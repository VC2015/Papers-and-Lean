import DonskerMultiplierSampling
import DonskerCanonicalLaw
import DonskerNetTight
import MarginalHJGrid

/-! The Donsker hypothesis can be posed on the canonical sequence of iid
finite product laws. A measured data vector with the same product law
inherits its outer weak limit by sandwiching each bounded test between
its two measurable envelopes. No measurability of the empirical path
as a random element of the sup-norm space is imposed. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier

/-- The n observed rows have their canonical iid product law. -/
theorem sample_preserves {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) (P : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P) (n : ℕ) :
    MeasurePreserving (fun o (i : Fin n) => W i.val o) μ (Measure.pi (fun _ : Fin n => P)) := by
  refine ⟨measurable_pi_lambda _ (fun j => mw j.val),?_⟩
  have eq := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (mw i.val).aemeasurable)).mp
    (iid.precomp (Fin.val_injective (n:=n)))
  simpa only [law] using eq

/-- Ordinary outer weak convergence transfers from the canonical sample to
any realization with the same iid law, including nonmeasurable processes. -/
theorem canonical_weak_pullback {O : Type*} [MeasurableSpace O] {S : Type*} [MeasurableSpace S]
    {E H : Type*} [TopologicalSpace E] [MeasurableSpace H]
    (μ : Measure O) (P : Measure S) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (Z : (n : ℕ) → (Fin n → S) → E) (view : H → E)
    (hj : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P)) (fun x => φ (Z n x))) atTop
      (𝓝 (∫ z, φ (view z) ∂ν))) (φ : E →ᵇ ℝ) :
    Tendsto (fun n => OuterWeak.upper μ (fun o => φ (Z n (fun i => W i.val o)))) atTop
      (𝓝 (∫ z, φ (view z) ∂ν)) := by
  have hi (ψ : E →ᵇ ℝ) (n : ℕ) := upper_pullback_le μ _ _ (sample_preserves μ P W mw iid law n)
    (fun x => ψ (Z n x)) ‖ψ‖ (fun x => ψ.norm_coe_le_norm _)
  have lo := (hj (-φ)).neg
  simp only [BoundedContinuousFunction.neg_apply, integral_neg, neg_neg] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo (hj φ) _ (hi φ)
  intro n
  exact (neg_le_neg (hi (-φ) n)).trans
    (lower_le_upper μ (fun o => φ (Z n (fun i => W i.val o))) ‖φ‖ (fun o => φ.norm_coe_le_norm _))

/-- A canonical ordinary marginal CLT controls approximation on any grids
reconstructing almost every target path. -/
theorem canonical_grid_tails {S E : Type*} [MeasurableSpace S]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] (P : Measure S) [IsProbabilityMeasure P]
    (Z : (n : ℕ) → (Fin n → S) → E) (ν : ProbabilityMeasure E)
    (hj : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P)) (fun x => φ (Z n x))) atTop
      (𝓝 (∫ e, φ e ∂(ν:Measure E)))) (J : ℕ → E → E) (cont : ∀ m, Continuous (J m))
    (approx : ∀ᵐ e ∂(ν:Measure E), Tendsto (fun m => J m e) atTop (𝓝 e))
    {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, (Measure.pi (fun _ : Fin n => P)).real {x | δ ≤ dist (Z n x) (J m (Z n x))} < η := by
  let D m e := dist e (J m e)
  have dc m : Continuous (D m) := continuous_id.dist (cont m)
  have lim : ∀ᵐ e ∂(ν:Measure E), Tendsto (fun m => D m e) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [approx] with e h
    simpa only [D,dist_self] using (tendsto_const_nhds (x:=e)).dist h
  have t := (tendstoInMeasure_of_tendsto_ae (fun m => (dc m).aestronglyMeasurable) lim) δ hd
  have t' : Tendsto (fun m => (ν : Measure E) {e | δ ≤ D m e}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,D] using t
  filter_upwards [t'.eventually_lt_const (ENNReal.ofReal_pos.mpr he)] with m hm
  have ls := OuterWeak.hj_limsup_closed (fun n => (⟨Measure.pi (fun _ : Fin n => P),inferInstance⟩ :
    ProbabilityMeasure (Fin n → S))) Z ν hj (isClosed_le (continuous_const (y:=δ)) (dc m))
  filter_upwards [eventually_lt_of_limsup_lt (ls.trans_lt hm)] with n hn
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn).trans_eq (ENNReal.toReal_ofReal he.le)

end DRSelection.DonskerMultiplier
