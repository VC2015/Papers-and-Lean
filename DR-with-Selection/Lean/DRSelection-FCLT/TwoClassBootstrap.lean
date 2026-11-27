import TwoClassOrdinary
import JointOracleGrid

/-! The multiplier process uses one standard Gaussian weight per observed
row for both index classes. Their separate conditional grid approximations
therefore combine with the same mixed-covariance Gaussian laws used by the
ordinary empirical process. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open DRSelection.Bootstrap DRSelection.Inference DRSelection.Inference.GridConsistency DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
variable {A B S O : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
variable [MeasurableSpace S] [MeasurableSpace O]

noncomputable def sharedSum {V : Type*} {n : ℕ} (f : Fin n → PairPath A B) (w : Fin n → V → ℝ) (v : V) : PairPath A B :=
  ∑ i, (Real.sqrt n*(n:ℝ)⁻¹*(w i v - (n:ℝ)⁻¹ * ∑ j, w j v)) • f i

omit [DiscreteTopology A] [DiscreteTopology B] in
theorem sharedSum_apply {V : Type*} {n : ℕ} (f : Fin n → PairPath A B) (w : Fin n → V → ℝ) (v : V) (t : A ⊕ B) :
    sharedSum f w v t = Real.sqrt n * increment (fun i => w i v - (n:ℝ)⁻¹ * ∑ j, w j v) (fun i => f i t) := by
  simp only [sharedSum,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
    increment,←mul_assoc,mul_sum]

omit [DiscreteTopology A] [DiscreteTopology B] in
theorem measurable_sharedSum {V : Type*} [MeasurableSpace V] {n : ℕ} (f : Fin n → PairPath A B)
    (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i)) : Measurable (sharedSum f w) := by
  let F (z : Fin n → ℝ) := ∑ i, (Real.sqrt n*(n:ℝ)⁻¹*(z i - (n:ℝ)⁻¹ * ∑ j, z j)) • f i
  have hc : Continuous F := by unfold F; fun_prop
  exact hc.measurable.comp (measurable_pi_lambda _ hw)

private theorem target_tail (ν : ProbabilityMeasure (PairPath A B)) (k l : ℕ → ℕ)
    (a : ∀ m, Fin (k m) → A) (b : ∀ m, Fin (l m) → B) (u : ∀ m, A → Fin (k m)) (v : ∀ m, B → Fin (l m))
    (hA : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inl (a m) (u m) z δ)
    (hB : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inr (b m) (v m) z δ)
    {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun m => (ν : Measure _).real {z | δ < dist z
      (extendGrid (joinAnchor (u m) (v m)) (readGrid (joinPoint (a m) (b m)) z))}) atTop (𝓝 0) := by
  let J m := extendGrid (joinAnchor (u m) (v m)) ∘ readGrid (joinPoint (a m) (b m))
  let E m (z : PairPath A B) := dist z (J m z)
  have hE (m : ℕ) : Measurable (E m) :=
    (continuous_id.dist ((extendGrid_lipschitz _).continuous.comp (readGrid_lipschitz _).continuous)).measurable
  have lim : ∀ᵐ z ∂(ν : Measure _), Tendsto (fun m => E m z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [target_approx ν k l a b u v hA hB] with z hz
    simpa only [dist_self] using (tendsto_const_nhds (x:=z)).dist hz
  have hh := (tendstoInMeasure_of_tendsto_ae (fun m => (hE m).aestronglyMeasurable) lim) δ hδ
  have ht := (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hh
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [ENNReal.toReal_zero] using ht)
  intro m
  change (ν : Measure (PairPath A B)).real _ ≤ (ν : Measure (PairPath A B)).real {x | δ ≤ dist (E m x) 0}
  apply measureReal_mono (μ:=(ν:Measure (PairPath A B))) (h₂:=measure_ne_top _ _)
  intro z hz
  change δ ≤ dist (E m z) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hz.le

/-- Conditional convergence for the pair of index classes. The two
oscillation assumptions concern separate blocks; the covariance on each
mixed grid is derived from the actual joint rows and shared weights. -/
theorem conditional_two_class (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : S → PairPath A B) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (k l : ℕ → ℕ) (a : ∀ m, Fin (k m) → A) (b : ∀ m, Fin (l m) → B)
    (u : ∀ m, A → Fin (k m)) (v : ∀ m, B → Fin (l m)) (ν : ProbabilityMeasure (PairPath A B))
    (matchGrid : ∀ m, (ν : Measure _).map (readGrid (joinPoint (a m) (b m))) =
      (jointGridLaw P (fun j s => G s (joinPoint (a m) (b m) j)) (fun _ => mg _) (fun _ => h2 _) : Measure _))
    (νA : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inl (a m) (u m) z δ)
    (νB : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inr (b m) (v m) z δ) :
    let F := fun (n : ℕ) (o : O) => sharedSum (fun i : Fin n => G (W i.val o)) (w n)
    (∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {z | blockError Sum.inl (a m) (u m) (F n o z) δ}} < η) →
    (∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {z | blockError Sum.inr (b m) (v m) (F n o z) δ}} < η) →
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (F n o) ν) := by
  intro F oscA oscB
  let points m := joinPoint (a m) (b m)
  let anchors m := joinAnchor (u m) (v m)
  have hX n (o : O) (h : BLTest (PairPath A B)) : AEStronglyMeasurable (fun z => h.test (F n o z)) (Q n) :=
    (h.lip.continuous.measurable.comp (measurable_sharedSum _ (w n) (hw n))).aestronglyMeasurable
  apply conditional_law_from_finite_grids (fun _ => μ) Q (ν : Measure _) F hX (fun m => k m+l m)
    (fun m => readGrid (points m)) (fun m => extendGrid (anchors m)) (fun m => readGrid_lipschitz _) (fun m => extendGrid_lipschitz _)
  · intro m
    let ψ := fun j (s : S) => G s (points m j)
    let f n o := observed W ψ n o
    have mf n j (i : Fin n) : Measurable (fun o => f n o j i) := (mg _).comp (mw _)
    have fit : TendstoInMeasure μ (fun n o => meanSqError (f n o) (observed W ψ n o)) atTop 0 := by
      intro e he
      simp [f,meanSqError,avg_eq,not_le.mpr he]
    have ind : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => iid.indepFun h
    have same i : IdentDistrib (W i) (W 0) μ μ := ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
    have base : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,aemeasurable_id,by simp [law]⟩
    obtain ⟨hV,clt⟩ := iid_fitted_grid_multiplier_limit μ P W ind same base ψ (fun _ => mg _) (fun _ => h2 _)
      f mf fit Q w hw hi hN
    have htarget := (matchGrid m).trans (jointGridLaw_eq P ψ (fun _ => mg _) (fun _ => h2 _) hV)
    have eq (n : ℕ) (o : O) : readGrid (points m) ∘ F n o = (fun z j => Real.sqrt n *
        increment (fun i => w n i z - (n:ℝ)⁻¹ * ∑ l, w n l z) (f n o j)) := by
      funext z j
      exact sharedSum_apply _ _ _ _
    change (ν : Measure _).map (readGrid (points m)) = gridGaussianLaw hV.sqrt at htarget
    simpa only [eq,htarget] using clt
  · intro δ hδ κ hκ η hη
    obtain ⟨m,ht,ha,hb⟩ := (((target_tail ν k l a b u v νA νB hδ).eventually_lt_const hκ).and
      ((oscA _ _ _ hδ (half_pos hκ) (half_pos hη)).and (oscB _ _ _ hδ (half_pos hκ) (half_pos hη)))).exists
    refine ⟨m,ht.le,?_⟩
    filter_upwards [ha,hb] with n hl hr
    let L o := {z | blockError Sum.inl (a m) (u m) (F n o z) δ}
    let R o := {z | blockError Sum.inr (b m) (v m) (F n o z) δ}
    let C := {o | κ/2 < (Q n).real (L o)}
    let D := {o | κ/2 < (Q n).real (R o)}
    apply le_trans (b:=μ.real (C ∪ D)) (measureReal_mono (μ:=μ) ?_)
    · exact (measureReal_union_le _ _).trans (by dsimp [C,D,L,R]; linarith)
    · intro o ho
      have eq : {z | δ < dist (F n o z) (extendGrid (anchors m) (readGrid (points m) (F n o z)))} = L o ∪ R o := by
        ext z
        exact error_iff _ _ _ _ _ hδ.le
      change κ < (Q n).real _ at ho
      rw [eq] at ho
      change κ/2 < (Q n).real (L o) ∨ κ/2 < (Q n).real (R o)
      by_cases hh : κ/2 < (Q n).real (L o)
      · exact Or.inl hh
      · right
        linarith [measureReal_union_le (μ:=Q n) (L o) (R o),not_lt.mp hh]

end DRSelection.TwoClass
