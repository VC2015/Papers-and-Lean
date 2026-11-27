import HJConditionalDelta
import HJDelta

/-! If an estimated argument is outside the functional's domain, an
implementation may return a default value. The limit requires agreement
only for admissible data and multiplier draws. -/
open Filter MeasureTheory Set
open DRSelection.Bootstrap
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

variable {A W : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Two outputs can be interchanged in conditional probability whenever
they agree on admissible draws. The exceptional data and conditional
multiplier sections are measured by their outer probabilities. -/
private theorem localize_remainder (good : ∀ n, Set (A n)) (valid : ∀ n, A n → Set (W n))
    (Z Y H : ∀ n, A n → W n → F)
    (agree : ∀ n d, d ∈ good n → ∀ w ∈ valid n d, Y n d w = Z n d w)
    (pg : Tendsto (fun n => (P n).real (good n)ᶜ) atTop (𝓝 0))
    (pv : VanishesInOuterProbability P (fun n d => (Q n).real (valid n d)ᶜ))
    (small : ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n d => (Q n).real
      {w | δ < dist (Z n d w) (H n d w)})) :
    ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n d => (Q n).real
      {w | δ < dist (Y n d w) (H n d w)}) := by
  classical
  intro δ hδ κ hκ
  let tail := fun n d => {w | δ < dist (Z n d w) (H n d w)}
  let bad₁ n := {d | κ/2 < (Q n).real (valid n d)ᶜ}
  let bad₂ n := {d | κ/2 < (Q n).real (tail n d)}
  have incl n : {d | κ < (Q n).real {w | δ < dist (Y n d w) (H n d w)}} ⊆
      (good n)ᶜ ∪ (bad₁ n ∪ bad₂ n) := by
    intro d hd
    by_contra h
    have g : d ∈ good n := not_not.mp (fun ng => h (Or.inl ng))
    have v : (Q n).real (valid n d)ᶜ ≤ κ/2 := le_of_not_gt (fun ex => h (Or.inr (Or.inl ex)))
    have r : (Q n).real (tail n d) ≤ κ/2 := le_of_not_gt (fun ex => h (Or.inr (Or.inr ex)))
    have sub : {w | δ < dist (Y n d w) (H n d w)} ⊆ (valid n d)ᶜ ∪ tail n d := by
      intro w ex
      by_cases hw : w ∈ valid n d
      · exact Or.inr (by simpa only [mem_setOf_eq,agree n d g w hw] using ex)
      · exact Or.inl hw
    have upper := (measureReal_mono (μ:=Q n) sub).trans
      ((measureReal_union_le _ _).trans (add_le_add v r))
    exact (not_lt_of_ge (upper.trans_eq (add_halves _))) hd
  have lim := pg.add ((pv _ (half_pos hκ)).add (small _ hδ _ (half_pos hκ)))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [add_zero] using lim)
  intro n
  exact (measureReal_mono (incl n)).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

/-- Conditional functional delta method for any multiplier-measurable
version of the computed change. Values outside the domain are arbitrary,
and no measurability of the raw extension of the functional is required. -/
theorem hj_conditional_delta_version
    (base : ∀ n, A n → E) (B : ∀ n, A n → W n → E) (Y : ∀ n, A n → W n → F)
    (μ ν : ProbabilityMeasure E) {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D T x L) (addT : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (positive : ∀ᶠ n in atTop, 0 < t n)
    (dataHJ : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun d => g (base n d)))
      atTop (𝓝 (∫ z, g z ∂(μ : Measure E))))
    (tμ : TightIn μ T) (tν : TightIn ν T) (mB : ∀ n d, AEMeasurable (B n d) (Q n))
    (boot : VanishesInOuterProbability P (fun n d => lawGap (Q n) (B n d) (ν : Measure E)))
    (dom : Tendsto (fun n => (P n).real {d | x+t n • base n d ∉ D}) atTop (𝓝 0))
    (domB : VanishesInOuterProbability P (fun n d => (Q n).real
        {w | (x+t n • base n d)+t n • B n d w ∉ D}))
    (mY : ∀ n d, AEMeasurable (Y n d) (Q n))
    (agree : ∀ n d, x+t n • base n d ∈ D → ∀ w, (x+t n • base n d)+t n • B n d w ∈ D →
      Y n d w = change f (x+t n • base n d) (t n) (B n d w)) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (Y n d) ((ν : Measure E).map L)) := by
  let Z := fun n d w => change f (x+t n • base n d) (t n) (B n d w)
  let H := fun n d w => L (B n d w)
  have sm : ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n d => (Q n).real {w | δ < dist (Z n d w) (H n d w)}) :=
    hj_conditional_remainder P Q base B μ ν deriv addT ht positive dataHJ tμ tν mB boot dom domB
  have rem := localize_remainder P Q (fun n => {d | x+t n • base n d ∈ D})
    (fun n d => {w | (x+t n • base n d)+t n • B n d w ∈ D}) Z Y H agree dom domB sm
  exact conditional_delta_transfer P Q (ν : Measure E) L B Y mB mY boot rem


/-- The ordinary statistic can also be any version agreeing with the
nonlinear change on admissible data. Upper and lower expectations allow
the version to depend nonmeasurably on the observations. -/
theorem hj_delta_version (base : ∀ n, A n → E) (Y : ∀ n, A n → F) (μ : ProbabilityMeasure E)
    {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D T x L) (ht : Tendsto t atTop (𝓝 0))
    (positive : ∀ᶠ n in atTop, 0 < t n)
    (dataHJ : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun d => g (base n d)))
      atTop (𝓝 (∫ z, g z ∂(μ : Measure E)))) (tμ : TightIn μ T)
    (dom : Tendsto (fun n => P n {d | x+t n • base n d ∉ D}) atTop (𝓝 0))
    (agree : ∀ n d, x+t n • base n d ∈ D → Y n d = change f x (t n) (base n d))
    (test : F →ᵇ ℝ) :
    Tendsto (fun n => OuterWeak.upper (P n) (fun d => test (Y n d))) atTop (𝓝 (∫ z, test z ∂(μ : Measure E).map L)) ∧
    Tendsto (fun n => OuterWeak.lower (P n) (fun d => test (Y n d))) atTop (𝓝 (∫ z, test z ∂(μ : Measure E).map L)) := by
  let p := fun n => (⟨P n,inferInstance⟩ : ProbabilityMeasure (A n))
  let target := μ.map L.continuous.measurable.aemeasurable
  apply OuterWeak.hj_converging_together p (fun n d => change f x (t n) (base n d)) Y target _ _ test
  · exact fun g => (hj_delta_method p base deriv ht positive dataHJ tμ dom g).1
  · intro δ hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds dom (fun _ => zero_le _) _
    intro n
    apply measure_mono
    intro d hd valid
    change δ ≤ dist (change f x (t n) (base n d)) (Y n d) at hd
    rw [agree n d valid,dist_self] at hd
    exact (not_le_of_gt hδ) hd

end DRSelection.HadamardDelta
