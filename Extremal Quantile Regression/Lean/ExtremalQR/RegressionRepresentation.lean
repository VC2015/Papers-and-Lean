import ExtremalQR.RegressionCriterion
import ExtremalQR.Extreme

/-! The inverse Hessian applied to the sample score gives a first-order
representation of the fitted regression coefficients. We obtain the local
quadratic approximation directly from the observed check-loss criterion. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Intermediate ExtremalQR.StochasticArgmin

private theorem crossing_nonnegative (v u : ℝ) : 0 ≤ crossingRemainder v u := by
  simp only [crossingRemainder,max_def]
  split_ifs <;> linarith

private theorem crossing_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ell : E →ₗ[ℝ] ℝ) (u : ℝ) : ConvexOn ℝ univ (fun z => crossingRemainder (ell z) u) := by
  let H := ((ell.convexOn (s := univ) convex_univ).add_const (-u)).sup (convexOn_const (0:ℝ) convex_univ)
  let slope : E →ₗ[ℝ] ℝ := (-(if u ≤ 0 then (1:ℝ) else 0)) • ell
  have h := (H.add_const (-max (-u) 0)).add (slope.convexOn (s := univ) convex_univ)
  convert h using 1
  ext z
  dsimp [crossingRemainder,slope]
  simp only [sub_eq_add_neg, smul_eq_mul]
  ring

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)
variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem convex_drift (ell : X → V d →ₗ[ℝ] ℝ) (m : ℝ) (n : ℕ) (w : Ω) :
    ConvexOn ℝ univ (fun z => S.drift m (fun x => ell x z) n w) := by
  let u := fun i => S.scale m n*((S.Z n i w).2-q (S.Z n i w).1 (S.p n))
  have hc (t : Finset (Fin (S.T n))) : ConvexOn ℝ univ
      (fun z => ∑ i ∈ t, crossingRemainder (ell (S.Z n i w).1 z) (u i)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using convexOn_const (0:ℝ) (convex_univ : Convex ℝ (univ : Set (V d)))
    | insert i t hi ih =>
      simpa [Finset.sum_insert hi] using (crossing_convex (ell (S.Z n i w).1) (u i)).add ih
  simpa [drift,fittedRemainder,Finset.sum_apply,u] using
    (hc Finset.univ).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
private theorem nonnegative_drift (ell : X → V d →ₗ[ℝ] ℝ) (m : ℝ) (n : ℕ) (w : Ω) (z : V d) :
    0 ≤ S.drift m (fun x => ell x z) n w := by
  simp only [drift, Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ => crossing_nonnegative _ _)

/-- The local uniform approximation to the actual sample drift in Theorem 5.1.
`H` names the continuous quadratic form given by the displayed design integral. -/
theorem uniform_quadratic_drift (ell : X → V d →ₗ[ℝ] ℝ)
    (meas : ∀ z, Measurable (fun x => ell x z))
    (bounded : ∀ z, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |ell x z| ≤ B)
    {m : ℝ} (hm : 1 < m) (H : V d → ℝ) (cont : Continuous H)
    (moment : ∀ z, H z = ∫ x, (ell x z)^2/2*(curvature m ξ/(K x)^ξ) ∂μ) :
    ∀ R > 0, ∀ δ > 0, Tendsto (fun n => P {w | ∃ z, ‖z‖ ≤ R ∧
      δ ≤ |S.drift m (fun x => ell x z) n w-H z|}) atTop (𝓝 0) := by
  apply convex_uniform_in_probability P _ H cont (S.convex_drift ell m) (S.nonnegative_drift ell m)
  intro z δ hδ
  obtain ⟨B,hB,hb⟩ := bounded z
  rw [moment]
  exact S.drift_in_probability hm _ (meas z) hB hb δ hδ

/-- The sample score as a linear functional of coefficient displacement. Its
weak indicator gives an identity for the empirical loss at ties. -/
noncomputable def score (ell : X → V d →ₗ[ℝ] ℝ) (n : ℕ) (w : Ω) : V d →ₗ[ℝ] ℝ :=
  (S.rootCount n)⁻¹ • ∑ i, ((if (S.Z n i w).2 ≤ q (S.Z n i w).1 (S.p n) then (1:ℝ) else 0) -
    S.p n) • ell (S.Z n i w).1

private theorem loss_gap (p u v : ℝ) :
    Extreme.checkLoss p (u-v)-Extreme.checkLoss p u =
      ((if u ≤ 0 then 1 else 0)-p)*v + crossingRemainder v u := by
  rw [Extreme.checkLoss_split, show Extreme.checkLoss p u = p*u+max (-u) 0 by
    simpa [Extreme.hinge] using Extreme.checkLoss_split p u 0]
  unfold crossingRemainder Extreme.hinge
  ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- Any minimizing coefficient estimate minimizes the score-plus-drift criterion
after scaling. `β` is its population coefficient and `y` the fitted coefficient. -/
theorem normalized_minimizes (ell : X → V d →ₗ[ℝ] ℝ) (β y : V d) (n : ℕ) (w : Ω)
    (linearQ : ∀ x, q x (S.p n) = ell x β) {m : ℝ} (ha : 0 < S.scale m n)
    (minim : ∀ v, ∑ i, Extreme.checkLoss (S.p n) ((S.Z n i w).2 - ell (S.Z n i w).1 y) ≤
      ∑ i, Extreme.checkLoss (S.p n) ((S.Z n i w).2 - ell (S.Z n i w).1 v)) :
    let z := S.scale m n • (y-β)
    ∀ t, S.score ell n w z + S.drift m (fun x => ell x z) n w ≤
      S.score ell n w t + S.drift m (fun x => ell x t) n w := by
  intro z t
  let p := S.p n
  let a := S.scale m n
  let loss := fun v : V d => ∑ i, Extreme.checkLoss p ((S.Z n i w).2 - ell (S.Z n i w).1 v)
  have eq (s : V d) : S.score ell n w s + S.drift m (fun x => ell x s) n w =
      (S.rootCount n)⁻¹ * (a * (loss (β+a⁻¹ • s)-loss β)) := by
    simp only [score,drift,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_apply,
      LinearMap.sum_apply,Function.comp_apply,← mul_add,← Finset.sum_add_distrib,loss,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let z' := S.Z n i w
    let u := z'.2-ell z'.1 β
    let v := ell z'.1 s
    have hom (r : ℝ) : Extreme.checkLoss p (a*r) = a*Extreme.checkLoss p r := by
      have he : a*r ≤ 0 ↔ r ≤ 0 := by simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left ha : a*r ≤ a*0 ↔ r ≤ 0)
      simp [Extreme.checkLoss,he]; ring
    have hit : a*u ≤ 0 ↔ z'.2 ≤ q z'.1 (S.p n) := by
      have hh : a*u ≤ 0 ↔ u ≤ 0 := by simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left ha : a*u ≤ a*0 ↔ u ≤ 0)
      simpa only [u,sub_nonpos,linearQ] using hh
    have vsub : a*(z'.2-ell z'.1 (β+a⁻¹ • s)) = a*u-v := by
      simp [u,v,map_add,map_smul,ha.ne',a,smul_eq_mul]
      field_simp [ha.ne']; ring
    have H := loss_gap p (a*u) v
    simp only [hit] at H
    rw [← vsub,hom,hom] at H
    change ((if z'.2 ≤ q z'.1 (S.p n) then (1:ℝ) else 0)-p)*v +
      crossingRemainder v (a*(z'.2-q z'.1 (S.p n))) = _
    rw [linearQ]
    simp only [u,linearQ] at H
    simp only [mul_sub] at H ⊢
    exact H.symm
  rw [eq,eq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply sub_le_sub_right
  have hz : β+a⁻¹ • z = y := by
    dsimp only [z]
    rw [← smul_assoc]
    simp [a,ha.ne']
  rw [hz]
  exact minim _

end ExtremalQR.Curvature.IntermediateSample
