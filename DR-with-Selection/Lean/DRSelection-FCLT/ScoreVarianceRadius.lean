import ScoreMetric
import Mathlib.Probability.Variance

/-! A deterministic population radius for ghost-sample symmetrization. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.FCLT.Brackets
namespace DRSelection.FCLT.Chaining

theorem score_variance_radius {W : Type*} [MeasurableSpace W] (P : Measure W)
    [IsProbabilityMeasure P] (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (hmeas : ∀ x, Measurable (a x) ∧ Measurable (b x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > (0:ℝ), ∀ t s : ScoreIndex d, nearby h t s →
      let g := fun w => marked (a t.1.val) (b t.1.val) D Y t.2 w -
        marked (a s.1.val) (b s.1.val) D Y s.2 w
      Measurable g ∧ MemLp g 2 P ∧ variance g P ≤ ε^2/8 := by
  let C := 8*L^2 + 2*B^2*M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let h := min 1 ((ε^2/8)/(C+1))
  have hp : 0 < h := lt_min one_pos (div_pos (by positivity) (by linarith))
  have h1 : h ≤ 1 := min_le_left _ _
  have hsize : h*(C+1) ≤ ε^2/8 := (le_div_iff₀ (by linarith : 0 < C+1)).mp (min_le_right _ _)
  refine ⟨h,hp,?_⟩
  intro t s near g
  have hc := coeff _ _ t.1.prop s.1.prop h hp.le near.2.2.2
  have hm t' (y : ℝ) : Measurable (marked (a t') (b t') D Y y) :=
    (hmeas _).1.add (Measurable.ite (hD.inter (measurableSet_le hY measurable_const)) (hmeas _).2 measurable_const)
  have mg : Measurable g := (hm _ _).sub (hm _ _)
  have m := marked_mse P _ _ _ _ D Y hD hY t.2 s.2 (L*h) B (mul_nonneg hL hp.le) hB
    (fun w => (hc w).1) (fun w => (hc w).2) (bound _ t.1.prop) (bound _ s.1.prop) (hmeas _) (hmeas _)
  have hLp : MemLp g 2 P := (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr m.1
  refine ⟨mg,hLp,?_⟩
  have hvariance := variance_def' hLp
  change variance g P = (∫ w, (g w)^2 ∂P) - (∫ w, g w ∂P)^2 at hvariance
  have hmse : (∫ w, (g w)^2 ∂P) ≤ 8*(L*h)^2 + 2*B^2*|rank P D Y t.2-rank P D Y s.2| := m.2
  have hr := (rank_distance_bound P D Y hD hY M stripBound near.1 near.2.1).trans
    (mul_le_mul_of_nonneg_left near.2.2.1 hM)
  have hh := mul_nonneg (show 0 ≤ 8*L^2 by positivity) (mul_nonneg hp.le (sub_nonneg.mpr h1))
  dsimp [C] at hsize
  nlinarith only [hvariance,sq_nonneg (∫ w, g w ∂P),hmse, mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*B^2 by positivity),hh,hsize,hp.le]

end DRSelection.FCLT.Chaining
