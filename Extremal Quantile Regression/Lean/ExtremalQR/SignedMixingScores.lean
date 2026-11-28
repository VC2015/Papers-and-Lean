import ExtremalQR.RareWeightedScores

/-! Signed Cramér–Wold scores have a small deterministic term outside the
tail event. The covariance estimate accounts for this term as well. -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → ℝ} (mf : Measurable f) {b : ℝ} (hf : ∀ w, |f w| ≤ b) : Integrable f P :=
  (integrable_const b).mono' mf.aestronglyMeasurable (.of_forall hf)

/-- Mixing controls any two signed bounded functions of the observations. -/
theorem bounded_score_covariance {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (U V : Ω → E) (mU : Measurable U) (mV : Measurable V)
    (f g : E → ℝ) (mf : Measurable f) (mg : Measurable g) (B : ℝ) (bp : 0 < B)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) (a : ℝ)
    (mix : ∀ D, MeasurableSet D → ∀ F, MeasurableSet F →
      |P.real ((U ⁻¹' D) ∩ (V ⁻¹' F))-P.real (U ⁻¹' D)*P.real (V ⁻¹' F)| ≤ a) :
    |(∫ w, f (U w)*g (V w) ∂P) - (∫ w, f (U w) ∂P)*(∫ w, g (V w) ∂P)| ≤ (2*B)^2*a := by
  let F := fun x => (f x+B)/(2*B)
  let G := fun x => (g x+B)/(2*B)
  have mF : Measurable F := (mf.add_const B).div_const _
  have mG : Measurable G := (mg.add_const B).div_const _
  have unit {z : ℝ} (h : |z| ≤ B) : (z+B)/(2*B) ∈ Icc 0 1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp h
    constructor
    · apply div_nonneg <;> linarith
    · apply (div_le_iff₀ (by positivity)).mpr; linarith
  have bound := covariance_of_level_sets P (F ∘ U) (G ∘ V) (mF.comp mU) (mG.comp mV)
    (fun w => unit (bf _)) (fun w => unit (bg _)) a (fun t _ u _ =>
      mix {x | t ≤ F x} (measurableSet_le measurable_const mF) {x | u ≤ G x} (measurableSet_le measurable_const mG))
  have fi : Integrable (fun w => f (U w)) P := bounded_integrable P (mf.comp mU) (fun w => bf (U w))
  have gi : Integrable (fun w => g (V w)) P := bounded_integrable P (mg.comp mV) (fun w => bg (V w))
  have fgi : Integrable (fun w => f (U w)*g (V w)) P := bounded_integrable P
    ((mf.comp mU).mul (mg.comp mV)) (fun w => by
      rw [abs_mul]; exact mul_le_mul (bf _) (bg _) (abs_nonneg _) bp.le)
  have prod (w) : (F ∘ U) w*(G ∘ V) w =
      (f (U w)*g (V w)+f (U w)*B+g (V w)*B+B^2)/(2*B)^2 := by
    dsimp [F,G]; ring
  simp_rw [prod] at bound
  simp only [F,G,Function.comp_apply,integral_div] at bound
  rw [integral_add (f := fun w => f (U w)*g (V w)+f (U w)*B+g (V w)*B) ((fgi.add (fi.mul_const B)).add (gi.mul_const B)) (integrable_const (B^2)),
    integral_add (f := fun w => f (U w)*g (V w)+f (U w)*B) (fgi.add (fi.mul_const B)) (gi.mul_const B),
    integral_add fgi (fi.mul_const B),integral_add fi (integrable_const B),
    integral_add gi (integrable_const B)] at bound
  simp only [integral_mul_const,integral_const,measureReal_univ_eq_one,one_smul] at bound
  have ident (x y z : ℝ) : (z+x*B+y*B+B^2)/(2*B)^2-(x+B)/(2*B)*((y+B)/(2*B)) =
      (z-x*y)/(2*B)^2 := by ring
  rw [ident,abs_div,abs_of_pos (sq_pos_of_pos (show 0 < 2*B by positivity)),div_le_iff₀ (sq_pos_of_pos (show 0 < 2*B by positivity))] at bound
  simpa only [mul_comm a] using bound

end
end ExtremalQR.PointProcess
