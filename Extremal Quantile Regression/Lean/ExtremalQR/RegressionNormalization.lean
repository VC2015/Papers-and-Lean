import ExtremalQR.Extreme
import ExtremalQR.Centering

/-! Equations (4.1), (4.3), and (9.23)–(9.28). The finite-sample
change of variables works for every minimizing selection, including ties. -/
open Finset
namespace ExtremalQR.Extreme
noncomputable section

def sampleValue {D : Type*} (n : ℕ) (U : ℕ → ℝ) (mark : ℕ → D)
    (v : D → ℝ) (τ δ : ℝ) : ℝ :=
  (∑ i ∈ range n, cutHinge δ (U i) (v (mark i))) - τ * ∑ i ∈ range n, v (mark i)

theorem normalized_regression_minimizes {E D : Type*} [AddCommGroup E] [Module ℝ E]
    (X : D → E →ₗ[ℝ] ℝ) (e : E) (he : ∀ d, X d e = 1)
    (n : ℕ) (Y : ℕ → ℝ) (mark : ℕ → D) (β βr : E) (τ δ b s : ℝ) (hs : 0 < s)
    (opt : ∀ a, (∑ i ∈ range n, checkLoss τ (Y i-X (mark i) β)) ≤
      ∑ i ∈ range n, checkLoss τ (Y i-X (mark i) a)) :
    let U := fun i => (Y i-X (mark i) βr-b)/s
    let hat := s⁻¹ • (β-βr-b • e)
    ∀ z, sampleValue n U mark (fun d => X d hat) τ δ ≤
      sampleValue n U mark (fun d => X d z) τ δ := by
  intro U hat z
  let A := fun z : E => βr+b • e+s • z
  have recon : A hat = β := by
    simp only [A,hat,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel
  have loss (z : E) :
      (∑ i ∈ range n, checkLoss τ (Y i-X (mark i) (A z))) =
      s*(sampleValue n U mark (fun d => X d z) τ δ +
        ∑ i ∈ range n, (hinge (U i) (-δ)+τ*U i)) := by
    have eq (i) : Y i-X (mark i) (A z) = s*(U i-X (mark i) z) := by
      simp only [A,U,map_add,map_smul,he,smul_eq_mul,mul_one]
      field_simp
      ring
    have scale (t : ℝ) : checkLoss τ (s*t) = s*checkLoss τ t := by
      simp only [checkLoss,show s*t ≤ 0 ↔ t ≤ 0 by simpa using (mul_le_mul_left hs : s*t ≤ s*0 ↔ t ≤ 0)]
      ring
    simp_rw [eq,scale]
    rw [← Finset.mul_sum,sample_rearrangement (range n) U (fun i => X (mark i) z) τ δ]
    unfold sampleValue
    ring
  have cmp := opt (A z)
  rw [← recon,loss,loss] at cmp
  exact le_of_add_le_add_right ((mul_le_mul_left hs).mp cmp)

theorem normalized_population_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β βr βτ e : E) (b s : ℝ) :
    s⁻¹ • (β-βr-b • e) - s⁻¹ • (βτ-βr-b • e) = s⁻¹ • (β-βτ) := by
  rw [← smul_sub]
  congr 1
  abel
end
end ExtremalQR.Extreme
