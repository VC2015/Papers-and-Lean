import GenericML.Population

open MeasureTheory
namespace GenericML.Population
noncomputable section

/-- Conditional mean-square losses. The variance of Y in each arm enters the
same quadratic expectation as the squared error of the conditional mean. -/
def armLoss (m : Method) (p y0 y1 v0 v1 b s : ℝ) : ℝ := match m with
  | .wr => (p*((y1-b-(1-p)*s)^2+v1)+(1-p)*((y0-b+p*s)^2+v0))/(p*(1-p))
  | .ht => p*(((y1-b)/p-s)^2+v1/p^2)+(1-p)*((-(y0-b)/(1-p)-s)^2+v0/(1-p)^2)

def optimalBaseline (m : Method) (p y0 y1 : ℝ) : ℝ := match m with
  | .wr => y0+p*(y1-y0)
  | .ht => y0+(1-p)*(y1-y0)

def irreducible (m : Method) (p v0 v1 : ℝ) : ℝ := match m with
  | .wr => (p*v1+(1-p)*v0)/(p*(1-p))
  | .ht => v1/p+v0/(1-p)

theorem armLossDecomposition (m : Method) (p y0 y1 v0 v1 b s : ℝ)
    (hp : 0<p) (hq : p<1) :
    armLoss m p y0 y1 v0 v1 b s = (y1-y0-s)^2 +
      (optimalBaseline m p y0 y1-b)^2/(p*(1-p))+irreducible m p v0 v1 := by
  have h : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  cases m <;> simp only [armLoss,optimalBaseline,irreducible] <;>
    field_simp [ne_of_gt hp,h] <;> ring

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

theorem oracleDecomposition (m : Method) (p y0 y1 v0 v1 b s : Z → ℝ)
    (overlap : ∀ᵐ z ∂μ, 0<p z ∧ p z<1)
    (iτ : Integrable (fun z => (y1 z-y0 z-s z)^2) μ)
    (ib : Integrable (fun z => (optimalBaseline m (p z) (y0 z) (y1 z)-b z)^2/(p z*(1-p z))) μ)
    (iε : Integrable (fun z => irreducible m (p z) (v0 z) (v1 z)) μ) :
    (∫ z, armLoss m (p z) (y0 z) (y1 z) (v0 z) (v1 z) (b z) (s z) ∂μ) =
       (∫ z,(y1 z-y0 z-s z)^2 ∂μ) +
       (∫ z,(optimalBaseline m (p z) (y0 z) (y1 z)-b z)^2/(p z*(1-p z)) ∂μ) +
       (∫ z,irreducible m (p z) (v0 z) (v1 z) ∂μ) := by
  have plus := integral_add (iτ.add ib) iε
  simp only [Pi.add_apply] at plus
  rw [← integral_add iτ ib, ← plus]
  apply integral_congr_ae
  filter_upwards [overlap] with z h using armLossDecomposition m _ _ _ _ _ _ _ h.1 h.2

/-- Addition of a constant depending only on the baseline preserves every
risk minimizer in the effect class, including with misspecification. -/
theorem oracleMinimizers {F : Type*} (C : Set F) (risk actual : F → ℝ) (noise : ℝ)
    (identity : ∀ f ∈ C, actual f = risk f + noise) (s : F) (hs : s ∈ C) :
    (∀ f ∈ C, actual s ≤ actual f) ↔ (∀ f ∈ C, risk s ≤ risk f) := by
  constructor <;> intro h f hf
  · simpa only [identity s hs, identity f hf, add_le_add_iff_right] using h f hf
  · rw [identity s hs, identity f hf]; exact add_le_add_right (h f hf) _

end
end GenericML.Population
