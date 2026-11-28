import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Tactic

/-! # The finite-sample transform of the intermediate score

With independent observations, the characteristic function of the row sum
is a power of the single-observation transform. In the intercept model each
summand takes just two values.
-/
open MeasureTheory ProbabilityTheory Complex Filter
open scoped BigOperators
namespace ExtremalQR.BernoulliTransform

/-- Fubini applied to the common product law gives the exact characteristic
function of any scalar projection of a row sum. The argument `v` can include
the row normalization. -/
theorem iid_transform {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (X : Fin n → Ω → S) (hm : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = ν) (v : S → ℝ) (hv : Measurable v) :
    (∫ ω, Complex.exp ((∑ i, v (X i ω) : ℝ) * I) ∂P) =
    (∫ y, Complex.exp ((v y : ℂ) * I) ∂ν) ^ n := by
  classical
  let f (y : S) : ℂ := Complex.exp ((v y : ℂ) * I)
  have mf : Measurable f := by dsimp [f]; fun_prop
  have mp : Measurable (fun y : Fin n → S => ∏ i, f (y i)) := by fun_prop
  have mj : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hm
  have joint := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp ind
  simp_rw [hlaw] at joint
  have split (ω : Ω) : Complex.exp ((∑ i, v (X i ω) : ℝ) * I) = ∏ i, f (X i ω) := by
    simp only [ofReal_sum, Finset.sum_mul, Complex.exp_sum, f]
  simp_rw [split]
  calc
    _ = ∫ y : Fin n → S, ∏ i, f (y i) ∂(P.map (fun ω i => X i ω)) :=
      (integral_map mj.aemeasurable mp.aestronglyMeasurable).symm
    _ = _ := by
      rw [joint]
      letI : MeasureSpace S := ⟨ν⟩
      letI : IsProbabilityMeasure (volume : Measure S) := ‹IsProbabilityMeasure ν›
      simpa only [Fintype.card_fin] using (integral_fintype_prod_eq_pow (Fin n) f)

/-- The characteristic function of the centered rare-event indicator. -/
theorem bernoulli_transform {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (X : Fin n → Ω → S) (hm : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = ν) (A : Set S) (hA : MeasurableSet A)
    (p t : ℝ) (hp : ν.real A = p) :
    (∫ ω, Complex.exp (((∑ i, t * (A.indicator (fun _ => (1 : ℝ)) (X i ω) - p) : ℝ) : ℂ) * I) ∂P) =
      ((1 - p : ℂ) * Complex.exp ((t * (-p) : ℝ) * I) +
        (p : ℂ) * Complex.exp ((t * (1-p) : ℝ) * I)) ^ n := by
  classical
  let v (y : S) := t * (A.indicator (fun _ => (1 : ℝ)) y - p)
  have hv : Measurable v := measurable_const.mul
    ((Measurable.indicator measurable_const hA).sub measurable_const)
  rw [iid_transform P ν X hm ind hlaw v hv]
  congr 1
  let b : ℂ := Complex.exp ((t * (1-p) : ℝ) * I)
  let a : ℂ := Complex.exp ((t * (-p) : ℝ) * I)
  have eqf : (fun y => Complex.exp ((v y : ℂ) * I)) =
      A.piecewise (fun _ => b) (fun _ => a) := by
    funext y
    by_cases hy : y ∈ A <;> simp [v, Set.indicator, Set.piecewise, hy, a, b]
  rw [eqf, integral_piecewise hA (integrable_const b).integrableOn (integrable_const a).integrableOn,
    setIntegral_const, setIntegral_const, measureReal_compl hA, hp]
  simp [Complex.real_smul, a, b, add_comm]

end ExtremalQR.BernoulliTransform
