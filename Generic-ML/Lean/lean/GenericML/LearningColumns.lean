import GenericML.LearningTrial

/-! Finite aggregation in Appendix C. Each arm-adjusted regression has one
transformed column per baseline candidate and one per effect candidate. -/
open MeasureTheory Finset GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section
variable {Z X B S : Type*} [MeasurableSpace Z] [MeasurableSpace X]
variable {μ : Measure X} {ν : Measure Z} {K : ℝ}

/-- Convex combinations preserve the envelope of the underlying predictors. -/
def simplexDictionary {k : ℕ} (cols : Fin k → Z → ℝ)
    (m : ∀ i, Measurable (cols i)) (b : ∀ i z, |cols i z| ≤ K) :
    Dictionary Z (stdSimplex ℝ (Fin k)) K where
  val z f := ∑ i, f.val i * cols i z
  meas f := Finset.measurable_sum _ fun i _ => measurable_const.mul (m i)
  bound z f := calc
    |∑ i, f.val i * cols i z| ≤ ∑ i, |f.val i * cols i z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, f.val i * K := sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (f.property.1 i)]
      exact mul_le_mul_of_nonneg_left (b i z) (f.property.1 i)
    _ = K := by rw [← sum_mul,f.property.2,one_mul]
  segment f g t h0 h1 := by
    let v := (1-t) • f.val + t • g.val
    have hv : v ∈ stdSimplex ℝ (Fin k) :=
      convex_stdSimplex ℝ (Fin k) f.property g.property (sub_nonneg.mpr h1) h0 (by ring)
    refine ⟨⟨v,hv⟩,fun z => ?_⟩
    change (∑ i, ((1-t)*f.val i + t*g.val i)*cols i z) = _
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    ring

/-- The two sets of initial predictors may use independent coefficient vectors.
Centering at the population minimizer subtracts its coefficients columnwise. -/
theorem centeredColumns {k : ℕ}
    (T : Trial X Z μ ν K) (Db : Dictionary Z B K) (Ds : Dictionary Z S K)
    (m : Method) (star : B×S)
    (bc sc : Fin k → Z → ℝ) (bw : B → Fin k → ℝ) (sw : S → Fin k → ℝ)
    (base : ∀ z f, Db.val z f = ∑ j, bw f j * bc j z)
    (signal_repr : ∀ z f, Ds.val z f = ∑ j, sw f j * sc j z) :
    ∃ (cols : Sum (Fin k) (Fin k) → X → ℝ) (coeff : (B×S) → Sum (Fin k) (Fin k) → ℝ),
      ∀ x f, (regression T Db Ds m).pred x f - (regression T Db Ds m).pred x star =
        ∑ j, coeff f j * cols j x := by
  let cols : Sum (Fin k) (Fin k) → X → ℝ :=
    Sum.elim (fun j x => scale m (T.p (T.z x)) (T.arm x)*bc j (T.z x))
      (fun j x => signal m (T.p (T.z x)) (T.arm x)*sc j (T.z x))
  let coeff (f : B×S) : Sum (Fin k) (Fin k) → ℝ :=
    Sum.elim (fun j => bw f.1 j-bw star.1 j) (fun j => sw f.2 j-sw star.2 j)
  refine ⟨cols,coeff,fun x f => ?_⟩
  have adjust (a : ℝ) (w v c : Fin k → ℝ) :
      (∑ j,(w j-v j)*(a*c j)) = a*(∑ j,w j*c j)-a*(∑ j,v j*c j) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  simp only [regression,phi,base,signal_repr,Fintype.sum_sum_type,coeff,cols,
    Sum.elim_inl,Sum.elim_inr,adjust]
  ring

/-- For simplex aggregation the required column representation follows directly
from the two lists of initial predictors, on every realized sample. -/
theorem simplexCenteredColumns {k : ℕ} (T : Trial X Z μ ν K) (m : Method)
    (bc sc : Fin k → Z → ℝ) (mb : ∀ i, Measurable (bc i)) (ms : ∀ i, Measurable (sc i))
    (hb : ∀ i z, |bc i z|≤K) (hs : ∀ i z, |sc i z|≤K)
    (star : stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k)) :
    let r := regression T (simplexDictionary bc mb hb) (simplexDictionary sc ms hs) m
    ∃ (cols : Sum (Fin k) (Fin k) → X → ℝ)
      (coeff : (stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k)) → Sum (Fin k) (Fin k) → ℝ),
      ∀ x f, r.pred x f-r.pred x star = ∑ j,coeff f j*cols j x :=
  centeredColumns T _ _ m star bc sc (fun v => v.val) (fun v => v.val) (fun _ _ => rfl) (fun _ _ => rfl)

end
end GenericML.Learning.Causal
