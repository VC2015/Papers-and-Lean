import GenericML.MedianSplitSymmetry
import GenericML.MedianSplitPrediction

/-! Fixed-target risk for the two median interval endpoints in Lemma 4.1.
The maximum is taken after integrating the loss at each endpoint. -/
open MeasureTheory Filter Finset
open scoped Topology
namespace GenericML.MedianEndpointRisk
open GenericML.FiniteSplits GenericML.MedianTests GenericML.MedianSplitSymmetry
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- Expected loss of a uniform split and of its pooled median. -/
def splitRisk (μ : Measure Ω) (x : Ω → Fin k → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, average (fun i => |x ω i - t|) ∂μ

def pooledRisk (μ : Measure Ω) (hk : 0 < k) (x : Ω → Fin k → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, |median hk (x ω) - t| ∂μ

private theorem integrableSplitLoss (μ : Measure Ω) (x : Ω → Fin k → ℝ) (t : ℝ)
    (hx : ∀ i, Integrable (fun ω => |x ω i - t|) μ) :
    Integrable (fun ω => average (fun i => |x ω i - t|)) μ :=
  (integrable_finset_sum univ (fun i _ => hx i)).div_const _

private theorem factorTwo (μ : Measure Ω) (hk : 0 < k) (x : Ω → Fin k → ℝ) (t : ℝ)
    (mx : Measurable x) (hx : ∀ i, Integrable (fun ω => |x ω i - t|) μ) :
    pooledRisk μ hk x t ≤ 2 * splitRisk μ x t := by
  have ha := integrableSplitLoss μ x t hx
  have hm : Measurable (fun ω => median hk (x ω) - t) :=
    ((medianContinuous hk).measurable.comp mx).sub measurable_const
  apply expectedMedianAbsoluteError μ hk x t _ ha
  apply (ha.const_mul 2).mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
  exact .of_forall fun ω => by simpa only [Function.comp_apply, Real.norm_eq_abs, abs_abs] using medianAbsoluteError hk (x ω) t

/-- In the longer prediction proof, every point between the members of a pair
attains the minimum sum of distances. -/
theorem pairMinimum {x y m : ℝ} (left : x ≤ m) (right : m ≤ y) (c : ℝ) :
    |x-m| + |y-m| = y-x ∧ y-x ≤ |x-c| + |y-c| := by
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr left), abs_of_nonneg (sub_nonneg.mpr right)]
    ring
  · linarith [neg_abs_le (x-c),le_abs_self (y-c)]

/-- The unconditional loss for predicting a uniformly selected split.
The two nested finite averages in the comparison draw with replacement. -/
theorem expectedSplitPrediction (μ : Measure Ω) (hk : 0 < k)
    (x : Ω → Fin k → ℝ) (mx : Measurable x) (ix : ∀ i, Integrable (fun ω => x ω i) μ) :
    (∫ ω, average (fun i => |x ω i - median hk (x ω)|) ∂μ) ≤
      ∫ ω, average (fun j => average (fun i => |x ω i-x ω j|)) ∂μ := by
  let loss ω := average (fun i => |x ω i-median hk (x ω)|)
  let comparison ω := average (fun j => average (fun i => |x ω i-x ω j|))
  have h (ω : Ω) : loss ω ≤ comparison ω :=
    average_const_le hk _ _ (fun j => medianMinimizesDeviation hk (x ω) (x ω j))
  have ic : Integrable comparison μ := by
    apply Integrable.div_const
    apply integrable_finset_sum
    intro j _
    apply Integrable.div_const
    apply integrable_finset_sum
    intro i _
    exact ((ix i).sub (ix j)).abs
  have ml : Measurable loss := by
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    exact continuous_abs.measurable.comp (((measurable_pi_iff.mp mx) i).sub ((medianContinuous hk).measurable.comp mx))
  have il : Integrable loss μ := ic.mono' ml.aestronglyMeasurable (.of_forall fun ω => by
    have hn : 0 ≤ loss ω := div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (Nat.cast_nonneg _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hn] using h ω)
  exact integral_mono il ic h

/-- Equation (4.3), with no matching or symmetry assumption. -/
theorem expectedEndpointFactorTwo (μ : Measure Ω) (hk : 0 < k) (L U : Ω → Fin k → ℝ) (t : ℝ)
    (mL : Measurable L) (mU : Measurable U)
    (iL : ∀ i, Integrable (fun ω => |L ω i - t|) μ)
    (iU : ∀ i, Integrable (fun ω => |U ω i - t|) μ) :
    max (pooledRisk μ hk L t) (pooledRisk μ hk U t) ≤
      2 * max (splitRisk μ L t) (splitRisk μ U t) := by
  apply max_le
  · linarith [factorTwo μ hk L t mL iL, le_max_left (splitRisk μ L t) (splitRisk μ U t)]
  · linarith [factorTwo μ hk U t mU iU, le_max_right (splitRisk μ L t) (splitRisk μ U t)]

/-- Complementary pairs may have distinct lower and upper centers. -/
theorem expectedPairedEndpoints (μ : Measure Ω) {j : ℕ} (hj : 0 < j)
    (L U : Ω → Fin (2*j) → ℝ) (π : Ω → Equiv.Perm (Fin (2*j)))
    (invol : ∀ ω, Function.Involutive (π ω)) (cL cU rL rU : Ω → ℝ) (t : ℝ)
    (pairsL : ∀ᵐ ω ∂μ, ∀ i, |(L ω i + L ω (π ω i))/2 - cL ω| ≤ rL ω)
    (pairsU : ∀ᵐ ω ∂μ, ∀ i, |(U ω i + U ω (π ω i))/2 - cU ω| ≤ rU ω)
    (mL : Measurable L) (mU : Measurable U)
    (iL : ∀ i, Integrable (fun ω => |L ω i - t|) μ)
    (iU : ∀ i, Integrable (fun ω => |U ω i - t|) μ)
    (irL : Integrable rL μ) (irU : Integrable rU μ) :
    max (pooledRisk μ (by omega) L t) (pooledRisk μ (by omega) U t) ≤
      max (splitRisk μ L t) (splitRisk μ U t) + 2 * max (∫ ω, rL ω ∂μ) (∫ ω, rU ω ∂μ) := by
  apply max_le
  · exact (expectedComplementaryRisk μ hj L π invol cL rL (fun _ => t) pairsL mL
      measurable_const iL irL).trans (add_le_add (le_max_left _ _) (by gcongr; exact le_max_left _ _))
  · exact (expectedComplementaryRisk μ hj U π invol cU rU (fun _ => t) pairsU mU
      measurable_const iU irU).trans (add_le_add (le_max_right _ _) (by gcongr; exact le_max_right _ _))

/-- The denominator is the larger single-split risk, even when one endpoint has zero risk. -/
theorem relativePairedEndpoints (PL PU SL SU eL eU : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, max (PL n) (PU n) ≤ max (SL n) (SU n) + 2 * max (eL n) (eU n))
    (pos : ∀ᶠ n in atTop, 0 < max (SL n) (SU n))
    (small : Tendsto (fun n => max (eL n) (eU n) / max (SL n) (SU n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, max (PL n) (PU n) / max (SL n) (SU n) ≤ 1 + ε :=
  asymptoticRelativeRisk bound pos small

/-- The lower and upper midpoint errors are respectively the difference and
sum of the estimate-midpoint and half-width-midpoint errors. -/
theorem waldMidpoints {x y h g c w r s : ℝ}
    (estimate : |(x+y)/2-c| ≤ r) (width : |(h+g)/2-w| ≤ s) :
    |((x-h)+(y-g))/2-(c-w)| ≤ r+s ∧ |((x+h)+(y+g))/2-(c+w)| ≤ r+s := by
  obtain ⟨xl, xu⟩ := abs_le.mp estimate
  obtain ⟨hl, hu⟩ := abs_le.mp width
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The expected single-split midpoint loss is at most the larger endpoint risk. -/
theorem midpointRiskLeEndpointRisk (μ : Measure Ω) (L U : Ω → Fin k → ℝ) (t : ℝ)
    (iL : ∀ i, Integrable (fun ω => |L ω i - t|) μ)
    (iU : ∀ i, Integrable (fun ω => |U ω i - t|) μ)
    (mx : Measurable (fun ω i => (L ω i + U ω i)/2)) :
    splitRisk μ (fun ω i => (L ω i + U ω i)/2) t ≤ max (splitRisk μ L t) (splitRisk μ U t) := by
  let X := fun ω i => (L ω i + U ω i)/2
  have step (ω : Ω) (i : Fin k) : |X ω i - t| ≤ (|L ω i-t| + |U ω i-t|)/2 := by
    have e : X ω i - t = ((L ω i-t)+(U ω i-t))/2 := by dsimp [X]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have ix (i : Fin k) : Integrable (fun ω => |X ω i - t|) μ := by
    apply (((iL i).add (iU i)).div_const 2).mono'
      (continuous_abs.measurable.comp (((measurable_pi_iff.mp mx) i).sub measurable_const)).aestronglyMeasurable
    exact .of_forall fun ω => by simpa only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs,abs_abs] using step ω i
  let A := fun (v : Ω → Fin k → ℝ) ω => average (fun i => |v ω i-t|)
  have h (ω : Ω) : A X ω ≤ (A L ω + A U ω)/2 := by
    change (∑ i, |X ω i-t|)/(k:ℝ) ≤ _
    have aux := div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun i _ => step ω i)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    apply aux.trans_eq
    simp only [A,average,← sum_div,sum_add_distrib]
    ring
  have aL := integrableSplitLoss μ L t iL
  have aU := integrableSplitLoss μ U t iU
  have cmp := integral_mono (integrableSplitLoss μ X t ix) ((aL.add aU).div_const 2) h
  change (∫ ω, A X ω ∂μ) ≤ ∫ ω, (A L ω + A U ω)/2 ∂μ at cmp
  rw [integral_div, integral_add aL aU] at cmp
  change splitRisk μ X t ≤ (splitRisk μ L t + splitRisk μ U t)/2 at cmp
  linarith [le_max_left (splitRisk μ L t) (splitRisk μ U t), le_max_right (splitRisk μ L t) (splitRisk μ U t)]

/-- With the Wald pairing, the same random envelope r+s works for both endpoints. -/
theorem waldExpectedRisk (μ : Measure Ω) {j : ℕ} (hj : 0 < j)
    (x h : Ω → Fin (2*j) → ℝ) (π : Ω → Equiv.Perm (Fin (2*j)))
    (invol : ∀ ω, Function.Involutive (π ω)) (c w r s : Ω → ℝ) (t : ℝ)
    (mid : ∀ᵐ ω ∂μ, ∀ i, |(x ω i+x ω (π ω i))/2-c ω| ≤ r ω)
    (width : ∀ᵐ ω ∂μ, ∀ i, |(h ω i+h ω (π ω i))/2-w ω| ≤ s ω)
    (mx : Measurable x) (mh : Measurable h)
    (iL : ∀ i, Integrable (fun ω => |x ω i-h ω i-t|) μ)
    (iU : ∀ i, Integrable (fun ω => |x ω i+h ω i-t|) μ)
    (ir : Integrable r μ) (is : Integrable s μ) :
    max (pooledRisk μ (by omega) (x-h) t) (pooledRisk μ (by omega) (x+h) t) ≤
      max (splitRisk μ (x-h) t) (splitRisk μ (x+h) t) +
        2 * ((∫ ω, r ω ∂μ) + ∫ ω, s ω ∂μ) := by
  have paired := mid.and width
  have bound := expectedPairedEndpoints μ hj (x-h) (x+h) π invol (c-w) (c+w) (r+s) (r+s) t
    (paired.mono fun ω hw i => (waldMidpoints (hw.1 i) (hw.2 i)).1)
    (paired.mono fun ω hw i => (waldMidpoints (hw.1 i) (hw.2 i)).2)
    (mx.sub mh) (mx.add mh) iL iU (ir.add is) (ir.add is)
  simpa only [max_self,Pi.add_apply,integral_add ir is] using bound

/-- Transfer the relative point-estimate error to the larger endpoint scale.
This also handles a vanishing smaller endpoint risk. -/
theorem waldRelativeRisk (pooled single point r s : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, pooled n ≤ single n + 2*(r n+s n))
    (point_pos : ∀ᶠ n in atTop, 0 < point n)
    (dominates : ∀ᶠ n in atTop, point n ≤ single n)
    (nonneg : ∀ᶠ n in atTop, 0 ≤ r n)
    (point_small : Tendsto (fun n => r n/point n) atTop (𝓝 0))
    (width_small : Tendsto (fun n => s n/single n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, pooled n/single n ≤ 1+ε := by
  have pos : ∀ᶠ n in atTop, 0 < single n := by
    filter_upwards [point_pos,dominates] with n hn hd using hn.trans_le hd
  have small : Tendsto (fun n => r n/single n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ point_small
    · filter_upwards [nonneg,pos] with n hr hp using div_nonneg hr hp.le
    · filter_upwards [nonneg,point_pos,dominates] with n hr hp hd
      exact div_le_div_of_nonneg_left hr hp hd
  apply asymptoticRelativeRisk bound pos
  simpa only [add_div,add_zero] using small.add width_small

end
end GenericML.MedianEndpointRisk
