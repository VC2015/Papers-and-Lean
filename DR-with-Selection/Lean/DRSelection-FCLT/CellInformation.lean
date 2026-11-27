import LikelihoodEntries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace DRSelection.Model

/-- The finite-cell information inequality also applies to two selected
cells whose total mass is less than one, provided their total mass is fixed. -/
theorem cell_information {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (mass : ∑ i, q i ≤ ∑ i, p i) :
    ∑ i, p i * Real.log (q i) ≤ ∑ i, p i * Real.log (p i) := by
  have h (i) : p i*Real.log (q i)-p i*Real.log (p i) ≤ q i-p i := by
    have l := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at l
    have v := mul_le_mul_of_nonneg_left l (hp i).le
    simp only [mul_sub] at v
    rw [mul_div_cancel₀ _ (hp i).ne',mul_one] at v
    simpa [mul_sub] using v
  have s := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  simp only [Finset.sum_sub_distrib] at s
  linarith

private theorem binary_information {p q u v : ℝ} (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v)
    (sum : u+v=p+q) :
    p*Real.log u + q*Real.log v ≤ p*Real.log p+q*Real.log q := by
  let a : Fin 2 → ℝ := ![p,q]
  let b : Fin 2 → ℝ := ![u,v]
  have h := cell_information a b (fun i => by fin_cases i <;> first | exact hp | exact hq)
    (fun i => by fin_cases i <;> first | exact hu | exact hv) (by simpa [a,b,Fin.sum_univ_two] using sum.le)
  simpa [a,b,Fin.sum_univ_two] using h

/-- Conditional expected stage log likelihood with the actual three
observation probabilities evaluated at the true predictor. -/
noncomputable def cellExpected (stage : Stage) (truth fit : Index) : ℝ :=
  probability .below truth * contribution stage 0 fit +
  probability .above truth * contribution stage 1 fit +
  probability .unselected truth * contribution stage 2 fit

/-- The first-stage binary criterion is maximal at the true selection
probability. The second stage fixes that probability at its first-stage
value, so the two selected masses sum to the same number at each candidate. -/
theorem cellExpected_le (stage : Stage) (truth fit : Index)
    (fixed : stage = .outcome → fit.2.1 = truth.2.1) :
    cellExpected stage truth fit ≤ cellExpected stage truth truth := by
  have total (v : Index) : probability .below v + probability .above v = probability .selected v := by
    change (DRSelection.Gaussian.Phi v.2.1 - upperCell v) + upperCell v = DRSelection.Gaussian.Phi v.2.1
    ring
  cases stage with
  | false =>
    have h := binary_information (probability_pos .selected truth) (probability_pos .unselected truth)
      (probability_pos .selected fit) (probability_pos .unselected fit) (by
        change DRSelection.Gaussian.Phi fit.2.1 + (1-DRSelection.Gaussian.Phi fit.2.1) = DRSelection.Gaussian.Phi truth.2.1 + (1-DRSelection.Gaussian.Phi truth.2.1)
        ring)
    simpa [cellExpected,contribution,Stage.selection,logProbability,←add_mul,total] using h
  | true =>
    have h := binary_information (probability_pos .below truth) (probability_pos .above truth)
      (probability_pos .below fit) (probability_pos .above fit) (by rw [total,total]; exact congrArg DRSelection.Gaussian.Phi (fixed rfl))
    simpa [cellExpected,contribution,Stage.selection,logProbability] using h

/-- Equality for the selection criterion identifies the selection predictor;
the remaining indices do not enter this stage. -/
theorem selection_index_of_cell_tie (truth fit : Index)
    (tie : cellExpected .selection truth fit = cellExpected .selection truth truth) :
    fit.2.1 = truth.2.1 := by
  apply DRSelection.Gaussian.phi_strictMono.injective
  by_contra ne
  let p := probability .selected truth
  let q := probability .selected fit
  let p' := probability .unselected truth
  let q' := probability .unselected fit
  have hp : 0 < p := probability_pos _ _
  have hq : 0 < q := probability_pos _ _
  have hp' : 0 < p' := probability_pos _ _
  have hq' : 0 < q' := probability_pos _ _
  have neq : q / p ≠ 1 := by
    intro h
    apply ne
    simpa using (div_eq_iff hp.ne').mp h
  have lt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp) neq) hp
  have le := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp'.le
  rw [Real.log_div hq.ne' hp.ne'] at lt
  rw [Real.log_div hq'.ne' hp'.ne'] at le
  simp only [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp'.ne',mul_one] at lt le
  have total (r : Index) : probability .below r + probability .above r = probability .selected r := by
    change (DRSelection.Gaussian.Phi r.2.1-upperCell r)+upperCell r=DRSelection.Gaussian.Phi r.2.1
    ring
  have eq : p*Real.log q+p'*Real.log q' = p*Real.log p+p'*Real.log p' := by
    simpa [cellExpected,contribution,Stage.selection,logProbability,←add_mul,total,p,q,p',q'] using tie
  have mass : q+q'=p+p' := by change q+(1-q)=p+(1-p); ring
  linarith

/-- On the compact search set, an equally good candidate is also a global
maximizer whenever the population truth is globally optimal. Every directional
derivative therefore vanishes, so uniqueness of the score zero identifies
the maximizer even if that candidate lies on the boundary of the search set. -/
theorem identified_gap_of_global_optimum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (objective : E → ℝ) (gradient : E → E → ℝ) (Θ : Set E) (θ₀ : E)
    (opt : ∀ ξ, objective ξ ≤ objective θ₀)
    (deriv : ∀ ξ ∈ Θ, ∀ v, HasDerivAt (fun t : ℝ => objective (ξ+t • v)) (gradient ξ v) 0)
    (identified : ∀ ξ ∈ Θ, (∀ v, gradient ξ v = 0) → ξ = θ₀) :
    ∀ ξ ∈ Θ, ξ ≠ θ₀ → objective ξ < objective θ₀ := by
  intro ξ hξ hn
  apply lt_of_le_of_ne (opt ξ)
  intro eq
  apply hn (identified ξ hξ _)
  intro v
  have maxLine : IsLocalMax (fun t : ℝ => objective (ξ+t • v)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [zero_smul,add_zero,eq] using (opt (ξ+t • v))
  exact maxLine.hasDerivAt_eq_zero (deriv ξ hξ v)

end DRSelection.Model
