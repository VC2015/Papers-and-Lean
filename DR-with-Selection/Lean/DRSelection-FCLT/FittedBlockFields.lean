import FeasibleMatrixFCLT
import TwoStepGaussian
import UniformHessianInverse

open MeasureTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.JointScore DRSelection.IntervalPaths DRSelection.Bootstrap
open DRSelection.StochasticZ DRSelection.FCLT.Chaining
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

variable {O : Type*} [MeasurableSpace O] {p q : ℕ}

/-- An unrestricted fitted field defines an element of the bounded-path
space whenever its supremum is finite. Uniform consistency will ensure
this on a single outer-probability event tending to one. -/
noncomputable def boundedVersion (f : Interval → ℝ) : Path := by
  classical
  exact if h : ∃ M : ℝ, ∀ t, |f t| ≤ M then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t : Time => f t.val)
      h.choose (fun t => h.choose_spec t.val) else 0

theorem boundedVersion_agrees {f : Interval → ℝ} (h : ∃ M : ℝ, ∀ t, |f t| ≤ M)
    (t : Time) : boundedVersion f t = f t.val := by
  classical
  unfold boundedVersion
  rw [dif_pos h]
  rfl

/-- Uniform convergence of a real matrix field on the threshold interval
is precisely the consistency needed for its matrix of bounded paths. -/
theorem field_outer_consistency (μ : Measure O) [IsProbabilityMeasure μ]
    (F : ℕ × O → Interval → Fin p → Fin q → ℝ) (B : Fin p → Fin q → C(Interval,ℝ))
    (unif : TendstoUniformly F (fun t i j => B i j t) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    (∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ i j t,
      boundedVersion (fun s => F a s i j) t = F a t.val i j) ∧
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      ‖(fun i j => boundedVersion (fun s => F (n,o) s i j)) - fun i j => embed (B i j)‖) := by
  have point : ∀ ε > (0:ℝ), ∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure),
      ∀ t i j, |F a t i j - B i j t| ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp unif ε hε] with a ha t i j
    rw [←Real.dist_eq,dist_comm]
    exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (ha t).le)
  have agrees : ∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ i j t,
      boundedVersion (fun s => F a s i j) t = F a t.val i j := by
    filter_upwards [point 1 zero_lt_one] with a ha i j t
    apply boundedVersion_agrees
    refine ⟨1+‖B i j‖,fun s => ?_⟩
    have h := abs_sub_abs_le_abs_sub (F a s i j) (B i j s)
    have hb : |B i j s| ≤ ‖B i j‖ := (B i j).norm_coe_le_norm s
    linarith [ha s i j]
  refine ⟨agrees,?_⟩
  intro ε hε
  let bad n (o : O) := ε < ‖(fun i j => boundedVersion (fun s => F (n,o) s i j)) - fun i j => embed (B i j)‖
  have good : ∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ¬ bad a.1 a.2 := by
    filter_upwards [point ε hε,agrees] with a ha ag
    apply not_lt_of_ge
    apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro j
    apply (BoundedContinuousFunction.norm_le hε.le).2
    intro t
    change |boundedVersion (fun s => F a s i j) t - B i j t.val| ≤ ε
    rw [ag]
    exact ha _ _ _
  simpa only [bad,not_not] using outer_bad_zero μ (fun n o => ¬bad n o) good

/-- The second block of the negative inverse score Jacobian evaluated at
one threshold, as a polynomial in its two inverse Hessians and cross
Jacobian. -/
noncomputable def secondBlockAt (K₁ : Fin p → Fin p → ℝ) (C : Fin q → Fin p → ℝ) (K : Fin q → Fin q → ℝ)
    (i : Fin q) (j : Fin (p+q)) : ℝ :=
  Sum.elim (fun b => ∑ v, (∑ u, K i u * C u v) * K₁ v b) (fun b => -K i b) (finSumFinEquiv.symm j)

theorem secondBlockAt_continuous :
    Continuous (fun z : (Fin p → Fin p → ℝ) × (Fin q → Fin p → ℝ) × (Fin q → Fin q → ℝ) =>
      secondBlockAt z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases h : (finSumFinEquiv : Fin p ⊕ Fin q ≃ _).symm j <;> simp only [secondBlockAt,h,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem secondBlockAt_eq (K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ))
    (K : Fin q → Fin q → C(Interval,ℝ)) (t : Interval) (i : Fin q) (j : Fin (p+q)) :
    secondBlockAt K₁ (fun a b => C a b t) (fun a b => K a b t) i j = secondStepCoefficients K₁ C K i j t := by
  change Sum.elim _ _ (finSumFinEquiv.symm j) = _
  unfold secondStepCoefficients
  change _ = (match (finSumFinEquiv : Fin p ⊕ Fin q ≃ _).symm j with
    | Sum.inl b => ∑ v, (∑ u, K i u * C u v) * ContinuousMap.const _ (K₁ v b)
    | Sum.inr b => -K i b) t
  cases h : (finSumFinEquiv : Fin p ⊕ Fin q ≃ _).symm j <;> simp [ContinuousMap.sum_apply]

/-- Represent the complete fitted coefficient matrix without requiring an
inverse Hessian bound at exceptional samples. -/
noncomputable def fittedSecondBlock (H : ℕ × O → Interval → Fin p → Fin p → ℝ)
    (C : ℕ × O → Interval → Fin q → Fin p → ℝ) (K : ℕ × O → Interval → Fin q → Fin q → ℝ)
    (n : ℕ) (o : O) (i : Fin q) (j : Fin (p+q)) : Path :=
  boundedVersion (fun t => secondBlockAt (H (n,o) t) (C (n,o) t) (K (n,o) t) i j)

theorem fittedSecondBlock_consistent (μ : Measure O) [IsProbabilityMeasure μ]
    (h : ℕ × O → Interval → Fin p → Fin p → ℝ) (c : ℕ × O → Interval → Fin q → Fin p → ℝ)
    (k : ℕ × O → Interval → Fin q → Fin q → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (hh : TendstoUniformly h (fun _ => (H : Fin p → Fin p → ℝ)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (hc : TendstoUniformly c (fun t i j => C i j t) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (hk : TendstoUniformly k (fun t i j => K i j t) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    (∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ i j t,
      fittedSecondBlock h c k a.1 a.2 i j t = secondBlockAt (h a t.val) (c a t.val) (k a t.val) i j) ∧
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      ‖(fittedSecondBlock h c k n o) - fun i j => embed (secondStepCoefficients H C K i j)‖) := by
  let g (t : Interval) : (Fin p → Fin p → ℝ) × (Fin q → Fin p → ℝ) × (Fin q → Fin q → ℝ) := (H, (fun i j => C i j t), fun i j => K i j t)
  let f (a : ℕ × O) (t : Interval) := (h a t,c a t,k a t)
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have conv : TendstoUniformly f g (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hh ε hε, Metric.tendstoUniformly_iff.mp hc ε hε,
      Metric.tendstoUniformly_iff.mp hk ε hε] with a a1 a2 a3 t
    exact max_lt (a1 t) (max_lt (a2 t) (a3 t))
  have poly := DRSelection.Fit.uniform_compact_range_map g hgc f conv
    (fun z => secondBlockAt z.1 z.2.1 z.2.2) (fun t => secondBlockAt_continuous.continuousAt)
  apply field_outer_consistency μ _ (secondStepCoefficients H C K)
  have eq : (fun t : Interval => secondBlockAt H (fun a b => C a b t) (fun a b => K a b t)) =
      fun t i j => secondStepCoefficients H C K i j t := by
    funext t i j
    exact secondBlockAt_eq H C K t i j
  simpa only [f,g,eq] using poly

end DRSelection.JointBootstrap
