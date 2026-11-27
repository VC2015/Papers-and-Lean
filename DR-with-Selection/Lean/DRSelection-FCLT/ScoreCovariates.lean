import JointOracleHJ

/-! Finite covariate moments can be observed alongside the threshold scores
on the same data row. A covariate moment is repeated at every time index;
its path increments vanish, even if the moment function is unbounded. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.OracleBootstrap DRSelection.JointScore DRSelection.Empirical
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates

inductive Coordinate (p : ℕ) (S : Type*) [MeasurableSpace S] (P : Measure S) where
  | score (G : OracleCoordinate p S P)
  | moment (f : S → ℝ) (hm : Measurable f) (hlp : MemLp f 2 P)

variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {P : Measure S} {p : ℕ}
namespace Coordinate

noncomputable def eval (g : Coordinate p S P) (t : Interval) : S → ℝ :=
  match g with
  | .score G => G.eval t
  | .moment f _ _ => f

noncomputable def response (g : Coordinate p S P) (w : S) : Path :=
  match g with
  | .score G => oracleRow G.θ G.a G.b G.D G.Y G.K G.bound w
  | .moment f _ _ => BoundedContinuousFunction.const _ (f w)

theorem response_apply (g : Coordinate p S P) (w : S) (t : Time) : g.response w t = g.eval t.val w := by
  cases g <;> rfl

theorem measurable (g : Coordinate p S P) (t : Interval) : Measurable (g.eval t) := by
  cases g with
  | score G => exact G.measurable t
  | moment f hm _ => exact hm

theorem lp [IsProbabilityMeasure P] (g : Coordinate p S P) (t : Interval) : MemLp (g.eval t) 2 P := by
  cases g with
  | score G => exact G.lp t
  | moment f _ h => exact h

noncomputable def rate (g : Coordinate p S P) : ℝ :=
  match g with
  | .score G => 8*(G.L*G.T)^2+2*G.B^2*G.M
  | .moment .. => 0

theorem increment [IsProbabilityMeasure P] (g : Coordinate p S P) (s t : Interval) :
    (∫ w, (g.eval s w-g.eval t w)^2 ∂P) ≤ g.rate*|s.val-t.val| := by
  cases g with
  | score G => exact G.increment s t
  | moment f hm h2 => simp [eval,rate]

/-- A score coordinate retains its original empirical path. A covariate
coordinate is the normalized centered sum, constant as a function of time. -/
noncomputable def empirical [IsProbabilityMeasure P] (g : Coordinate p S P) (W : ℕ → O → S) (n : ℕ) (o : O) : Path :=
  match g with
  | .score G => oracleEmpiricalPath P G.eval G.K G.bound W n o
  | .moment f _ _ => BoundedContinuousFunction.const _
      ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (f (W i.val o) - ∫ z, f z ∂P))

omit [MeasurableSpace O] in
theorem empirical_apply [IsProbabilityMeasure P] (g : Coordinate p S P) (W : ℕ → O → S) (n : ℕ) (o : O) (t : Time) :
    g.empirical W n o t = (Real.sqrt n)⁻¹ * ∑ i : Fin n, (g.eval t.val (W i.val o) - ∫ z, g.eval t.val z ∂P) := by
  cases g <;> rfl

theorem empirical_approx (μ : Measure O) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (g : Coordinate p S P) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real {o | δ ≤ dist (project m (g.empirical W n o)) (g.empirical W n o)} < η := by
  cases g with
  | score G =>
    exact oracleCurve_grid_approx μ P W mW ind law G.θ G.box G.curve.continuous G.a G.b G.D G.Y G.hD G.hY
      G.meas G.L G.B G.M G.hL G.hB G.hM G.lip G.jump G.stripBound G.K G.bound hδ hη
  | moment f hm hlp =>
    apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro n
    have eq (o : O) : project m ((Coordinate.moment (p:=p) f hm hlp).empirical W n o) =
        (Coordinate.moment (p:=p) f hm hlp).empirical W n o := by ext t; rfl
    simpa only [eq,dist_self,not_le.mpr hδ,setOf_false,measureReal_empty] using hη

end Coordinate

variable {d : ℕ} {e : Fin d → ℕ}

noncomputable def Marginals (P : Measure S) [IsProbabilityMeasure P] (g : (i : Fin d) → Coordinate (e i) S P)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
    (ν : Measure (Fin d → C(Interval,ℝ))).map (fun u j => u (c j) (t j)) =
      (jointGridLaw P (fun j => (g (c j)).eval (t j)) (fun j => (g (c j)).measurable (t j))
        (fun j => (g (c j)).lp (t j)) : Measure _)

theorem common_target (P : Measure S) [IsProbabilityMeasure P] (g : (i : Fin d) → Coordinate (e i) S P) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧ Marginals P g ν :=
  joint_curve_target P (fun c => (g c).eval) (fun c => (g c).measurable) (fun c => (g c).lp)
    (fun c => (g c).rate) (fun c => (g c).increment)

end DRSelection.ScoreCovariates
