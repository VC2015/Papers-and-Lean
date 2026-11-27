import FittedHessianField

open Filter MeasureTheory ProbabilityTheory Set Metric
open DRSelection.FCLT.Brackets DRSelection.GaussianDyadic DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d k m : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

private theorem segment_in_box {x y : Fin d → ℝ} (hx : InBox x) (hy : InBox y) :
    segment ℝ x y ⊆ {z | InBox z} := by
  have conv : Convex ℝ (univ.pi fun _ : Fin d => Icc (0:ℝ) 1) :=
    convex_pi (fun _ _ => convex_Icc _ _)
  intro z hz i
  exact conv.segment_subset (fun j _ => hx j) (fun j _ => hy j) hz i (mem_univ _)

private theorem segment_dist {x y z : Fin d → ℝ} (hz : z ∈ segment ℝ x y) :
    dist x z ≤ dist x y := by
  rw [dist_comm x z]
  apply (convex_closedBall x (dist x y)).segment_subset ?_ ?_ hz
  · exact mem_closedBall_self dist_nonneg
  · exact mem_closedBall.mpr (dist_comm _ _).le

variable (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)

include data in
theorem segment_cell_converges (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : CellRegular c)
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, InBox (θ t)) (fit : ℕ × O → Interval → Fin d → ℝ)
    (hfit : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (fit p t)) (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    ∀ ε > (0:ℝ), ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t x, x ∈ segment ℝ (θ t) (fit p t) →
      |empiricalCell X D Y c p t x - population P D Y c t (θ t)| < ε := by
  intro ε he
  have gap : 0 < ε/(2*(hc.L+1)) := div_pos he (by linarith [hc.hL])
  filter_upwards [cell_outer_law μ P X data.ind data.same data.law D data.hD Y data.hY data.M data.hM
    data.stripMass c hc (ε/2) (half_pos he),hfit,Metric.tendstoUniformly_iff.mp con _ gap]
    with p hp hb hh t x hx
  have box := segment_in_box (hθ t) (hb t) hx
  have a := hp x box t t.prop
  have b := (population_param P D data.hD Y data.hY c hc t (θ t) x (hθ t) box).trans
    (mul_le_mul_of_nonneg_left (segment_dist hx) hc.hL)
  have hs := (lt_div_iff₀ (by linarith [hc.hL] : 0 < 2*(hc.L+1))).mp (hh t)
  change dist (empiricalCell X D Y c p t x) (population P D Y c t (θ t)) < ε
  have aa : dist (empiricalCell X D Y c p t x) (population P D Y c t x) < ε/2 := a
  apply (dist_triangle _ (population P D Y c t x) _).trans_lt
  rw [dist_comm (population P D Y c t x)]
  linarith [dist_nonneg (x := θ t) (y := fit p t)]

/-- A family of errors that vanishes uniformly on its possibly random domain
has a single nonnegative envelope tending to zero under the same filter.
No measurability of the supremum over the domain is needed. -/
theorem exists_vanishing_envelope {A T : Type*} (l : Filter A) (G : A → T → Prop)
    (f : A → T → ℝ) (hf : ∀ ε > (0:ℝ), ∀ᶠ p in l, ∀ j, G p j → f p j < ε) :
    ∃ e : A → ℝ, (∀ p, 0 ≤ e p) ∧ Tendsto e l (𝓝 0) ∧ ∀ᶠ p in l, ∀ j, G p j → f p j ≤ e p := by
  classical
  let F (p : A) : Set ℝ := insert 0 {v | ∃ j, G p j ∧ f p j = v}
  let e (p : A) := if BddAbove (F p) then sSup (F p) else 0
  have h0 (p : A) : 0 ∈ F p := mem_insert _ _
  have pos (p : A) : 0 ≤ e p := by
    dsimp [e]
    split_ifs with h
    · exact le_csSup h (h0 p)
    · rfl
  have upper (p : A) (ε : ℝ) (he : 0 ≤ ε) (bound : ∀ j, G p j → f p j ≤ ε) : ε ∈ upperBounds (F p) := by
    rintro _ (h|⟨j,hj,rfl⟩)
    · exact h ▸ he
    · exact bound j hj
  refine ⟨e,pos,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [hf (ε/2) (half_pos he)] with p hp
    have ub := upper p (ε/2) (half_pos he).le (fun j hj => (hp j hj).le)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos p)]
    simp only [e,if_pos (show BddAbove (F p) from ⟨_,ub⟩)]
    exact (csSup_le ⟨0,h0 p⟩ ub).trans_lt (half_lt_self he)
  · filter_upwards [hf 1 zero_lt_one] with p hp j hj
    have ub := upper p 1 zero_le_one (fun a ha => (hp a ha).le)
    have b : BddAbove (F p) := ⟨1,ub⟩
    simp only [e,if_pos b]
    exact le_csSup b (Or.inr ⟨j,hj,rfl⟩)

include data in
/-- All empirical Jacobian entries are uniformly close to their population
values at the truth along the entire random segment for every threshold. -/
theorem segment_matrix_error
    (c : Fin k → Fin m → Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : ∀ i j, CellRegular (c i j))
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, InBox (θ t)) (fit : ℕ × O → Interval → Fin d → ℝ)
    (hfit : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (fit p t)) (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    ∃ e : ℕ × O → ℝ, (∀ p, 0 ≤ e p) ∧ Tendsto e (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 0) ∧
      ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t x, x ∈ segment ℝ (θ t) (fit p t) → ∀ i j,
        |empiricalCell X D Y (c i j) p t x - population P D Y (c i j) t (θ t)| ≤ e p := by
  let T := Interval × (Fin d → ℝ) × Fin k × Fin m
  let G (p : ℕ × O) (v : T) := v.2.1 ∈ segment ℝ (θ v.1) (fit p v.1)
  let f (p : ℕ × O) (v : T) := |empiricalCell X D Y (c v.2.2.1 v.2.2.2) p v.1 v.2.1 -
    population P D Y (c v.2.2.1 v.2.2.2) v.1 (θ v.1)|
  obtain ⟨e,ep,elim,eb⟩ := exists_vanishing_envelope (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) G f (by
    intro ε he
    have each (i : Fin k) (j : Fin m) := segment_cell_converges μ P X D Y data (c i j) (hc i j)
      θ hθ fit hfit con ε he
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (each i))] with p hp v hv
    exact hp v.2.2.1 v.2.2.2 v.1 v.2.1 hv)
  refine ⟨e,ep,elim,?_⟩
  filter_upwards [eb] with p hp t x hx i j
  exact hp (t,x,i,j) hx

end DRSelection.Fit
