import ExtremalQR.StochasticArgmin
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Combination

/-! Pointwise convergence in probability of the nonnegative convex remainders
implies uniform convergence on compact balls. First the values at the vertices
of a larger cube control the slope on the smaller ball. A finite net then bounds
the discrepancy everywhere on that ball. -/

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace ExtremalQR.StochasticArgmin

variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ

private theorem finite_tests (Q : V d → ℝ) (hQ : Continuous Q) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) : ∃ S : Finset (V d), ∃ δ > 0, ∀ f : V d → ℝ,
      ConvexOn ℝ univ f → (∀ x, 0 ≤ f x) → (∀ x ∈ S, |f x-Q x| < δ) →
      ∀ x, ‖x‖ ≤ R → |f x-Q x| < ε := by
  classical
  let B := R+2
  let vertices : Set (V d) := univ.pi fun _ => ({-B,B} : Set ℝ)
  have hV : vertices.Finite := Set.Finite.pi (fun _ => (finite_singleton B).insert (-B))
  obtain ⟨C,hC⟩ := (hV.image Q).exists_le
  let M := max 0 C+1
  have hM : 0 < M := by dsimp [M]; positivity
  let A := closedBall (0 : V d) R
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨e,he,heQ⟩ := Metric.uniformContinuousOn_iff.mp
    (hA.uniformContinuousOn_of_continuous hQ.continuousOn) (ε/3) (by positivity)
  let η := min e (ε/(3*(2*M+1)))
  have hη : 0 < η := lt_min he (div_pos hε (by positivity))
  have hcover : A ⊆ ⋃ y ∈ A, ball y η := fun y hy =>
    mem_iUnion₂.mpr ⟨y,hy,mem_ball_self hη⟩
  obtain ⟨s,hs,hsfin,hnet⟩ := hA.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcover
  refine ⟨hV.toFinset ∪ hsfin.toFinset, min 1 (ε/3), lt_min zero_lt_one (by positivity),?_⟩
  intro f hf hpos htest
  have hver : vertices ⊆ {x | x ∈ univ ∧ f x ≤ M} := by
    intro x hx
    have H := (abs_lt.mp (htest x (Finset.mem_union_left _ (hV.mem_toFinset.mpr hx)))).2
    have hQx := hC (Q x) ⟨x,hx,rfl⟩
    exact ⟨mem_univ _,by dsimp [M]; linarith [min_le_left (1:ℝ) (ε/3),le_max_right (0:ℝ) C]⟩
  have hball : ∀ x : V d, dist x 0 < B → |f x| ≤ M := by
    intro x hx
    rw [dist_zero_right] at hx
    rw [abs_of_nonneg (hpos x)]
    apply (convexHull_min hver (hf.convex_le M) _).2
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair,segment_eq_Icc (show -B≤B by dsimp [B]; linarith)]
    exact abs_le.mp ((norm_le_pi_norm x i).trans hx.le)
  have lip := (hf.subset (subset_univ (ball (0 : V d) B)) (convex_ball ..)).lipschitzOnWith_of_abs_le
    (show (0:ℝ)<1 by norm_num) hball
  have incl (x : V d) (hx : x ∈ A) : x ∈ ball (0:V d) (B-1) := by
    change dist x 0 ≤ R at hx
    change dist x 0 < R+2-1
    linarith
  intro x hx
  have hxA : x ∈ A := by simpa [A] using hx
  obtain ⟨y,hys,hxy⟩ := mem_iUnion₂.mp (hnet hxA)
  have hy := hs hys
  have distxy : dist x y < η := hxy
  have h₁ := lip.dist_le_mul x (incl x hxA) y (incl y hy)
  rw [div_one,Real.coe_toNNReal _ (by positivity)] at h₁
  have h₂ := htest y (Finset.mem_union_right _ (hsfin.mem_toFinset.mpr hys))
  have h₃ := heQ x hxA y hy (distxy.trans_le (min_le_left _ _))
  have hdist := (lt_div_iff₀ (show 0<3*(2*M+1) by positivity)).mp (distxy.trans_le (min_le_right _ _))
  have h₄ : 2*M*dist x y < ε/3 := by
    rw [lt_div_iff₀ (by norm_num)]
    calc
      _ ≤ dist x y * (3*(2*M+1)) := by
        ring_nf
        linarith [dist_nonneg (x := x) (y := y)]
      _ < ε := hdist
  have h := dist_triangle4 (f x) (f y) (Q y) (Q x)
  rw [dist_comm (Q y)] at h
  change dist (f y) (Q y) < _ at h₂
  have hsum := add_lt_add (add_lt_add (h₁.trans_lt h₄) (h₂.trans_le (min_le_right _ _))) h₃
  rw [show ε/3+ε/3+ε/3 = ε by ring] at hsum
  exact h.trans_lt hsum

/-- The finite-dimensional convexity step used after (9.47). The bad event is
bounded by a finite union, so the estimate holds even if the supremum has not
yet been proved measurable. -/
theorem convex_uniform_in_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → V d → ℝ) (Q : V d → ℝ) (hQ : Continuous Q)
    (hf : ∀ n w, ConvexOn ℝ univ (F n w)) (hpos : ∀ n w x, 0 ≤ F n w x)
    (pointwise : ∀ x δ, 0 < δ → Tendsto (fun n => P {w | δ ≤ |F n w x-Q x|}) atTop (𝓝 0)) :
    ∀ R > 0, ∀ ε > 0, Tendsto (fun n => P {w | ∃ x, ‖x‖ ≤ R ∧ ε ≤ |F n w x-Q x|})
      atTop (𝓝 0) := by
  classical
  intro R hR ε hε
  obtain ⟨S,δ,hδ,h⟩ := finite_tests Q hQ hR hε
  let bad := fun n x => {w | δ ≤ |F n w x-Q x|}
  have ht : Tendsto (fun n => ∑ x ∈ S, P (bad n x)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum S (fun x _ => pointwise x δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _)
  refine Eventually.of_forall fun n => (measure_mono ?_).trans (measure_biUnion_finset_le S (bad n))
  rintro w ⟨x,hx,he⟩
  by_contra H
  have hg (y) (hy : y ∈ S) : |F n w y-Q y| < δ :=
    lt_of_not_ge fun hh => H (mem_iUnion₂.mpr ⟨y,hy,hh⟩)
  exact (not_lt_of_ge he) (h _ (hf n w) (hpos n w) hg x hx)

end ExtremalQR.StochasticArgmin
