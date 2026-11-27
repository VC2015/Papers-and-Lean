import PrincipalMix
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

open Set Filter Topology Metric
namespace DRSelection.Univalence
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Principal minors of the ordinary Jacobian in the coordinate basis. -/
noncomputable def PositivePrincipal (F : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : Prop :=
  ∀ S : Finset n, 0 < ((LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap).submatrix
    (fun i : S => (i:n)) (fun j : S => (j:n))).det

private theorem locally_positive (F : (n → ℝ) → (n → ℝ)) {x : n → ℝ}
    (smooth : ContDiffAt ℝ 1 F x) (h : PositivePrincipal F x) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 F z ∧ PositivePrincipal F z := by
  have cj := (smooth.fderiv_right (m:=0) (by norm_num)).continuousAt
  have entry (i j : n) : ContinuousAt (fun z => LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap i j) x := by
    simp only [LinearMap.toMatrix'_apply]
    exact (continuous_apply i).continuousAt.comp
      ((continuous_id.clm_apply (continuous_const (y := fun k : n => if k=j then (1:ℝ) else 0))).continuousAt.comp cj)
  have pos (S : Finset n) : ∀ᶠ z in 𝓝 x,
      0 < ((LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap).submatrix
        (fun i : S => (i:n)) (fun j : S => (j:n))).det := by
    have cm : ContinuousAt (fun z => (LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap).submatrix
      (fun i : S => (i:n)) (fun j : S => (j:n))) x :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => entry i j
    exact (continuous_id.matrix_det.continuousAt.comp cm).eventually (Ioi_mem_nhds (h S))
  exact (smooth.eventually (by simp)).and (Filter.eventually_all.mpr pos)

/-- Compactness and continuity of the principal minors extend their strict
positivity to one common, slightly larger, coordinate rectangle. -/
theorem rectangular_neighborhood (F : (n → ℝ) → (n → ℝ)) (l u : n → ℝ) (ordered : l ≤ u)
    (smooth : ∀ x ∈ Icc l u, ContDiffAt ℝ 1 F x) (pm : ∀ x ∈ Icc l u, PositivePrincipal F x) :
    ∃ e : ℝ, 0 < e ∧ ∀ z : n → ℝ, (∀ i, z i ∈ Icc (l i - e) (u i + e)) →
      ContDiffAt ℝ 1 F z ∧ PositivePrincipal F z := by
  let V := {z | ContDiffAt ℝ 1 F z ∧ PositivePrincipal F z}
  have inside : Icc l u ⊆ interior V := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (locally_positive F (smooth x hx) (pm x hx))
  obtain ⟨e,he,thick⟩ := isCompact_Icc.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨e,he,fun z hz => (show z ∈ V from @interior_subset _ _ V z (thick ?_))⟩
  let p : n → ℝ := fun i => max (l i) (min (u i) (z i))
  have hp : p ∈ Icc l u := ⟨fun i => le_max_left _ _, fun i => max_le (ordered i) (min_le_left _ _)⟩
  apply mem_cthickening_of_dist_le z p e _ hp
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro i
  change |z i - max (l i) (min (u i) (z i))| ≤ e
  have hlo := (hz i).1
  have hhi := (hz i).2
  have hl := ordered i
  rcases le_total (z i) (u i) with h|h
  · rw [min_eq_right h]
    rcases le_total (l i) (z i) with g|g
    · simp [max_eq_right g,he.le]
    · rw [max_eq_left g,abs_of_nonpos (sub_nonpos.mpr g)]
      linarith
  · rw [min_eq_left h,max_eq_right hl,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
end DRSelection.Univalence
