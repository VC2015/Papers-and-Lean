import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The facial determinant proof uses a globally continuous Jacobian field
to choose a neighborhood of the parameter domain. A cutoff extends the
actual field from a neighborhood of a compact set, keeping it unchanged on
a smaller open neighborhood. -/
open Filter Set
open scoped Topology
namespace DRSelection.Univalence

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous vector-valued field on an open neighborhood of a compact
set has a globally continuous extension that agrees on a smaller neighborhood. -/
theorem continuous_extension_near_compact {K U : Set X} (hk : IsCompact K)
    (uo : IsOpen U) (ku : K ⊆ U) (J : X → G) (cj : ContinuousOn J U) :
    ∃ (J' : X → G) (V : Set X), Continuous J' ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn J' J V := by
  obtain ⟨W,wc,wcl,kw,wu⟩ := exists_compact_closed_between hk uo ku
  obtain ⟨V,vc,_,kv,vw⟩ := exists_compact_closed_between hk isOpen_interior kw
  obtain ⟨b,h1,h0,_,_⟩ := exists_continuous_one_zero_of_isCompact vc isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr vw)
  let J' := fun x => b x • J x
  refine ⟨J',interior V, ?_,isOpen_interior,kv,interior_subset.trans (vw.trans (interior_subset.trans wu)),?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact b.continuous.continuousAt.smul ((cj x hx).continuousAt (uo.mem_nhds hx))
    · have out : x ∈ Wᶜ := fun h => hx (wu h)
      apply (continuousAt_const (y := (0:G))).congr_of_eventuallyEq
      filter_upwards [wcl.isOpen_compl.mem_nhds out] with y hy
      change b y • J y = (0:G)
      have z : b y = 0 := h0 (fun h => hy (interior_subset h))
      rw [z,zero_smul]
  · intro x hx
    change b x • J x = J x
    rw [show b x = 1 from h1 (interior_subset hx),one_smul]

/-- For a map that is continuously differentiable near each admissible
point, its derivative therefore has a globally continuous representative
that equals the actual derivative on a neighborhood of the parameter set. -/
theorem jacobian_extension_near_compact {K : Set X} (hk : IsCompact K) (f : X → G)
    (s : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ (J : X → X →L[ℝ] G) (V : Set X), Continuous J ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ x ∈ V, ContDiffAt ℝ 1 f x ∧ J x = fderiv ℝ f x := by
  let U := {x | ContDiffAt ℝ 1 f x}
  have uo : IsOpen U := isOpen_iff_mem_nhds.mpr (fun x hx =>
    (show ContDiffAt ℝ 1 f x from hx).eventually (by simp))
  have ku : K ⊆ U := s
  have cj : ContinuousOn (fderiv ℝ f) U := fun x hx =>
    ((show ContDiffAt ℝ 1 f x from hx).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨J,V,cc,vo,kv,vu,eq⟩ := continuous_extension_near_compact hk uo ku _ cj
  exact ⟨J,V,cc,vo,kv,fun x hx => ⟨vu hx,eq hx⟩⟩

end DRSelection.Univalence
