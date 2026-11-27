import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Continuity of the symmetric standardizer for fixed-dimensional OLS.
A compact set of positive semidefinite square roots is homeomorphic to its
image under squaring. This avoids choices of eigenvectors near repeated roots. -/
open Set Matrix Filter
open scoped Matrix Topology
namespace GenericML.MatrixStudentization
noncomputable section
variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

open scoped MatrixOrder Matrix.Norms.L2Operator

def psdRoot (A : Mat d) : Mat d := CFC.sqrt A

theorem psdRoot_sq {A : Mat d} (h : A.PosSemidef) : psdRoot A ^ 2 = A :=
  CFC.sq_sqrt A h.nonneg

theorem continuousWithinAt_psdRoot (A : Mat d) (ha : A.PosSemidef) :
    ContinuousWithinAt psdRoot {M | M.PosSemidef} A := by
  apply (CFC.continuousOn_sqrt A ha.nonneg).mono
  exact fun _ h => h.nonneg

private def box (C : ℝ) : Set (Mat d) :=
  Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (-C) C))

private theorem compact_box (C : ℝ) : IsCompact (box C : Set (Mat d)) :=
  isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

theorem matrixInverse_continuousAt (A : Mat d) (h : A.det ≠ 0) :
    ContinuousAt (fun X : Mat d => X⁻¹) A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h

def invRoot (A : Mat d) := (psdRoot A)⁻¹

theorem invRoot_continuousWithinAt (A : Mat d) (ha : A.PosDef) :
    ContinuousWithinAt invRoot {M | M.PosSemidef} A := by
  have det : (psdRoot A).det ≠ 0 := by
    intro h
    have eq := congrArg Matrix.det (psdRoot_sq ha.posSemidef)
    rw [det_pow,h] at eq
    exact ha.det_pos.ne' (by simpa using eq.symm)
  exact (matrixInverse_continuousAt _ det).comp_continuousWithinAt (continuousWithinAt_psdRoot A ha.posSemidef)

/-- The population class is specified by coordinate bounds and a lower bound on
its quadratic form. Both conditions survive limits. -/
def conditioned (d : ℕ) (C c : ℝ) : Set (Mat d) :=
  box C ∩ {A | A.IsHermitian ∧ ∀ v : Fin d → ℝ,
     c*(∑ i, (v i)^2) ≤ dotProduct (star v) (A *ᵥ v)}

theorem compact_conditioned (C c : ℝ) : IsCompact (conditioned d C c) := by
  have hH : IsClosed {A : Mat d | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hQ : IsClosed (⋂ v : Fin d → ℝ, {A : Mat d |
      c*(∑ i,(v i)^2) ≤ dotProduct (star v) (A *ᵥ v)}) :=
    isClosed_iInter (fun v => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
  apply (compact_box C).inter_right
  convert hH.inter hQ using 1
  ext A
  simp

theorem posDef_of_conditioned {C c : ℝ} (hc : 0<c) {A : Mat d} (h : A ∈ conditioned d C c) :
    A.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨h.2.1,fun v hv => ?_⟩
  have exists' : ∃ i, v i ≠ 0 := by
    by_contra! allzero
    exact hv (funext allzero)
  obtain ⟨i,hi⟩ := exists'
  have term := Finset.single_le_sum (f := fun j => (v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (mul_pos hc ((sq_pos_of_ne_zero hi).trans_le term)).trans_le (h.2.2 v)

/-- Use the transpose on the left so the estimated sandwich is positive
semidefinite, even away from the population matrix. Symmetric Gram inverses
give the usual Q⁻¹ M Q⁻¹ expression. -/
def sandwich (u : Mat d × Mat d) := u.1⁻¹.conjTranspose * u.2 * u.1⁻¹

def multiplier (u : Mat d × Mat d) := invRoot (sandwich u) * u.1⁻¹

theorem sandwich_psd (u : Mat d × Mat d) (h : u.2.PosSemidef) : (sandwich u).PosSemidef :=
  h.conjTranspose_mul_mul_same _

theorem sandwich_pd (u : Mat d × Mat d) (hg : u.1.PosDef) (hm : u.2.PosDef) :
    (sandwich u).PosDef := hm.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2 hg.inv.isUnit)

theorem sandwich_ca (u : Mat d × Mat d) (hg : u.1.PosDef) : ContinuousAt sandwich u := by
  have inv := (matrixInverse_continuousAt u.1 hg.det_pos.ne').comp continuous_fst.continuousAt
  exact ((continuous_id.matrix_conjTranspose.continuousAt.comp inv).mul continuous_snd.continuousAt).mul inv

theorem multiplier_cwa (u : Mat d × Mat d) (hg : u.1.PosDef) (hm : u.2.PosDef) :
    ContinuousWithinAt multiplier {v | v.2.PosSemidef} u := by
  have inv := (matrixInverse_continuousAt u.1 hg.det_pos.ne').comp continuous_fst.continuousAt
  have whit := (invRoot_continuousWithinAt (sandwich u) (sandwich_pd u hg hm)).comp
    (sandwich_ca u hg).continuousWithinAt (fun v hv => sandwich_psd v hv)
  exact whit.mul inv.continuousWithinAt

/-- Uniform continuity at a compact family. Only the population point belongs
to the compact subset. The estimated point can range throughout the domain. -/
theorem uniformNearWithin {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : E → F) (K D : Set E) (compact : IsCompact K) (sub : K ⊆ D)
    (cont : ∀ x ∈ K, ContinuousWithinAt f D x) {ε : ℝ} (hε : 0<ε) :
    ∃ r>0, ∀ x∈K, ∀ y∈D, dist x y < r → dist (f x) (f y) < ε := by
  let k : Set D := Subtype.val ⁻¹' K
  have compact' : IsCompact k := by
    apply Subtype.isCompact_iff.2
    rw [show Subtype.val '' k = K from Set.image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x,sub hx⟩,rfl⟩)]
    exact compact
  let g : D → F := fun x => f x
  have hg : ∀ x ∈ k, ContinuousAt g x := fun x hx =>
    (continuousWithinAt_iff_continuousAt_restrict f x.property).1 (cont _ hx)
  obtain ⟨r,hr,h⟩ := Metric.mem_uniformity_dist.mp
    (compact'.uniformContinuousAt_of_continuousAt g hg (Metric.dist_mem_uniformity hε))
  exact ⟨r,hr,fun x hx y hy hxy => @h ⟨x,sub hx⟩ ⟨y,hy⟩ hxy hx⟩

open scoped Matrix.Norms.Elementwise

theorem uniformSandwichMultiplier (d : ℕ) (C c : ℝ) (hc : 0<c) {ε : ℝ} (hε : 0<ε) :
    ∃ r>0, ∀ u ∈ (conditioned d C c) ×ˢ (conditioned d C c),
      ∀ v : Mat d × Mat d, v.2.PosSemidef → dist u v < r →
        dist (sandwich u, multiplier u) (sandwich v, multiplier v) < ε := by
  have comp := (compact_conditioned (d := d) C c).prod (compact_conditioned (d := d) C c)
  exact uniformNearWithin (fun u => (sandwich u,multiplier u)) _ {v | v.2.PosSemidef} comp
    (fun u hu => (posDef_of_conditioned hc hu.2).posSemidef)
    (fun u hu => ((sandwich_ca u (posDef_of_conditioned hc hu.1)).continuousWithinAt).prodMk
      (multiplier_cwa u (posDef_of_conditioned hc hu.1) (posDef_of_conditioned hc hu.2))) hε

/-- Relative consistency is uniform even when the true sandwich changes from
row to row. Closeness of the input pair is the only sampling event. -/
theorem uniformRelativeSandwich (d : ℕ) (C c : ℝ) (hc : 0<c) {ε : ℝ} (hε : 0<ε) :
    ∃ r>0, ∀ u ∈ (conditioned d C c) ×ˢ (conditioned d C c),
      ∀ v : Mat d × Mat d, dist u v < r →
        dist (1 : Mat d) (sandwich v * (sandwich u)⁻¹) < ε := by
  let K := (conditioned d C c) ×ˢ (conditioned d C c)
  let diag := fun u : Mat d × Mat d => (u,u)
  let f := fun p : (Mat d × Mat d) × (Mat d × Mat d) => sandwich p.2 * (sandwich p.1)⁻¹
  have hK : IsCompact K := (compact_conditioned C c).prod (compact_conditioned C c)
  have compact := hK.image (f := diag) (continuous_id.prodMk continuous_id)
  have cont : ∀ p ∈ diag '' K, ContinuousWithinAt f Set.univ p := by
    rintro _ ⟨u,hu,rfl⟩
    have hQ := posDef_of_conditioned hc hu.1
    have hB := posDef_of_conditioned hc hu.2
    have hs := sandwich_ca u hQ
    have hi := (matrixInverse_continuousAt _ (sandwich_pd u hQ hB).det_pos.ne').comp hs
    have cs : ContinuousAt Prod.snd (u,u) := continuous_snd.continuousAt
    have cf : ContinuousAt Prod.fst (u,u) := continuous_fst.continuousAt
    exact ((hs.comp cs).mul (hi.comp cf)).continuousWithinAt
  obtain ⟨r,hr,near⟩ := uniformNearWithin f _ Set.univ compact (Set.subset_univ _) cont hε
  refine ⟨r,hr,?_⟩
  intro u hu v hdist
  have hdist' : dist (diag u) (u,v) < r := by simpa [diag,Prod.dist_eq,hr] using hdist
  have h := near (diag u) ⟨u,hu,rfl⟩ (u,v) (Set.mem_univ _) hdist'
  have hV := sandwich_pd u (posDef_of_conditioned hc hu.1) (posDef_of_conditioned hc hu.2)
  simpa [f,diag, Matrix.mul_nonsing_inv _ hV.det_pos.ne'.isUnit] using h

end
end GenericML.MatrixStudentization
