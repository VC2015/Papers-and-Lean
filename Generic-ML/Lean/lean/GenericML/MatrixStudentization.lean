import Mathlib.Analysis.Matrix
import Mathlib.Data.Real.StarOrdered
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

def psdRoot (A : Mat d) : Mat d := by
  classical
  exact if h : A.PosSemidef then h.sqrt else 0

theorem psdRoot_eq {A : Mat d} (h : A.PosSemidef) : psdRoot A = h.sqrt := dif_pos h

theorem isClosed_psd : IsClosed {A : Mat d | A.PosSemidef} := by
  have hH : IsClosed {A : Mat d | A.IsHermitian} := by
    change IsClosed {A : Mat d | A.conjTranspose = A}
    exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hQ : IsClosed (⋂ x : Fin d → ℝ, {A : Mat d | 0 ≤ dotProduct (star x) (A *ᵥ x)}) :=
    isClosed_iInter (fun x => isClosed_le continuous_const
      (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)))
  convert hH.inter hQ using 1
  ext A
  simp [Matrix.PosSemidef]

private def box (C : ℝ) : Set (Mat d) :=
  Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (-C) C))

private theorem compact_box (C : ℝ) : IsCompact (box C : Set (Mat d)) :=
  isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

private def rootBox (C : ℝ) : Set (Mat d) := box C ∩ {A | A.PosSemidef}
private theorem compact_rootBox (C : ℝ) : IsCompact (rootBox C : Set (Mat d)) :=
  (compact_box C).inter_right isClosed_psd

private def squares (C : ℝ) : Set (Mat d) := (fun X => X^2) '' rootBox C

theorem continuousOn_root_squares (C : ℝ) : ContinuousOn psdRoot (squares C : Set (Mat d)) := by
  let K := (rootBox C : Set (Mat d))
  letI : CompactSpace K := isCompact_iff_compactSpace.1 (compact_rootBox C)
  let f : K → Mat d := fun X => X.val^2
  have hf : Continuous f := continuous_subtype_val.pow 2
  have inj : Function.Injective f := by
    intro X Y h
    exact Subtype.ext (X.property.2.eq_of_sq_eq_sq Y.property.2 h)
  have emb := (hf.isClosedEmbedding inj).isEmbedding
  let g : squares C → K := fun A => ⟨psdRoot A.val, by
    obtain ⟨X,hX,eq⟩ := A.property
    have eq' := hX.2.eq_sqrt_of_sq_eq (eq ▸ hX.2.pow 2) eq
    rwa [psdRoot_eq (eq ▸ hX.2.pow 2), ← eq']⟩
  have fg : ∀ A : squares C, f (g A) = A.val := by
    rintro ⟨A,X,hX,rfl⟩
    change (psdRoot (X^2))^2 = X^2
    rw [psdRoot_eq (hX.2.pow 2), (hX.2.pow 2).sq_sqrt]
  have hg : Continuous g := emb.continuous_iff.mpr (by
    have eq : f ∘ g = Subtype.val := funext fg
    rw [eq]; exact continuous_subtype_val)
  exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hg)

theorem root_mem_box {A : Mat d} (ha : A.PosSemidef) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ i, A i i ≤ C^2) : ha.sqrt ∈ rootBox C := by
  refine ⟨?_,ha.posSemidef_sqrt⟩
  intro i _ j _
  have symm (i j : Fin d) : ha.sqrt j i = ha.sqrt i j := by
    simpa using congrFun (congrFun ha.posSemidef_sqrt.1.eq i) j
  have diag : ∑ l, (ha.sqrt i l)^2 = A i i := by
    have h := congrFun (congrFun ha.sq_sqrt i) i
    simpa only [pow_two,Matrix.mul_apply, ← symm i] using h
  have one := Finset.single_le_sum (f := fun l => (ha.sqrt i l)^2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  rw [diag] at one
  have sq : (ha.sqrt i j)^2 ≤ C^2 := one.trans (hd i)
  exact abs_le.mp ((sq_le_sq.mp sq).trans_eq (abs_of_nonneg hc))

theorem continuousOn_root_diagonalBox (C : ℝ) (hc : 0 ≤ C) :
    ContinuousOn psdRoot {A : Mat d | A.PosSemidef ∧ ∀ i, A i i ≤ C^2} := by
  apply (continuousOn_root_squares C).mono
  rintro A ⟨ha,hd⟩
  exact ⟨ha.sqrt,root_mem_box ha hc hd,ha.sq_sqrt⟩

theorem continuousWithinAt_psdRoot (A : Mat d) (ha : A.PosSemidef) :
    ContinuousWithinAt psdRoot {M | M.PosSemidef} A := by
  obtain ⟨C,hC⟩ := Finset.exists_le (Finset.univ.image (fun i => A i i))
  let B := |C|+1
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have diag (i : Fin d) : A i i < B^2 := by
    have h := hC (A i i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,rfl⟩)
    dsimp [B]; nlinarith [abs_nonneg C, le_abs_self C, sq_nonneg |C|]
  have near : ∀ᶠ M : Mat d in 𝓝 A, ∀ i, M i i ≤ B^2 := by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_id.matrix_elem i i).continuousAt.eventually_lt continuousAt_const (diag i)).mono
      (fun _ h => h.le)
  exact (continuousOn_root_diagonalBox B hb A ⟨ha,fun i => (diag i).le⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds near))

theorem matrixInverse_continuousAt (A : Mat d) (h : A.det ≠ 0) :
    ContinuousAt (fun X : Mat d => X⁻¹) A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h

def invRoot (A : Mat d) := (psdRoot A)⁻¹

theorem invRoot_continuousWithinAt (A : Mat d) (ha : A.PosDef) :
    ContinuousWithinAt invRoot {M | M.PosSemidef} A := by
  have det : (psdRoot A).det ≠ 0 := by
    rw [psdRoot_eq ha.posSemidef]
    intro h
    have eq := congrArg Matrix.det ha.posSemidef.sq_sqrt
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
      (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)))
  apply (compact_box C).inter_right
  convert hH.inter hQ using 1
  ext A
  simp

theorem posDef_of_conditioned {C c : ℝ} (hc : 0<c) {A : Mat d} (h : A ∈ conditioned d C c) :
    A.PosDef := by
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

attribute [local instance] Matrix.seminormedAddCommGroup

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
