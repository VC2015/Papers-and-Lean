import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Set Function Filter Topology
namespace DRSelection.Univalence

/-- A closed local homeomorphism has constant fiber cardinality one on a
connected target if it has a singleton fiber anywhere. -/
theorem injective_of_unique_fiber {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [PreconnectedSpace Y] (F : X → Y) (localF : IsLocalHomeomorph F)
    (closedF : IsClosedMap F) (witness : ∃ y, ∃! x, F x = y) : Injective F := by
  classical
  let U : Set Y := {y | ∃! x, F x = y}
  have onto : Surjective F := by
    have closedRange : IsClosed (range F) := by simpa using closedF univ isClosed_univ
    have openRange : IsOpen (range F) := by simpa using localF.isOpenMap univ isOpen_univ
    obtain ⟨y,x,hx,_⟩ := witness
    exact range_eq_univ.mp ((show IsClopen (range F) from ⟨closedRange,openRange⟩).eq_univ ⟨y,x,hx⟩)
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x,hx,uniq⟩
    obtain ⟨V,oV,xV,inj⟩ := localF.isLocallyInjective x
    have yV : y ∈ F '' V := ⟨x,xV,hx⟩
    have yc : y ∈ (F '' Vᶜ)ᶜ := by
      rintro ⟨a,haV,ha⟩
      exact haV (uniq a ha ▸ xV)
    filter_upwards [(localF.isOpenMap V oV).mem_nhds yV,
      (closedF Vᶜ oV.isClosed_compl).isOpen_compl.mem_nhds yc] with b hb hbc
    obtain ⟨a,ha,hfa⟩ := hb
    refine ⟨a,hfa,fun c hc => inj ?_ ha (hc.trans hfa.symm)⟩
    by_contra hn
    exact hbc ⟨c,hn,hc⟩
  have oc : IsOpen Uᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨a,ha⟩ := onto y
    have ex : ∃ b, F b = y ∧ b ≠ a := by
      by_contra! h
      exact hy ⟨a,ha,h⟩
    obtain ⟨b,hb,hba⟩ := ex
    obtain ⟨A,B,oA,oB,aA,bB,dis⟩ := t2_separation hba.symm
    filter_upwards [(localF.isOpenMap A oA).mem_nhds (show y ∈ F '' A from ⟨a,aA,ha⟩),
      (localF.isOpenMap B oB).mem_nhds (show y ∈ F '' B from ⟨b,bB,hb⟩)] with z hzA hzB
    rintro ⟨x,_,hu⟩
    obtain ⟨v,hv,hvz⟩ := hzA
    obtain ⟨w,hw,hwz⟩ := hzB
    exact disjoint_left.mp dis hv ((hu v hvz).trans (hu w hwz).symm ▸ hw)
  have eq : U = univ := (show IsClopen U from ⟨isOpen_compl_iff.mp oc,ou⟩).eq_univ witness
  intro a b hab
  obtain ⟨x,_,h⟩ := (show F a ∈ U from eq.symm ▸ mem_univ _)
  exact (h a rfl).trans (h b hab.symm).symm

/-- Adding a continuous perturbation whose range lies in a compact set
gives a closed map, even if the perturbation does not vanish at infinity. -/
theorem closed_of_compact_displacement {E : Type*} [NormedAddCommGroup E] (F : E → E)
    (hF : Continuous F) (K : Set E) (hK : IsCompact K) (disp : ∀ x, F x - x ∈ K) :
    IsClosedMap F := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro C hC
  let back : E × K → E := fun t => t.1 - (t.2 : E)
  have cont : Continuous back := continuous_fst.sub (continuous_subtype_val.comp continuous_snd)
  let G : Set (E × K) := back ⁻¹' C ∩ {t | F (back t) = t.1}
  have closedG : IsClosed G := (hC.preimage cont).inter (isClosed_eq (hF.comp cont) continuous_fst)
  have eq : F '' C = Prod.fst '' G := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let k : K := ⟨F x - x, disp x⟩
      have cancel : back (F x,k) = x := by simp [back,k]
      refine ⟨(F x,k),⟨?_, congrArg F cancel⟩,rfl⟩
      change back (F x,k) ∈ C
      rwa [cancel]
    · rintro ⟨t,ht,rfl⟩
      exact ⟨back t,ht.1,ht.2⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace G closedG

/-- A compact perturbation of the identity that becomes a translation
when every coordinate is sufficiently large has a singleton fiber. -/
theorem unique_fiber_at_corner {n : Type*} [Fintype n]
    (F : (n → ℝ) → (n → ℝ)) (B : ℝ) (b w : n → ℝ)
    (bound : ∀ x i, F x i - x i ≤ B)
    (tail : ∀ x, (∀ i, b i ≤ x i) → F x = x + w) :
    ∃ y, ∃! x, F x = y := by
  let x : n → ℝ := fun i => b i + max 0 (B - w i)
  have high : ∀ i, b i ≤ x i := fun i => le_add_of_nonneg_right (le_max_left _ _)
  have hx := tail x high
  refine ⟨F x,x,rfl,?_⟩
  intro z hz
  have h (i : n) : b i ≤ z i := by
    have he := congrFun (hz.trans hx) i
    change F z i = b i + max 0 (B-w i) + w i at he
    have hh := bound z i
    have hm := le_max_right (0:ℝ) (B-w i)
    linarith
  have he := (tail z h).symm.trans (hz.trans hx)
  exact add_right_cancel he

/-- A differentiable global test combining the inverse function theorem,
the compactness of the displacement and its behavior on one exterior corner. -/
theorem injective_of_compact_translation {n : Type*} [Fintype n] (F : (n → ℝ) → (n → ℝ))
    (der : ∀ x, ∃ A : (n → ℝ) ≃L[ℝ] (n → ℝ), HasStrictFDerivAt F (A : _ →L[ℝ] _) x)
    (K : Set (n → ℝ)) (hK : IsCompact K) (disp : ∀ x, F x - x ∈ K)
    (B : ℝ) (b w : n → ℝ) (bound : ∀ x i, F x i - x i ≤ B)
    (tail : ∀ x, (∀ i, b i ≤ x i) → F x = x + w) : Injective F := by
  have lh : IsLocalHomeomorph F := by
    intro x
    obtain ⟨A,hA⟩ := der x
    exact ⟨hA.toPartialHomeomorph F,hA.mem_toPartialHomeomorph_source,hA.toPartialHomeomorph_coe.symm⟩
  exact injective_of_unique_fiber F lh (closed_of_compact_displacement F lh.continuous K hK disp)
    (unique_fiber_at_corner F B b w bound tail)

end DRSelection.Univalence
