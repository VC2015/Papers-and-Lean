import ExtremalQR.VaguePointMeasure
import Mathlib.Topology.Separation.Hausdorff
open Filter Set MeasureTheory TopologicalSpace Topology
namespace ExtremalQR.PointProcess
noncomputable section
variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]

/-- Extract the countable subbasis used for occupancy tests from the
particular basis in (9.38), so that every void test stays in the given class. -/
theorem countable_test_basis (B : Set (Set E)) (hB : IsTopologicalBasis B) :
    ∃ D ⊆ B, D.Countable ∧ IsTopologicalBasis D := by
  classical
  let A := countableBasis E
  have hA := isBasis_countableBasis E
  have cover (a : A) : ∃ C : Set (Set E), C.Countable ∧ C ⊆ B ∧ ⋃₀ C = (a : Set E) := by
    choose V hv using fun x : a.1 => hB.exists_subset_of_mem_open x.2 (hA.isOpen a.2)
    obtain ⟨S,hS,hs⟩ := (HereditarilyLindelof_LindelofSets a.1).elim_countable_subcover V
      (fun x => hB.isOpen (hv x).1) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hv _).2.1⟩)
    refine ⟨V '' S,hS.image V,?_,?_⟩
    · rintro _ ⟨x,h,rfl⟩
      exact (hv x).1
    · ext x
      simp only [sUnion_image,mem_iUnion]
      exact ⟨fun ⟨y,hy,hx⟩ => (hv y).2.2 hx,fun hx => by simpa using hs hx⟩
  choose C cnt sub eq using cover
  letI : Countable A := (countable_countableBasis E).to_subtype
  refine ⟨⋃ a, C a,iUnion_subset sub,countable_iUnion cnt,?_⟩
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h => hB.isOpen ((iUnion_subset sub) h)
  intro x O hx ho
  obtain ⟨a,ha,xa,aO⟩ := hA.exists_subset_of_mem_open hx ho
  let i : A := ⟨a,ha⟩
  have xin : x ∈ ⋃₀ C i := by rwa [eq]
  obtain ⟨v,hv,xv⟩ := xin
  exact ⟨v,mem_iUnion.mpr ⟨i,hv⟩,xv,(sUnion_subset_iff.mp ((eq i).le.trans aO)) v hv⟩

/-- A finite disjoint collection of basis opens inside a window. The
empty collection handles empty configurations. -/
structure OpenPacking (B : Set (Set E)) (O : Set E) where
  cells : Finset B
  inside : ∀ i ∈ cells, (i : Set E) ⊆ O
  separate : (cells : Set B).PairwiseDisjoint (fun i => (i : Set E))

instance {B : Set (Set E)} {O : Set E} [Countable B] : Countable (OpenPacking B O) :=
  Function.Injective.countable (f := OpenPacking.cells) (by rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h; congr)
instance {B : Set (Set E)} {O : Set E} : Nonempty (OpenPacking B O) :=
  ⟨⟨∅,by simp,by simp⟩⟩

omit [SecondCountableTopology E] in
/-- Every point of a finite simple configuration can be witnessed by a
different occupied basis open inside the window. -/
theorem pack_simple_window [T2Space E] {B : Set (Set E)} (hB : IsTopologicalBasis B)
    (O : Set E) (ho : IsOpen O) (S : Finset E) (inside : (S : Set E) ⊆ O) :
    ∃ p : OpenPacking B O, p.cells.card = S.card ∧ ∀ i ∈ p.cells, ∃ x ∈ S, x ∈ (i : Set E) := by
  classical
  obtain ⟨V,openV,disj⟩ := S.finite_toSet.t2_separation
  choose v hv using fun x : S => hB.exists_subset_of_mem_open (show x.1 ∈ V x.1 ∩ O from ⟨(openV _).1,inside x.2⟩)
    ((openV _).2.inter ho)
  let j : S → B := fun x => ⟨v x,(hv x).1⟩
  have dj {a b : S} (ne : a ≠ b) : Disjoint (v a) (v b) :=
    (disj a.2 b.2 (fun h => ne (Subtype.ext h))).mono ((hv a).2.2.trans inter_subset_left) ((hv b).2.2.trans inter_subset_left)
  have inj : Function.Injective j := by
    intro a b h
    by_contra ne
    have eq : v a = v b := congrArg Subtype.val h
    have mem : a.1 ∈ v b := eq ▸ (hv a).2.1
    exact Set.disjoint_left.mp (dj ne) (hv a).2.1 mem
  let p : OpenPacking B O := {
    cells := Finset.univ.image j
    inside := by rintro i hi; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi; exact (hv a).2.2.trans inter_subset_right
    separate := by
      intro i hi k hk ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hk
      exact dj (fun h => ne (congrArg j h)) }
  refine ⟨p,by simp [p,Finset.card_image_of_injective _ inj],?_⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨a,a.2,(hv a).2.1⟩
end
end ExtremalQR.PointProcess
