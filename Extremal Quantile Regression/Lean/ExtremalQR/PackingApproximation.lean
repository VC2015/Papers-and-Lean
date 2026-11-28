import ExtremalQR.OpenCountWitness
import ExtremalQR.VoidPatterns
open Filter Set MeasureTheory TopologicalSpace Topology
namespace ExtremalQR.PointProcess
noncomputable section
variable {E : Type*} {B : Set (Set E)} {O : Set E}

namespace OpenPacking
/-- Number of occupied members of a finite disjoint packing. -/
def hits (P : OpenPacking B O) (count : Set E → ℕ) : ℕ := by
  classical
  exact (P.cells.filter (fun i => count i.1 ≠ 0)).card

theorem hits_le (P : OpenPacking B O) (count : Set E → ℕ)
    (bound : ∑ i ∈ P.cells, count i.1 ≤ count O) : P.hits count ≤ count O := by
  classical
  apply le_trans _ bound
  rw [hits,Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.mpr h
  · exact Nat.zero_le _

/-- Occupied packing with largest count among the first n packings. -/
def lowerCount (P : ℕ → OpenPacking B O) (n : ℕ) (count : Set E → ℕ) : ℕ :=
  (Finset.range n).sup fun a => (P a).hits count

theorem lowerCount_le (P : ℕ → OpenPacking B O) (n : ℕ) (count : Set E → ℕ)
    (bound : ∀ a, ∑ i ∈ (P a).cells, count i.1 ≤ count O) : lowerCount P n count ≤ count O :=
  Finset.sup_le fun a _ => hits_le _ _ (bound a)

theorem lowerCount_simple [TopologicalSpace E] [T2Space E] (hB : IsTopologicalBasis B) (ho : IsOpen O)
    (P : ℕ → OpenPacking B O) (onto : Function.Surjective P) (count : Set E → ℕ)
    (bound : ∀ a, ∑ i ∈ (P a).cells, count i.1 ≤ count O)
    (S : Finset E) (inside : (S : Set E) ⊆ O) (card : S.card = count O)
    (hit : ∀ i : B, i.1 ⊆ O → ∀ x ∈ S, x ∈ (i : Set E) → count i.1 ≠ 0) :
    ∀ᶠ n in atTop, lowerCount P n count = count O := by
  classical
  obtain ⟨pack,hs,h⟩ := pack_simple_window hB O ho S inside
  obtain ⟨a,ha⟩ := onto pack
  have eq : pack.hits count = count O := by
    rw [hits,Finset.filter_eq_self.mpr,hs,card]
    intro i hi
    obtain ⟨x,hx,xi⟩ := h i hi
    exact hit i (pack.inside i hi) x hx xi
  filter_upwards [eventually_gt_atTop a] with n hn
  apply (lowerCount_le P n count bound).antisymm
  rw [← eq,← ha]
  exact Finset.le_sup (f := fun k => (P k).hits count) (Finset.mem_range.mpr hn)

theorem measurable_lowerCount {Ω : Type*} [MeasurableSpace Ω] (pack : ℕ → OpenPacking B O)
    (n : ℕ) (N : Ω → Set E → ℕ) (mN : ∀ i ∈ B, Measurable (fun w => N w i)) :
    Measurable (fun w => lowerCount pack n (N w)) := by
  classical
  have hit (a) : Measurable (fun w => (pack a).hits (N w)) := by
    let S := (pack a).cells
    let read := fun (v : S → ℕ) => (Finset.univ.filter (fun i : S => v i ≠ 0)).card
    have h := (measurable_of_countable read).comp (measurable_pi_lambda _ (fun i : S => mN i.1.1 i.1.2))
    convert h using 1
    ext w
    simp [hits,read,S,Finset.card_filter]
    exact (Finset.sum_attach (pack a).cells (fun x => if N w x.1 = 0 then (0:ℕ) else 1)).symm
  induction n with
  | zero => simp [lowerCount,measurable_const]
  | succ n ih => simpa [lowerCount,Finset.range_succ,Finset.sup_insert] using (hit n).sup ih

end OpenPacking

private def readRecord {J : Type*} (O : J → Set E) (pack : ∀ j, ℕ → OpenPacking B (O j))
    (k : ℕ) (L : Finset B) (v : Finset L) (j : J) : ℕ := by
  classical
  exact (Finset.range k).sup fun a => ((pack j a).cells.filter fun i => i ∉ v.image Subtype.val).card

private theorem readRecord_eq {J Ω : Type*} (O : J → Set E) (pack : ∀ j, ℕ → OpenPacking B (O j))
    (k : ℕ) (L : Finset B) (inc : ∀ j a, a < k → (pack j a).cells ⊆ L)
    (N : Ω → Set E → ℕ) (w : Ω) :
    readRecord O pack k L (voidSet (fun i : L => {v | N v i.1.1 = 0}) w) =
      fun j => OpenPacking.lowerCount (pack j) k (N w) := by
  classical
  funext j
  apply Finset.sup_congr rfl
  intro a ha
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have mem := inc j a (Finset.mem_range.mp ha) hi
  simp [voidSet,mem]

private theorem finite_void_record {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → Set E → ℕ) (Y : Ω' → Set E → ℕ)
    (mx : ∀ n i, i ∈ B → Measurable (fun w => X n w i)) (my : ∀ i ∈ B, Measurable (fun w => Y w i))
    (void : ∀ s : Finset B, Tendsto (fun n => P.real {w | ∀ i ∈ s, X n w i.1 = 0}) atTop
      (𝓝 (Q.real {w | ∀ i ∈ s, Y w i.1 = 0}))) (L : Finset B) (g : Finset L → ℝ) :
    Tendsto (fun n => ∫ w, g (voidSet (fun i : L => {v | X n v i.1.1 = 0}) w) ∂P) atTop
      (𝓝 (∫ w, g (voidSet (fun i : L => {v | Y v i.1.1 = 0}) w) ∂Q)) := by
  classical
  apply void_grid_limit
  · exact fun n i => (mx n i.1.1 i.1.2) (measurableSet_singleton 0)
  · exact fun i => (my i.1.1 i.1.2) (measurableSet_singleton 0)
  · intro s
    simpa only [Finset.forall_mem_image,mem_setOf_eq] using void (s.image Subtype.val)

/-- For finite lists of windows and packings, the estimated counts are
functions of a single finite record of void events. This gives their joint
law directly under (9.38), without distributional assumptions on the limit. -/
theorem packing_laws {J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → Set E → ℕ) (Y : Ω' → Set E → ℕ)
    (O : J → Set E) (pack : ∀ j, ℕ → OpenPacking B (O j))
    (mx : ∀ n i, i ∈ B → Measurable (fun w => X n w i)) (my : ∀ i ∈ B, Measurable (fun w => Y w i))
    (void : ∀ L : Finset B, Tendsto (fun n => P.real {w | ∀ i ∈ L, X n w i.1 = 0}) atTop
      (𝓝 (Q.real {w | ∀ i ∈ L, Y w i.1 = 0})))
    (k : ℕ) (f : (J → ℕ) → ℝ) :
    Tendsto (fun n => ∫ w, f (fun j => OpenPacking.lowerCount (pack j) k (X n w)) ∂P) atTop
      (𝓝 (∫ w, f (fun j => OpenPacking.lowerCount (pack j) k (Y w)) ∂Q)) := by
  classical
  let L := Finset.univ.biUnion fun j : J => (Finset.range k).biUnion fun a => (pack j a).cells
  have inc : ∀ j a, a < k → (pack j a).cells ⊆ L := by
    intro j a ha i hi
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr ha,hi⟩⟩
  have result := finite_void_record P Q X Y mx my void L (fun v => f (readRecord O pack k L v))
  have e : (∫ w, f (readRecord O pack k L (voidSet (fun i : L => {v | Y v i.1.1 = 0}) w)) ∂Q) =
      ∫ w, f (fun j => OpenPacking.lowerCount (pack j) k (Y w)) ∂Q :=
    integral_congr_ae (ae_of_all _ fun w => congrArg f (readRecord_eq O pack k L inc Y w))
  rw [e] at result
  exact result.congr fun n => integral_congr_ae (ae_of_all _ fun w => congrArg f (readRecord_eq O pack k L inc (X n) w))
end
end ExtremalQR.PointProcess
