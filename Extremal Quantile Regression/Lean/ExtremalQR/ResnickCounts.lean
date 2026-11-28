import ExtremalQR.WindowCount
import ExtremalQR.PackingApproximation
import ExtremalQR.LowerCountTransfer
open Filter Set MeasureTheory TopologicalSpace Topology
namespace ExtremalQR.PointProcess
noncomputable section
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
private theorem count_union_void (μ : VaguePointMeasure E) {I : Type*} (L : Finset I) (A : I → Set E)
    (mA : ∀ i, MeasurableSet (A i)) (hc : IsCompact (closure (⋃ i ∈ L, A i))) :
    μ.count (⋃ i ∈ L, A i) = 0 ↔ ∀ i ∈ L, μ.count (A i) = 0 := by
  classical
  let W := ⋃ i ∈ L, A i
  obtain ⟨n,x,_,h⟩ := μ.onCompact (closure W) hc
  have mW : MeasurableSet W := MeasurableSet.biUnion L.countable_toSet fun i _ => mA i
  have sub (i) (hi : i ∈ L) : A i ⊆ W := subset_iUnion₂_of_subset i hi Subset.rfl
  rw [μ.count_window mW subset_closure x h]
  simp only [Finset.card_eq_zero,Finset.filter_eq_empty_iff,Finset.mem_univ,true_implies]
  constructor
  · intro emp i hi
    rw [μ.count_window (mA i) ((sub i hi).trans subset_closure) x h]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ hj
    exact @emp j (sub i hi hj)
  · intro zero j hit
    obtain ⟨i,hi,hj⟩ := mem_iUnion₂.mp hit
    have z := zero i hi
    rw [μ.count_window (mA i) ((sub i hi).trans subset_closure) x h] at z
    exact (Finset.card_ne_zero.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩) z

/-- The joint counts on arbitrary finite collections of the actual open
basis sets converge under (9.38)–(9.39). Sets may overlap, and only the
limit process is simple. The proof uses disjoint open witnesses for each
point and the first-moment bound to recover multiplicities. -/
theorem resnick_joint_counts {Ω Ω' J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype J]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → VaguePointMeasure E) (Y : Ω' → VaguePointMeasure E) (simple : ∀ᵐ w ∂Q, (Y w).Simple)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (compact : ∀ A ∈ B, IsCompact (closure A))
    (union : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B)
    (mx : ∀ n A, A ∈ B → Measurable (fun w => (X n w).count A)) (my : ∀ A ∈ B, Measurable (fun w => (Y w).count A))
    (ix : ∀ A ∈ B, ∀ᶠ n in atTop, Integrable (fun w => ((X n w).count A : ℝ)) P)
    (iy : ∀ A ∈ B, Integrable (fun w => ((Y w).count A : ℝ)) Q)
    (void : ∀ A ∈ B, Tendsto (fun n => P.real {w | (X n w).count A = 0}) atTop (𝓝 (Q.real {w | (Y w).count A = 0})))
    (mean : ∀ A ∈ B, Tendsto (fun n => ∫ w, ((X n w).count A : ℝ) ∂P) atTop (𝓝 (∫ w, ((Y w).count A : ℝ) ∂Q)))
    (O : J → Set E) (hO : ∀ j, O j ∈ B) (f : (J → ℕ) → ℝ) (M : ℝ) (bnd : ∀ a, |f a| ≤ M) :
    Tendsto (fun n => ∫ w, f (fun j => (X n w).count (O j)) ∂P) atTop (𝓝 (∫ w, f (fun j => (Y w).count (O j)) ∂Q)) := by
  classical
  obtain ⟨D,sub,cnt,basis⟩ := countable_test_basis B base
  letI : Countable D := cnt.to_subtype
  choose pack onto using fun j : J => exists_surjective_nat (OpenPacking D (O j))
  let N := fun n w => (X n w).count
  let T := fun w => (Y w).count
  let A := fun k n w j => OpenPacking.lowerCount (pack j) k (N n w)
  let C := fun k w j => OpenPacking.lowerCount (pack j) k (T w)
  have mD : ∀ i ∈ D, MeasurableSet i := fun i hi => (basis.isOpen hi).measurableSet
  have bound (μ : VaguePointMeasure E) (j a) := μ.packing_bound (compact _ (hO j)) (base.isOpen (hO j)).measurableSet mD (pack j a)
  have voids (L : Finset D) : Tendsto (fun n => P.real {w | ∀ i ∈ L, N n w i.1 = 0}) atTop (𝓝 (Q.real {w | ∀ i ∈ L, T w i.1 = 0})) := by
    rcases L.eq_empty_or_nonempty with rfl|hne
    · simp [tendsto_const_nhds]
    have hb : (⋃ i ∈ L, i.1) ∈ B := by
      induction L using Finset.induction_on with
      | empty => simp at hne
      | @insert i s _ ih =>
        rw [Finset.set_biUnion_insert]
        rcases s.eq_empty_or_nonempty with rfl|hs
        · simpa using sub i.2
        · exact union _ (sub i.2) _ (ih hs)
    have eq (μ : VaguePointMeasure E) := count_union_void μ L Subtype.val (fun i => mD _ i.2) (compact _ hb)
    simpa only [N,T,eq] using void _ hb
  apply transfer_lower_counts P Q _ _ A C (fun n j => mx n _ (hO j)) (fun j => my _ (hO j))
    (fun k n j => OpenPacking.measurable_lowerCount (pack j) k (N n) (fun i hi => mx n i (sub hi)))
    (fun k j => OpenPacking.measurable_lowerCount (pack j) k T (fun i hi => my i (sub hi)))
    (eventually_all.mpr (fun j => ix _ (hO j))) (fun j => iy _ (hO j))
    (fun k n => Eventually.of_forall fun w j => OpenPacking.lowerCount_le _ _ _ (bound (X n w) j))
    (fun k => Eventually.of_forall fun w j => OpenPacking.lowerCount_le _ _ _ (bound (Y w) j)) _ (fun j => mean _ (hO j)) _ f M bnd
  · filter_upwards [simple] with w sw j
    obtain ⟨S,ins,card,hit⟩ := (Y w).simple_window_points sw (compact _ (hO j)) (base.isOpen (hO j)).measurableSet
    exact OpenPacking.lowerCount_simple basis (base.isOpen (hO j)) (pack j) (onto j) (T w) (bound (Y w) j)
      S ins card (fun i h => hit i.1 (mD _ i.2) h)
  · exact packing_laws P Q N T O pack (fun n i hi => mx n i (sub hi)) (fun i hi => my i (sub hi)) voids
end
end ExtremalQR.PointProcess
