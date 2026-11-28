import ExtremalQR.OpenCountWitness
open Filter Set MeasureTheory TopologicalSpace Topology
namespace ExtremalQR.PointProcess
noncomputable section
variable {E V : Type*} [TopologicalSpace E] [NormedAddCommGroup V]

/-- Finite linear combinations of indicators of allowed basis sets. -/
def basisStep (v : List (Set E × V)) (x : E) := (v.map fun t => t.1.indicator (fun _ => t.2) x).sum

/-- Compactly supported continuous tests admit finite approximations by
linear combinations of basis indicators. In an overlapping cover, the
contribution from a new patch is its value times the difference of two
successive union indicators. Only unions from the original basis occur. -/
theorem approximate_by_basis (B : Set (Set E)) (base : IsTopologicalBasis B)
    (union : ∀ A ∈ B, ∀ D ∈ B, A ∪ D ∈ B) (W : Set E) (hw : IsOpen W)
    (g : E → V) (cg : Continuous g) (K : Set E) (compact : IsCompact K)
    (inside : K ⊆ W) (supp : Function.support g ⊆ K) (η : ℝ) (pos : 0 < η) :
    ∃ v : List (Set E × V), (∀ t ∈ v, t.1 ∈ B ∧ t.1 ⊆ W) ∧
      ∀ x, ‖g x-basisStep v x‖ ≤ W.indicator (fun _ => η) x := by
  classical
  let U := fun x : K => W ∩ g ⁻¹' Metric.ball (g x) η
  have openU x : IsOpen (U x) := hw.inter (Metric.isOpen_ball.preimage cg)
  have xin (x : K) : x.1 ∈ U x := ⟨inside x.2,Metric.mem_ball_self pos⟩
  choose A hA using fun x : K => base.exists_subset_of_mem_open (xin x) (openU x)
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover A (fun x => base.isOpen (hA x).1)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hA _).2.1⟩)
  let F := fun s : Finset K => ⋃ i ∈ s, A i
  have win (s : Finset K) : F s ⊆ W := iUnion₂_subset fun i _ => (hA i).2.2.trans inter_subset_left
  have cls (s : Finset K) (hs : s.Nonempty) : F s ∈ B := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert a s _ ih =>
      simp only [F,Finset.set_biUnion_insert]
      rcases s.eq_empty_or_nonempty with rfl|hne
      · simpa using (hA a).1
      · exact union _ (hA a).1 _ (ih hne)
  have claim (s : Finset K) : ∃ v : List (Set E × V), (∀ t ∈ v, t.1 ∈ B ∧ t.1 ⊆ W) ∧
      (∀ x ∈ F s, ‖g x-basisStep v x‖ < η) ∧ (∀ x ∉ F s, basisStep v x = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [F],by simp [basisStep]⟩
    | @insert a s _ ih =>
      obtain ⟨v,hv,good,off⟩ := ih
      let C := F (insert a s)
      have eq : C = A a ∪ F s := by simp only [C,F,Finset.set_biUnion_insert]
      have mC : C ∈ B := cls _ (Finset.insert_nonempty _ _)
      have near {x} (hx : x ∈ A a) : ‖g x-g a‖ < η  := by
        have h : dist (g x) (g a) < η := ((hA a).2.2 hx).2
        rwa [dist_eq_norm] at h
      rcases s.eq_empty_or_nonempty with rfl|hs
      · refine ⟨[(C,g a)],by simpa using And.intro mC (win _),?_,?_⟩
        · intro x hx
          have xc : x ∈ C := hx
          have empty : F ∅ = ∅ := by simp [F]
          have xa : x ∈ A a := by simpa only [eq,empty,Set.union_empty] using xc
          simpa [basisStep,xc] using near xa
        · intro x hx
          have xc : x ∉ C := hx
          simp [basisStep,xc]
      · let v' := (C,g a)::(F s,-g a)::v
        refine ⟨v',?_,?_,?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨mC,win _⟩
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨cls _ hs,win _⟩
          · exact hv _ ht
        · intro x hx
          have xc : x ∈ C := hx
          by_cases xs : x ∈ F s
          · simpa [v',basisStep,xc,xs] using good x xs
          · have xa : x ∈ A a := (eq ▸ xc : x ∈ A a ∪ F s).resolve_right xs
            simpa [v',basisStep,xc,xs,show (v.map fun t => t.1.indicator (fun _ => t.2) x).sum = 0 from off x xs] using near xa
        · intro x hx
          have xc : x ∉ C := hx
          have xs : x ∉ F s := fun h => xc (eq ▸ Or.inr h)
          simp [v',basisStep,xc,xs,show (v.map fun t => t.1.indicator (fun _ => t.2) x).sum = 0 from off x xs]
  obtain ⟨v,hv,good,off⟩ := claim s
  refine ⟨v,hv,?_⟩
  intro x
  by_cases h : x ∈ F s
  · simpa [indicator_of_mem (win s h)] using (good x h).le
  · have gx : g x = 0 := not_ne_iff.mp fun ne => h (cover (supp ne))
    by_cases hwx : x ∈ W <;> simp [gx,off x h,hwx,pos.le]
end
end ExtremalQR.PointProcess
