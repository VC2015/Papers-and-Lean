import ExtremalQR.MarkedUnionRates

/-! To recover multiplicities from occupancy, split a marked band at the
midpoint of its two reference intensities. This splits its limiting mass
in half even when the mark law has atoms or the band has no lower endpoint. -/
open Set MeasureTheory
open scoped Classical
namespace ExtremalQR.PointProcess.MarkedBand
noncomputable section
variable {D : Type*} [MeasurableSpace D]

private def midpoint (b : MarkedBand D) : ℝ :=
  Real.log ((b.lo.elim 0 Real.exp + Real.exp b.hi)/2)

private theorem low_nonneg (b : MarkedBand D) : 0 ≤ b.lo.elim 0 Real.exp := by
  cases b.lo <;> simp [Real.exp_nonneg]

private theorem low_le_hi (b : MarkedBand D) : b.lo.elim 0 Real.exp ≤ Real.exp b.hi := by
  cases h : b.lo with
  | none => exact (Real.exp_pos _).le
  | some a => exact Real.exp_le_exp.mpr (b.ordered a h)

private theorem exp_midpoint (b : MarkedBand D) :
    Real.exp b.midpoint = (b.lo.elim 0 Real.exp + Real.exp b.hi)/2 :=
  Real.exp_log (by linarith [low_nonneg b,Real.exp_pos b.hi])

private theorem midpoint_le (b : MarkedBand D) : b.midpoint ≤ b.hi := by
  apply Real.exp_le_exp.mp
  rw [exp_midpoint]; linarith [low_le_hi b]

def half (b : MarkedBand D) : Bool → MarkedBand D
  | false => { b with
      hi := b.midpoint
      ordered := by
        intro a ha
        apply Real.exp_le_exp.mp
        rw [exp_midpoint,ha,Option.elim_some]
        linarith [Real.exp_le_exp.mpr (b.ordered a ha)] }
  | true => { b with
      lo := some b.midpoint
      ordered := by
        intro a ha; cases ha; exact midpoint_le b }

theorem half_mass (b : MarkedBand D) (k : Bool) (μ : Measure D) (K : D → ℝ) :
    (b.half k).mass μ K = b.mass μ K / 2 := by
  cases k <;> simp only [half,mass,Option.elim_some,exp_midpoint] <;> ring

theorem half_partition (b : MarkedBand D) (h : ℝ → ℝ) (mh : Monotone h) :
    (b.half false).region h ∪ (b.half true).region h = b.region h ∧
      Disjoint ((b.half false).region h) ((b.half true).region h) := by
  let H := Iic (h b.hi) ×ˢ b.marks
  let M := Iic (h b.midpoint) ×ˢ b.marks
  let L := b.lo.elim (∅ : Set (ℝ × D)) (fun a => Iic (h a) ×ˢ b.marks)
  have upper : M ⊆ H := fun x hx => ⟨hx.1.trans (mh (midpoint_le b)),hx.2⟩
  have lower : L ⊆ M := by
    dsimp only [L]
    cases eq : b.lo with
    | none => exact empty_subset _
    | some a =>
      have ha : a ≤ b.midpoint := (b.half false).ordered a eq
      exact fun x hx => ⟨hx.1.trans (mh ha),hx.2⟩
  change (M \ L) ∪ (H \ M) = H \ L ∧ Disjoint (M \ L) (H \ M)
  constructor
  · ext x
    simp only [mem_union,mem_diff]
    have a := @upper x
    have b := @lower x
    tauto
  · exact Set.disjoint_left.mpr fun x hx hy => hy.2 hx.1

/-- A common dyadic depth works for all coarse bands. Each binary word
indexes one leaf, ordered from the root split to the final split. -/
def leaf (b : MarkedBand D) : (n : ℕ) → (Fin n → Bool) → MarkedBand D
  | 0, _ => b
  | n+1, w => (b.half (w 0)).leaf n (Fin.tail w)

theorem leaf_mass (b : MarkedBand D) (n : ℕ) (w : Fin n → Bool) (μ : Measure D) (K : D → ℝ) :
    (b.leaf n w).mass μ K = b.mass μ K / (2:ℝ)^n := by
  induction n generalizing b with
  | zero => simp [leaf]
  | succ n ih => rw [leaf,ih,half_mass,pow_succ]; ring

theorem leaf_bounds (b : MarkedBand D) (n : ℕ) (w : Fin n → Bool) :
    (b.leaf n w).hi ≤ b.hi ∧ (b.leaf n w).marks = b.marks := by
  induction n generalizing b with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h,m⟩ := ih (b.half (w 0)) (Fin.tail w)
    have hh : (b.half (w 0)).hi ≤ b.hi := by cases w 0; exact midpoint_le _; exact le_rfl
    exact ⟨h.trans hh,m.trans (by cases w 0 <;> rfl)⟩

theorem leaf_partition (b : MarkedBand D) (h : ℝ → ℝ) (mh : Monotone h) (n : ℕ) :
    (⋃ w : Fin n → Bool, (b.leaf n w).region h) = b.region h ∧
      Pairwise (fun u v : Fin n → Bool => Disjoint ((b.leaf n u).region h) ((b.leaf n v).region h)) := by
  induction n generalizing b with
  | zero =>
    exact ⟨by ext x; simp [leaf],fun i j ne => (ne (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    have cover (k : Bool) := (ih (b.half k)).1
    have incl (w : Fin (n+1) → Bool) : (b.leaf (n+1) w).region h ⊆ (b.half (w 0)).region h := by
      rw [← cover]
      exact subset_iUnion (fun v => ((b.half (w 0)).leaf n v).region h) (Fin.tail w)
    obtain ⟨split,sep⟩ := b.half_partition h mh
    constructor
    · ext x
      constructor
      · intro hx
        obtain ⟨w,hw⟩ := mem_iUnion.mp hx
        rw [← split]
        have hit := incl w hw
        cases eq : w 0 <;> simp only [eq] at hit
        · exact Or.inl hit
        · exact Or.inr hit
      · intro hx
        have pick (k : Bool) (hit : x ∈ (b.half k).region h) :
            x ∈ ⋃ w : Fin (n+1) → Bool, (b.leaf (n+1) w).region h := by
          rw [← cover] at hit
          obtain ⟨w,hw⟩ := mem_iUnion.mp hit
          exact mem_iUnion.mpr ⟨Fin.cons k w,by simpa [leaf,Fin.tail_cons] using hw⟩
        rw [← split] at hx
        exact hx.elim (pick false) (pick true)
    · intro u v ne
      by_cases eq : u 0 = v 0
      · have diff : Fin.tail u ≠ Fin.tail v := fun same => ne (by
          rw [← Fin.cons_self_tail u,← Fin.cons_self_tail v,eq,same])
        simp only [leaf,eq]
        exact (ih (b.half (v 0))).2 diff
      · apply Disjoint.mono (incl u) (incl v)
        cases hu : u 0 <;> cases hv : v 0 <;> simp [hu,hv] at eq
        · exact sep
        · exact sep.symm

end
end ExtremalQR.PointProcess.MarkedBand
