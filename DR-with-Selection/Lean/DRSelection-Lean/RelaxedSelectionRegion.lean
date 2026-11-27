import ObservedClassification

/-! Identification from one thresholded outcome. The selection probability and
selected lower-outcome probability in instrument cell `z` are `p z` and `q z`.
A completed four-cell probability table also specifies the outcome when the
individual is not selected. The outcome exclusion requires the lower-outcome
margin to agree across the two instrument cells. -/
open Set
open DRSelection.Gaussian DRSelection.Classification DRSelection.Observed
noncomputable section
namespace DRSelection.Relaxed

noncomputable def cellSet (p q : ℝ) : Set (Score × ℝ) :=
  {x | x.2 ∈ Icc (-1 : ℝ) 1 ∧ moment x.1 (normalScore p) x.2 = q}

/-- The two correlations are indexed by the observed binary instrument. -/
noncomputable abbrev Parameter := Score × (Bool → ℝ)

noncomputable def equationRegion (p q : Bool → ℝ) : Set Parameter :=
  {x | ∀ z, (x.1, x.2 z) ∈ cellSet (p z) (q z)}

/-- Conditional masses for the four possibilities for the threshold indicator
and selection; `true` means below the outcome threshold, or selected. -/
structure Table where
  mass : Bool → Bool → ℝ
  nonneg : ∀ i j, 0 ≤ mass i j
  total : mass true true + mass true false + mass false true + mass false false = 1

noncomputable def Table.lower (t : Table) := t.mass true true + t.mass true false

noncomputable def Table.selected (t : Table) := t.mass true true + t.mass false true

noncomputable def Table.joint (t : Table) := t.mass true true

/-- A point is attainable if two actual finite conditional probability tables
match the observables, have the common outcome margin, and realize its LGR. -/
noncomputable def attainable (p q : Bool → ℝ) (restriction : (Bool → ℝ) → Prop) : Set Parameter :=
  {x | restriction x.2 ∧ ∃ t : Bool → Table, ∀ z,
    (t z).lower = margin x.1 ∧ (t z).selected = p z ∧ (t z).joint = q z ∧
    x.2 z ∈ Icc (-1 : ℝ) 1 ∧ moment x.1 (normalScore (t z).selected) (x.2 z) = (t z).joint}

theorem margin_bounds (s : Score) : margin s ∈ Icc (0 : ℝ) 1 := by
  cases s with
  | bottom => exact ⟨le_rfl, zero_le_one⟩
  | top => exact ⟨zero_le_one, le_rfl⟩
  | finite m => exact ⟨(phi_strict_bounds m).1.le,(phi_strict_bounds m).2.le⟩

theorem margin_surjective {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ∃ s, margin s = u := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · exact ⟨.bottom,h⟩
  rcases eq_or_lt_of_le hu.2 with k | k
  · exact ⟨.top,k.symm⟩
  exact ⟨.finite (normalScore u),normalScore_spec ⟨h,k⟩⟩

theorem moment_bounds (s : Score) (c : ℝ) {r : ℝ} (hr : r ∈ Icc (-1:ℝ) 1) :
    max 0 (margin s + Phi c - 1) ≤ moment s c r ∧ moment s c r ≤ min (margin s) (Phi c) := by
  obtain ⟨lo,hi⟩ := phi_strict_bounds c
  cases s with
  | bottom => simp [moment,margin,max_eq_left (show Phi c-1 ≤ 0 by linarith),lo.le]
  | top => simp [moment,margin,hi.le,lo.le,show 1 + Phi c - 1 = Phi c by ring]
  | finite m =>
    change max 0 (Phi m + Phi c - 1) ≤ curve m c r ∧ curve m c r ≤ min (Phi m) (Phi c)
    rw [←curve_neg_one,←curve_one]
    exact ⟨(curve_strictMonoOn m c).monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1,
      (curve_strictMonoOn m c).monotoneOn hr ⟨by norm_num,le_rfl⟩ hr.2⟩

/-- Fréchet bounds are necessary and sufficient for each extended outcome
score, even when the margins force the observed cell probability. -/
theorem cell_feasible_iff (s : Score) {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    (∃ r, (s,r) ∈ cellSet p q) ↔
       max 0 (margin s+p-1) ≤ q ∧ q ≤ min (margin s) p := by
  constructor
  · rintro ⟨r,hr,eq⟩
    have h := moment_bounds s (normalScore p) hr
    rwa [normalScore_spec hp,eq] at h
  · intro h
    cases s with
    | bottom =>
      change max 0 (0+p-1) ≤ q ∧ q ≤ min 0 p at h
      have eq : q = 0 := le_antisymm (h.2.trans (min_le_left _ _)) ((le_max_left _ _).trans h.1)
      exact ⟨0,⟨by norm_num,by norm_num⟩,eq.symm⟩
    | top =>
      change max 0 (1+p-1) ≤ q ∧ q ≤ min 1 p at h
      have eq : p = q := le_antisymm (by linarith [(le_max_right _ _).trans h.1]) (h.2.trans (min_le_right _ _))
      exact ⟨0,⟨by norm_num,by norm_num⟩,(normalScore_spec hp).trans eq⟩
    | finite m =>
      have e := (existsUnique_correlation m (normalScore p) q
        (by simpa [margin,normalScore_spec hp] using h.1) (by simpa [margin,normalScore_spec hp] using h.2)).exists
      exact e

theorem cell_nonempty {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Icc 0 p) :
    (cellSet p q).Nonempty := by
  obtain ⟨s,he⟩ := margin_surjective (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans hp.2.le⟩)
  obtain ⟨r,hr⟩ := (cell_feasible_iff s hp).mpr (by
    rw [he]
    exact ⟨max_le hq.1 (by linarith [hp.2]),le_min le_rfl hq.2⟩)
  exact ⟨(s,r),hr⟩

/-- The four masses are uniquely determined by the two margins and the joint
cell. The bounds are precisely the nonnegativity of the four entries. -/
noncomputable def complete (u p q : ℝ) (h : max 0 (u+p-1) ≤ q ∧ q ≤ min u p) : Table where
  mass
    | true, true => q
    | true, false => u-q
    | false, true => p-q
    | false, false => 1-u-p+q
  nonneg := by
    intro i j
    cases i <;> cases j <;> dsimp
    · linarith [(le_max_right _ _).trans h.1]
    · exact sub_nonneg.mpr (h.2.trans (min_le_right _ _))
    · exact sub_nonneg.mpr (h.2.trans (min_le_left _ _))
    · exact (le_max_left _ _).trans h.1
  total := by ring

theorem attainable_eq (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1)
    (restriction : (Bool → ℝ) → Prop) :
    attainable p q restriction = equationRegion p q ∩ {x | restriction x.2} := by
  ext x
  constructor
  · rintro ⟨hr,tab,fit⟩
    refine ⟨fun z => ?_,hr⟩
    obtain ⟨_,sel,j,rz,c⟩ := fit z
    exact ⟨rz,by rwa [sel,j] at c⟩
  · rintro ⟨eqs,hr⟩
    have h z := (cell_feasible_iff x.1 (hp z) (q:=q z)).mp ⟨x.2 z,eqs z⟩
    refine ⟨hr,fun z => complete _ _ _ (h z),fun z => ?_⟩
    have sel : (complete _ _ _ (h z)).selected = p z := by simp [Table.selected,complete]
    refine ⟨by simp [Table.lower,complete],sel,rfl,(eqs z).1,?_⟩
    rw [sel]
    exact (eqs z).2

noncomputable def band (b : ℝ) (r : Bool → ℝ) := |r false - r true| ≤ b
noncomputable def positive (r : Bool → ℝ) := 0 ≤ min (r false) (r true)

/-- Theorem A.1 for the two instrument-specific threshold tables. -/
theorem identified_regions (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    attainable p q (fun _ => True) = equationRegion p q ∧
    attainable p q (band b) = equationRegion p q ∩ {x | band b x.2} ∧
    attainable p q positive = equationRegion p q ∩ {x | positive x.2} := by
  exact ⟨by simpa using attainable_eq p q hp (fun _ => True),
    attainable_eq p q hp (band b),attainable_eq p q hp positive⟩

theorem identified_score_region (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1)
    (restriction : (Bool → ℝ) → Prop) :
    {s | ∃ r, (s,r) ∈ attainable p q restriction}
      = Prod.fst '' (equationRegion p q ∩ {x | restriction x.2}) := by
  rw [←attainable_eq p q hp restriction]
  ext s
  exact ⟨fun ⟨r,h⟩ => ⟨(s,r),h,rfl⟩,fun ⟨x,h,he⟩ => he ▸ ⟨x.2,h⟩⟩

/-- On the outcome-probability scale the sharp bounds are the intersection of
the two missing-outcome intervals, one from each instrument cell. -/
theorem balke_pearl_projection (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1)
    (hq : ∀ z, q z ∈ Icc 0 (p z)) :
    (fun x : Parameter => margin x.1) '' equationRegion p q =
      Icc (max (q false) (q true)) (min (q false + 1 - p false) (q true + 1 - p true)) := by
  ext u
  constructor
  · rintro ⟨⟨s,r⟩,hx,rfl⟩
    have h z := (cell_feasible_iff s (hp z) (q:=q z)).mp ⟨r z,hx z⟩
    have bounds z : q z ≤ margin s ∧ margin s ≤ q z + 1 - p z := by
      exact ⟨(h z).2.trans (min_le_left _ _),by linarith [(le_max_right _ _).trans (h z).1]⟩
    exact ⟨max_le (bounds false).1 (bounds true).1,le_min (bounds false).2 (bounds true).2⟩
  · intro hu
    obtain ⟨hlo,hhi⟩ := hu
    have b z : q z ≤ u ∧ u ≤ q z + 1 - p z := by
      cases z
      · exact ⟨(le_max_left _ _).trans hlo,hhi.trans (min_le_left _ _)⟩
      · exact ⟨(le_max_right _ _).trans hlo,hhi.trans (min_le_right _ _)⟩
    obtain ⟨s,ms⟩ := margin_surjective (u:=u)
      ⟨(hq false).1.trans (b false).1,by linarith [(b false).2,(hq false).2]⟩
    have ex z : ∃ r, (s,r) ∈ cellSet (p z) (q z) := by
      apply (cell_feasible_iff s (hp z)).mpr
      rw [ms]
      exact ⟨max_le (hq z).1 (by linarith [(b z).2]),le_min (b z).1 (hq z).2⟩
    choose r hr using ex
    exact ⟨(s,r),hr,ms⟩

/-- Intersecting all positive relaxations returns exactly the common-correlation
solutions, including at degenerate outcome margins. -/
theorem intersect_relaxations (p q : Bool → ℝ) :
    (⋂ b : {b : ℝ // 0 < b ∧ b ≤ 2}, equationRegion p q ∩ {x | band b.1 x.2}) =
      equationRegion p q ∩ {x | x.2 false = x.2 true} := by
  ext x
  simp only [mem_iInter,mem_inter_iff,mem_setOf_eq]
  constructor
  · intro h
    refine ⟨(h ⟨1,by norm_num⟩).1,sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
    apply le_antisymm _ (abs_nonneg _)
    by_contra! pos
    let b := min 1 (|x.2 false-x.2 true|/2)
    have hb : 0 < b ∧ b ≤ 2 := ⟨lt_min (by norm_num) (half_pos pos),(min_le_left _ _).trans (by norm_num)⟩
    have hh := (h ⟨b,hb⟩).2
    change |x.2 false-x.2 true| ≤ b at hh
    linarith [hh.trans (min_le_right _ _)]
  · rintro ⟨he,hu⟩ b
    exact ⟨he,by simpa [band,hu] using b.property.1.le⟩

end DRSelection.Relaxed
