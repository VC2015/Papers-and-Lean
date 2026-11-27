import FullIdentification
open Set DRSelection.Gaussian
noncomputable section
namespace DRSelection.Classification

/-- The six boundary patterns from the appendix, in terms of the joint
selected-outcome probabilities rather than one minus the unselected mass. -/
def IsBoundary (p₀ p₁ q₀ q₁ : ℝ) : Prop :=
  (q₀ = p₀ ∧ q₁ = p₁) ∨ (q₀ = 0 ∧ q₁ = 0) ∨ (q₁ = q₀ ∧ 0 < q₀) ∨
  (q₁ < p₁ ∧ q₀ = p₀) ∨ (0 < q₁ ∧ q₀ = 0) ∨ (q₁ - q₀ = p₁ - p₀ ∧ q₁ < p₁)

private theorem cells_weak {u r p₀ p₁ q₀ q₁ : ℝ} (h₀ : 0 < p₀) (ho : p₀ < p₁)
    (hs : Shape u r p₀ p₁ q₀ q₁) :
    0 ≤ q₀ ∧ q₀ ≤ p₀ ∧ q₀ ≤ q₁ ∧ q₁-q₀ ≤ p₁-p₀ := by
  cases hs with
  | zero h a b => (repeat' apply And.intro) <;> linarith
  | one h a b => (repeat' apply And.intro) <;> linarith
  | upper lo hi corr a b =>
    simp only [min_def] at a b
    split at a <;> split at b <;> (repeat' apply And.intro) <;> linarith
  | lower lo hi corr a b =>
    simp only [max_def] at a b
    split at a <;> split at b <;> (repeat' apply And.intro) <;> linarith
  | regular lo hi left right a b e f => (repeat' apply And.intro) <;> linarith

/-- For every admissible parameter pair, exclusion of all the appendix's
six boundary patterns is equivalent to the four strict cell inequalities. -/
theorem no_boundary_iff_regular (s : Score) {r c d : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (cuts : c < d) :
    let p₀ := Phi c
    let p₁ := Phi d
    let q₀ := moment s c r
    let q₁ := moment s d r
    ¬IsBoundary p₀ p₁ q₀ q₁ ↔ 0 < q₀ ∧ q₀ < p₀ ∧ q₀ < q₁ ∧ q₁-q₀ < p₁-p₀ := by
  let p₀ := Phi c
  let p₁ := Phi d
  let q₀ := moment s c r
  let q₁ := moment s d r
  change ¬IsBoundary p₀ p₁ q₀ q₁ ↔ _
  have h₀ : 0 < p₀ := (phi_strict_bounds c).1
  have ho : p₀ < p₁ := phi_strictMono cuts
  obtain ⟨lo,hi,mono,inc⟩ := cells_weak h₀ ho (gaussian_shape s hr cuts)
  change 0 ≤ q₀ at lo
  change q₀ ≤ p₀ at hi
  change q₀ ≤ q₁ at mono
  change q₁-q₀ ≤ p₁-p₀ at inc
  have hi₁ : q₁ ≤ p₁ := by linarith
  constructor
  · intro hnone
    by_cases a : q₀ = 0
    · exfalso; apply hnone
      by_cases b : q₁ = 0
      · exact Or.inr (Or.inl ⟨a,b⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne (lo.trans mono) (Ne.symm b), a⟩))))
    have a₀ : 0 < q₀ := lt_of_le_of_ne lo (Ne.symm a)
    by_cases b : q₀ = p₀
    · exfalso; apply hnone
      by_cases e : q₁ = p₁
      · exact Or.inl ⟨b,e⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne hi₁ e,b⟩)))
    have b₀ := lt_of_le_of_ne hi b
    by_cases e : q₁ = q₀
    · exact False.elim (hnone (Or.inr (Or.inr (Or.inl ⟨e,a₀⟩))))
    have last : q₁-q₀ ≠ p₁-p₀ := by
      intro h; apply hnone
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,by linarith⟩))))
    exact ⟨a₀,b₀,lt_of_le_of_ne mono (Ne.symm e),lt_of_le_of_ne inc last⟩
  · rintro ⟨a,b,e,f⟩ h
    change 0 < q₀ at a
    change q₀ < p₀ at b
    change q₀ < q₁ at e
    change q₁-q₀ < p₁-p₀ at f
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ <;> linarith


/-- In cases (3) through (6), the two cells determine both the score and
the correlation, including the two points where case descriptions overlap. -/
theorem unique_mixed_observable (s : Score) {r c d : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (cuts : c < d)
    (mixed :
      (moment s d r = moment s c r ∧ 0 < moment s c r) ∨
      (moment s d r < Phi d ∧ moment s c r = Phi c) ∨
      (0 < moment s d r ∧ moment s c r = 0) ∨
      (moment s d r-moment s c r = Phi d-Phi c ∧ moment s d r < Phi d)) :
    ∃! sr : Score × ℝ, sr.2 ∈ Icc (-1 : ℝ) 1 ∧
      moment sr.1 c sr.2 = moment s c r ∧ moment sr.1 d sr.2 = moment s d r := by
  refine ⟨(s,r),⟨hr,rfl,rfl⟩,?_⟩
  rintro ⟨t,R⟩ ⟨hR, hc, hd⟩
  change moment t c R = moment s c r at hc
  change moment t d R = moment s d r at hd
  have x := gaussian_patterns s hr cuts
  have y := gaussian_patterns t hR cuts
  rw [hc,hd] at y
  have same {a k : ℝ} (ht : R = k ∧ margin t = a) (hs : r = k ∧ margin s = a) :
      (t,R) = (s,r) :=
    Prod.ext (margin_injective (ht.2.trans hs.2.symm)) (ht.1.trans hs.1.symm)
  rcases mixed with h | h | h | h
  · exact same ((y.2.2.1.mp h).2.2) ((x.2.2.1.mp h).2.2)
  · exact same ((y.2.2.2.1.mp h).2.2) ((x.2.2.2.1.mp h).2.2)
  · exact same ((y.2.2.2.2.1.mp h).2.2) ((x.2.2.2.2.1.mp h).2.2)
  · exact same ((y.2.2.2.2.2.1.mp h).2.2) ((x.2.2.2.2.2.1.mp h).2.2)

/-- All admissible parameter pairs are distinguished by their observable
cells except when both selected subprobabilities vanish or both saturate. -/
theorem unique_outside_saturation (s : Score) {r c d : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (cuts : c < d)
    (not_full : ¬(moment s c r = Phi c ∧ moment s d r = Phi d))
    (not_empty : ¬(moment s c r = 0 ∧ moment s d r = 0)) :
    ∃! sr : Score × ℝ, sr.2 ∈ Icc (-1 : ℝ) 1 ∧
      moment sr.1 c sr.2 = moment s c r ∧ moment sr.1 d sr.2 = moment s d r := by
  by_cases bd : IsBoundary (Phi c) (Phi d) (moment s c r) (moment s d r)
  · rcases bd with h | h | h
    · exact (not_full h).elim
    · exact (not_empty h).elim
    · exact unique_mixed_observable s hr cuts h
  · exact unique_interior_observable s hr cuts ((no_boundary_iff_regular s hr cuts).mp bd)


/-- Exact criterion for point identification over the extended score line
and the closed correlation interval. The two saturated cell vectors admit,
among others, the two opposite correlations at the same infinite score. -/
theorem identified_iff (s : Score) {r c d : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (cuts : c < d) :
    (∃! sr : Score × ℝ, sr.2 ∈ Icc (-1 : ℝ) 1 ∧
      moment sr.1 c sr.2 = moment s c r ∧ moment sr.1 d sr.2 = moment s d r) ↔
    ¬(moment s c r = Phi c ∧ moment s d r = Phi d) ∧
    ¬(moment s c r = 0 ∧ moment s d r = 0) := by
  constructor
  · intro unique
    have diff (S : Score) (a : moment S c (-1) = moment s c r)
        (b : moment S d (-1) = moment s d r) (e : moment S c 1 = moment s c r)
        (f : moment S d 1 = moment s d r) : False := by
      have same : (S,(-1 : ℝ)) = (S,1) := unique.unique ⟨by constructor <;> norm_num,a,b⟩
        ⟨by constructor <;> norm_num,e,f⟩
      have := congrArg Prod.snd same
      norm_num at this
    constructor
    · rintro ⟨a,b⟩
      exact diff .top a.symm b.symm a.symm b.symm
    · rintro ⟨a,b⟩
      exact diff .bottom a.symm b.symm a.symm b.symm
  · rintro ⟨a,b⟩
    exact unique_outside_saturation s hr cuts a b

end DRSelection.Classification
