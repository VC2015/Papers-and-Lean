import CellClassification
import GaussianCells

/-! # Observable cases in Appendix A.2 for the Gaussian model

`Score` represents the extended outcome-score line, with its two infinite
endpoints named separately. `moment` at a finite score is the probability of
a lower orthant under an explicit pair of independent standard normal draws.
The two saturation conventions are the probabilities of the empty or full
outcome event at the infinite scores. -/
open Set
open DRSelection.Gaussian
noncomputable section
namespace DRSelection.Classification

inductive Score where
  | bottom
  | finite (value : ℝ)
  | top

/-- Outcome probability at the specified score. -/
def margin : Score → ℝ
  | .bottom => 0
  | .finite m => Phi m
  | .top => 1

/-- Joint probability at outcome score `s` and selection cutoff `c`. -/
def moment : Score → ℝ → ℝ → ℝ
  | .bottom, _, _ => 0
  | .finite m, c, r => curve m c r
  | .top, c, _ => Phi c

/-- The outcome margin uniquely specifies its extended normal score. -/
theorem margin_injective : Function.Injective margin := by
  intro s t heq
  cases s <;> cases t <;> simp only [margin] at heq
  all_goals first
    | rfl
    | exact congrArg Score.finite (phi_strictMono.injective heq)
    | exfalso; first
      | exact (phi_strict_bounds _).1.ne heq
      | exact (phi_strict_bounds _).1.ne' heq
      | exact (phi_strict_bounds _).2.ne heq
      | exact (phi_strict_bounds _).2.ne' heq
      | norm_num at heq

theorem gaussian_shape (s : Score) {r c d : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hcd : c < d) :
    Shape (margin s) r (Phi c) (Phi d) (moment s c r) (moment s d r) := by
  cases s with
  | top => exact .one rfl rfl rfl
  | bottom => exact .zero rfl rfl rfl
  | finite m =>
    change Shape (Phi m) r (Phi c) (Phi d) (curve m c r) (curve m d r)
    obtain ⟨lo,hi⟩ := phi_strict_bounds m
    rcases eq_or_lt_of_le hr.1 with h | left
    · subst r
      exact .lower lo hi rfl (by rw [curve_neg_one, max_comm])
        (by rw [curve_neg_one, max_comm])
    rcases eq_or_lt_of_le hr.2 with h | right
    · subst r
      exact .upper lo hi rfl (curve_one _ _) (curve_one _ _)
    obtain ⟨a,b,e,f⟩ := strict_cells (m := m) (abs_lt.mpr ⟨left,right⟩) hcd
    exact .regular lo hi left right a b e f

/-- All seven observable patterns, in particular both degenerate outcome
margins and the equality cases for the two singular correlations. -/
theorem gaussian_patterns (s : Score) {r c d : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hcd : c < d) :
    Patterns (margin s) r (Phi c) (Phi d) (moment s c r) (moment s d r) :=
  patterns_of_shape (phi_strict_bounds c).1 (phi_strictMono hcd) (phi_strict_bounds d).2
    (gaussian_shape s hr hcd)

/-- The remaining (interior) observable pattern admits exactly one model
parameter pair for model-generated data. -/
theorem unique_interior_observable (s : Score) {r c d : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (hcd : c < d)
    (hcell : 0 < moment s c r ∧ moment s c r < Phi c ∧ moment s c r < moment s d r ∧
      moment s d r - moment s c r < Phi d - Phi c) :
    ∃! sr : Score × ℝ, sr.2 ∈ Icc (-1 : ℝ) 1 ∧
      moment sr.1 c sr.2 = moment s c r ∧ moment sr.1 d sr.2 = moment s d r := by
  refine ⟨(s,r),⟨hr,rfl,rfl⟩,?_⟩
  rintro ⟨t,R⟩ ⟨hR, hc, hd⟩
  change moment t c R = moment s c r at hc
  change moment t d R = moment s d r at hd
  have regular {S : Score} {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
      (h₀ : moment S c z = moment s c r) (h₁ : moment S d z = moment s d r) :
      0 < margin S ∧ margin S < 1 ∧ -1 < z ∧ z < 1 := by
    apply (gaussian_patterns S hz hcd).2.2.2.2.2.2.mp
    rwa [h₀,h₁]
  obtain ⟨ls,us,lr,ur⟩ := regular hr rfl rfl
  obtain ⟨lt',ut,lR,uR⟩ := regular hR hc hd
  cases s with
  | bottom => exact False.elim ((lt_irrefl 0) ls)
  | top => exact False.elim ((lt_irrefl 1) us)
  | finite m =>
    cases t with
    | bottom => exact False.elim ((lt_irrefl 0) lt')
    | top => exact False.elim ((lt_irrefl 1) ut)
    | finite M =>
      have hrr := abs_lt.mpr ⟨lr,ur⟩
      have hRR := abs_lt.mpr ⟨lR,uR⟩
      simp only [moment, curve_eq_phi2 _ _ _ hrr, curve_eq_phi2 _ _ _ hRR] at hc hd
      obtain ⟨hm,he⟩ := identify hRR hrr hcd hc hd
      change R = r at he
      simp [hm,he]

end DRSelection.Classification
