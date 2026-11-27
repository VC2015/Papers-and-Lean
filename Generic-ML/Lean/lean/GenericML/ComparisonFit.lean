import GenericML.ComparisonFitPath

/-! Corollary J.1. All probability bounds are outer bounds on the full joint
law of the design, split and data. The block count can be random and the two
fits can depend arbitrarily on each other. -/
open Filter MeasureTheory Set
open scoped Topology
namespace GenericML.ComparisonFit
noncomputable section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]

/-- A high-probability event with a specified bound on its failure probability. -/
def High (H : ∀ n, Ω n → Prop) (p : ℝ) : Prop :=
  ∀ᶠ n in atTop, (P n).real {ω | ¬ H n ω} ≤ p

private theorem highMono {H G : ∀ n, Ω n → Prop} {p : ℝ} (h : High P H p)
    (hg : ∀ n ω, H n ω → G n ω) : High P G p := by
  apply h.mono
  intro n hn
  have inc : {ω | ¬G n ω} ⊆ {ω | ¬H n ω} := fun ω hh hH => hh (hg n ω hH)
  exact (measureReal_mono (μ:=P n) inc).trans hn

private theorem highAnd {H G : ∀ n, Ω n → Prop} {p q : ℝ} (h : High P H p)
    (k : High P G q) : High P (fun n ω => H n ω ∧ G n ω) (p+q) := by
  apply ((show _ from h).and (show _ from k)).mono
  intro n hn
  have inc : {ω | ¬ (H n ω ∧ G n ω)} ⊆ {ω | ¬ H n ω} ∪ {ω | ¬ G n ω} := by
    intro ω hh; by_cases hk : H n ω
    · exact Or.inr fun hz => hh ⟨hk,hz⟩
    · exact Or.inl hk
  exact ((measureReal_mono (μ:=P n) inc).trans (measureReal_union_le _ _)).trans (add_le_add hn.1 hn.2)

/-- A threshold-indexed family of events growing with its upper bound. -/
structure Envelope (Ω : ℕ → Type*) where
  event : ℝ → ∀ n, Ω n → Prop
  mono : ∀ {B C}, 1 ≤ B → B ≤ C → ∀ n ω, event B n ω → event C n ω

/-- Boundedness in probability. A single envelope can control all village
Gram norms in a row, even when there are a random number of villages. -/
def Tight (e : Envelope Ω) : Prop :=
  ∀ p > 0, ∃ B, 1 ≤ B ∧ High P (e.event B) p

namespace Envelope
def upper (x : ∀ n, Ω n → ℝ) : Envelope Ω :=
  ⟨fun B n ω => x n ω ≤ B, fun _ h _ _ hx => hx.trans h⟩

def away (x : ∀ n, Ω n → ℝ) : Envelope Ω :=
  ⟨fun B n ω => 1/B ≤ x n ω, fun hp h _ _ hx =>
    (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hp) h).trans hx⟩

def block {g : ∀ n, Ω n → ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ∀ n (ω : Ω n), Fit E (g n ω)) : Envelope Ω :=
  ⟨fun B n ω => ∀ i, ‖(X n ω).K i‖ ≤ B, fun _ h _ _ hh i => (hh i).trans h⟩

def both (e f : Envelope Ω) : Envelope Ω :=
  ⟨fun B n ω => e.event B n ω ∧ f.event B n ω,
    fun hB h n ω pair => ⟨e.mono hB h n ω pair.1,f.mono hB h n ω pair.2⟩⟩
end Envelope

private theorem tightBoth {e f : Envelope Ω} (h : Tight P e) (k : Tight P f) : Tight P (e.both f) := by
  intro p hp
  obtain ⟨b,hb,he⟩ := h (p/2) (by linarith)
  obtain ⟨c,hc,hf⟩ := k (p/2) (by linarith)
  refine ⟨max b c,hb.trans (le_max_left _ _),?_⟩
  have u := highAnd P (highMono P he (e.mono hb (le_max_left b c)))
    (highMono P hf (f.mono hc (le_max_right b c)))
  simpa only [show p/2+p/2=p from by ring] using u

def Vanishes (x : ∀ n, Ω n → ℝ) : Prop :=
  ∀ t > 0, ∀ p > 0, High P (fun n ω => x n ω ≤ t) p

/-- The row count tends to infinity in probability. -/
def Growing (g : ∀ n, Ω n → ℕ) : Prop :=
  ∀ k : ℕ, ∀ p > 0, High P (fun n ω => k ≤ g n ω) p

private theorem smallInverseRoot {g : ∀ n, Ω n → ℕ} (grow : Growing P g)
    {t p : ℝ} (ht : 0<t) (hp : 0<p) :
    High P (fun n ω => 0 < root (g n ω) ∧ (root (g n ω))⁻¹ ≤ t) p := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((1/t)^2+1)
  apply highMono P (grow K p hp)
  intro n ω hk
  have hb : (1/t)^2+1 < ((g n ω : ℕ):ℝ) := hK.trans_le (by exact_mod_cast hk)
  have gp : 0 < ((g n ω:ℕ):ℝ) := by nlinarith [sq_nonneg (1/t)]
  have rpos : 0 < root (g n ω) := Real.sqrt_pos.mpr gp
  refine ⟨rpos,?_⟩
  rw [←one_div, div_le_iff₀ rpos]
  have hdiff : 1/t ≤ root (g n ω) := by
    unfold root; nlinarith [Real.sq_sqrt gp.le,Real.sqrt_nonneg ((g n ω:ℕ):ℝ),show 0 ≤ 1/t by positivity]
  linarith [((div_le_iff₀ ht).mp hdiff)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Corollary J.1 under the observed Gram and score conditions. Its comparison
normal approximation holds at all cutoffs. The scale in each statistic is the
square root of its own fitted village sandwich along the specified contrast. -/
theorem comparisonFitR1 (a : E →L[ℝ] ℝ) (g : ∀ n, Ω n → ℕ)
    (X H : ∀ n (ω : Ω n), Fit E (g n ω)) (grow : Growing P g)
    (reference : ∀ η > 0, ∀ᶠ n in atTop, ∀ z,
      |(P n).real {ω | (H n ω).stat a < z} - GenericML.Normal.cdf z| ≤ η)
    (scaleLower : Tight P (Envelope.away (fun n ω => (H n ω).scale a)))
    (bi : Tight P (Envelope.upper (fun n ω => ‖(X n ω).inv‖)))
    (bj : Tight P (Envelope.upper (fun n ω => ‖(H n ω).inv‖)))
    (score : Tight P (Envelope.upper (fun n ω => ‖(H n ω).score‖)))
    (energy : Tight P (Envelope.upper (fun n ω => (∑ i, ‖(H n ω).u i‖^2)/(g n ω:ℝ))))
    (blockX : Tight P (Envelope.block X)) (blockH : Tight P (Envelope.block H))
    (gram : Vanishes P (fun n ω => ‖(X n ω).gram-(H n ω).gram‖))
    (sum : Vanishes P (fun n ω => ‖(X n ω).score-(H n ω).score‖))
    (ms : Vanishes P (fun n ω => (∑ i, ‖(X n ω).u i-(H n ω).u i‖^2)/(g n ω:ℝ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, |(P n).real {ω | (X n ω).stat a < z}-GenericML.Normal.cdf z| ≤ ε := by
  apply BlockComparisons.transferR1 P _ (fun n ω => (H n ω).stat a) reference
  intro δ hd η he
  have bounds := tightBoth P scaleLower (tightBoth P bi (tightBoth P bj (tightBoth P score
    (tightBoth P energy (tightBoth P blockX blockH)))))
  obtain ⟨B,hB,good⟩ := bounds (η/5) (by linarith)
  obtain ⟨t,ht,stable⟩ := uniformStudentizedComparison a hB hd
  have small := highAnd P (smallInverseRoot P grow ht (show 0 < η/5 by linarith))
    (highAnd P (gram t ht (η/5) (by linarith))
      (highAnd P (sum t ht (η/5) (by linarith)) (ms (t^2) (by positivity) (η/5) (by linarith))))
  have both := highAnd P good small
  have clos := highMono P both (G:= fun n ω => |(X n ω).stat a-(H n ω).stat a| ≤ δ) (by
    intro n ω hw
    rcases hw with ⟨⟨lo,ix,ih,rs,re,kx,kh⟩,⟨gp,gi⟩,gd,sd,md⟩
    apply stable (X n ω) (H n ω) gp gi lo ix ih rs _ kx kh gd sd
    · rw [rms_formula]
      exact Real.sqrt_le_iff.mpr ⟨ht.le,md⟩
    · rw [rms_formula]
      exact Real.sqrt_le_iff.mpr ⟨by linarith,(show _ ≤ B from re).trans (by nlinarith)⟩)
  have wt : η/5+(η/5+(η/5+(η/5+η/5)))=η := by ring
  simpa only [High,not_le,wt] using clos

end
end GenericML.ComparisonFit
