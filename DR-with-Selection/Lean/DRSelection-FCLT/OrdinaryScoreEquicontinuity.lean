import JointSignedScore
import ScoreSeparability
import ScoreVarianceRadius

/-! Ordinary empirical stochastic equicontinuity jointly in all smooth score
parameters and the outcome threshold, including the uncountable index set. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Empirical DRSelection.FCLT.Brackets
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining

private theorem expand_nearby {d : ℕ} {t s : ScoreIndex d} {h r : ℝ}
    (hr : h ≤ r) (hN : nearby h t s) : nearby r t s :=
  ⟨hN.1,hN.2.1,hN.2.2.1.trans hr,fun j => (hN.2.2.2 j).trans hr⟩

/-- For any positive increment tolerance and failure probability, one
deterministic radius controls all parameter and threshold pairs in the score
box for all sufficiently large samples. The raw score differences are centered
by their actual population means. The event on the full index set is evaluated
by outer probability. -/
theorem ordinary_score_equicontinuity {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (d : ℕ)
    (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (hmeas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let c := (Real.sqrt (n:ℝ))⁻¹
      μ.real {ω | ∃ t s : ScoreIndex d, nearby h t s ∧ ε ≤
        |signedSum c (1 : Fin n → ℝ) (scoreDifference a b D Y t s) (fun i => X i.val ω) -
          c * n * (∫ y, scoreDifference a b D Y t s y ∂P)|} < α := by
  let q (p : ScoreGrid d × ScoreGrid d) := gridScoreIndex p.1
  let r (p : ScoreGrid d × ScoreGrid d) := gridScoreIndex p.2
  obtain ⟨hS,hSpos,hsign⟩ := joint_rademacher_score_modulus μ P X hX hi hlaw d a b D Y hD hY
    (fun x => (hmeas x).1) (fun x => (hmeas x).2) L B M hL hB hM lip bound stripBound q r
    (show 0 < (ε/2)/4 by positivity) (show 0 < α/4 by positivity)
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨hV,hVpos,hvar⟩ := score_variance_radius P d a b D Y hD hY L B M hL hB hM lip bound stripBound hmeas he
  let h := min hV hS
  have hp : 0 < h := lt_min hVpos hSpos
  refine ⟨h/2,half_pos hp,?_⟩
  let f (p : LocalGridPairs d h) := scoreDifference a b D Y (q p.val) (r p.val)
  have v (p : LocalGridPairs d h) :
      Measurable (f p) ∧ MemLp (f p) 2 P ∧ variance (f p) P ≤ (ε/2)^2/8 :=
    hvar _ _ (expand_nearby (min_le_left _ _) p.prop)
  filter_upwards [hsign,eventually_gt_atTop (0:ℕ)] with n hs hn
  let c := (Real.sqrt (n:ℝ))⁻¹
  let R := Measure.pi (fun _ : Fin n => DRSelection.Inference.signLaw)
  let U (t s : ScoreIndex d) (ω : O) :=
    signedSum c (1 : Fin n → ℝ) (scoreDifference a b D Y t s) (fun i => X i.val ω) -
      c * n * (∫ y, scoreDifference a b D Y t s y ∂P)
  have small := sample_symmetrization μ P X hX hi hlaw f (fun p => (v p).1)
    (fun p => (v p).2.1) he (fun p => (v p).2.2) hn
  have hinc : {ω | ∃ t s, nearby (h/2) t s ∧ ε ≤ |U t s ω|} ⊆
      {ω | ∃ p : LocalGridPairs d h, ε/2 ≤ |U (q p.val) (r p.val) ω|} := by
    intro ω hω
    have incl := localized_score_subset a b D Y P hB lip bound hD hY hmeas
      c (c*n) (1 : Fin n → ℝ) (half_lt_self hp) (half_lt_self hε)
    obtain ⟨p,hh⟩ := incl (show (fun i : Fin n => X i.val ω) ∈ _ from hω)
    exact ⟨p,hh.le⟩
  have hsigninc :
      {z : (Fin n → ℝ) × O | ∃ p : LocalGridPairs d h, ε/2/4 <
        |signedSum c z.1 (f p) (fun i => X i.val z.2)|} ⊆
      {z : (Fin n → ℝ) × O | ∃ p : ScoreGrid d × ScoreGrid d, nearby hS (q p) (r p) ∧ ε/2/4 <
        |signedSum c z.1 (f := fun y => scoreAt a b D Y (q p) y - scoreAt a b D Y (r p) y)
          (fun i => X i.val z.2)|} := by
    rintro z ⟨p,hy⟩
    exact ⟨p.val,expand_nearby (min_le_right _ _) p.prop,hy⟩
  have e := (measureReal_mono (μ := μ) hinc).trans small
  have qsmall := (measureReal_mono (μ := R.prod μ) hsigninc).trans_lt hs
  change μ.real {ω | ∃ t s, nearby (h/2) t s ∧ ε ≤ |U t s ω|} < α
  exact e.trans_lt (by linarith)

end DRSelection.FCLT.Chaining
