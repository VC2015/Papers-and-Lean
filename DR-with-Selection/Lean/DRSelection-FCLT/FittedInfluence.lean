import GridCovarianceConsistency
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal BigOperators
noncomputable section
namespace DRSelection.Inference.GridConsistency

variable {U E F S : Type*} [PseudoMetricSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- A finite collection of second-step contrasts. Each last operator is one
row of the inverse second-step Jacobian, possibly followed by a contrast. -/
abbrev GridFit (k : ℕ) (U E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Fin k → U) × (E →L[ℝ] E) × (Fin k → E →L[ℝ] F) × (Fin k → F →L[ℝ] ℝ)

noncomputable def fittedInfluence (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p : GridFit k U E F) (j : Fin k) (z : S) : ℝ :=
  -p.2.2.2 j (s₂ j (p.1 j) z - p.2.2.1 j (p.2.1 (s₁ j (p.1 j) z)))

private theorem apply_bound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (Kh K : A →L[ℝ] B) (sh s : A) (M b L d : ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hM : 0 ≤ M) (hn : ‖K‖ ≤ M) (hb : ‖s‖ ≤ b)
    (hK : ‖Kh-K‖ ≤ d) (hs : ‖sh-s‖ ≤ L*d) :
    ‖Kh sh - K s‖ ≤ ((M+1)*L+b)*d := by
  have hKh : ‖Kh‖ ≤ M+1 := by linarith [norm_sub_norm_le Kh K]
  have decomp : Kh sh - K s = Kh (sh-s) + (Kh-K) s := by simp
  rw [decomp]
  calc
    _ ≤ ‖Kh (sh-s)‖ + ‖(Kh-K) s‖ := norm_add_le _ _
    _ ≤ ‖Kh‖*‖sh-s‖ + ‖Kh-K‖*‖s‖ := add_le_add (Kh.le_opNorm _) ((Kh-K).le_opNorm _)
    _ ≤ (M+1)*(L*d) + d*b := add_le_add
      (mul_le_mul hKh hs (norm_nonneg _) (by linarith)) (mul_le_mul hK hb (norm_nonneg _) hd)
    _ = _ := by ring

/-- A local modulus for the actual expression −K₂(s₂−C K₁ s₁). The nuisance
index and all three operators may change at once. -/
noncomputable def fitModulus (M L : ℝ) := (M+1)*(L + ((M+1)*((M+1)*L+M)+M*M)) + (M+M*(M*M))

theorem influence_difference (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p q : GridFit k U E F) {M L : ℝ} (hM : 0 ≤ M) {j : Fin k} (z : S)
    (m₁ : ‖p.2.1‖ ≤ M) (mC : ‖p.2.2.1 j‖ ≤ M) (m₂ : ‖p.2.2.2 j‖ ≤ M)
    (b₁ : ‖s₁ j (p.1 j) z‖ ≤ M) (b₂ : ‖s₂ j (p.1 j) z‖ ≤ M)
    (l₁ : ‖s₁ j (q.1 j) z - s₁ j (p.1 j) z‖ ≤ L*dist q p)
    (l₂ : ‖s₂ j (q.1 j) z - s₂ j (p.1 j) z‖ ≤ L*dist q p)
    (hsmall : dist q p ≤ 1) :
    |fittedInfluence s₁ s₂ q j z - fittedInfluence s₁ s₂ p j z| ≤ fitModulus M L * dist q p := by
  let d := dist q p
  have hx : dist q.2 p.2 ≤ d := le_max_right _ _
  have hxx : dist q.2.2 p.2.2 ≤ d := (le_max_right _ _).trans hx
  have dK : ‖q.2.1 - p.2.1‖ ≤ d := by rw [← dist_eq_norm]; exact (le_max_left _ _).trans hx
  have dC : ‖q.2.2.1 j - p.2.2.1 j‖ ≤ d := by
    rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ j).trans ((le_max_left _ _).trans hxx)
  have dJ : ‖q.2.2.2 j - p.2.2.2 j‖ ≤ d := by
    rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ j).trans ((le_max_right _ _).trans hxx)
  let a := p.2.1 (s₁ j (p.1 j) z)
  let ah := q.2.1 (s₁ j (q.1 j) z)
  have ha : ‖a‖ ≤ M*M := (p.2.1.le_opNorm _).trans (mul_le_mul m₁ b₁ (norm_nonneg _) hM)
  have da : ‖ah-a‖ ≤ ((M+1)*L+M)*d := apply_bound _ _ _ _ _ _ _ _ dist_nonneg hsmall hM m₁ b₁ dK l₁
  have db := apply_bound (q.2.2.1 j) (p.2.2.1 j) ah a M (M*M) _ d dist_nonneg hsmall hM mC ha dC da
  let v := s₂ j (p.1 j) z - p.2.2.1 j a
  let vh := s₂ j (q.1 j) z - q.2.2.1 j ah
  have hv : ‖v‖ ≤ M + M*(M*M) := (norm_sub_le _ _).trans (add_le_add b₂
      (((p.2.2.1 j).le_opNorm _).trans (mul_le_mul mC ha (norm_nonneg _) hM)))
  have dv : ‖vh-v‖ ≤ (L + ((M+1)*((M+1)*L+M) + M*M))*d := by
    have he : vh-v = (s₂ j (q.1 j) z - s₂ j (p.1 j) z) - ((q.2.2.1 j) ah - (p.2.2.1 j) a) := by
      dsimp [vh,v]; abel
    rw [he,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add l₂ db)
  have hp := apply_bound (q.2.2.2 j) (p.2.2.2 j) vh v M _ _ d dist_nonneg hsmall hM m₂ hv dJ dv
  simpa only [fittedInfluence,neg_sub_neg,abs_sub_comm,← Real.norm_eq_abs,norm_sub_rev,fitModulus] using hp

/-- On the chosen finite grid the observed scores are bounded at the truth and
locally Lipschitz in the nuisance index, uniformly over observations. -/
structure GridScoreBounds (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p : GridFit k U E F) where
  M : ℝ
  L : ℝ
  nonnegM : 0 ≤ M
  nonnegL : 0 ≤ L
  K₁ : ‖p.2.1‖ ≤ M
  C : ∀ j, ‖p.2.2.1 j‖ ≤ M
  K₂ : ∀ j, ‖p.2.2.2 j‖ ≤ M
  score₁ : ∀ j z, ‖s₁ j (p.1 j) z‖ ≤ M
  score₂ : ∀ j z, ‖s₂ j (p.1 j) z‖ ≤ M
  lip₁ : ∀ j t z, dist t (p.1 j) ≤ 1 → ‖s₁ j t z - s₁ j (p.1 j) z‖ ≤ L*dist t (p.1 j)
  lip₂ : ∀ j t z, dist t (p.1 j) ≤ 1 → ‖s₂ j t z - s₂ j (p.1 j) z‖ ≤ L*dist t (p.1 j)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Consistency of the nuisance vector, the fitted inverse Hessians, and the
fitted cross Jacobian in their joint product metric gives empirical mean-square
consistency of the individual influences. The same data can determine all
fitted quantities. No independence across fitted observations is needed. -/
theorem influence_meanSq_consistent (μ : Measure Ω) (W : ℕ → Ω → S)
    (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p : GridFit k U E F) (bounds : GridScoreBounds s₁ s₂ p)
    (fit : ℕ → Ω → GridFit k U E F) (consistent : TendstoInMeasure μ fit atTop (fun _ => p)) :
    TendstoInMeasure μ (fun n ω => meanSqError
      (fun j (i : Fin n) => fittedInfluence s₁ s₂ (fit n ω) j (W i.val ω))
      (fun j (i : Fin n) => fittedInfluence s₁ s₂ p j (W i.val ω))) atTop 0 := by
  let C := fitModulus bounds.M bounds.L
  let g := fun d : ℝ => (k:ℝ)*(C*d)^2
  have hC : 0 ≤ C := by dsimp [C,fitModulus]; have := bounds.nonnegM; have := bounds.nonnegL; positivity
  have g0 : g 0 = 0 := by simp [g]
  have cg : Continuous g := by unfold g; fun_prop
  intro ε hε
  obtain ⟨r,hr,hg⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x := 0)) ε hε
  have tol : 0 < min 1 r := lt_min zero_lt_one hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (consistent (min 1 r) tol)
    (fun n => zero_le _) (fun n => measure_mono ?_)
  intro ω hbad
  by_contra hfar
  let q := fit n ω
  let d := dist q p
  have hd : d < min 1 r := lt_of_not_ge hfar
  have hdist : dist d 0 < r := by
    simpa [Real.dist_eq,abs_of_nonneg (show 0 ≤ d from dist_nonneg)] using hd.trans_le (min_le_right _ _)
  have hh : |g d| < ε := by simpa only [g0,Real.dist_eq,sub_zero] using hg hdist
  let diff := fun j (i : Fin n) =>
    fittedInfluence s₁ s₂ q j (W i.val ω) - fittedInfluence s₁ s₂ p j (W i.val ω)
  have db (j : Fin k) (i : Fin n) : |diff j i| ≤ C*d := by
    have hdj : dist (q.1 j) (p.1 j) ≤ d := (dist_le_pi_dist _ _ j).trans (le_max_left _ _)
    have sm := (hd.trans_le (min_le_left _ _)).le
    have hsm := hdj.trans sm
    exact influence_difference s₁ s₂ p q bounds.nonnegM _ bounds.K₁ (bounds.C j) (bounds.K₂ j)
      (bounds.score₁ _ _) (bounds.score₂ _ _)
      ((bounds.lip₁ j _ _ hsm).trans (mul_le_mul_of_nonneg_left hdj bounds.nonnegL))
      ((bounds.lip₂ j _ _ hsm).trans (mul_le_mul_of_nonneg_left hdj bounds.nonnegL)) sm
  have eq (j : Fin k) : avg (fun i => (diff j i)^2) ≤ (C*d)^2 := by
    by_cases he : n=0
    · subst n; simp [avg_eq,sq_nonneg]
    · letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero he)
      apply Finset.expect_le Finset.univ_nonempty
      intro i _
      have sq := pow_le_pow_left₀ (abs_nonneg _) (db j i) 2
      simpa only [sq_abs] using sq
  have hn : 0 ≤ ∑ j, avg (fun i => (diff j i)^2) := Finset.sum_nonneg fun j _ =>
    Finset.expect_nonneg fun i _ => sq_nonneg _
  change ε ≤ dist (∑ j, avg (fun i => (diff j i)^2)) 0 at hbad
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn] at hbad
  have hb : (∑ j, avg (fun i => (diff j i)^2)) ≤ g d := by
    simpa [g] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => eq j)
  exact (not_lt_of_ge (hbad.trans (hb.trans (le_abs_self _)))) hh

theorem bounded_oracle_influence (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p : GridFit k U E F) (bounds : GridScoreBounds s₁ s₂ p) (j : Fin k) (z : S) :
    ‖fittedInfluence s₁ s₂ p j z‖ ≤ bounds.M*(bounds.M + bounds.M*(bounds.M*bounds.M)) := by
  let M := bounds.M
  have ha : ‖p.2.1 (s₁ j (p.1 j) z)‖ ≤ M*M :=
    (p.2.1.le_opNorm _).trans (mul_le_mul bounds.K₁ (bounds.score₁ j z) (norm_nonneg _) bounds.nonnegM)
  have hb := ((p.2.2.1 j).le_opNorm (p.2.1 (s₁ j (p.1 j) z))).trans
    (mul_le_mul (bounds.C j) ha (norm_nonneg _) bounds.nonnegM)
  have hv := (norm_sub_le (s₂ j (p.1 j) z) _).trans (add_le_add (bounds.score₂ j z) hb)
  unfold fittedInfluence
  rw [norm_neg]
  exact ((p.2.2.2 j).le_opNorm _).trans (mul_le_mul (bounds.K₂ j) hv (norm_nonneg _) bounds.nonnegM)

open DRSelection.Bootstrap

/-- The fitted inverse Hessians and fitted cross derivative enter each influence value
exactly as in equation (D.24). Joint consistency of these finite-grid inputs,
together with the score bounds, gives the simultaneous conditional bootstrap limit. -/
theorem iid_two_step_plugin_multiplier_limit [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (p : GridFit k U E F) (bounds : GridScoreBounds s₁ s₂ p)
    (fit : ℕ → Ω → GridFit k U E F) (consistent : TendstoInMeasure μ fit atTop (fun _ => p))
    (mψ : ∀ j, Measurable (fittedInfluence s₁ s₂ p j))
    (mf : ∀ n j (i : Fin n), Measurable (fun ω => fittedInfluence s₁ s₂ (fit n ω) j (W i.val ω)))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ hV : Matrix.PosSemidef (popCov P (fittedInfluence s₁ s₂ p)),
      VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
        (fun v j => Real.sqrt n * increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v)
          (fun i => fittedInfluence s₁ s₂ (fit n d) j (W i.val d))) (gridGaussianLaw hV.sqrt)) := by
  apply iid_fitted_grid_multiplier_limit μ P W ind same law _ mψ _ _ mf
    (influence_meanSq_consistent μ W s₁ s₂ p bounds fit consistent) Q w hw hi hN
  intro j
  exact MemLp.of_bound (mψ j).aestronglyMeasurable _
    (ae_of_all P (bounded_oracle_influence s₁ s₂ p bounds j))

end DRSelection.Inference.GridConsistency
