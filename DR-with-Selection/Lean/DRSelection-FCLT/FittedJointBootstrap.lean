import JointOracleBootstrap
import JointOracleHJ
import FittedScoreModulus

/-! The estimators can depend on the observations and vary arbitrarily with
the threshold. Conditional equicontinuity on the entire score class
controls the effect of substituting these fitted parameter curves. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid DRSelection.Inference.GridConsistency
open DRSelection.FCLT.Chaining DRSelection.FCLT.Brackets DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {k : ℕ} {p : Fin k → ℕ}

private theorem fitted_row_bound {d : ℕ} {P : Measure S} (G : OracleCoordinate d S P)
    (x : Interval → Fin d → ℝ) (box : ∀ t i, x t i ∈ Icc 0 1) (t : Interval) (s : S) :
    |marked (G.a (x t)) (G.b (x t)) G.D G.Y t.val s| ≤ G.K + 2*G.L := by
  have close (i : Fin d) : |x t i-G.θ t i| ≤ 1 := by
    have ht := box t i
    have hs := G.box t i
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  obtain ⟨a,b⟩ := G.lip (x t) (G.θ t) (box t) (G.box t) 1 zero_le_one close s
  simp only [mul_one,abs_le] at a b
  have bound := abs_le.mp (G.bound t s)
  rw [abs_le]
  by_cases h : s ∈ G.D ∧ G.Y s ≤ t.val
  · simp only [marked,if_pos h] at bound ⊢
    constructor <;> linarith [a.1,a.2,b.1,b.2,bound.1,bound.2]
  · simp only [marked,if_neg h,add_zero] at bound ⊢
    constructor <;> linarith [a.1,a.2,bound.1,bound.2,G.hL]

/-- The fitted nuisance indices are chosen from the parameter box using
the data alone. No continuity in threshold is required of the fitted curve. -/
noncomputable def fittedStack {P : Measure S} (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (W : ℕ → O → S) {n : ℕ} (o : O) (x : (c : Fin k) → Interval → Fin (p c) → ℝ)
    (box : ∀ c t i, x c t i ∈ Icc 0 1) {V : Type*} (w : Fin n → V → ℝ) : V → Fin k → Path :=
  jointPathSum (fun c i => oracleRow (x c) (G c).a (G c).b (G c).D (G c).Y
    ((G c).K+2*(G c).L) (fitted_row_bound (G c) (x c) (box c)) (W i.val o)) w

/-- Uniform consistency of each fitted parameter curve makes the joint
fitted and oracle multiplier paths asymptotically indistinguishable in
conditional probability, itself taken in outer data probability. -/
theorem fitted_joint_score_remainder
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (x : ℕ → O → (c : Fin k) → Interval → Fin (p c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    (consistent : ∀ c ε, 0 < ε → Tendsto (fun n => μ.real {o | ∃ t i, ε < |x n o c t i-(G c).θ t i|}) atTop (𝓝 0))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) {δ : ℝ} (hδ : 0 < δ) :
    VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real {v |
      δ < dist (fittedStack G W o (x n o) (box n o) (w n) v) (oracleStack G W o (w n) v)}) := by
  classical
  have ind : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => hiid.indepFun h
  have same (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
    ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
  have base : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,aemeasurable_id,by simp [law]⟩
  let proc n (o : O) (c : Fin k) (j : ScoreIndex (p c)) :=
    projection (observedScore W (G c).a (G c).b (G c).D (G c).Y n o j) (w n)
  let fit n (o : O) (c : Fin k) (t : Time) := curveIndex (x n o c) (box n o c) t
  let oracle (c : Fin k) (t : Time) := curveIndex (G c).θ (G c).box t
  let E n o c : Set (V n) := {v | ∃ t, δ < |proc n o c (fit n o c t) v-proc n o c (oracle c t) v|}
  intro κ hκ
  apply finite_outer_tail μ Q k E _ _ hκ
  · intro c
    apply fitted_score_modulus μ Q (fun n o => proc n o c) (fun n o => fit n o c) (fun _ _ => oracle c) _ _ hδ (by positivity)
    · intro h hh
      apply squeeze_zero (fun _ => measureReal_nonneg) _ (consistent c h hh)
      intro n
      refine measureReal_mono ?_
      rintro o ⟨t,fail⟩
      by_contra! all
      apply fail
      refine ⟨t.val.property,t.val.property,by simpa only [fit,oracle,curveIndex,sub_self,abs_zero] using hh.le,?_⟩
      intro i
      exact le_of_not_gt (fun hi => all ⟨t.val,i,hi⟩)
    · intro ε hε α hα
      exact gaussian_score_outer_equicontinuity μ P W ind same base (p c) (G c).a (G c).b
        (G c).D (G c).Y (G c).hD (G c).hY (G c).L (G c).B (G c).M (G c).hL (G c).hB
        (G c).hM (G c).lip (G c).jump (G c).stripBound Q w hw hi hN hε hα
  · intro n o v hv
    by_contra all
    apply (not_lt_of_ge ((dist_pi_le_iff hδ.le).2 (fun c => (BoundedContinuousFunction.dist_le hδ.le).2 (fun t => ?_)))) hv
    have le : |proc n o c (fit n o c t) v-proc n o c (oracle c t) v| ≤ δ :=
      le_of_not_gt (fun ex => all (mem_iUnion.2 ⟨c,t,ex⟩))
    simpa only [fittedStack,oracleStack,jointPathSum,pathSum_projection,Real.dist_eq] using le


/-- All coordinate and time covariances in the ordinary joint marginal
description identify the target for the oracle multiplier bootstrap. -/
theorem oracle_bootstrap_of_marginals
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (ν : ProbabilityMeasure (Fin k → C(Interval,ℝ))) (marg : OracleMarginals P G ν) :
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
      (oracleStack G W o (w n)) ((ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k))) := by
  apply joint_oracle_bootstrap_to μ P W mw hiid law G Q w hw hi hN ν
  intro m
  let c := fun q => (unpack k m q).1
  let t := fun q => (node m (unpack k m q).2).val
  let ψ := fun q => (G (c q)).eval (t q)
  have mg q : Measurable (ψ q) := (G _).measurable _
  have h2 q : MemLp (ψ q) 2 P := (G _).lp _
  let hV := popCov_psd P ψ mg h2
  exact ⟨hV,(marg _ c t).trans (jointGridLaw_eq P ψ mg h2 hV)⟩

/-- Fitted coefficient indices preserve the conditional score law of any
continuous target satisfying the joint mixed-coordinate marginal property. -/
theorem fitted_bootstrap_of_marginals
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (x : ℕ → O → (c : Fin k) → Interval → Fin (p c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    (consistent : ∀ c ε, 0 < ε → Tendsto (fun n => μ.real {o | ∃ t i, ε < |x n o c t i-(G c).θ t i|}) atTop (𝓝 0))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (ν : ProbabilityMeasure (Fin k → C(Interval,ℝ))) (marg : OracleMarginals P G ν) :
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
      (fittedStack G W o (x n o) (box n o) (w n)) ((ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k))) := by
  let γ := (ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k)
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_map (vectorEmbed_continuous k).measurable.aemeasurable
  apply conditional_law_transfer (fun _ => μ) Q γ _ (fun n o => oracleStack G W o (w n))
  · intro n o h
    exact (h.lip.continuous.measurable.comp (measurable_jointPathSum _ (w n) (hw n))).aestronglyMeasurable
  · intro n o h
    exact (h.lip.continuous.measurable.comp (measurable_jointPathSum _ (w n) (hw n))).aestronglyMeasurable
  · exact oracle_bootstrap_of_marginals μ P W mw hiid law G Q w hw hi hN ν marg
  · intro δ hδ
    exact fitted_joint_score_remainder μ P W mw hiid law G x box consistent Q w hw hi hN hδ

/-- The ordinary oracle score process and the feasible, sample-centered
multiplier score process converge to one joint continuous Gaussian law. -/
theorem common_fitted_score_fclts
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (x : ℕ → O → (c : Fin k) → Interval → Fin (p c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    (consistent : ∀ c ε, 0 < ε → Tendsto (fun n => μ.real {o | ∃ t i, ε < |x n o c t i-(G c).θ t i|}) atTop (𝓝 0))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ ν : ProbabilityMeasure (Fin k → C(Interval,ℝ)), IsTightMeasureSet {(ν : Measure (Fin k → C(Interval,ℝ)))} ∧
      OracleMarginals P G ν ∧
      (∀ test : (Fin k → Path) →ᵇ ℝ,
        let γ := (ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k)
        Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂γ)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂γ))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
        (fittedStack G W o (x n o) (box n o) (w n)) ((ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k))) := by
  obtain ⟨ν,tight,marg,hj⟩ := joint_oracle_fclt μ P W mw hiid law G
  refine ⟨ν,tight,marg,hj,?_⟩
  exact fitted_bootstrap_of_marginals μ P W mw hiid law G x box consistent Q w hw hi hN ν marg

end DRSelection.JointBootstrap
