import CondBLTransfer
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.Normed.Ring.Units

/-!
At threshold y the multiplier update is the negative inverse Jacobian
applied to the score process. Both the fitted and oracle processes use
the same multiplier draw. The difference splits into a fitted-score error
and an inverse-Jacobian error. All norms below are supremum norms over
the index, which may carry the discrete topology to include every bounded
path. The multiplier and data outer probabilities allow arbitrary tail sets.
-/

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

noncomputable section

namespace DRSelection.Bootstrap

variable {I E F : Type*} [TopologicalSpace I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- Apply the sign and the inverse Jacobian of the two-step score equation
separately at each threshold. -/
noncomputable def multiplierUpdate (K : (I →ᵇ (E →L[ℝ] F))) (s : (I →ᵇ E)) : I →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun i => -(K i (s i)))
    (K.continuous.clm_apply s.continuous).neg (‖K‖ * ‖s‖) (fun i => by
      rw [norm_neg]
      exact ((K i).le_opNorm _).trans (mul_le_mul (K.norm_coe_le_norm i) (s.norm_coe_le_norm i)
        (norm_nonneg _) (norm_nonneg K)))

/-- The two terms measure the effect of fitting the score and the effect of
estimating its inverse Jacobian, respectively. -/
theorem multiplier_update_bound (Khat K : (I →ᵇ (E →L[ℝ] F))) (shat s : (I →ᵇ E)) :
    dist (multiplierUpdate Khat shat) (multiplierUpdate K s) ≤
      ‖Khat‖ * ‖shat-s‖ + ‖Khat-K‖ * ‖s‖ := by
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  change ‖-Khat i (shat i) - (-K i (s i))‖ ≤ _
  have hid : -Khat i (shat i) - (-K i (s i)) =
      -(Khat i ((shat-s) i) + (Khat-K) i (s i)) := by
    change -Khat i (shat i) - (-K i (s i)) =
      -(Khat i (shat i - s i) + (Khat i (s i)-K i (s i)))
    rw [map_sub]
    abel
  rw [hid,norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((Khat i).le_opNorm _).trans (mul_le_mul (Khat.norm_coe_le_norm i)
      ((shat-s).norm_coe_le_norm i) (norm_nonneg _) (norm_nonneg Khat))
  · exact (((Khat-K) i).le_opNorm _).trans (mul_le_mul ((Khat-K).norm_coe_le_norm i)
      (s.norm_coe_le_norm i) (norm_nonneg _) (norm_nonneg (Khat-K)))

variable {D V : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (V n)]

/-- Conditional stochastic boundedness of the oracle score norm in outer
data probability. The norm cutoff may depend on both probability tolerances. -/
noncomputable def ConditionallyBounded (P : (n : ℕ) → Measure (D n)) (Q : (n : ℕ) → Measure (V n))
    (g : (n : ℕ) → D n → V n → ℝ) : Prop :=
  ∀ τ > 0, ∀ α > 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in atTop, (P n).real {d | τ < (Q n).real {v | M < g n d v}} ≤ α

/-- Outer consistency of the inverse-Jacobian path and conditional
equicontinuity at the fitted scores make the feasible-to-oracle multiplier
difference negligible in conditional outer probability, in outer data
probability. The hypothesis on the oracle is tightness of its norm. -/
theorem conditional_multiplier_linearization
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (K : (I →ᵇ (E →L[ℝ] F))) (Khat : (n : ℕ) → D n → (I →ᵇ (E →L[ℝ] F)))
    (s shat : (n : ℕ) → D n → V n → (I →ᵇ E))
    (coefficient : VanishesInOuterProbability P (fun n d => ‖Khat n d - K‖))
    (oracle : ConditionallyBounded P Q (fun n d v => ‖s n d v‖))
    (fitted : ∀ t > 0, VanishesInOuterProbability P (fun n d =>
      (Q n).real {v | t < ‖shat n d v - s n d v‖}))
    (ε : ℝ) (hε : 0 < ε) :
    VanishesInOuterProbability P (fun n d => (Q n).real {v | ε <
      dist (multiplierUpdate (Khat n d) (shat n d v)) (multiplierUpdate K (s n d v))}) := by
  intro τ hτ
  apply Metric.tendsto_nhds.mpr
  intro α hα
  obtain ⟨M,hM,oracleTail⟩ := oracle (τ/2) (by positivity) (α/4) (by positivity)
  let C := ‖K‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let t := (ε/2)/C
  have ht : 0 < t := div_pos (half_pos hε) hC
  let c := min 1 ((ε/2)/(M+1))
  have hM' : 0 < M+1 := by linarith
  have hc : 0 < c := lt_min zero_lt_one (div_pos (half_pos hε) hM')
  have coeffTail := (coefficient c hc).eventually_lt_const (show 0 < α/4 by positivity)
  have fittedTail := (fitted t ht (τ/2) (by positivity)).eventually_lt_const
    (show 0 < α/4 by positivity)
  filter_upwards [oracleTail,coeffTail,fittedTail] with n ho hk hs
  let A := {d : D n | c < ‖Khat n d-K‖}
  let B := {d : D n | τ/2 < (Q n).real {v | M < ‖s n d v‖}}
  let T := {d : D n | τ/2 < (Q n).real {v | t < ‖shat n d v-s n d v‖}}
  let R := fun d v => dist (multiplierUpdate (Khat n d) (shat n d v)) (multiplierUpdate K (s n d v))
  have dataSub : {d | τ < (Q n).real {v | ε < R d v}} ⊆ (A ∪ B) ∪ T := by
    intro d hd
    by_contra h
    have ha : ‖Khat n d-K‖ ≤ c := le_of_not_gt fun h' => h (Or.inl (Or.inl h'))
    have hb : (Q n).real {v | M < ‖s n d v‖} ≤ τ/2 :=
      le_of_not_gt fun h' => h (Or.inl (Or.inr h'))
    have ht' : (Q n).real {v | t < ‖shat n d v-s n d v‖} ≤ τ/2 :=
      le_of_not_gt fun h' => h (Or.inr h')
    have hK : ‖Khat n d‖ ≤ C := by
      have hh := norm_sub_norm_le (Khat n d) K
      dsimp [C]
      linarith [ha.trans (min_le_left _ _)]
    have multiplierSub : {v | ε < R d v} ⊆
        {v | M < ‖s n d v‖} ∪ {v | t < ‖shat n d v-s n d v‖} := by
      intro v hv
      by_cases hoV : M < ‖s n d v‖
      · exact Or.inl hoV
      by_cases hsV : t < ‖shat n d v-s n d v‖
      · exact Or.inr hsV
      exfalso
      have h₀ := le_of_not_gt hoV
      have h₁ := le_of_not_gt hsV
      have h₂ := mul_le_mul hK h₁ (norm_nonneg _) hC.le
      have h₃ := mul_le_mul (ha.trans (min_le_right _ _)) (h₀.trans (show M ≤ M+1 by linarith))
        (norm_nonneg _) (div_nonneg (half_pos hε).le hM'.le)
      have h₄ : C*t = ε/2 := by dsimp [t]; rw [mul_comm, div_mul_cancel₀ _ hC.ne']
      rw [h₄] at h₂
      rw [div_mul_cancel₀ _ hM'.ne'] at h₃
      have h₅ := multiplier_update_bound (Khat n d) K (shat n d v) (s n d v)
      change ε < dist _ _ at hv
      linarith
    have hm := (measureReal_mono (μ := Q n) multiplierSub).trans (measureReal_union_le _ _)
    change τ < (Q n).real {v | ε < R d v} at hd
    linarith
  have hdata := (measureReal_mono (μ := P n) dataSub).trans (measureReal_union_le _ _)
  have hab := measureReal_union_le (μ := P n) A B
  change (P n).real B ≤ α/4 at ho
  change (P n).real A < α/4 at hk
  change (P n).real T < α/4 at hs
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
  change (P n).real {d | τ < (Q n).real {v | ε < R d v}} < α
  linarith

/-- A unit in the operator-path algebra gives the ordinary two-sided
Jacobian inverse at every threshold. -/
theorem inverse_path_at_threshold (J : (I →ᵇ (E →L[ℝ] E))ˣ) (i : I) (u : E) :
    J.val i ((↑J⁻¹ : I →ᵇ (E →L[ℝ] E)) i u) = u ∧
      (↑J⁻¹ : I →ᵇ (E →L[ℝ] E)) i (J.val i u) = u :=
  ⟨congrArg (fun f : I →ᵇ (E →L[ℝ] E) => f i u) J.val_inv,
    congrArg (fun f : I →ᵇ (E →L[ℝ] E) => f i u) J.inv_val⟩

/-- A uniform neighborhood of the population Jacobian consists of invertible
paths. Uniform consistency therefore rules out singular fitted Jacobians
with outer probability tending to one. -/
theorem fitted_path_invertible [CompleteSpace E]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (J : (I →ᵇ (E →L[ℝ] E))ˣ) (Jhat : (n : ℕ) → D n → I →ᵇ (E →L[ℝ] E))
    (consistent : VanishesInOuterProbability P (fun n d => ‖Jhat n d - J.val‖)) :
    Tendsto (fun n => (P n).real {d | ¬ IsUnit (Jhat n d)}) atTop (𝓝 0) := by
  have hn : {x : I →ᵇ (E →L[ℝ] E) | IsUnit x} ∈ 𝓝 J.val := (Units.isOpen (R := I →ᵇ (E →L[ℝ] E))).mem_nhds J.isUnit
  obtain ⟨δ,hδ,hunit⟩ := Metric.mem_nhds_iff.mp hn
  have sub (n : ℕ) : {d | ¬ IsUnit (Jhat n d)} ⊆ {d | δ/2 < ‖Jhat n d - J.val‖} := by
    intro d hd
    by_contra h
    apply hd
    apply hunit
    change dist (Jhat n d) J.val < δ
    rw [dist_eq_norm (Jhat n d) J.val]
    have hb : ‖Jhat n d - J.val‖ ≤ δ/2 := le_of_not_gt h
    linarith
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (μ := P n) (sub n))
    (consistent (δ/2) (half_pos hδ))

/-- A uniformly invertible population Jacobian is a unit in the Banach
algebra of bounded operator paths. Continuity of inversion at this unit
transfers uniform outer consistency of the Jacobian to its inverse. -/
theorem inverse_path_consistency [CompleteSpace E]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (J : (I →ᵇ (E →L[ℝ] E))ˣ) (Jhat : (n : ℕ) → D n → I →ᵇ (E →L[ℝ] E))
    (consistent : VanishesInOuterProbability P (fun n d => ‖Jhat n d - J.val‖)) :
    VanishesInOuterProbability P (fun n d => ‖Ring.inverse (Jhat n d) - (↑J⁻¹ : I →ᵇ (E →L[ℝ] E))‖) := by
  intro ε hε
  obtain ⟨δ,hδ,h_inv⟩ := Metric.continuousAt_iff.mp (NormedRing.inverse_continuousAt (R := I →ᵇ (E →L[ℝ] E)) J) ε hε
  have sub (n : ℕ) : {d | ε < ‖Ring.inverse (Jhat n d) - (↑J⁻¹ : I →ᵇ (E →L[ℝ] E))‖} ⊆
      {d | δ/2 < ‖Jhat n d - J.val‖} := by
    intro d hd
    by_contra! h
    have hdist : dist (Jhat n d) J.val < δ := by
      rw [dist_eq_norm (Jhat n d) J.val]
      have hh : ‖Jhat n d - J.val‖ ≤ δ/2 := le_of_not_gt h
      linarith
    have hh := h_inv hdist
    rw [Ring.inverse_unit, dist_eq_norm (Ring.inverse (Jhat n d)) (↑J⁻¹)] at hh
    exact (not_lt_of_ge hh.le) hd
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (μ := P n) (sub n))
    (consistent (δ/2) (half_pos hδ))

/-- The conditional law of the feasible negative inverse-Jacobian update
therefore has the oracle limit. The input consistency concerns the fitted
Jacobian itself. The limit law may be the Gaussian law in Theorem D.2. -/
theorem feasible_multiplier_law [CompleteSpace E] [MeasurableSpace (I →ᵇ E)]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (J : (I →ᵇ (E →L[ℝ] E))ˣ) (Jhat : (n : ℕ) → D n → I →ᵇ (E →L[ℝ] E))
    (s shat : (n : ℕ) → D n → V n → (I →ᵇ E)) (L : Measure (I →ᵇ E)) [IsProbabilityMeasure L]
    (consistent : VanishesInOuterProbability P (fun n d => ‖Jhat n d - J.val‖))
    (oracle : ConditionallyBounded P Q (fun n d v => ‖s n d v‖))
    (fitted : ∀ t > 0, VanishesInOuterProbability P (fun n d =>
      (Q n).real {v | t < ‖shat n d v - s n d v‖}))
    (hX : ∀ n (d : D n) (h : BLTest (I →ᵇ E)), AEStronglyMeasurable
      (fun v => h.test (multiplierUpdate (Ring.inverse (Jhat n d)) (shat n d v))) (Q n))
    (hY : ∀ n (d : D n) (h : BLTest (I →ᵇ E)), AEStronglyMeasurable
      (fun v => h.test (multiplierUpdate (↑J⁻¹) (s n d v))) (Q n))
    (oracleLaw : VanishesInOuterProbability P (fun n d =>
      lawGap (Q n) (fun v => multiplierUpdate (↑J⁻¹) (s n d v)) L)) :
    VanishesInOuterProbability P (fun n d =>
      lawGap (Q n) (fun v => multiplierUpdate (Ring.inverse (Jhat n d)) (shat n d v)) L) := by
  apply conditional_law_transfer P Q L _ _ hX hY oracleLaw
  exact conditional_multiplier_linearization P Q _ _ s shat (inverse_path_consistency P J Jhat consistent)
    oracle fitted

end DRSelection.Bootstrap
