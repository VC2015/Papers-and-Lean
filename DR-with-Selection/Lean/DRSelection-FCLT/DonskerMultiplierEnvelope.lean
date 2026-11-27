import DonskerMultiplierSampling
import BootstrapOuterSections

/-! Measurable multiplier ranks, a two-sided iid prefix majorant and a
conditional tail inequality valid even for an outer (nonmeasurable) norm. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {V O S E : Type*} [MeasurableSpace V] [MeasurableSpace O] [MeasurableSpace S]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Select a measurable function using a finite measurable partition. -/
private theorem measurable_select {T I : Type*} [MeasurableSpace T] [Fintype I]
    (index : T → I) (hi : ∀ j, MeasurableSet {t | index t=j})
    (Y : I → T → ℝ) (hY : ∀ j, Measurable (Y j)) : Measurable (fun t => Y (index t) t) := by
  classical
  have eq : (fun t => Y (index t) t) = fun t => ∑ i, {s | index s=i}.indicator (Y i) t := by
    funext t
    rw [Finset.sum_eq_single (index t)]
    · simp
    · intro j _ hj
      have hjj : index t ≠ j := Ne.symm hj
      simp [hjj]
    · simp
  rw [eq]
  exact Finset.measurable_sum _ fun i _ => (hY _).indicator (hi _)

/-- Rank of the nonnegative part, largest first, with ties broken by index. -/
def partRank {n : ℕ} (w : Fin n → V → ℝ) (v : V) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => -max (w i v) 0)

/-- The ranked nonnegative part, padded by zero from index n onward. -/
def partWeight {n : ℕ} (w : Fin n → V → ℝ) (v : V) (j : ℕ) : ℝ :=
  if hj : j < n then max (w (partRank w v ⟨j,hj⟩) v) 0 else 0

omit [MeasurableSpace V] in
theorem partWeight_nonneg {n : ℕ} (w : Fin n → V → ℝ) (v : V) (j : ℕ) :
    0 ≤ partWeight w v j := by
  unfold partWeight
  split <;> simp

omit [MeasurableSpace V] in
theorem partWeight_decreasing {n : ℕ} (w : Fin n → V → ℝ) (v : V) (j : ℕ) (hj : j<n) :
    partWeight w v (j+1) ≤ partWeight w v j := by
  by_cases hs : j+1<n
  · have hh := Tuple.monotone_sort (fun i => -max (w i v) 0)
        (show (⟨j,hj⟩ : Fin n) ≤ ⟨j+1,hs⟩ from Nat.le_succ _)
    simpa [partWeight,partRank,hs,hj,Function.comp_def] using hh
  · simp [partWeight,hs,hj]

omit [MeasurableSpace V] in
theorem partWeight_eq_at {n : ℕ} (w : Fin n → V → ℝ) (v : V) (j : Fin n) :
    partWeight w v j = max (w (partRank w v j) v) 0 := by simp [partWeight,j.isLt]

theorem partRank_fiber {n : ℕ} (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i))
    (σ : Equiv.Perm (Fin n)) : MeasurableSet {v | partRank w v = σ} :=
  measurable_sort_fiber (fun i v => -max (w i v) 0) (fun i => ((hw i).max measurable_const).neg) σ

theorem measurable_partWeight {n : ℕ} (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i)) (j : ℕ) :
    Measurable (fun v => partWeight w v j) := by
  by_cases hj : j<n
  · simp only [partWeight,dif_pos hj]
    exact measurable_select (partRank w) (partRank_fiber w hw) (fun σ v => max (w (σ ⟨j,hj⟩) v) 0)
      fun σ => (hw _).max measurable_const
  · simp only [partWeight,dif_neg hj]
    exact measurable_const

/-- One side of the product-space majorant. -/
def partEnvelope {n : ℕ} (w : Fin n → V → ℝ) (W : ℕ → O → S)
    (M : (k : ℕ) → (Fin k → S) → ℝ) (p : O × V) : ℝ :=
  prefixMajorant (partRank w p.2) W (partWeight w p.2) M p.1

theorem partEnvelope_measurable {n : ℕ} (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i))
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (M : (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ k, Measurable (M k)) : Measurable (partEnvelope w W M) := by
  apply measurable_select (fun p : O × V => partRank w p.2)
    (fun σ => (partRank_fiber w hw σ).preimage measurable_snd)
    (fun σ p => prefixMajorant σ W (partWeight w p.2) M p.1)
  intro σ
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact ((measurable_partWeight w hw _).sub (measurable_partWeight w hw _)).comp measurable_snd
  · exact (mM _).comp ((measurable_pi_lambda _ (fun j => mW _)).comp measurable_fst)

omit [MeasurableSpace V] [MeasurableSpace O] [MeasurableSpace S] in
theorem partEnvelope_nonneg {n : ℕ} (w : Fin n → V → ℝ) (W : ℕ → O → S)
    (M : (k : ℕ) → (Fin k → S) → ℝ) (pos : ∀ k z, 0 ≤ M k z) (p : O × V) :
    0 ≤ partEnvelope w W M p := by
  unfold partEnvelope prefixMajorant
  exact Finset.sum_nonneg (fun (i : Fin n) _ => mul_nonneg (sub_nonneg.mpr (partWeight_decreasing w _ _ i.isLt)) (pos _ _))

/-- The distribution-free conditional tail bound. The multipliers are
independent of the sample by construction of the product measure. On the
right, their distribution only enters the expected iid prefix weights. -/
private theorem conditional_tail_ae_nonnegative {n : ℕ}
    (μ : Measure O) (Q : Measure V) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ) (law : ∀ j, μ.map (W j)=P)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i))
    (x : S → E) (M : (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ k, Measurable (M k)) (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P)))
    (upper : ∀ k, ∀ᵐ z ∂(Measure.pi (fun _ : Fin k => P)), ‖∑ j, x (z j)‖ ≤ M k z) (nn : ∀ k z, 0 ≤ M k z)
    (C : ℕ → ℝ) (mean : ∀ k, 0 < k → (∫ z, M k z ∂(Measure.pi (fun _ : Fin k => P))) ≤ C k)
    {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ)
    (budget : V → ℝ) (iBudget : Integrable budget Q)
    (bound : ∀ v, (∑ i : Fin n, ((partWeight w v i-partWeight w v (i.val+1)) +
      (partWeight (fun j t => -w j t) v i-partWeight (fun j t => -w j t) v (i.val+1))) * C (i.val+1)) ≤ budget v) :
    μ.real {o | κ < Q.real {v | δ < ‖∑ i, w i v • x (W i.val o)‖}} ≤ (∫ v, budget v ∂Q) / δ / κ := by
  let negW := fun i (v : V) => -w i v
  let Y := fun p : O × V => partEnvelope w W M p + partEnvelope negW W M p
  have mY : Measurable Y := (partEnvelope_measurable w mw W mW M mM).add
      (partEnvelope_measurable negW (fun i => (mw i).neg) W mW M mM)
  have nonneg p : 0 ≤ Y p := add_nonneg (partEnvelope_nonneg _ _ _ nn _) (partEnvelope_nonneg _ _ _ nn _)
  have good : ∀ᵐ o ∂μ, ∀ (σ : Equiv.Perm (Fin n)) (k : Fin n),
      ‖∑ j, x (prefixRows σ k W o j)‖ ≤ M (k.val+1) (prefixRows σ k W o) := by
    refine (ae_all_iff.2 fun σ => ae_all_iff.2 fun k => ?_)
    exact (prefix_preserves σ k μ P W mW iid law).quasiMeasurePreserving.ae (upper _)
  have maj : ∀ᵐ o ∂μ, ∀ v : V, ‖∑ i, w i v • x (W i.val o)‖ ≤ Y (o,v) := by
    filter_upwards [good] with o ho
    intro v
    apply (signed_weighted_prefix _ _ (partRank w v) (partRank negW v) (partWeight w v) (partWeight negW v)
      (partWeight_eq_at w v) (partWeight_eq_at negW v) (by simp [partWeight]) (by simp [partWeight])
        (partWeight_decreasing w v) (partWeight_decreasing negW v)).trans
    exact add_le_add (prefixMajorant_dominates_at _ W x _ (partWeight_decreasing w v) M o (ho _))
      (prefixMajorant_dominates_at _ W x _ (partWeight_decreasing negW v) M o (ho _))
  have intSide (f : Fin n → V → ℝ) (v : V) := prefixMajorant_integral (partRank f v) μ P W mW iid law
        (partWeight f v) M mM iM
  have iv (v : V) : Integrable (fun o => Y (o,v)) μ := ((intSide w v).1).add (intSide negW v).1
  have meanY (v : V) : (∫ o, Y (o,v) ∂μ) ≤ budget v := by
    unfold Y partEnvelope
    rw [integral_add (intSide w v).1 (intSide negW v).1,(intSide w v).2,(intSide negW v).2,←sum_add_distrib]
    apply le_trans _ (bound v)
    apply sum_le_sum
    intro i _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (mean _ (Nat.succ_pos _)) (add_nonneg (sub_nonneg.mpr (partWeight_decreasing w _ _ i.isLt))
      (sub_nonneg.mpr (partWeight_decreasing negW _ _ i.isLt)))
  have sY : Measurable (fun v => ∫ o, Y (o,v) ∂μ) := mY.stronglyMeasurable.integral_prod_left'.measurable
  have intY : Integrable Y (μ.prod Q) := by
    apply (integrable_prod_iff' mY.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ iv,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (nonneg _)]
    apply iBudget.mono' sY.aestronglyMeasurable
    exact ae_of_all _ fun v => (abs_of_nonneg (integral_nonneg fun o => nonneg (o,v))).trans_le (meanY v)
  have hd : (μ.prod Q).real {p | δ ≤ Y p} ≤ (∫ v, budget v ∂Q) / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nonneg) intY δ).trans
    rw [integral_prod_symm Y intY]
    exact integral_mono intY.integral_prod_right iBudget meanY
  have hh := DRSelection.Bootstrap.conditional_outer_tail_bound μ Q {p : O × V | δ ≤ Y p} hκ
  apply le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (μ:=μ) ?_)) (hh.trans (div_le_div_of_nonneg_right hd hκ.le))
  filter_upwards [maj] with o hm
  intro ho
  exact lt_of_lt_of_le ho (measureReal_mono (μ:=Q) (fun v hv => (le_of_lt hv).trans (hm v)))

/-- The comparison permits an almost-everywhere ordinary prefix
majorant; the exceptional data set is uniform over all multiplier ranks. -/
theorem conditional_tail_from_prefix_means_ae {n : ℕ}
    (μ : Measure O) (Q : Measure V) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ) (law : ∀ j, μ.map (W j)=P)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i))
    (x : S → E) (M : (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ k, Measurable (M k)) (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P)))
    (upper : ∀ k, ∀ᵐ z ∂(Measure.pi (fun _ : Fin k => P)), ‖∑ j, x (z j)‖ ≤ M k z)
    (C : ℕ → ℝ) (mean : ∀ k, 0 < k → (∫ z, M k z ∂(Measure.pi (fun _ : Fin k => P))) ≤ C k)
    {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ)
    (budget : V → ℝ) (iBudget : Integrable budget Q)
    (bound : ∀ v, (∑ i : Fin n, ((partWeight w v i-partWeight w v (i.val+1)) +
      (partWeight (fun j t => -w j t) v i-partWeight (fun j t => -w j t) v (i.val+1))) * C (i.val+1)) ≤ budget v) :
    μ.real {o | κ < Q.real {v | δ < ‖∑ i, w i v • x (W i.val o)‖}} ≤ (∫ v, budget v ∂Q) / δ / κ := by
  let M' := fun k (z : Fin k → S) => max (M k z) 0
  have eq (k : ℕ) : M' k =ᵐ[Measure.pi (fun _ : Fin k => P)] M k := by
    filter_upwards [upper k] with z hz
    exact max_eq_left ((norm_nonneg _).trans hz)
  refine conditional_tail_ae_nonnegative μ Q P W mW iid law w mw x M' (fun k => (mM k).max measurable_const)
      (fun k => (integrable_congr (eq k)).2 (iM k)) ?_ (fun _ _ => le_max_right _ _) C ?_ hδ hκ budget iBudget bound
  · intro k
    filter_upwards [upper k] with z hz
    exact hz.trans (le_max_left _ _)
  · intro k hk
    rw [integral_congr_ae (eq k)]
    exact mean k hk

/-- Pointwise majorants in the distribution-free conditional tail bound. -/
theorem conditional_tail_from_prefix_means {n : ℕ}
    (μ : Measure O) (Q : Measure V) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ) (law : ∀ j, μ.map (W j)=P)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i))
    (x : S → E) (M : (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ k, Measurable (M k)) (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P)))
    (upper : ∀ k z, ‖∑ j, x (z j)‖ ≤ M k z)
    (C : ℕ → ℝ) (mean : ∀ k, 0 < k → (∫ z, M k z ∂(Measure.pi (fun _ : Fin k => P))) ≤ C k)
    {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ)
    (budget : V → ℝ) (iBudget : Integrable budget Q)
    (bound : ∀ v, (∑ i : Fin n, ((partWeight w v i-partWeight w v (i.val+1)) +
      (partWeight (fun j t => -w j t) v i-partWeight (fun j t => -w j t) v (i.val+1))) * C (i.val+1)) ≤ budget v) :
    μ.real {o | κ < Q.real {v | δ < ‖∑ i, w i v • x (W i.val o)‖}} ≤ (∫ v, budget v ∂Q) / δ / κ := by
  exact conditional_tail_from_prefix_means_ae μ Q P W mW iid law w mw x M mM iM
    (fun k => ae_of_all _ (upper k)) C mean hδ hκ budget iBudget bound

end DRSelection.DonskerMultiplier
