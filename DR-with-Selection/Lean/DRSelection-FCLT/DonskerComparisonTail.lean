import DonskerComparisonLimit
import DonskerMultiplierEnvelope

/-! The Gaussian comparison applies to ordinary empirical-process grid errors
before centering the multiplier weights by their sample mean. The same sample
space may support all grid errors, and their Banach-valued rows need only
have measurable real upper bounds on the ordinary prefix norms. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
namespace DRSelection.DonskerMultiplier
open DRSelection.Inference

variable {S O E : Type*} [MeasurableSpace S] [MeasurableSpace O]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positive_rank_eq {V : Type*} {n : ℕ} (w : Fin n → V → ℝ) (v : V) (i : ℕ) :
    partWeight w v i = rankedWeight 1 (fun j => w j v) i := by
  simp [partWeight,partRank,rankedWeight,weightRank]

private theorem negative_rank_eq {V : Type*} {n : ℕ} (w : Fin n → V → ℝ) (v : V) (i : ℕ) :
    partWeight (fun j t => -w j t) v i = rankedWeight (-1) (fun j => w j v) i := by
  simp [partWeight,partRank,rankedWeight,weightRank]

/-- Conditional tail bound with a finite head and small ordinary mean grid
errors in the remaining prefixes. -/
theorem gaussian_conditional_tail_bound_ae {V : Type*} [MeasurableSpace V] {n K : ℕ}
    (μ : Measure O) (Q : Measure V) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ)
    (law : ∀ j, μ.map (W j) = P) (hn : 0<n) (hK : K ≤ n)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) (hN : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (x : S → E) (M : (k : ℕ) → (Fin k → S) → ℝ) (mM : ∀ k, Measurable (M k))
    (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P)))
    (bound : ∀ k, ∀ᵐ z ∂(Measure.pi (fun _ : Fin k => P)), ‖∑ j, x (z j)‖ ≤ M k z)
    (g : ℕ → ℝ) (mean : ∀ k, 0 < k → (∫ z, M k z ∂(Measure.pi (fun _ : Fin k => P))) ≤ Real.sqrt k * g k)
    {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B) (head : ∀ j<K, g (j+1) ≤ B) (tail : ∀ j≥K, g (j+1) ≤ e)
    {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ) :
    μ.real {o | κ < Q.real {v | δ < ‖∑ i, w i v • x (W i.val o)‖ / Real.sqrt (n:ℝ)}} ≤
      (2 * (B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e*4)) *
        (1 + ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) / δ / κ := by
  let c := B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e*4
  let T := fun v => ∑ i, w i v ^ 4
  let b := fun v => (2*c*Real.sqrt (n:ℝ)) * (1+T v/n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hn'
  have hi i := gaussian_fourth_integrable Q (w i) (hN i)
  have iT : Integrable T Q := integrable_finset_sum _ (fun i _ => hi i)
  have ib : Integrable b Q := ((integrable_const 1).add (iT.div_const _)).const_mul _
  have rhs (v : V) (s : ℝ) (h : |s| ≤ 1) := (div_le_iff₀ hs).mp
    (ranked_prefix_mean_bound hn hK s h (fun i => w i v) g he hB head tail)
  have dom (v : V) : (∑ i : Fin n, ((partWeight w v i-partWeight w v (i.val+1)) +
      (partWeight (fun j t => -w j t) v i-partWeight (fun j t => -w j t) v (i.val+1))) *
      (Real.sqrt ((i.val+1:ℕ):ℝ)*g (i.val+1))) ≤ b v := by
    simp only [negative_rank_eq, positive_rank_eq, Nat.cast_succ,add_mul]
    have negR (j : ℕ) : rankedWeight 1 (fun p => -w p v) j =
        rankedWeight (-1) (fun p => w p v) j := by simp [rankedWeight,weightRank]
    simp only [negR]
    rw [sum_add_distrib]
    have l := rhs v 1 (by norm_num)
    have r := rhs v (-1) (by norm_num)
    rw [← Fin.sum_univ_eq_sum_range] at l r
    simp only [rankMass, mul_assoc] at l r
    change _ ≤ (2*c*Real.sqrt (n:ℝ))*(1+T v/n)
    dsimp [c,T]
    linarith
  have hb := conditional_tail_from_prefix_means_ae μ Q P W mW iid law w mw x M mM iM bound
    (fun k => Real.sqrt k*g k) mean (mul_pos hδ hs) hκ b ib dom
  have av : ∫ v, T v ∂Q = n * ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
    dsimp [T]
    rw [integral_finset_sum _ (fun i _ => hi i)]
    have hm (i : Fin n) : (∫ v, w i v ^ 4 ∂Q) = ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
      rw [← hN i, integral_map (mw i).aemeasurable
        (show AEStronglyMeasurable (fun z : ℝ => z^4) _ from
          (by fun_prop : Measurable (fun z : ℝ => z^4)).aestronglyMeasurable)]
    simp [hm]
  simp only [lt_div_iff₀ hs]
  apply hb.trans_eq
  unfold b
  rw [integral_const_mul, integral_add (integrable_const 1) (iT.div_const _),
    integral_const, integral_div,av]
  simp only [measureReal_univ_eq_one,one_smul]
  dsimp [c]
  field_simp
  ring

/-- Conditional tail bound with a finite head and small ordinary mean grid
errors in the remaining prefixes. -/
theorem gaussian_conditional_tail_bound {V : Type*} [MeasurableSpace V] {n K : ℕ}
    (μ : Measure O) (Q : Measure V) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ)
    (law : ∀ j, μ.map (W j) = P) (hn : 0<n) (hK : K ≤ n)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) (hN : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (x : S → E) (M : (k : ℕ) → (Fin k → S) → ℝ) (mM : ∀ k, Measurable (M k))
    (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P)))
    (bound : ∀ k z, ‖∑ j, x (z j)‖ ≤ M k z)
    (g : ℕ → ℝ) (mean : ∀ k, 0 < k → (∫ z, M k z ∂(Measure.pi (fun _ : Fin k => P))) ≤ Real.sqrt k * g k)
    {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B) (head : ∀ j<K, g (j+1) ≤ B) (tail : ∀ j≥K, g (j+1) ≤ e)
    {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ) :
    μ.real {o | κ < Q.real {v | δ < ‖∑ i, w i v • x (W i.val o)‖ / Real.sqrt (n:ℝ)}} ≤
      (2 * (B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e*4)) *
        (1 + ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) / δ / κ :=
  gaussian_conditional_tail_bound_ae μ Q P W mW iid law hn hK w mw hN x M mM iM
    (fun k => ae_of_all _ (bound k)) g mean he hB head tail hδ hκ

/-- The outer conditional probability of a large normalized Gaussian
oscillation vanishes whenever the ordinary normalized prefix means vanish
in the iterated grid/sample limit. No rates in either index are required. -/
theorem gaussian_conditional_oscillation_from_eventual_prefix_means_ae
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : Measure O)
    (Q : ∀ n, Measure (V n)) (P : Measure S)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ)
    (law : ∀ j, μ.map (W j) = P) (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (x : ℕ → S → E) (M : ℕ → (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ m k, Measurable (M m k))
    (valid : ∀ᶠ m in atTop, ∀ k, Integrable (M m k) (Measure.pi (fun _ : Fin k => P)) ∧
      ∀ᵐ z ∂(Measure.pi (fun _ : Fin k => P)), ‖∑ j, x m (z j)‖ ≤ M m k z)
    (small : ∀ ε > (0:ℝ), ∀ᶠ m in atTop, ∀ᶠ k in atTop,
      (∫ z, M m k z ∂(Measure.pi (fun _ : Fin k => P))) / Real.sqrt (k:ℝ) < ε)
    {δ κ η : ℝ} (hδ : 0<δ) (hκ : 0<κ) (hη : 0<η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real {o | κ < (Q n).real {v |
      δ < ‖∑ i, w n i v • x m (W i.val o)‖ / Real.sqrt (n:ℝ)}} < η := by
  let A := 1 + ∫ z : ℝ, z^4 ∂gaussianReal 0 1
  have hA : 0 < A := by
    have hp : 0 ≤ ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := integral_nonneg fun _ => by positivity
    dsimp [A]; linarith
  let e := η*δ*κ/(32*A)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [small e he,valid] with m hm hvalid
  let g := fun k : ℕ => (∫ z, M m k z ∂(Measure.pi (fun _ : Fin k => P))) / Real.sqrt (k:ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hm
  let B := ∑ j ∈ range K, |g (j+1)|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have head (j : ℕ) (hj : j<K) : g (j+1) ≤ B := (le_abs_self _).trans
    (single_le_sum (f:=fun j => |g (j+1)|) (fun _ _ => abs_nonneg _) (mem_range.mpr hj))
  have tail (j : ℕ) (hj : K ≤ j) : g (j+1) ≤ e := (hK _ (hj.trans (Nat.le_succ j))).le
  have hhead : Tendsto (fun n : ℕ => B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop fourthRoot_nat_tendsto :
      Tendsto (fun n : ℕ => 4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) atTop (𝓝 0)).const_mul B)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1,hhead.eventually_lt_const (show 0 < e*4 by positivity)] with n hn hnpos hnhead
  have hs : 0<n := by omega
  have mean (k : ℕ) (h : 0 < k) : (∫ z, M m k z ∂(Measure.pi (fun _ : Fin k => P))) ≤
       Real.sqrt (k:ℝ) * g k := by
    have hk : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast h)
    dsimp [g]
    apply le_of_eq
    field_simp
  have h := gaussian_conditional_tail_bound_ae μ (Q n) P W mW iid law hs hn (w n) (mw n) (hN n)
    (x m) (M m) (mM m) (fun k => (hvalid k).1) (fun k => (hvalid k).2) g mean he.le hB head tail hδ hκ
  apply h.trans_lt
  apply (div_lt_iff₀ hκ).mpr
  apply (div_lt_iff₀ hδ).mpr
  change 2 * (_ + e*4)*A < _
  have eid : e*(32*A) = η*δ*κ := by dsimp [e]; field_simp
  linear_combination (norm := (ring_nf; exact le_rfl)) 2 * (mul_lt_mul_of_pos_right hnhead hA) + 16 * (mul_pos he hA) + eid

/-- The outer conditional probability of a large normalized Gaussian
oscillation vanishes whenever the ordinary normalized prefix means vanish
in the iterated grid/sample limit. No rates in either index are required. -/
theorem gaussian_conditional_oscillation_from_prefix_means_ae
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : Measure O)
    (Q : ∀ n, Measure (V n)) (P : Measure S)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ)
    (law : ∀ j, μ.map (W j) = P) (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (x : ℕ → S → E) (M : ℕ → (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ m k, Measurable (M m k)) (iM : ∀ m k, Integrable (M m k) (Measure.pi (fun _ : Fin k => P)))
    (upper : ∀ m k, ∀ᵐ z ∂(Measure.pi (fun _ : Fin k => P)), ‖∑ j, x m (z j)‖ ≤ M m k z)
    (small : ∀ ε > (0:ℝ), ∀ᶠ m in atTop, ∀ᶠ k in atTop,
      (∫ z, M m k z ∂(Measure.pi (fun _ : Fin k => P))) / Real.sqrt (k:ℝ) < ε)
    {δ κ η : ℝ} (hδ : 0<δ) (hκ : 0<κ) (hη : 0<η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real {o | κ < (Q n).real {v |
      δ < ‖∑ i, w n i v • x m (W i.val o)‖ / Real.sqrt (n:ℝ)}} < η :=
  gaussian_conditional_oscillation_from_eventual_prefix_means_ae μ Q P W mW iid law w mw hN x M mM
    (Eventually.of_forall fun m k => ⟨iM m k,upper m k⟩) small hδ hκ hη

/-- The outer conditional probability of a large normalized Gaussian
oscillation vanishes whenever the ordinary normalized prefix means vanish
in the iterated grid/sample limit. No rates in either index are required. -/
theorem gaussian_conditional_oscillation_from_prefix_means
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : Measure O)
    (Q : ∀ n, Measure (V n)) (P : Measure S)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ j, Measurable (W j)) (iid : iIndepFun W μ)
    (law : ∀ j, μ.map (W j) = P) (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (x : ℕ → S → E) (M : ℕ → (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ m k, Measurable (M m k)) (iM : ∀ m k, Integrable (M m k) (Measure.pi (fun _ : Fin k => P)))
    (upper : ∀ m k z, ‖∑ j, x m (z j)‖ ≤ M m k z)
    (small : ∀ ε > (0:ℝ), ∀ᶠ m in atTop, ∀ᶠ k in atTop,
      (∫ z, M m k z ∂(Measure.pi (fun _ : Fin k => P))) / Real.sqrt (k:ℝ) < ε)
    {δ κ η : ℝ} (hδ : 0<δ) (hκ : 0<κ) (hη : 0<η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real {o | κ < (Q n).real {v |
      δ < ‖∑ i, w n i v • x m (W i.val o)‖ / Real.sqrt (n:ℝ)}} < η :=
  gaussian_conditional_oscillation_from_prefix_means_ae μ Q P W mW iid law w mw hN x M mM iM
    (fun m k => ae_of_all _ (upper m k)) small hδ hκ hη

end DRSelection.DonskerMultiplier
