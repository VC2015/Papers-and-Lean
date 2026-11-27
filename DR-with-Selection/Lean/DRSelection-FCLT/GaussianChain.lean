import DyadicChain
import EntropyRates
import ProjectionControl

/-! # A conditional Gaussian chaining bound

For a fixed data array, Gaussian multipliers define random linear
functionals of its centered score vectors. Successive empirical-rank
nets control the variance of each realized edge. The total probability
and size of the omitted edges both tend to zero with the starting scale. -/
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets
variable {Ω T : Type*} [MeasurableSpace Ω]

noncomputable def edgeRate (d : ℕ) (R : ℝ) (k : ℕ) : ℝ := (2*R*weight k)*charge d k

theorem edgeRate_summable (d : ℕ) (R : ℝ) : Summable (edgeRate d R) := by
  change Summable (fun k => (2*R*weight k)*charge d k)
  simpa only [mul_assoc] using (rate_summable d).mul_left (2*R)

noncomputable def tailRate (d : ℕ) (R : ℝ) (K : ℕ) : ℝ := ∑' j, edgeRate d R (j+K)
noncomputable def tailProbability (K : ℕ) : ℝ := ∑' j, weight (j+K)

theorem tailRate_zero (d : ℕ) (R : ℝ) : Tendsto (tailRate d R) atTop (𝓝 0) :=
  tendsto_sum_nat_add (edgeRate d R)
theorem tailProbability_zero : Tendsto tailProbability atTop (𝓝 0) :=
  tendsto_sum_nat_add weight

theorem projection_net_tail (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (Z : (Fin N → ℝ) → Ω → ℝ) (control : ProjectionControl Q Z)
    (d : ℕ) (f : T → Fin N → ℝ) (g : (k : ℕ) → Level d k → Fin N → ℝ)
    (π : (k : ℕ) → T → Level d k) (R : ℝ) (hR : 0 < R)
    (close : ∀ k t, sampleSq (g k (π k t)-f t) ≤ (R*weight k)^2)
    (K : ℕ) :
    Q.real {ω | ∃ t, tailRate d R K < |Z (f t) ω -
      Z (g K (π K t)) ω|} ≤ tailProbability K := by
  have zeroW : Tendsto weight atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have limits (t : T) (ω : Ω) : Tendsto (fun k => Z (g k (π k t)) ω)
      atTop (𝓝 (Z (f t) ω)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨B,path⟩ := control.pathwise ω
    have vanish : Tendsto (fun k => (B*R)*weight k) atTop (𝓝 0) := by
      simpa using zeroW.const_mul (B*R)
    filter_upwards [vanish.eventually (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq]
    have b := path (g k (π k t)) (f t) (R*weight k) (mul_pos hR (weight_pos k)).le (close k t)
    exact b.trans_lt (by simpa only [←mul_assoc] using hk)
  have edges (k : ℕ) (t : T) :
      Q.real {ω | edgeRate d R k < |Z (g (k+1) (π (k+1) t)) ω -
        Z (g k (π k t)) ω|} ≤ weight k / Fintype.card (Level d k × Level d (k+1)) := by
    let a := g (k+1) (π (k+1) t)
    let b := g k (π k t)
    have hprev : sampleSq (f t - b) ≤ (R*weight k)^2 := by
      rw [sampleSq_symm]; exact close k t
    have hnxt := close (k+1) t
    change sampleSq (a-f t) ≤ _ at hnxt
    rw [weight_succ] at hnxt
    have dist : sampleSq (a-b) ≤ (2*R*weight k)^2 := by
      apply (sampleSq_triangle a (f t) b).trans
      nlinarith only [hnxt,hprev,sq_nonneg (R*weight k)]
    have edge := control.tail a b (2*R*weight k) (charge d k)
      (mul_pos (mul_pos (by norm_num) hR) (weight_pos _)) dist
    exact edge.trans (edge_allocation d k)
  suffices h : Q.real {ω | ∃ t, (∑' j, edgeRate d R (K+j)) < |Z (f t) ω -
        Z (g K (π K t)) ω|} ≤ ∑' j, weight (K+j) by
    simpa only [tailRate,tailProbability,Nat.add_comm K] using h
  apply countable_chain Q (fun j => Level d (K+j)) (fun j => π (K+j))
    (fun j i => Z (g (K+j) i)) (fun t => Z (f t))
    (fun j => edgeRate d R (K+j)) (fun j => weight (K+j))
  · intro j
    exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*R) (weight_pos _).le) (charge_nonneg _ _)
  · simpa only [Nat.add_comm K] using (summable_nat_add_iff K).2 (edgeRate_summable d R)
  · exact fun j => (weight_pos _).le
  · simpa only [Nat.add_comm K] using (summable_nat_add_iff K).2 weight_summable
  · intro t ω
    have funeq : (fun j : ℕ => K+j) = (fun j : ℕ => j+K) := funext (fun j => Nat.add_comm K j)
    have steps : Tendsto (fun j : ℕ => K+j) atTop atTop := funeq ▸ tendsto_add_atTop_nat K
    exact (limits t ω).comp steps
  · intro j t
    exact edges (K+j) t

theorem gaussian_net_tail (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hG : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (d : ℕ) (f : T → Fin N → ℝ) (g : (k : ℕ) → Level d k → Fin N → ℝ)
    (π : (k : ℕ) → T → Level d k) (R : ℝ) (hR : 0 < R)
    (close : ∀ k t, sampleSq (g k (π k t)-f t) ≤ (R*weight k)^2)
    (K : ℕ) :
    Q.real {ω | ∃ t, tailRate d R K < |projection (f t) w ω -
      projection (g K (π K t)) w ω|} ≤ tailProbability K :=
  projection_net_tail Q _ (gaussian_projectionControl Q hN w hw hi hG) d f g π R hR close K

end DRSelection.FCLT.Chaining
