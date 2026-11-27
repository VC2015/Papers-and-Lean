import GaussianChain

/-! # Local Gaussian oscillation on empirical score arrays

Two nearby scores first move to their respective grid points. The fine
chains are controlled simultaneously for all scores. At most one additional
coarse edge between these grid points is needed. -/
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets
variable {Ω T : Type*} [MeasurableSpace Ω]

noncomputable def oscillationRate (d : ℕ) (R : ℝ) (K : ℕ) :=
  2*tailRate d R K + (4*R*weight K)*charge d K

noncomputable def oscillationFailure (K : ℕ) := tailProbability K + weight K

theorem oscillationRate_zero (d : ℕ) (R : ℝ) : Tendsto (oscillationRate d R) atTop (𝓝 0) := by
  have h := ((tailRate_zero d R).const_mul 2).add ((rate_summable d).tendsto_atTop_zero.const_mul (4*R))
  change Tendsto (fun K => 2*tailRate d R K + (4*R*weight K)*charge d K) atTop (𝓝 0)
  simpa only [mul_assoc,mul_zero,add_zero] using h

theorem oscillationFailure_zero : Tendsto oscillationFailure atTop (𝓝 0) := by
  simpa only [oscillationFailure,add_zero] using tailProbability_zero.add weight_summable.tendsto_atTop_zero

private theorem card_step (d k : ℕ) : Fintype.card (Level d k) ≤ Fintype.card (Level d (k+1)) := by
  simp only [mesh_count]
  have h : 2^k ≤ 2^(k+1) := by rw [pow_succ]; omega
  gcongr

/-- On a fixed sample, the probability of an oscillation above the stated
modulus over pairs at empirical distance at most R·2⁻ᴷ is bounded by a
quantity tending to zero with K. Both bounds are independent of sample size. -/
theorem projection_local_oscillation (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (Z : (Fin N → ℝ) → Ω → ℝ) (control : ProjectionControl Q Z)
    (d : ℕ) (f : T → Fin N → ℝ) (g : (k : ℕ) → Level d k → Fin N → ℝ)
    (π : (k : ℕ) → T → Level d k) (R : ℝ) (hR : 0 < R)
    (close : ∀ k t, sampleSq (g k (π k t)-f t) ≤ (R*weight k)^2)
    (K : ℕ) :
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
      oscillationRate d R K < |Z (f t) ω-Z (f s) ω|} ≤ oscillationFailure K := by
  classical
  let r := R*weight K
  let σ := 4*R*weight K
  let V := fun j => Z (g K j)
  let used (j : Level d K × Level d K) := ∃ t s, π K t = j.1 ∧ π K s = j.2 ∧ sampleSq (f t-f s) ≤ r^2
  let bad (j : Level d K × Level d K) : Set Ω := if used j then
    {ω | σ*charge d K < |V j.1 ω-V j.2 ω|} else ∅
  let coarse : Set Ω := ⋃ j, bad j
  let fine : Set Ω := {ω | ∃ t, tailRate d R K < |Z (f t) ω-V (π K t) ω|}
  have fineprob : Q.real fine ≤ tailProbability K := projection_net_tail Q Z control d f g π R hR close K
  have each (j : Level d K × Level d K) : Q.real (bad j) ≤
      weight K / Fintype.card (Level d K × Level d (K+1)) := by
    by_cases hj : used j
    · obtain ⟨t,s,ht,hs,near⟩ := hj
      have clt := close K t
      have cls := close K s
      rw [ht] at clt
      rw [hs,sampleSq_symm] at cls
      have e : sampleSq (g K j.1-g K j.2) ≤ σ^2 := by
        have a := sampleSq_triangle (g K j.1) (f t) (g K j.2)
        have b := sampleSq_triangle (f t) (f s) (g K j.2)
        dsimp [r] at near
        dsimp [σ]
        nlinarith only [a,b,clt,cls,near,sq_nonneg (R*weight K)]
      have probs := control.tail (g K j.1) (g K j.2) σ (charge d K)
        (mul_pos (mul_pos (by norm_num) hR) (weight_pos _)) e
      have hu : used j := ⟨t,s,ht,hs,near⟩
      simp only [bad,if_pos hu,V]
      exact probs.trans (edge_allocation d K)
    · simp only [bad,if_neg hj,measureReal_empty]
      exact div_nonneg (weight_pos _).le (Nat.cast_nonneg _)
  have coarseprob : Q.real coarse ≤ weight K := by
    apply (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun j _ => each j).trans ?_)
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have dom : (Fintype.card (Level d K × Level d K) : ℝ) ≤
        Fintype.card (Level d K × Level d (K+1)) := by
      have h : Fintype.card (Level d K × Level d K) ≤ Fintype.card (Level d K × Level d (K+1)) := by
        rw [Fintype.card_prod (Level d K) (Level d K),Fintype.card_prod (Level d K) (Level d (K+1))]
        exact Nat.mul_le_mul_left _ (card_step d K)
      exact_mod_cast h
    have pos : 0 < (Fintype.card (Level d K × Level d (K+1)) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (mul_le_mul_of_nonneg_right dom (div_nonneg (weight_pos _).le pos.le)).trans
      (le_of_eq (mul_div_cancel₀ _ pos.ne'))
  apply ((measureReal_mono (μ:=Q) (s₂:=fine ∪ coarse) ?_).trans (measureReal_union_le _ _)).trans
    (add_le_add fineprob coarseprob)
  rintro ω ⟨t,s,near,exceed⟩
  by_cases hf : ω ∈ fine
  · exact Or.inl hf
  right
  let j : Level d K × Level d K := (π K t,π K s)
  have hj : used j := ⟨t,s,rfl,rfl,near⟩
  refine mem_iUnion.2 ⟨j,?_⟩
  simp only [bad,if_pos hj,mem_setOf_eq]
  have nbad (h : T) : |Z (f h) ω - V (π K h) ω| ≤ tailRate d R K :=
    le_of_not_gt fun hx => hf ⟨h,hx⟩
  have rev := nbad s
  rw [abs_sub_comm] at rev
  have t1 := abs_sub_le (Z (f t) ω) (V (π K t) ω) (Z (f s) ω)
  have t2 := abs_sub_le (V (π K t) ω) (V (π K s) ω) (Z (f s) ω)
  change 2*tailRate d R K+σ*charge d K < _ at exceed
  change σ*charge d K < |V (π K t) ω - V (π K s) ω|
  linarith only [exceed,nbad t,rev,t1,t2]

theorem gaussian_local_oscillation (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hG : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (d : ℕ) (f : T → Fin N → ℝ) (g : (k : ℕ) → Level d k → Fin N → ℝ)
    (π : (k : ℕ) → T → Level d k) (R : ℝ) (hR : 0 < R)
    (close : ∀ k t, sampleSq (g k (π k t)-f t) ≤ (R*weight k)^2)
    (K : ℕ) :
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
      oscillationRate d R K < |projection (f t) w ω-projection (f s) w ω|} ≤ oscillationFailure K :=
  projection_local_oscillation Q _ (gaussian_projectionControl Q hN w hw hi hG) d f g π R hR close K

end DRSelection.FCLT.Chaining
