import ExtremalQR.RegressionBandCounts

/-! Removing the far lower response tail requires only a first moment for
rare hits. The bound holds without a response moment or temporal independence. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

theorem sample_lower_chart_negligible {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B → ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter) :
    ∀ ε > (0:ℝ), ∀ᶠ l : ℝ in atBot, ∀ᶠ n : ℕ in atTop,
      P.real {w | ∃ i < n, ((Z i w).1-A.center (q n))/A.scale (q n) ≤ A.shape l} < ε := by
  let cut := fun n s => A.center (q n)+A.scale (q n)*A.shape s
  let b : MarkedBand D := ⟨0,none,by simp,univ,MeasurableSet.univ⟩
  obtain ⟨ep,_⟩ := domain_marked_union ν μ G mG conditional A r q hq K H bounded r1
    (∅ : Finset Unit) (fun _ => b) (fun _ hi => by simp at hi)
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  have pos := (A.atQuantile r hp hq).scale_pos
  intro ε he
  have vanish : Tendsto (fun l => Real.exp l * ∫ x in univ, K x ∂μ) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (∫ x in univ, K x ∂μ) |>.congr (fun _ => mul_comm _ _)
  filter_upwards [vanish.eventually_lt_const he] with l hl
  filter_upwards [pos,(ep l univ MeasurableSet.univ).eventually_lt_const hl] with n hn small
  change 0 < A.scale (q n) at hn
  let E := Iic (cut n l) ×ˢ (univ : Set D)
  have eq : {w | ∃ i < n, ((Z i w).1-A.center (q n))/A.scale (q n) ≤ A.shape l} =
      ⋃ i ∈ Finset.range n, Z i ⁻¹' E := by
    ext w
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_range,Set.mem_preimage,E,
      Set.mem_prod,Set.mem_Iic,Set.mem_univ,and_true,div_le_iff₀ hn,cut]
    simp only [exists_prop]
    exact exists_congr fun i => and_congr_right fun _ => by rw [mul_comm (A.shape l)]; constructor <;> intro hh <;> linarith
  rw [eq]
  have prob (i) : P.real (Z i ⁻¹' E) = ν.real E := congrArg ENNReal.toReal
    ((marg i).measure_preimage ((measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet))
  exact (measureReal_biUnion_finset_le (μ := P) (Finset.range n) (fun i => Z i ⁻¹' E)).trans_lt
    (by simpa only [prob,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using small)

/-- On one event of probability one, every canonical arrival lies above
a common path-dependent lower chart cutoff. -/
theorem arrival_lower_chart_eventually {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (R : Measure Ω) [IsProbabilityMeasure R] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H) :
    ∀ᵐ w ∂ R, ∀ᶠ l : ℝ in atBot, ∀ i, l <
      Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2) := by
  filter_upwards [marked_arrival_paths R μ Y mY ind law] with w hw
  let S := markedArrivalTime (fun j => Y j w)
  have mono : Monotone S := monotone_nat_of_le_succ fun i => by
    simp only [S,markedArrivalTime,Finset.sum_range_succ,le_add_iff_nonneg_right]; exact (hw.1 i).le
  have pos : 0 < S 1 := by simpa [S,markedArrivalTime] using hw.1 0
  have hp : 0 < H := (pK _).trans_le (bound (Y 0 w).2)
  filter_upwards [eventually_lt_atBot (Real.log (S 1/H))] with l hl
  intro i
  apply hl.trans_le
  apply Real.log_le_log (div_pos pos hp)
  exact div_le_div₀ (pos.le.trans (mono (Nat.succ_le_succ (Nat.zero_le i)))) (mono (Nat.succ_le_succ (Nat.zero_le i))) (pK _) (bound _)
end
end ExtremalQR.PointProcess
