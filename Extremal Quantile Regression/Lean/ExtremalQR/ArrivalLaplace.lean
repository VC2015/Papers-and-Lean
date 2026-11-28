import ExtremalQR.ArrivalPointMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section

private theorem exp_path_product {D : Type*} (g : ℝ → D → ℝ) (T : ℝ) (ht : 0 ≤ T)
    (z : ℕ → ℝ × D) (nn : ∀ i, 0 ≤ (z i).1)
    (grow : Tendsto (fun n => markedArrivalTime z (n+1)) atTop atTop)
    (off : ∀ t > T, ∀ x, g t x = 0) :
    (∑' n : ℕ, arrivalWeight (fun t x => Real.exp (-g t x)) T n 0 (fun i => z i.val)) =
      Real.exp (-(∑' i, g (markedArrivalTime z (i+1)) (z i).2)) := by
  classical
  let S := markedArrivalTime z
  have mono : Monotone S := monotone_nat_of_le_succ fun i => by simp [S,markedArrivalTime,Finset.sum_range_succ,nn]
  have exit := (grow.eventually_gt_atTop T).exists
  let N := windowSize (fun i => S (i+1)) T
  have hn := (windowSize_eq T exit N).mp rfl
  have before : S N ≤ T := by
    cases eq : N with
    | zero => simpa [S,markedArrivalTime] using ht
    | succ j => exact hn.2 j (by omega)
  have prod (n) := arrivalWeight_path (fun t x => Real.exp (-g t x)) 0 T ht n z nn
  simp only [zero_add] at prod
  change ∀ n, _ = (if S n ≤ T ∧ T < S (n+1) then ∏ i ∈ Finset.range n, Real.exp (-g (S (i+1)) (z i).2) else 0) at prod
  rw [tsum_eq_single N,prod,if_pos (show S N ≤ T ∧ T < S (N+1) from ⟨before,hn.1⟩),
    ← Real.exp_sum,Finset.sum_neg_distrib,← stopped_eq_infinite g T z nn exit off]
  · rfl
  · intro j hj
    rw [prod,if_neg]
    intro h
    rcases lt_or_gt_of_ne hj with less|more
    · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt less)).trans before)) h.2
    · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt more)).trans h.1)) hn.1

set_option maxHeartbeats 1200000 in
/-- In the coordinate s=h(u), the canonical point measure has the
Poisson Laplace functional with intensity ds K(x) dF_X(x). -/
theorem marked_point_laplace {Ω D : Type*} [MeasurableSpace Ω] [MetricSpace D] [CompactSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (R : Measure Ω) [IsProbabilityMeasure R] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y R)
    (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (mK : Measurable K) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (f : (ℝ≥0 × D) →C_c ℝ) (pos : ∀ z, 0 ≤ f z) :
    (∫ w, Real.exp (-(arrivalPointMeasure K pK H bound (fun j => Y j w)).eval f) ∂ R) =
      Real.exp (∫ x, K x * (∫ s in Ioi (0:ℝ), Real.exp (-f (s.toNNReal,x))-1) ∂ μ) := by
  classical
  obtain ⟨b,hb⟩ := (f.hasCompactSupport.image (NNReal.continuous_coe.comp continuous_fst)).bddAbove
  let T := (max b 0+1)*(max H 0+1)
  have ht : 0 < T := by dsimp [T]; positivity
  let g := fun (t : ℝ) x => f ((t/K x).toNNReal,x)
  let q := fun (t : ℝ) x => Real.exp (-g t x)
  have mg : Measurable (Function.uncurry g) := f.continuous.measurable.comp
    ((measurable_real_toNNReal.comp (measurable_fst.div (mK.comp measurable_snd))).prodMk measurable_snd)
  have mq : Measurable (Function.uncurry q) := mg.neg.exp
  have cq (x) : Continuous (fun t => q t x) := Real.continuous_exp.comp (f.continuous.comp
    ((continuous_real_toNNReal.comp (continuous_id.div_const (K x))).prodMk (continuous_const (y := x)))).neg
  have bq (t x) : q t x ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pos _))⟩
  have off (t : ℝ) (large : T < t) (x : D) : g t x = 0 := by
    apply not_ne_iff.mp
    intro nz
    have mem : ((t/K x).toNNReal,x) ∈ Function.support f := nz
    have small : ((t/K x).toNNReal:ℝ) ≤ b := hb (mem_image_of_mem _ (subset_tsupport f mem))
    have h := (div_le_iff₀ (pK x)).mp ((Real.le_coe_toNNReal _).trans small)
    have h' := mul_le_mul_of_nonneg_right (le_max_left b 0) (pK x).le
    have h'' := mul_le_mul_of_nonneg_left ((bound x).trans (le_max_left H 0)) (le_max_right b 0)
    dsimp [T] at large
    nlinarith [le_max_right b 0,le_max_right H 0]
  have raw := marked_arrival_functional R μ Y mY ind law q mq cq bq 0 T ht.le
  have L := integral_congr_ae (μ := R) (f := fun w => Real.exp (-(arrivalPointMeasure K pK H bound (fun j => Y j w)).eval f))
    (g := fun w => ∑' n, arrivalWeight q T n 0 (fun i => Y i.val w)) (by
      filter_upwards [arrivalPointMeasure_representation R μ Y mY ind law K pK H bound,marked_arrival_paths R μ Y mY ind law]
        with w rep path
      rw [rep.2.2 f]
      exact (exp_path_product g T ht.le _ (fun i => (path.1 i).le) path.2 off).symm)
  rw [L,raw]
  apply congrArg Real.exp
  let S := volume.restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure S := by dsimp [S]; infer_instance
  have iq : Integrable (Function.uncurry q) (S.prod μ) := (integrable_const (1:ℝ)).mono' mq.aestronglyMeasurable
    (ae_of_all _ fun z => by change ‖q z.1 z.2‖ ≤ 1; rw [Real.norm_of_nonneg (bq _ _).1]; exact (bq _ _).2)
  have iqx (x) : Integrable (fun t => q t x) S := (integrable_const (1:ℝ)).mono' (cq x).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa [Real.norm_of_nonneg (bq t x).1] using (bq t x).2)
  have eq (x) : (∫ t, q t x - 1 ∂ S) = K x * ∫ s in Ioi (0:ℝ), Real.exp (-f (s.toNNReal,x))-1 := by
    calc
      _ = ∫ t in Ioi (0:ℝ), q t x - 1 := by
        symm
        apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (f := fun t => q t x - 1) (μ := volume) measurableSet_Ioi (Ioc_subset_Ioi_self (b := T))
        intro t h
        have lt : T < t := lt_of_not_ge fun small => h.2 ⟨h.1,small⟩
        simp [q,off t lt x]
      _ = _ := by
        simpa [q,g,div_eq_mul_inv,mul_comm,smul_eq_mul] using integral_comp_mul_left_Ioi
          (fun t : ℝ => Real.exp (-f (t.toNNReal,x))-1) 0 (inv_pos.mpr (pK x))
  rw [intervalIntegral.integral_of_le ht.le,sub_zero]
  change (∫ t, ∫ x, q t x ∂ μ ∂ S) - T = _
  rw [integral_integral_swap iq]
  have ic : (∫ _ : ℝ, (1:ℝ) ∂ S) = T := by simp [S,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal ht.le]
  have iavg : Integrable (fun x => ∫ t, q t x ∂ S) μ := iq.swap.integral_prod_left
  calc
    _ = ∫ x, ((∫ t, q t x ∂ S)-T) ∂ μ := by rw [integral_sub iavg (integrable_const T),integral_const]; simp
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by rw [← eq x,integral_sub (iqx x) (integrable_const _),ic])
end
end ExtremalQR.PointProcess
