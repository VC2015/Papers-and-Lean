import ExtremalQR.DiscardedScoreBlocks
import ExtremalQR.LindebergTransform
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

/-- Characteristic-function CLT for a stationary triangular array of
centered scores. Its inputs are lag moments and the truncated moment
of one contiguous block. The gaps, product approximation and Gaussian
limit for the independent-block transform are all derived here. -/
theorem stationary_block_clt {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → X) (mZ : ∀ i, Measurable (Z i))
    (stat : ∀ j, P.map (fun w i => Z (j+i) w) = P.map (fun w i => Z i w))
    (f : ℕ → X → ℝ) (mf : ∀ n, Measurable (f n)) (p : ℕ → ℝ) (pos : ∀ᶠ n in atTop, 0 < p n)
    (lp : ∀ n i, MemLp (f n ∘ Z i) 2 P) (mean : ∀ᶠ n in atTop, ∀ i, ∫ w, f n (Z i w) ∂P = 0)
    (v : ℕ → ℕ → ℝ) (mom : ∀ n s, (∫ w, f n (Z 0 w)*f n (Z s w) ∂P) = v n s)
    (D : ℝ) (diag : Tendsto (fun n => v n 0/p n) atTop (𝓝 D))
    (off : Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |v n s|)/p n) atTop (𝓝 0))
    (M φ : ℝ) (hm : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ i s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+s))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (lind : ∀ (b : ℕ → ℕ), (∀ᶠ n in atTop, 0 < b n) → Tendsto (fun n : ℕ => (b n:ℝ)^3/n) atTop (𝓝 0) →
      ∀ ε > 0, Tendsto (fun n : ℕ => (∫ w, if ε*Real.sqrt (n*p n) < |∑ i ∈ Finset.range (b n), f n (Z i w)|
        then (∑ i ∈ Finset.range (b n), f n (Z i w))^2 else 0 ∂P)/((b n:ℝ)*p n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp ((((∑ i ∈ Finset.range n, f n (Z i w))/Real.sqrt (n*p n):ℝ):ℂ)*Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (((-D/2:ℝ):ℂ)))) := by
  obtain ⟨b,g,bt,gt,cube,_,kt,cover,decouple⟩ := score_block_lengths φ rate
  let k := fun n => n/(b n+g n)
  let s := fun n : ℕ => Real.sqrt (n*p n)
  let raw := fun n (J : Finset ℕ) w => ∑ i ∈ J, f n (Z i w)
  let V := fun n J w => raw n J w/s n
  let B := fun n => Finset.range (b n)
  let R := fun n => keptDates (k n) (b n) (g n)
  let G := fun n => Finset.range n \ R n
  have sub n : R n ⊆ Finset.range n := kept_dates_subset _ _ _
  have sz n : (R n).card = k n*b n := kept_dates_card _ _ _
  have km : Tendsto (fun n => (k n:ℝ)*b n/n) atTop (𝓝 1) := cover
  have nn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := (eventually_gt_atTop (0:ℕ)).mono fun n h => by exact_mod_cast h
  have bp := bt.eventually_gt_atTop 0
  have sp : ∀ᶠ n in atTop, 0 < s n := (nn.and pos).mono fun n h => Real.sqrt_pos.mpr (mul_pos h.1 h.2)
  have sq n (pn : 0 < p n) : (s n)^2 = (n:ℝ)*p n := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) pn.le)
  have ml n (J : Finset ℕ) : MemLp (raw n J) 2 P := memLp_finset_sum _ fun i _ => lp n i
  have mv n (J : Finset ℕ) : Measurable (V n J) := (Finset.measurable_sum _ fun i _ => (mf n).comp (mZ i)).div_const _
  have lv n J : MemLp (V n J) 2 P := by
    simpa only [V,div_eq_inv_mul] using (ml n J).const_mul (s n)⁻¹
  have lags n i j (h : i ≤ j) : (∫ w, f n (Z i w)*f n (Z j w) ∂P) = v n (j-i) :=
    (stationary_score_lags P Z mZ stat _ (mf n) i j h).trans (mom _ _)
  have subB : ∀ᶠ n in atTop, B n ⊆ Finset.range n := by
    filter_upwards [cube.eventually_lt_const zero_lt_one,nn,bp] with n cu np bn
    apply Finset.range_mono
    rw [div_lt_iff₀ np,one_mul] at cu
    have one : (1:ℝ) ≤ b n := by exact_mod_cast bn
    have h : (b n:ℝ) ≤ n := le_trans (by simpa using pow_le_pow_right₀ one (show 1 ≤ 3 by decide)) cu.le
    exact_mod_cast h
  have one : Tendsto (fun n => ((B n).card:ℝ)/(b n:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [bp] with n bn
    simp [B,bn.ne']
  have bl := subset_score_second P (fun n i => f n ∘ Z i) lp v lags p pos D diag off B subB
    (fun n => (b n:ℝ)) (bp.mono fun n h => Nat.cast_pos.mpr h) 1 one
  have blocksecond : Tendsto (fun n => (k n:ℝ)*(∫ w, (V n (B n) w)^2 ∂P)) atTop (𝓝 D) := by
    have lim := km.mul bl
    simp only [one_mul] at lim
    apply lim.congr'
    filter_upwards [bp,pos,nn] with n bn pn np
    change (k n:ℝ)*b n/n*((∫ w, (raw n (B n) w)^2 ∂P)/((b n:ℝ)*p n)) = _
    simp only [V,div_pow,integral_div,sq _ pn]
    field_simp [bn.ne',np.ne',pn.ne']; ring
  have gaussian := IntermediateScore.lindeberg_transform P (fun n => V n (B n)) (fun n => lv n _) (fun n => mv n _)
    (by
      filter_upwards [mean] with n hn
      have ig i : Integrable (fun w => f n (Z i w)) P := (lp n i).integrable one_le_two
      simp only [V,raw,integral_div,integral_finset_sum _ (fun i _ => ig i),hn,
        Finset.sum_const_zero,zero_div]) k kt D blocksecond (by
      intro ε he
      have lim := km.mul (lind b bp cube ε he)
      simp only [mul_zero] at lim
      apply lim.congr'
      filter_upwards [sp,bp,pos,nn] with n ps bn pn np
      let W := raw n (B n)
      have eq w : (if ε < |V n (B n) w| then (V n (B n) w)^2 else 0) =
          (if ε*s n < |W w| then (W w)^2 else 0)/(s n)^2 := by
        simp only [V,W,abs_div,abs_of_pos ps,lt_div_iff₀ ps,div_pow]
        split <;> simp
      simp_rw [eq]; rw [integral_div,sq _ pn]
      change (k n:ℝ)*b n/n*((∫ w, if ε*s n < |W w| then (W w)^2 else 0 ∂P)/((b n:ℝ)*p n)) = _
      field_simp [bn.ne',pn.ne',np.ne']; ring)
  let ph := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
  let phi := fun n J => ∫ w, ph (V n J w) ∂P
  have kept : Tendsto (fun n => phi n (R n)-(phi n (B n))^(k n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => (16*M)*((k n:ℝ)*(g n:ℝ)^(-φ))) atTop (𝓝 0) by simpa using decouple.const_mul (16*M))
    filter_upwards [gt.eventually_gt_atTop 0] with n gn
    let u := fun x => f n x/s n
    let block := fun j w => ∑ i ∈ Finset.range (b n), u (Z (j*(b n+g n)+i) w)
    have fact := retained_block_transform P Z mZ u ((mf n).div_const _) (b n) (g n) _ (mul_nonneg hm (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun i => mix i (g n) gn) (k n)
    have left w : (∑ j ∈ Finset.range (k n), block j w) = V n (R n) w := by
      simp only [V,raw,R,kept_dates_sum,Finset.sum_div,block,u]
    let test := fun path : ℕ → X => ph (∑ i ∈ Finset.range (b n), u (path i))
    have mt : Measurable test := by
      exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum _ fun i _ => ((mf n).div_const _).comp (measurable_pi_apply i))).mul_const _)
    have same j : (∫ w, ph (block j w) ∂P) = phi n (B n) := by
      let shift := j*(b n+g n)
      have h := congrArg (fun Q : Measure (ℕ → X) => ∫ z, test z ∂Q) (stat shift)
      dsimp only at h
      rw [integral_map (measurable_pi_lambda _ fun i => mZ (shift+i)).aemeasurable mt.aestronglyMeasurable,
        integral_map (measurable_pi_lambda _ mZ).aemeasurable mt.aestronglyMeasurable] at h
      simpa only [phi,V,raw,B,Finset.sum_div] using h
    change ‖(∫ w, ph (∑ j ∈ Finset.range (k n), block j w) ∂P)-∏ j ∈ Finset.range (k n), ∫ w, ph (block j w) ∂P‖ ≤ _ at fact
    simp only [left,same,Finset.prod_const,Finset.card_range] at fact
    exact fact.trans_eq (by ring)
  have frac : Tendsto (fun n : ℕ => ((G n).card:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have lim := (tendsto_const_nhds (x := (1:ℝ))).sub km
    rw [sub_self] at lim
    apply lim.congr'
    filter_upwards [nn] with n np
    have c := Finset.card_le_card (sub n)
    simp only [sz,Finset.card_range] at c
    simp only [G,Finset.card_sdiff (sub n),sz,Finset.card_range,Nat.cast_sub c,Nat.cast_mul]
    field_simp
  have gap := subset_score_second P (fun n i => f n ∘ Z i) lp v lags p pos D diag off G
    (.of_forall fun _ => Finset.sdiff_subset) (fun n => (n:ℝ)) nn 0 frac
  simp only [zero_mul] at gap
  have subtract n w : V n (Finset.range n) w-V n (R n) w = V n (G n) w := by
    dsimp only [V,raw,G]; rw [← sub_div]; congr 1
    exact sub_eq_of_eq_add (Finset.sum_sdiff (sub n)).symm
  have rem := phase_difference_tendsto P (fun n => V n (Finset.range n)) (fun n => V n (R n))
    (fun n => mv n _) (fun n => mv n _) (fun n => by simp_rw [subtract]; exact (lv _ _).integrable_sq)
    (by
      simp_rw [subtract]
      apply gap.congr'
      filter_upwards [pos] with n pn
      simp only [V,div_pow,integral_div,sq _ pn,raw]; rfl)
  simpa only [phi,ph,V,raw,s,zero_add,sub_add_cancel] using rem.add (kept.add gaussian)
end
end ExtremalQR.PointProcess
