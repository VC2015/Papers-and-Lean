import ScoreGaussianOscillation

/-! The finite-threshold alternative does not require a density. A small
enough neighborhood cannot contain two distinct thresholds in the finite
set. Changes of the smooth coefficients are then bounded pointwise. -/
open Set MeasureTheory ProbabilityTheory Filter Finset
noncomputable section
universe u
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

theorem finite_threshold_gap (Y : Finset ℝ) :
    ∃ h > (0:ℝ), ∀ t ∈ Y, ∀ s ∈ Y, |t-s| ≤ h → t = s := by
  classical
  let A := ((Y ×ˢ Y).image fun x : ℝ × ℝ => |x.1-x.2|).filter (0 < ·)
  have inA {t s : ℝ} (ht : t ∈ Y) (hs : s ∈ Y) (neq : t ≠ s) : |t-s| ∈ A :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(t,s),mem_product.mpr ⟨ht,hs⟩,rfl⟩,abs_pos.mpr (sub_ne_zero.mpr neq)⟩
  by_cases nonempty : A.Nonempty
  · let a := A.min' nonempty
    have pos : 0 < a := (mem_filter.mp (A.min'_mem nonempty)).2
    refine ⟨a/2,half_pos pos,?_⟩
    intro t ht s hs near
    by_contra neq
    have le : a ≤ |t-s| := A.min'_le _ (inA ht hs neq)
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro t ht s hs _
    by_contra neq
    exact nonempty ⟨_,inA ht hs neq⟩

/-- The same-threshold empirical distance is small on every fixed data
array, including arrays with atoms. -/
theorem shared_threshold_metric {d N : ℕ} (hN : 0 < N)
    (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (L : ℝ) {t s : ScoreIndex d} {h : ℝ} (eq : t.2 = s.2)
    (coeff : ∀ i, |a t.1.val i-a s.1.val i| ≤ L*h ∧ |b t.1.val i-b s.1.val i| ≤ L*h) :
    sampleSq (scoreVector a b D Y t-scoreVector a b D Y s) ≤ (2*L*h)^2 := by
  classical
  have diff (i) : |scoreVector a b D Y t i-scoreVector a b D Y s i| ≤ 2*L*h := by
    obtain ⟨al,au⟩ := abs_le.mp (coeff i).1
    obtain ⟨bl,bu⟩ := abs_le.mp (coeff i).2
    by_cases ind : i ∈ D ∧ Y i ≤ s.2 <;>
      simp only [scoreVector,marked,eq,ind,and_self,if_true,if_false,add_zero,abs_le] <;>
      constructor <;> linarith only [al,au,bl,bu]
  have inequality := sum_le_sum (s:=univ) fun i _ => sq_le_sq' (abs_le.mp (diff i)).1 (abs_le.mp (diff i)).2
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ hn).2
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (N:ℝ)] using inequality

/-- For a finite threshold set, conditional equicontinuity in the original
coordinates holds on each fixed sample, with a single radius for all
samples. This includes the Gaussian and Rademacher multiplier projections. -/
theorem finite_threshold_score_modulus (d : ℕ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ys : Finset ℝ) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      {N : ℕ} (_ : 0 < N) (Z : (Fin N → ℝ) → Ω → ℝ) (_ : ProjectionControl Q Z)
      (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
      (_ : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Set.Icc 0 1) → (∀ i, z i ∈ Set.Icc 0 1) →
        ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
          |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
      (_ : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B),
      let f := scoreVector a b D Y
      Q.real {ω | ∃ t s, t.2 ∈ ys ∧ s.2 ∈ ys ∧ |t.2-s.2| ≤ h ∧
        (∀ i, |t.1.val i-s.1.val i| ≤ h) ∧ ε < |Z (f t) ω-Z (f s) ω|} < α := by
  obtain ⟨r,hr,uniform⟩ := uniform_projection_score_modulus.{u} d L B hL hB hε hα
  obtain ⟨gap,hgap,sep⟩ := finite_threshold_gap ys
  let h := min gap (r/(2*L+1))
  have den : 0 < 2*L+1 := by linarith
  have hpos : 0 < h := lt_min hgap (div_pos hr den)
  have small : 2*L*h ≤ r := by
    have le := (le_div_iff₀ den).mp (show h ≤ r/(2*L+1) from min_le_right _ _)
    linarith
  refine ⟨h,hpos,?_⟩
  intro Ω _ Q _ N hN Z ctrl a b D Y coeff bound
  apply lt_of_le_of_lt (measureReal_mono (μ:=Q) ?_) (uniform Q hN Z ctrl a b D Y coeff bound)
  rintro ω ⟨t,s,ht,hs,ynear,xnear,ex⟩
  have same := sep t.2 ht s.2 hs (ynear.trans (min_le_left _ _))
  have metric := shared_threshold_metric hN a b D Y L same (coeff _ _ t.1.prop s.1.prop h hpos.le xnear)
  exact ⟨t,s,metric.trans (sq_le_sq' (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL) hpos.le]) small),ex⟩

end DRSelection.FCLT.Chaining
