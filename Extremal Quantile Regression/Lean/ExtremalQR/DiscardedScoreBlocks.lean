import ExtremalQR.BlockSecondMoments
import ExtremalQR.ScoreBlockLengths
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

def keptDates (k b g : ℕ) : Finset ℕ := (Finset.range k).biUnion fun j =>
  Finset.Ico (j*(b+g)) (j*(b+g)+b)

private theorem disjoint_chunks (b g : ℕ) {i j : ℕ} (ne : i ≠ j) :
    Disjoint (Finset.Ico (i*(b+g)) (i*(b+g)+b)) (Finset.Ico (j*(b+g)) (j*(b+g)+b)) := by
  have ord {u v : ℕ} (h : u < v) : u*(b+g)+b ≤ v*(b+g) := by
    have a := Nat.mul_le_mul_right (b+g) (show u+1 ≤ v from h)
    rw [Nat.succ_mul] at a; omega
  apply Finset.disjoint_left.mpr
  rintro x hx hy
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
  obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hy
  rcases lt_or_gt_of_ne ne with h | h
  · exact (not_lt_of_ge (ord h)) (h3.trans_lt h2)
  · exact (not_lt_of_ge (ord h)) (h1.trans_lt h4)

theorem kept_dates_card (k b g : ℕ) : (keptDates k b g).card = k*b := by
  rw [keptDates,Finset.card_biUnion (fun i _ j _ ne => disjoint_chunks b g ne)]
  simp

theorem kept_dates_subset (n b g : ℕ) : keptDates (n/(b+g)) b g ⊆ Finset.range n := by
  intro i hi
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
  have a := Nat.mul_le_mul_right (b+g) (show j+1 ≤ n/(b+g) from Finset.mem_range.mp hj)
  rw [Nat.succ_mul] at a
  have c := Nat.div_mul_le_self n (b+g)
  exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp h).2; omega)

theorem kept_dates_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k b g : ℕ) :
    ∑ i ∈ keptDates k b g, f i = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range b, f (j*(b+g)+i) := by
  rw [keptDates,Finset.sum_biUnion (fun i _ j _ ne => disjoint_chunks b g ne)]
  simp only [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

/-- Second moments for retained blocks and discarded dates. For a subset
occupying an asymptotic fraction θ, the normalized second moment has
limit θ times the single-observation limit. -/
theorem subset_score_second {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (lp : ∀ n i, MemLp (X n i) 2 P)
    (v : ℕ → ℕ → ℝ) (lags : ∀ n i j, i ≤ j → (∫ w, X n i w*X n j w ∂P) = v n (j-i))
    (p : ℕ → ℝ) (pos : ∀ᶠ n in atTop, 0 < p n) (D : ℝ)
    (diag : Tendsto (fun n => v n 0/p n) atTop (𝓝 D))
    (off : Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |v n s|)/p n) atTop (𝓝 0))
    (S : ℕ → Finset ℕ) (sub : ∀ᶠ n in atTop, S n ⊆ Finset.range n) (m : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (θ : ℝ) (size : Tendsto (fun n => ((S n).card:ℝ)/m n) atTop (𝓝 θ)) :
    Tendsto (fun n => (∫ w, (∑ i ∈ S n, X n i w)^2 ∂P)/(m n*p n)) atTop (𝓝 (θ*D)) := by
  let J := fun n => ∫ w, (∑ i ∈ S n, X n i w)^2 ∂P
  let e := fun n => (J n-(S n).card*v n 0)/(m n*p n)
  have err : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => 2*(((S n).card:ℝ)/m n)*((∑ s ∈ Finset.Ico 1 n, |v n s|)/p n)) atTop (𝓝 0) by simpa using (size.const_mul 2).mul off)
    filter_upwards [sub,pos,hm] with n sn pn mn
    dsimp only [e]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos mn pn),div_le_iff₀ (mul_pos mn pn)]
    apply (subset_second_error P _ (lp n) (v n) (lags n) n _ sn).trans_eq
    field_simp
  have lim := err.add (size.mul diag)
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [pos,hm] with n pn mn
  change e n+ _ = J n/_
  dsimp only [e]
  field_simp

private def ph (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

private theorem phase_difference (x y : ℝ) : ‖ph x-ph y‖ ≤ 2*|x-y| := by
  have eq : ph x-ph y = (ph (x-y)-1)*ph y := by
    dsimp [ph]; rw [sub_mul,one_mul,← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
  by_cases h : |x-y| ≤ 1
  · rw [eq,norm_mul,show ‖ph y‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    have he : ‖((x-y:ℝ):ℂ)*Complex.I‖ = |x-y| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (he ▸ h)).trans_eq (by rw [he])
  · apply (norm_sub_le _ _).trans
    simp only [ph,Complex.norm_exp_ofReal_mul_I]; linarith [le_of_not_ge h]

/-- An L²-negligible omitted score changes its characteristic function by
o(1), including when the retained and full sums are dependent. -/
theorem phase_difference_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x y : ℕ → Ω → ℝ) (mx : ∀ n, Measurable (x n)) (my : ∀ n, Measurable (y n))
    (ip : ∀ n, Integrable (fun w => (x n w-y n w)^2) P)
    (small : Tendsto (fun n => ∫ w, (x n w-y n w)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ w, Complex.exp ((x n w:ℂ)*Complex.I) ∂P) -
      (∫ w, Complex.exp ((y n w:ℂ)*Complex.I) ∂P)) atTop (𝓝 0) := by
  have ints (f : Ω → ℝ) (m : Measurable f) : Integrable (fun w => ph (f w)) P :=
    (integrable_const (1:ℝ)).mono' (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp m).mul_const _)).aestronglyMeasurable
      (.of_forall fun w => (Complex.norm_exp_ofReal_mul_I _).le)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/4
  have hd : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [small.eventually_lt_const (mul_pos hd hd)] with n hn
  rw [dist_zero_right]
  change ‖(∫ w, ph (x n w) ∂P)-(∫ w, ph (y n w) ∂P)‖ < ε
  rw [← integral_sub (ints _ (mx n)) (ints _ (my n))]
  apply (norm_integral_le_of_norm_le ((integrable_const (2*δ)).add (((ip n).div_const δ).const_mul 2)) ?_).trans_lt
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const (2*δ)) (((ip n).div_const δ).const_mul 2),integral_const_mul,integral_div,integral_const]
    simp only [measureReal_univ_eq_one,one_smul]
    have h := (div_lt_iff₀ hd).mpr hn
    simp only [integral_const_mul,integral_div]
    dsimp [δ] at *; linarith
  · apply ae_of_all
    intro w
    apply (phase_difference _ _).trans
    change 2*|x n w-y n w| ≤ 2*δ+2*((x n w-y n w)^2/δ)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases h : |x n w-y n w| ≤ δ
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd.le))
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg (x n w-y n w))
      rw [← sq,sq_abs] at hh
      exact ((le_div_iff₀ hd).mpr hh).trans (le_add_of_nonneg_left hd.le)
end
end ExtremalQR.PointProcess
