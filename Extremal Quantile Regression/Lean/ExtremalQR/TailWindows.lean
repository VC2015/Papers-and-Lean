import ExtremalQR.EmpiricalArrivalIntegrals

/-! The left endpoint in the first two tail domains corresponds to zero
intensity time. Below the lower breakpoint, the centered hinge is constant
in the response. This gives a continuous extension through zero. The upper
breakpoint determines a finite horizon in each of the three tail domains. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.Extreme
noncomputable section

/-- A response in intensity time, extended past the lower endpoint without
altering any of the hinges. Beyond a common upper time, all hinges vanish. -/
structure TailWindow (J : ℝ → ℝ) (lo hi : ℝ) where
  extension : ℝ → ℝ
  horizon : ℝ
  positive : 0 < horizon
  continuous : Continuous extension
  agrees : ∀ r > 0, extension r = J r ∨ (extension r ≤ lo ∧ J r ≤ lo)
  above : ∀ r, horizon ≤ r → hi ≤ extension r

private def clippedWindow (J : ℝ → ℝ) (lo hi c T : ℝ) (hc : 0 < c) (hT : 0 < T)
    (cont : ∀ r, 0 < r → ContinuousAt J r) (mono : MonotoneOn J (Ioi 0))
    (left : J c ≤ lo) (right : hi ≤ J T) : TailWindow J lo hi where
  extension r := J (max r c)
  horizon := T
  positive := hT
  continuous := continuous_iff_continuousAt.mpr fun r => by
    change ContinuousAt (J ∘ (fun y : ℝ => max y c)) r
    have hf : ContinuousAt (fun y : ℝ => max y c) r := (continuous_id.max continuous_const).continuousAt
    exact Filter.Tendsto.comp (g := J) (f := fun y : ℝ => max y c)
      (cont _ (hc.trans_le (le_max_right r c))) hf
  agrees r hr := by
    rcases le_total c r with h | h
    · exact Or.inl (by rw [max_eq_left h])
    · exact Or.inr ⟨by rwa [max_eq_right h],(mono hr hc h).trans left⟩
  above r hr := right.trans (mono hT (hc.trans_le (le_max_right r c)) (hr.trans (le_max_left _ _)))

def gumbelWindow (lo hi : ℝ) : TailWindow Real.log lo hi :=
  clippedWindow _ lo hi (Real.exp lo) (Real.exp hi) (Real.exp_pos _) (Real.exp_pos _)
    (fun _ h => Real.continuousAt_log h.ne') Real.strictMonoOn_log.monotoneOn
    (Real.log_exp _).le (Real.log_exp _).ge

def frechetWindow (ξ lo hi : ℝ) (hξ : 0 < ξ) (hl : lo < 0) (hh : hi < 0) :
    TailWindow (fun r => -(r ^ (-ξ))) lo hi := by
  let c := (-lo) ^ (-ξ)⁻¹
  let T := (-hi) ^ (-ξ)⁻¹
  refine clippedWindow _ lo hi c T (Real.rpow_pos_of_pos (neg_pos.mpr hl) _)
    (Real.rpow_pos_of_pos (neg_pos.mpr hh) _) (fun r hr => (Real.continuousAt_rpow_const r _ (.inl hr.ne')).neg) ?_ ?_ ?_
  · intro p hp q _ hpq
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hp hpq (neg_nonpos.mpr hξ.le))
  · change -(((-lo) ^ (-ξ)⁻¹) ^ (-ξ)) ≤ lo
    rw [Real.rpow_inv_rpow (neg_nonneg.mpr hl.le) (neg_ne_zero.mpr hξ.ne'),neg_neg]
  · change hi ≤ -(((-hi) ^ (-ξ)⁻¹) ^ (-ξ))
    rw [Real.rpow_inv_rpow (neg_nonneg.mpr hh.le) (neg_ne_zero.mpr hξ.ne'),neg_neg]

def weibullWindow (ξ lo hi : ℝ) (hξ : ξ < 0) :
    TailWindow (fun r => r ^ (-ξ)) lo hi where
  extension r := (max r 0) ^ (-ξ)
  continuous := (Real.continuous_rpow_const (neg_nonneg.mpr hξ.le)).comp (continuous_id.max continuous_const)
  horizon := (max hi 1) ^ (-ξ)⁻¹
  positive := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)) _
  agrees r hr := Or.inl (by rw [max_eq_left hr.le])
  above r hr := by
    apply (le_max_left hi 1).trans
    calc
      max hi 1 = (((max hi 1) ^ (-ξ)⁻¹) ^ (-ξ)) := (Real.rpow_inv_rpow
        (zero_le_one.trans (le_max_right _ _)) (neg_ne_zero.mpr hξ.ne)).symm
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
        (hr.trans (le_max_left _ _)) (neg_nonneg.mpr hξ.le)

/-- Extend the marked hinge to all real arrival times. The taper affects
only negative times. Hence the extension agrees at each actual arrival
and has a deterministic compact support when the mark support is compact. -/
theorem marked_cut_window {D : Type*} [TopologicalSpace D] {J : ℝ → ℝ}
    {lo hi : ℝ} (win : TailWindow J lo hi) (K v : D → ℝ) (cK : Continuous K)
    (cv : Continuous v) (hK : ∀ x, 0 < K x) (M : ℝ) (hM : 0 < M) (boundK : ∀ x, K x ≤ M)
    (δ : ℝ) (low : ∀ x, lo ≤ v x) (high : ∀ x, v x ≤ hi) (dl : lo ≤ -δ) (dh : -δ ≤ hi) :
    ∃ g : ℝ × D → ℝ, Continuous g ∧ 0 < M*win.horizon ∧
      (∀ r > 0, ∀ x, g (r,x) = cutHinge δ (J (r/K x)) (v x)) ∧
      (∀ y : ℝ × D, y.1 ∉ Icc (-1) (M*win.horizon) → g y = 0) := by
  let taper := fun r : ℝ => min 1 (max 0 (r+1))
  let g := fun y : ℝ × D => taper y.1 * cutHinge δ (win.extension (y.1/K y.2)) (v y.2)
  have ct : Continuous taper := by dsimp [taper]; fun_prop
  refine ⟨g,(ct.comp continuous_fst).mul ((cutHinge_continuous δ).comp
    ((win.continuous.comp (continuous_fst.div (cK.comp continuous_snd) (fun y => (hK y.2).ne'))).prodMk
      (cv.comp continuous_snd))),mul_pos hM win.positive,?_,?_⟩
  · intro r hr x
    have one : taper r = 1 := min_eq_left ((show 1 ≤ r+1 by linarith).trans (le_max_right _ _))
    simp only [g,one,one_mul]
    rcases win.agrees _ (div_pos hr (hK x)) with same | ⟨ha,hb⟩
    · rw [same]
    · rw [cutHinge_left _ _ _ (ha.trans (low x)) (ha.trans dl),
        cutHinge_left _ _ _ (hb.trans (low x)) (hb.trans dl)]
  · rintro ⟨r,x⟩ outside
    change r ∉ Icc (-1) (M*win.horizon) at outside
    by_cases h : r < -1
    · have zero : taper r = 0 := by simp [taper,max_eq_left (show r+1 ≤ 0 by linarith)]
      simp [g,zero]
    · have upper : M*win.horizon < r := lt_of_not_ge fun hr => outside ⟨le_of_not_gt h,hr⟩
      have tail := win.above (r/K x) ((le_div_iff₀ (hK x)).mpr (by
        rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (boundK x) win.positive.le).trans upper.le))
      simp [g,cutHinge_right _ _ _ ((high x).trans tail) (dh.trans tail)]

end
end ExtremalQR.Extreme
