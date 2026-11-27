import GenericML.ComparisonFitBounds

/-! Uniform pathwise estimates on a set where the quantities bounded in
probability in Corollary J.1 have a common finite bound. -/
set_option maxHeartbeats 900000
namespace GenericML.ComparisonFit
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {g : ℕ}

private theorem unit_of_close {Q H : End E} (unit : IsUnit H) (small : ‖Q-H‖*‖Ring.inverse H‖ < 1) :
    IsUnit Q := by
  obtain ⟨u, rfl⟩ := unit
  by_cases htr : Subsingleton E
  · letI := htr
    rw [Subsingleton.elim Q 1]
    exact isUnit_one
  letI := not_subsingleton_iff_nontrivial.mp htr
  rw [Ring.inverse_unit] at small
  exact (u.ofNearby Q (by rw [←one_div]; exact (lt_div_iff₀ (Units.norm_pos u⁻¹)).mpr small)).isUnit

/-- Once `B` bounds the tight quantities, the constants in this modulus
depend only on `B` and the contrast. -/
private def shiftBound (B : ℝ) := B*(B+1)
private def changeBound (B : ℝ) := B+B^3
private def scaleBound (A B : ℝ) := 2*A*B^2*shiftBound B + A*B + A*B^3

private theorem pathBounds (a : E →L[ℝ] ℝ) (f h : Fit E g) {B t : ℝ}
    (hB : 1 ≤ B) (ht : 0 ≤ t) (ht1 : t ≤ 1) (reg : t*B < 1)
    (hg : 0 < root g) (growing : (root g)⁻¹ ≤ t)
    (refpos : 0 < h.scale a) (bi : ‖f.inv‖ ≤ B) (bj : ‖h.inv‖ ≤ B)
    (refSum : ‖h.score‖ ≤ B) (refRms : rms h.u ≤ B)
    (bk : ∀ i, ‖f.K i‖ ≤ B) (bl : ∀ i, ‖h.K i‖ ≤ B)
    (oldGram : ‖f.gram-h.gram‖ ≤ t) (sumDiff : ‖f.score-h.score‖ ≤ t)
    (msDiff : rms (fun i => f.u i-h.u i) ≤ t) :
    |a f.scaled-a h.scaled| ≤ (‖a‖ * changeBound B)*t ∧
    |a h.scaled| ≤ ‖a‖ * shiftBound B ∧
    |f.scale a-h.scale a| ≤ scaleBound ‖a‖ B*t := by
  have bp : 0 ≤ B := by linarith
  have uh := h.unit_of_scale_pos a refpos
  have uf := unit_of_close uh ((mul_le_mul oldGram bj (norm_nonneg _) ht).trans_lt reg)
  have invDiff : ‖f.inv-h.inv‖ ≤ B*t*B := by
    rw [Fit.inv, Fit.inv, Ring.inverse_sub_inverse (iff_of_true uf uh)]
    have bounds := (norm_mul_le (Ring.inverse f.gram * (h.gram-f.gram)) (Ring.inverse h.gram)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    apply bounds.trans
    rw [norm_sub_rev h.gram]
    exact mul_le_mul (mul_le_mul bi oldGram (norm_nonneg _) bp) bj (norm_nonneg _) (mul_nonneg bp ht)
  have sumF : ‖f.score‖ ≤ B+1 := by linarith [norm_sub_norm_le f.score h.score]
  have ubF : ‖f.scaled‖ ≤ shiftBound B := by
    rw [f.normal_equation uf]
    exact (f.inv.le_opNorm _).trans (mul_le_mul bi sumF (norm_nonneg _) bp)
  have ubH : ‖h.scaled‖ ≤ shiftBound B := by
    rw [h.normal_equation uh]
    exact (h.inv.le_opNorm _).trans (mul_le_mul bj (refSum.trans (by linarith)) (norm_nonneg _) bp)
  have smallShift (j : Fit E g) (hh : ‖j.scaled‖ ≤ shiftBound B) : ‖j.shift‖ ≤ t*shiftBound B := by
    rw [j.shift_scaled hg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg)]
    exact mul_le_mul growing hh (norm_nonneg _) ht
  have coeff : ‖f.scaled-h.scaled‖ ≤ changeBound B*t := by
    rw [f.normal_equation uf,h.normal_equation uh]
    have eqn : f.inv f.score - h.inv h.score =
        f.inv (f.score-h.score) + (f.inv-h.inv) h.score := by simp
    rw [eqn]
    apply (norm_add_le _ _).trans
    have x := (f.inv.le_opNorm _).trans (mul_le_mul bi sumDiff (norm_nonneg _) bp)
    have y := ((f.inv-h.inv).le_opNorm _).trans (mul_le_mul invDiff refSum (norm_nonneg _) (by positivity))
    change ‖f.inv h.score-h.inv h.score‖ ≤ _ at y
    dsimp [changeBound]; linarith only [x,y]
  constructor
  · rw [←map_sub]
    have := (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left coeff (norm_nonneg _))
    simpa [mul_assoc,Real.norm_eq_abs] using this
  constructor
  · exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ubH (norm_nonneg _))
  · let rf := rms (fun i => a (f.inv (f.u i)))
    let rh := rms (fun i => a (h.inv (h.u i)))
    have projection (j : Fit E g) (ij : ‖j.inv‖ ≤ B) (kj : ∀ i, ‖j.K i‖ ≤ B)
        (sj : ‖j.scaled‖ ≤ shiftBound B) :
        |j.scale a-rms (fun i => a (j.inv (j.u i)))| ≤ ‖a‖*B*B*(t*shiftBound B) := by
      apply (j.rms_project a bp kj).trans
      gcongr
      exact smallShift j sj
    have left := projection f bi bk ubF
    have right := projection h bj bl ubH
    have raw := f.rms_raw h a
    have raw' : |rf-rh| ≤ ‖a‖*B*t + (‖a‖*(B*t*B))*B := by
      apply raw.trans
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left bi (norm_nonneg _)) msDiff
          (by unfold rms; positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left invDiff (norm_nonneg _)) refRms
          (by unfold rms; positivity) (by positivity)
    have tri := abs_sub_le (f.scale a) rf (h.scale a)
    have tri' := abs_sub_le rf rh (h.scale a)
    rw [abs_sub_comm rh (h.scale a)] at tri'
    change |f.scale a-rf| ≤ _ at left
    change |h.scale a-rh| ≤ _ at right
    dsimp only [scaleBound]
    linarith only [left,right,raw',tri,tri']

/-- Every fixed bound on the quantities bounded in probability gives a single
tolerance on the four vanishing discrepancies, uniform over both fits and
over the block count. The argument admits singular sample Grams off this set. -/
theorem uniformStudentizedComparison (a : E →L[ℝ] ℝ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ t > 0, ∀ {g : ℕ} (f h : Fit E g),
      0 < root g → (root g)⁻¹ ≤ t → 1/B ≤ h.scale a →
      ‖f.inv‖ ≤ B → ‖h.inv‖ ≤ B → ‖h.score‖ ≤ B → rms h.u ≤ B →
      (∀ i, ‖f.K i‖ ≤ B) → (∀ i, ‖h.K i‖ ≤ B) →
      ‖f.gram-h.gram‖ ≤ t → ‖f.score-h.score‖ ≤ t → rms (fun i => f.u i-h.u i) ≤ t →
      |f.stat a-h.stat a| ≤ ε := by
  have bp : 0 < B := by linarith
  let A := ‖a‖
  let S := scaleBound A B
  let C := A * changeBound B
  let Y := A * shiftBound B
  have hA : 0 ≤ A := norm_nonneg _
  have hS : 0 ≤ S := by dsimp [S,scaleBound,shiftBound]; positivity
  have hC : 0 ≤ C := by dsimp [C,changeBound]; positivity
  have hY : 0 ≤ Y := by dsimp [Y,shiftBound]; positivity
  let L := (C + Y*B*S) * (2*B)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let t := min (1/(2*B*(S+1))) (ε/(L+1))
  have tpos : 0 < t := lt_min (by positivity) (by positivity)
  have small : t*(2*B*(S+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have last : t*(L+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have htb : t*B < 1 := by nlinarith [mul_nonneg (mul_nonneg tpos.le bp.le) hS]
  have ht1 : t ≤ 1 := by nlinarith [mul_nonneg tpos.le (sub_nonneg.mpr hB)]
  refine ⟨t,tpos,?_⟩
  intro g f h hg grow lower bi bj refSum refRms bk bl gram sum ms
  have refpos := (one_div_pos.mpr bp).trans_le lower
  obtain ⟨hn,hy,hs⟩ := pathBounds a f h hB tpos.le ht1 htb hg grow refpos bi bj refSum refRms bk bl gram sum ms
  change |a f.scaled-a h.scaled| ≤ C*t at hn
  change |a h.scaled| ≤ Y at hy
  change |f.scale a-h.scale a| ≤ S*t at hs
  have refB : 1 ≤ h.scale a*B := (div_le_iff₀ bp).mp lower
  have boundS : 1 ≤ f.scale a*(2*B) := by
    have := mul_le_mul_of_nonneg_right (abs_le.mp hs).1 bp.le
    nlinarith [mul_nonneg tpos.le bp.le]
  have fpos : 0 < f.scale a := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh bp.le]
  have ydiv : |a h.scaled / h.scale a| ≤ Y*B := by
    rw [abs_div,abs_of_pos refpos,div_le_iff₀ refpos]
    nlinarith [mul_le_mul_of_nonneg_left refB hY]
  have frac : f.stat a-h.stat a =
      ((a f.scaled-a h.scaled) - (a h.scaled/h.scale a)*(f.scale a-h.scale a)) / f.scale a := by
    unfold Fit.stat
    field_simp [refpos.ne',fpos.ne']
    ring
  rw [frac,abs_div,abs_of_pos fpos,div_le_iff₀ fpos]
  have ab := abs_sub (a f.scaled-a h.scaled) ((a h.scaled/h.scale a)*(f.scale a-h.scale a))
  rw [abs_mul] at ab
  have and := mul_le_mul ydiv hs (abs_nonneg _) (by positivity)
  have num : |(a f.scaled-a h.scaled) - (a h.scaled/h.scale a)*(f.scale a-h.scale a)| ≤
      (C+Y*B*S)*t := by linarith only [hn,ab,and]
  have coeffP : 0 ≤ (C+Y*B*S)*t := by positivity
  have leLt : L*t ≤ ε := by nlinarith
  have prop := mul_le_mul_of_nonneg_left boundS coeffP
  have prope := mul_le_mul_of_nonneg_right leLt fpos.le
  apply num.trans
  dsimp [L] at prope
  linarith only [prop,prope]

end
end GenericML.ComparisonFit
