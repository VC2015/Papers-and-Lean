import ScoreMeshes

/-! # Distribution-free covers of a marked threshold class

Index thresholds by the probability of their selected lower set under the
measure defining the metric. Thresholds in the same rank bin may be far
apart on the real line, but their indicator functions differ on mass at
most one bin. This works for both diffuse and atomic measures. -/

open Set MeasureTheory
noncomputable section
namespace DRSelection.FCLT.Brackets

variable {W : Type*} [MeasurableSpace W]

/-- Selected observations below an outcome threshold. -/
noncomputable def lowerSet (D : Set W) (Y : W → ℝ) (y : ℝ) : Set W := {w | w ∈ D ∧ Y w ≤ y}

/-- Selected mass of a lower set. -/
noncomputable def rank (Q : Measure W) (D : Set W) (Y : W → ℝ) (y : ℝ) : ℝ :=
  Q.real (lowerSet D Y y)

theorem rank_mono (Q : Measure W) [IsFiniteMeasure Q] (D : Set W) (Y : W → ℝ) :
    Monotone (rank Q D Y) := fun _ _ h => measureReal_mono fun _ hw => ⟨hw.1,hw.2.trans h⟩

theorem strip_mass (Q : Measure W) [IsFiniteMeasure Q] (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) {l u : ℝ} (h : l ≤ u) :
    Q.real (strip D Y l u) = rank Q D Y u - rank Q D Y l := by
  have eq : strip D Y l u = lowerSet D Y u \ lowerSet D Y l := by
    ext w
    change (w ∈ D ∧ l < Y w ∧ Y w ≤ u) ↔ ((w ∈ D ∧ Y w ≤ u) ∧ ¬(w ∈ D ∧ Y w ≤ l))
    constructor
    · rintro ⟨d,b,c⟩
      exact ⟨⟨d,c⟩, fun n => (not_le_of_gt b) n.2⟩
    · rintro ⟨⟨d,c⟩,n⟩
      exact ⟨d,lt_of_not_ge fun t => n ⟨d,t⟩,c⟩
  have sub : lowerSet D Y l ⊆ lowerSet D Y u := fun _ hw => ⟨hw.1, hw.2.trans h⟩
  rw [eq,measureReal_diff sub (hD.inter (measurableSet_le hY measurable_const))]
  rfl

/-- Every probability law admits at most k+1 representative cutoffs so that
each threshold has a representative within 1/k in selected rank. Every
representative is itself a real threshold. -/
theorem rank_net (Q : Measure W) [IsProbabilityMeasure Q] (D : Set W) (Y : W → ℝ)
    (k : ℕ) (hk : 0 < k) :
    ∃ cut : Fin (k+1) → ℝ, ∀ y, ∃ j, |rank Q D Y y - rank Q D Y (cut j)| ≤ 1/k := by
  classical
  let bin (j : Fin (k+1)) (y : ℝ) := (j.val:ℝ)/k ≤ rank Q D Y y ∧
    rank Q D Y y ≤ j.val/k + 1/k
  let cut (j : Fin (k+1)) := if h : ∃ y, bin j y then Classical.choose h else 0
  refine ⟨cut,fun y => ?_⟩
  have unit : rank Q D Y y ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg,by simpa [rank] using (measureReal_mono (μ:=Q) (subset_univ (lowerSet D Y y)))⟩
  obtain ⟨j,lo,hi⟩ := unit_mesh k hk unit
  have by' : bin j y := ⟨lo,(le_min_iff.mp hi).2⟩
  have occupied : ∃ t, bin j t := ⟨y,by'⟩
  have bc : bin j (cut j) := by simpa [cut,occupied] using Classical.choose_spec occupied
  exact ⟨j,abs_le.mpr ⟨by linarith [by'.1,bc.2],by linarith [by'.2,bc.1]⟩⟩

theorem marked_mse (Q : Measure W) [IsProbabilityMeasure Q]
    (a b c e : W → ℝ) (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (y t η B : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (ac : ∀ w, |a w-c w| ≤ η) (be : ∀ w, |b w-e w| ≤ η)
    (bb : ∀ w ∈ D, |b w| ≤ B) (eb : ∀ w ∈ D, |e w| ≤ B)
    (mab : Measurable a ∧ Measurable b) (mce : Measurable c ∧ Measurable e) :
    Integrable (fun w => (marked a b D Y y w - marked c e D Y t w)^2) Q ∧
    (∫ w, (marked a b D Y y w - marked c e D Y t w)^2 ∂Q)
      ≤ 8*η^2 + 2*B^2*|rank Q D Y y-rank Q D Y t| := by
  let l := min y t
  let u := max y t
  let S := strip D Y l u
  let I := S.indicator (1 : W → ℝ)
  have hs : MeasurableSet S :=
    hD.inter ((measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const))
  have hi : Integrable I Q := (integrable_const 1).indicator hs
  have eq : Q.real S = |rank Q D Y y - rank Q D Y t| := by
    rcases le_total y t with h | h
    · simp only [S,l,u,min_eq_left h,max_eq_right h,strip_mass Q D Y hD hY h,
        abs_of_nonpos (sub_nonpos.mpr (rank_mono Q D Y h))]
      ring
    · simp only [S,l,u,min_eq_right h,max_eq_left h,strip_mass Q D Y hD hY h,
        abs_of_nonneg (sub_nonneg.mpr (rank_mono Q D Y h))]
  have abs_bound (w) :
      |marked a b D Y y w-marked c e D Y t w| ≤ radius D Y l u η B w := by
    rcases le_total t y with h | h
    · simpa only [l,u,min_eq_right h,max_eq_left h] using
        (pointwise h le_rfl hη hB ac be bb w)
    · rw [abs_sub_comm]
      simpa only [l,u,min_eq_left h,max_eq_right h] using
        (pointwise (Y := Y) h le_rfl hη hB (fun w => (abs_sub_comm (c w) (a w)) ▸ ac w)
          (fun w => (abs_sub_comm (e w) (b w)) ▸ be w) eb w)
  have envelope (w) :
      (marked a b D Y y w - marked c e D Y t w)^2 ≤ 8*η^2+2*B^2*I w := by
    have v := abs_bound w
    by_cases hw : w ∈ S
    · rw [show radius D Y l u η B w = 2*η+B by simp [radius, S, hw]] at v
      have sq := sq_le_sq' (abs_le.mp v).1 (abs_le.mp v).2
      simp only [I,Set.indicator_of_mem hw,Pi.one_apply,mul_one]
      nlinarith only [sq,sq_nonneg (2*η-B)]
    · rw [show radius D Y l u η B w = 2*η by simp [radius,S,hw]] at v
      have sq := sq_le_sq' (abs_le.mp v).1 (abs_le.mp v).2
      simp only [I,Set.indicator_of_not_mem hw,mul_zero,add_zero]
      nlinarith only [sq,sq_nonneg η]
  have mg {f g : W → ℝ} (t : ℝ) (m : Measurable f ∧ Measurable g) :
      Measurable (marked f g D Y t) :=
    m.1.add (Measurable.ite (hD.inter (measurableSet_le hY measurable_const)) m.2 measurable_const)
  have boundInt : Integrable (fun w => 8*η^2+2*B^2*I w) Q :=
    (integrable_const _).add (hi.const_mul _)
  have ig := boundInt.mono' (((mg y mab).sub (mg t mce)).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact envelope w)
  refine ⟨ig,?_⟩
  calc
    _ ≤ ∫ w, 8*η^2+2*B^2*I w ∂Q := integral_mono ig boundInt envelope
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul (2*B^2),
        show (∫ w, I w ∂Q) = Q.real S from integral_indicator_one hs,eq]
      simp

/-- The same polynomial cardinality works for every probability law Q,
including empirical distributions of any sample with any pattern of ties.
The actual representatives, which may depend on Q, belong to the marked
class. The result is squared L² error under Q. -/
theorem uniform_rank_cover (Q : Measure W) [IsProbabilityMeasure Q]
    (d n : ℕ) (hn : 0 < n) (a b : (Fin d → ℝ) → W → ℝ)
    (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      (∀ i, |x i-z i| ≤ 1/n) → ∀ w, |a x w-a z w| ≤ L/n ∧ |b x w-b z w| ≤ L/n)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (meas : ∀ x, Measurable (a x) ∧ Measurable (b x)) :
    ∃ grid : Mesh d n → (Fin d → ℝ) × ℝ,
      (∀ j i, (grid j).1 i ∈ Icc 0 1) ∧
      ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ y : ℝ, ∃ j,
        Integrable (fun w => (marked (a x) (b x) D Y y w -
          marked (a (grid j).1) (b (grid j).1) D Y (grid j).2 w)^2) Q ∧
        (∫ w, (marked (a x) (b x) D Y y w -
          marked (a (grid j).1) (b (grid j).1) D Y (grid j).2 w)^2 ∂Q)
          ≤ (8*L^2+2*B^2)/(n:ℝ)^2 := by
  classical
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨cut,covers⟩ := rank_net Q D Y (n^2) (pow_pos hn 2)
  let z (j : Mesh d n) := fun i => ((j.1 i).val:ℝ)/n
  have hz (j : Mesh d n) (i) : z j i ∈ Icc 0 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) nn.le,(div_le_one nn).2 ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (j.1 i).isLt
  refine ⟨fun j => (z j,cut j.2),hz,?_⟩
  intro x hx y
  obtain ⟨k,hk⟩ := covers y
  choose ids hlo hhi using fun i => unit_mesh n hn (hx i)
  let j : Mesh d n := (ids,k)
  have near (i) : |x i-z j i| ≤ 1/n := by
    change |x i-(ids i).val/n| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (hlo i))]
    linarith [(le_min_iff.mp (hhi i)).2]
  have inj := marked_mse Q (a x) (b x) (a (z j)) (b (z j)) D Y hD hY y (cut k)
    (L/n) B (div_nonneg hL nn.le) hB (fun w => (coeff x (z j) hx (hz j) near w).1)
    (fun w => (coeff x (z j) hx (hz j) near w).2) (bound x hx) (bound (z j) (hz j))
    (meas x) (meas (z j))
  refine ⟨j,inj.1,inj.2.trans ?_⟩
  rw [Nat.cast_pow] at hk
  calc
    _ ≤ 8*(L/n)^2 + 2*B^2*(1/(n:ℝ)^2) := by gcongr
    _ = _ := by ring

end DRSelection.FCLT.Brackets
