import ScoreBrackets

open Set MeasureTheory
noncomputable section
namespace DRSelection.FCLT.Brackets

/-- Every point of the closed unit interval belongs to a grid cell; the upper
endpoint is clipped to one. -/
theorem unit_mesh (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i : Fin (N+1), (i.val:ℝ)/N ≤ x ∧ x ≤ min 1 ((i.val:ℝ)/N + 1/N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let k := ⌊x*N⌋₊
  have hlo : (k : ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx.1 hn.le)
  have hhi : x*N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hcast : (k:ℝ) ≤ N := hlo.trans (by simpa using mul_le_mul_of_nonneg_right hx.2 hn.le)
  have hk : k ≤ N := by exact_mod_cast hcast
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,(div_le_iff₀ hn).mpr hlo,le_min hx.2 ?_⟩
  change x ≤ (k:ℝ)/N+1/N
  rw [← add_div,le_div_iff₀ hn]
  exact hhi.le

abbrev Mesh (d n : ℕ) := (Fin d → Fin (n+1)) × Fin (n^2+1)

theorem mesh_count (d n : ℕ) : Fintype.card (Mesh d n) = (n+1)^d * (n^2+1) := by
  simp [Mesh,Fintype.card_prod,Fintype.card_pi_const]

private noncomputable def node {n : ℕ} (i : Fin (n+1)) : ℝ := i.val/n
private noncomputable def leftCut {d n : ℕ} (j : Mesh d n) : ℝ := j.2.val / (n:ℝ)^2
private noncomputable def rightCut {d n : ℕ} (j : Mesh d n) : ℝ := min 1 (leftCut j + 1/(n:ℝ)^2)

/-- A parameter mesh of width 1/n and a threshold mesh of width 1/n² give
(n+1)^d (n²+1) pointwise brackets of squared integral width O(n⁻²).
The unit box is an affine rescaling of the compact index rectangle.
The two coefficients can have either sign. -/
theorem finite_score_brackets {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (d n : ℕ) (hn : 0 < n) (a b : (Fin d → ℝ) → Ω → ℝ)
    (D : Set Ω) (Y : Ω → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      (∀ i, |x i-z i| ≤ 1/n) → ∀ w, |a x w-a z w| ≤ L/n ∧ |b x w-b z w| ≤ L/n)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hstrip : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (hM : 0 ≤ M) (hmeas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    (hint : ∀ x, Integrable (a x) P ∧ Integrable (b x) P) :
    ∃ lower upper : Mesh d n → Ω → ℝ,
      (∀ j, Measurable (lower j) ∧ Measurable (upper j)) ∧
      (∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ y ∈ Icc (0:ℝ) 1,
        ∃ j, ∀ w, lower j w ≤ marked (a x) (b x) D Y y w ∧
                    marked (a x) (b x) D Y y w ≤ upper j w) ∧
      (∀ j, (∫ w, (upper j w-lower j w)^2 ∂P) ≤ (32*L^2+8*B^2*M)/(n:ℝ)^2) ∧
      (∀ j, Integrable (lower j) P ∧ Integrable (upper j) P ∧
        Integrable (fun w => (upper j w-lower j w)^2) P) := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let z (j : Mesh d n) := fun i => node (j.1 i)
  let c (j : Mesh d n) := marked (a (z j)) (b (z j)) D Y (leftCut j)
  let rad (j : Mesh d n) := radius D Y (leftCut j) (rightCut j) (L/n) B
  refine ⟨fun j w => c j w-rad j w,fun j w => c j w+rad j w,?_,?_,?_,?_⟩
  · intro j
    have hm : Measurable (c j) := (hmeas _).1.add (Measurable.ite
      (hD.inter (measurableSet_le hY measurable_const)) (hmeas _).2 measurable_const)
    have hs : MeasurableSet (strip D Y (leftCut j) (rightCut j)) :=
      hD.inter ((measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const))
    have hb : Measurable (rad j) := measurable_const.add (Measurable.ite hs measurable_const measurable_const)
    exact ⟨hm.sub hb,hm.add hb⟩
  · intro x hx y hy
    choose ids hlo hhi using fun i => unit_mesh n hn (hx i)
    obtain ⟨k,hl,hu⟩ := unit_mesh (n^2) (pow_pos hn 2) hy
    let j : Mesh d n := (ids,k)
    have hz (i) : z j i ∈ Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn'.le, (hlo i).trans (hx i).2⟩
    have near (i) : |x i-z j i| ≤ 1/n := by
      change |x i-(ids i).val/n| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr (hlo i))]
      linarith [(le_min_iff.mp (hhi i)).2]
    refine ⟨j, fun w => ?_⟩
    have diff := abs_le.mp (pointwise (D:=D) (Y:=Y) (l:=leftCut j) (y:=y) (u:=rightCut j) (by simpa [leftCut,j] using hl)
      (by simpa [leftCut,rightCut,j] using hu) (div_nonneg hL hn'.le) hB
      (fun v => (coeff x (z j) hx hz near v).1) (fun v => (coeff x (z j) hx hz near v).2)
      (bound x hx) w)
    change c j w-rad j w ≤ _ ∧ _ ≤ c j w+rad j w
    change -rad j w ≤ _ - c j w ∧ _ - c j w ≤ rad j w at diff
    constructor <;> linarith [diff.1,diff.2]
  · intro j
    have h0 : 0 ≤ leftCut j := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h1 : leftCut j ≤ 1 := by
      apply (div_le_one (pow_pos hn' 2)).mpr
      exact_mod_cast Nat.le_of_lt_succ j.2.isLt
    have hl : leftCut j ≤ rightCut j := le_min h1 (le_add_of_nonneg_right (by positivity))
    have hm := hstrip _ _ h0 hl (min_le_left _ _)
    have hle : rightCut j - leftCut j ≤ 1/(n:ℝ)^2 := by unfold rightCut; linarith [min_le_right 1 (leftCut j+1/(n:ℝ)^2)]
    have hb := squared_width P hD hY (M*(rightCut j-leftCut j)) hm (η:=L/n) (B:=B)
    have hw : (fun w => ((c j w+rad j w)-(c j w-rad j w))^2) =
        fun w => (2*rad j w)^2 := by ext w; ring
    rw [hw]
    apply hb.trans
    calc
      _ ≤ 32*(L/n)^2+8*B^2*(M*(1/(n:ℝ)^2)) := by
        gcongr
      _ = _ := by ring

  · intro j
    let S := strip D Y (leftCut j) (rightCut j)
    have hs : MeasurableSet S :=
      hD.inter ((measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const))
    have hi : Integrable ((D ∩ {w | Y w ≤ leftCut j}).indicator (b (z j))) P :=
      (hint _).2.indicator (hD.inter (measurableSet_le hY measurable_const))
    have hc : Integrable (c j) P := by
      apply ((hint (z j)).1.add hi).congr
      exact Filter.Eventually.of_forall fun w => by simp [c,marked,Set.indicator_apply]
    have hr : Integrable (rad j) P := (integrable_const _).add ((integrable_const B).indicator hs)
    refine ⟨hc.sub hr,hc.add hr,?_⟩
    have split : (fun w => ((c j w+rad j w)-(c j w-rad j w))^2) =
        fun w => 16*(L/n)^2 +
          S.indicator (fun _ => 16*(L/n)*B+4*B^2) w := by
      funext w
      by_cases hw : w ∈ S <;> simp [rad,radius,show strip D Y (leftCut j) (rightCut j) = S from rfl,hw] <;> ring
    rw [split]
    exact (integrable_const _).add ((integrable_const _).indicator hs)

end DRSelection.FCLT.Brackets
