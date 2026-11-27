import EmpiricalRanks

/-! # Polynomial empirical covers and pointwise brackets

Each sampled observation is an index, so a repeated covariate/outcome
pair receives the right multiplicity. Both the square error of the cover
and the square width of the brackets are actual empirical averages. -/
open Set MeasureTheory
noncomputable section
namespace DRSelection.FCLT.Brackets

/-- Distribution-free empirical L² nets with centers in the score class.
No measurability assumption is needed on vectors of sampled values. -/
theorem empirical_rank_cover (N : ℕ) (hN : 0 < N)
    (d n : ℕ) (hn : 0 < n) (a b : (Fin d → ℝ) → Fin N → ℝ)
    (D : Set (Fin N)) (Y : Fin N → ℝ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      (∀ i, |x i-z i| ≤ 1/n) → ∀ w, |a x w-a z w| ≤ L/n ∧ |b x w-b z w| ≤ L/n)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B) :
    ∃ grid : Mesh d n → (Fin d → ℝ) × ℝ,
      (∀ j i, (grid j).1 i ∈ Icc 0 1) ∧
      ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ y : ℝ, ∃ j,
        (∑ w, (marked (a x) (b x) D Y y w -
          marked (a (grid j).1) (b (grid j).1) D Y (grid j).2 w)^2) / N
          ≤ (8*L^2+2*B^2)/(n:ℝ)^2 := by
  letI := indexLaw_probability hN
  obtain ⟨grid,hgrid,cover⟩ := uniform_rank_cover (indexLaw N) d n hn a b D Y
      (Set.toFinite D).measurableSet (measurable_of_countable _) L B hL hB coeff bound
      (fun x => ⟨measurable_of_countable _,measurable_of_countable _⟩)
  refine ⟨grid,hgrid,fun x hx y => ?_⟩
  obtain ⟨j,_,hj⟩ := cover x hx y
  exact ⟨j,by simpa only [integral_indexLaw] using hj⟩

private theorem signed_bracket {W : Type*} (D : Set W) (Y : W → ℝ) (y : ℝ)
    (A C : Set W) (lower : A ⊆ lowerSet D Y y) (upper : lowerSet D Y y ⊆ C)
    (a b c e : W → ℝ) (η B : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (ac : ∀ w, |a w-c w| ≤ η) (be : ∀ w, |b w-e w| ≤ η)
    (bb : ∀ w ∈ D, |b w| ≤ B) (w : W) :
    |marked a b D Y y w - (c w + A.indicator e w)| ≤
      2*η + (C \ A).indicator (fun _ => B) w := by
  classical
  obtain ⟨al,au⟩ := abs_le.mp (ac w)
  obtain ⟨bl,bu⟩ := abs_le.mp (be w)
  by_cases ha : w ∈ A
  · obtain ⟨hd,hy⟩ := lower ha
    have diff : w ∉ C \ A := fun h => h.2 ha
    simp only [marked,hd,hy,and_self,if_true,Set.indicator_of_mem ha,
      Set.indicator_of_not_mem diff,add_zero,abs_le]
    constructor <;> linarith
  · by_cases hy : w ∈ lowerSet D Y y
    · have ⟨hd,hy'⟩ := hy
      obtain ⟨mb,pb⟩ := abs_le.mp (bb w hd)
      have diff : w ∈ C \ A := ⟨upper hy,ha⟩
      simp only [marked,hd,hy',and_self,if_true,Set.indicator_of_not_mem ha,
        Set.indicator_of_mem diff,add_zero,abs_le]
      constructor <;> linarith
    · change ¬(w ∈ D ∧ Y w ≤ y) at hy
      simp only [marked,if_neg hy,Set.indicator_of_not_mem ha,add_zero,abs_le]
      by_cases diff : w ∈ C \ A
      · rw [Set.indicator_of_mem diff]
        constructor <;> linarith
      · rw [Set.indicator_of_not_mem diff]
        constructor <;> linarith

/-- Pointwise brackets for the entire marked score class on any sample of
N observations. The bound on squared empirical width and the cardinality
of the index set are both uniform in N, the sample values and their ties. -/
theorem empirical_rank_brackets (N : ℕ) (hN : 0 < N)
    (d n : ℕ) (hn : 0 < n) (a b : (Fin d → ℝ) → Fin N → ℝ)
    (D : Set (Fin N)) (Y : Fin N → ℝ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      (∀ i, |x i-z i| ≤ 1/n) → ∀ w, |a x w-a z w| ≤ L/n ∧ |b x w-b z w| ≤ L/n)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B) :
    ∃ lo hi : Mesh d n → Fin N → ℝ,
      (∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ y : ℝ, ∃ j, ∀ w,
        lo j w ≤ marked (a x) (b x) D Y y w ∧ marked (a x) (b x) D Y y w ≤ hi j w) ∧
      ∀ j, (∑ w, (hi j w-lo j w)^2) / N ≤ (32*L^2+8*B^2)/(n:ℝ)^2 := by
  classical
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  letI := indexLaw_probability hN
  let Q := indexLaw N
  obtain ⟨low,high,mass,sets⟩ := finite_rank_brackets Q D Y (n^2) (pow_pos hn 2)
  let z (j : Mesh d n) := fun i => ((j.1 i).val:ℝ)/n
  let c (j : Mesh d n) (w : Fin N) := a (z j) w + (low j.2).indicator (b (z j)) w
  let S (j : Mesh d n) := high j.2 \ low j.2
  let r (j : Mesh d n) (w : Fin N) := 2*(L/n) + (S j).indicator (fun _ => B) w
  refine ⟨fun j w => c j w-r j w,fun j w => c j w+r j w,?_,?_⟩
  · intro x hx y
    obtain ⟨k,hl,hu⟩ := sets y
    choose ids hlo hhi using fun i => unit_mesh n hn (hx i)
    let j : Mesh d n := (ids,k)
    have hz (i) : z j i ∈ Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) nn.le,(hlo i).trans (hx i).2⟩
    have near (i) : |x i-z j i| ≤ 1/n := by
      change |x i-(ids i).val/n| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr (hlo i))]
      linarith [(le_min_iff.mp (hhi i)).2]
    refine ⟨j, fun w => ?_⟩
    have v := signed_bracket D Y y (low k) (high k) hl hu (a x) (b x) (a (z j)) (b (z j))
      (L/n) B (div_nonneg hL nn.le) hB (fun w => (coeff x (z j) hx hz near w).1)
      (fun w => (coeff x (z j) hx hz near w).2) (bound x hx) w
    change |marked (a x) (b x) D Y y w-c j w| ≤ r j w at v
    change c j w-r j w ≤ _ ∧ _ ≤ c j w+r j w
    constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2]
  · intro j
    let I := (S j).indicator (1 : Fin N → ℝ)
    have hs : MeasurableSet (S j) := (Set.toFinite _).measurableSet
    have iint : Integrable I Q := (integrable_const _).indicator hs
    have imass : (∫ w, I w ∂Q) = Q.real (S j) := integral_indicator_one hs
    have boundw (w) : ((c j w+r j w)-(c j w-r j w))^2 ≤
        32*(L/n)^2 + 8*B^2 * I w := by
      by_cases h : w ∈ S j
      · simp [r,I,h]
        nlinarith only [sq_nonneg (2*(L/n)-B)]
      · simp [r,I,h]
        nlinarith only [sq_nonneg (L/n)]
    have intval := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun w => sq_nonneg ((c j w+r j w)-(c j w-r j w)))
      ((integrable_const _).add (iint.const_mul (8*B^2))) (Filter.Eventually.of_forall boundw)
    change (∫ w, ((c j w+r j w)-(c j w-r j w))^2 ∂Q) ≤
      ∫ w, 32*(L/n)^2 + 8*B^2*I w ∂Q at intval
    rw [integral_add (integrable_const _) (iint.const_mul _),integral_const,
        integral_const_mul (8*B^2),imass,measureReal_univ_eq_one,one_smul] at intval
    have hm : Q.real (S j) ≤ 1/(n:ℝ)^2 := by simpa only [Nat.cast_pow] using (mass j.2).2
    rw [← integral_indexLaw]
    apply intval.trans
    calc
      _ ≤ 32*(L/n)^2+8*B^2*(1/(n:ℝ)^2) := by gcongr
      _ = _ := by ring

end DRSelection.FCLT.Brackets
