import ExtremalQR.CanonicalWindow

/-! In intensity time, a rectangle with response endpoints lo and hi has
arrival-time endpoints (K(x)lo) and (K(x)hi) at mark (x).
The finite-window law therefore gives the intensity in (9.41) directly. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

def markedSlab {D : Type*} (B : Set D) (lo hi : D → ℝ) : Set (ℝ × D) :=
  {z | z.2 ∈ B ∧ z.1 ∈ Ioc (lo z.2) (hi z.2)}

theorem measurable_markedSlab {D : Type*} [MeasurableSpace D] {B : Set D}
    (mB : MeasurableSet B) {lo hi : D → ℝ} (ml : Measurable lo) (mh : Measurable hi) :
    MeasurableSet (markedSlab B lo hi) :=
  (mB.preimage measurable_snd).inter ((measurableSet_lt (ml.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (mh.comp measurable_snd)))

def missWeight {D : Type*} (A : Set (ℝ × D)) (t : ℝ) (x : D) : ℝ :=
  if (t,x) ∈ A then 0 else 1

def miss_markedSlab {D : Type*} [MeasurableSpace D] (B : Set D) (mB : MeasurableSet B)
    (lo hi : D → ℝ) (ml : Measurable lo) (mh : Measurable hi) :
    TimeWeightLimit (missWeight (markedSlab B lo hi)) := by
  have g := (slab_weight_limit lo hi ml mh B mB).complement
  have eq : missWeight (markedSlab B lo hi) =
      fun t x => 1 - (if x ∈ B ∧ t ∈ Ioc (lo x) (hi x) then (1:ℝ) else 0) := by
    funext t x
    simp only [missWeight,markedSlab,Set.mem_setOf_eq]
    split_ifs <;> norm_num
  rw [eq]; exact g

theorem miss_finite_union {D I : Type*} [MeasurableSpace D] (A : I → Set (ℝ × D))
    (G : ∀ i, TimeWeightLimit (missWeight (A i))) (s : Finset I) :
    Nonempty (TimeWeightLimit (missWeight (⋃ i ∈ s, A i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset I), A i) = ∅ by simp]
    exact ⟨⟨fun _ _ _ => 1,fun _ => measurable_const,fun _ _ => continuous_const,
      fun _ _ _ => ⟨zero_le_one,le_rfl⟩,fun t x => by simp [missWeight]⟩⟩
  | insert i s _ ih =>
    simp only [Finset.set_biUnion_insert]
    have eq : missWeight (A i ∪ ⋃ j ∈ s, A j) =
        fun t x => missWeight (A i) t x * missWeight (⋃ j ∈ s, A j) t x := by
      funext t x
      by_cases h : (t,x) ∈ A i <;> by_cases u : (t,x) ∈ ⋃ j ∈ s, A j <;>
        simp only [missWeight,Set.mem_union,h,u,or_true,or_false,true_or,false_or,ite_true,ite_false,
          zero_mul,mul_zero,mul_one]
    rw [eq]
    exact ⟨(G i).multiply ih.some⟩

private theorem uniform_slab_probability {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) :
    (cond volume (Ioc 0 T)).real (Ioc a b) = (b-a)/T := by
  rw [measureReal_def,cond_apply measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha hb),Real.volume_Ioc,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hT.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

/-- The normalized finite window recovers exactly the paper's mass
((u-l)\int_B K\,dF_X) whenever the window includes the transformed slab. -/
theorem regression_window_mass {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (K : D → ℝ) (mK : Measurable K)
    (B : Set D) (mB : MeasurableSet B) (lo hi T : ℝ) (hT : 0 < T) (hlo : 0 ≤ lo)
    (ord : lo ≤ hi) (hk : ∀ x ∈ B, 0 ≤ K x) (upper : ∀ x ∈ B, K x*hi ≤ T) :
    T*(windowLocation ν 0 T).real (markedSlab B (fun x => K x*lo) (fun x => K x*hi)) =
      (hi-lo)*(∫ x in B, K x ∂ν) := by
  let μ := cond volume (Ioc 0 T)
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr hT).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let A := markedSlab B (fun x => K x*lo) (fun x => K x*hi)
  have mA : MeasurableSet A := measurable_markedSlab mB (mK.mul_const _) (mK.mul_const _)
  change T*(μ.prod ν).real A = _
  rw [← integral_indicator_one mA]
  change T*(∫ z, A.indicator (fun _ => (1:ℝ)) z ∂μ.prod ν) = _
  rw [integral_prod_symm _ ((integrable_const (1:ℝ)).indicator mA)]
  have slice (x) : (∫ t, A.indicator (fun _ => (1:ℝ)) (t,x) ∂μ) =
      B.indicator (fun x => K x*(hi-lo)/T) x := by
    by_cases h : x ∈ B
    · have eq (t : ℝ) : A.indicator (fun _ => (1:ℝ)) (t,x) =
          (Ioc (K x*lo) (K x*hi)).indicator (fun _ => (1:ℝ)) t := by
        simp only [A,markedSlab,Set.indicator_apply,Set.mem_setOf_eq,h,true_and]
      simp_rw [eq]
      rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,
        uniform_slab_probability hT (mul_nonneg (hk x h) hlo)
          (mul_le_mul_of_nonneg_left ord (hk x h)) (upper x h),indicator_of_mem h]
      ring
    · simp [A,markedSlab,h]
  simp_rw [slice]
  rw [integral_indicator mB,integral_div,integral_mul_const]
  field_simp
  ring

/-- The void probability of the marked exponential times in the transformed
rectangle (9.41), computed from the primitive spacing and mark laws. -/
theorem regression_rectangle_void {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (K : D → ℝ) (mK : Measurable K) (B : Set D) (mB : MeasurableSet B)
    (lo hi T : ℝ) (hT : 0 < T) (hlo : 0 ≤ lo) (ord : lo ≤ hi)
    (hk : ∀ x ∈ B, 0 ≤ K x) (upper : ∀ x ∈ B, K x*hi ≤ T) :
    let S := fun n w => ∑ i ∈ Finset.range n, (Z i w).1
    P.real {w | ∀ i, S (i+1) w ≤ T →
      ¬ ((Z i w).2 ∈ B ∧ S (i+1) w ∈ Ioc (K (Z i w).2*lo) (K (Z i w).2*hi))} =
        Real.exp (-((hi-lo)*(∫ x in B, K x ∂ν))) := by
  have h := canonical_marked_void P ν Z mZ ind law _
    (measurable_markedSlab mB (mK.mul_const lo) (mK.mul_const hi))
    (miss_markedSlab B mB _ _ (mK.mul_const lo) (mK.mul_const hi)) T hT
  rw [regression_window_mass ν K mK B mB lo hi T hT hlo ord hk upper] at h
  exact h

end
end ExtremalQR.PointProcess
