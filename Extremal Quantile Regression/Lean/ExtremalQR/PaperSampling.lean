import ExtremalQR.TransferBandVoid
import ExtremalQR.MixingVisits

/-! The stationary sampling clause in Theorem 4.1 acts on two different
sigma fields. Strong mixing concerns the full observations. Meyer (a)–(c)
concern the indicators of the open tests selected in Remark 9.1. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

inductive OpenRectangleTest {D : Type*} (F : Set ℝ) (B : Set (Set D)) (h : ℝ → ℝ) :
    Set (ℝ × D) → Prop
  | empty : OpenRectangleTest F B h ∅
  | rectangle {a b M} : a ∈ F → b ∈ F → M ∈ B → OpenRectangleTest F B h (Ioo (h a) (h b) ×ˢ M)
  | union {U V} : OpenRectangleTest F B h U → OpenRectangleTest F B h V → OpenRectangleTest F B h (U ∪ V)

theorem OpenRectangleTest.finite_union {D ι : Type*} {F : Set ℝ} {B : Set (Set D)} {h : ℝ → ℝ}
    (J : Finset ι) (U : ι → Set (ℝ × D)) (good : ∀ j ∈ J, OpenRectangleTest F B h (U j)) :
    OpenRectangleTest F B h (⋃ j ∈ J, U j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using (OpenRectangleTest.empty (F := F) (B := B) (h := h))
  | insert i s hi ih =>
    simpa only [Finset.set_biUnion_insert] using (good i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => good j (Finset.mem_insert_of_mem hj)))

theorem TestBox.test_of_basisUnion {D : Type*} [MeasurableSpace D] (a : TestBox D)
    {F : Set ℝ} {B : Set (Set D)} (h : ℝ → ℝ) (l : a.lo ∈ F) (u : a.hi ∈ F)
    (marks : BasisUnion B a.marks) : OpenRectangleTest F B h (a.openRow h) := by
  obtain ⟨t,ht,heq⟩ := marks
  have eq : a.openRow h = ⋃ M ∈ t, Ioo (h a.lo) (h a.hi) ×ˢ M := by
    ext z
    simp only [openRow,mem_prod,heq,mem_iUnion,exists_and_left]
  rw [eq]
  exact OpenRectangleTest.finite_union t _ (fun M hm => .rectangle l u (ht _ hm))

/-- The design basis and dense response faces refer to the admissible open
rectangles of the paper. The face condition is expressed in each normalized
row. No Meyer condition on arbitrary measurable design cells appears here. -/
def MeyerOnOpenTests {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D]
    [MeasurableSpace D] (P : Measure Ω) (ν : Measure (ℝ × D)) (Z : ℕ → Ω → ℝ × D)
    (h : ℝ → ℝ) (norm : ℕ → ℝ × D → ℝ × D) : Prop :=
  ∃ (F : Set ℝ) (B : Set (Set D)), Dense F ∧ TopologicalSpace.IsTopologicalBasis B ∧
    (∀ u ∈ F, ∀ n, ∀ᵐ z ∂ν, (norm n z).1 ≠ h u) ∧
    ∀ U, OpenRectangleTest F B h U → MeyerConditions P (fun n i => Z i ⁻¹' (norm n ⁻¹' U))

def StationarySampling {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D]
    [MeasurableSpace D] (P : Measure Ω) (ν : Measure (ℝ × D)) (Z : ℕ → Ω → ℝ × D)
    (h : ℝ → ℝ) (norm : ℕ → ℝ × D → ℝ × D) : Prop :=
  (∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
  (∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
    ∀ k g, ∀ U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α g) ∧ MeyerOnOpenTests P ν Z h norm

theorem stationary_regression_band_void {Ω D ι : Type*} [MeasurableSpace Ω] [MetricSpace D]
    [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B → ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (J : Finset ι) (b : ι → MarkedBand D)
    (dis : PairwiseDisjoint (J : Set ι) (fun j => (b j).region A.shape)) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    StationarySampling P ν Z A.shape norm →
    Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' (⋃ j ∈ J, (b j).region (cut n))) 0 n))
      atTop (𝓝 (Real.exp (-(∑ j ∈ J, (b j).mass μ K)))) := by
  intro cut norm sampling
  obtain ⟨stationary,_,faces,basis,dense,base,avoid,meyer⟩ := sampling
  obtain ⟨ep,rate⟩ := domain_marked_union ν μ G mG conditional A r q hq K H bounded r1 J b dis
  let κ := μ.withDensity (fun x => ENNReal.ofReal (K x))
  have ik : Integrable K μ := (integrable_const H).mono' mK.aestronglyMeasurable (.of_forall bounded)
  letI : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal ik.2
  have mass (M : Set D) (hm : MeasurableSet M) : κ.real M = ∫ x in M, K x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (pK x).le) mK.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (withDensity_apply _ hm)
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  have pos := (A.atQuantile r hp hq).scale_pos
  apply basis_band_union_void P ν κ Z marg stationary cut
    (pos.mono fun n hn _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left (A.mono.monotone h) hn.le) _)
    (fun s M hm => (mass M hm).symm ▸ ep s M hm) dense base _ A.shape norm
    (fun n => ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd) _ J b _ rate
  · intro a good
    apply meyer
    exact OpenRectangleTest.finite_union J _ fun j hj => (a j).test_of_basisUnion A.shape
      (good j hj).1 (good j hj).2.1 (good j hj).2.2
  · intro u hu
    filter_upwards [pos] with n hn
    filter_upwards [avoid u hu n] with z hz
    intro eq
    apply hz
    change (z.1-A.center (q n))/A.scale (q n) = A.shape u
    change 0 < A.scale (q n) at hn
    rw [eq,div_eq_iff (ne_of_gt hn)]
    dsimp [cut]; ring
  · intro a
    filter_upwards [pos] with n hn
    ext z
    change (((_ - _)/_ ∈ Ioo _ _) ∧ _) ↔ (_ ∈ Ioo _ _ ∧ _)
    apply and_congr_left
    intro _
    change 0 < A.scale (q n) at hn
    simp only [mem_Ioo,lt_div_iff₀ hn,div_lt_iff₀ hn,cut]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith [mul_comm (A.shape a.lo) (A.scale (q n)),mul_comm (A.shape a.hi) (A.scale (q n))]
end
end ExtremalQR.PointProcess
