import GenericMLGaussian.VillageDesign
import GenericMLGaussian.ConvexApproximation

/-! A fixed contrast of a conditionally Gaussian coefficient vector. -/
open Finset Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace MatrixOrder
namespace GenericML.Village
open GenericML.MatrixStudentization
noncomputable section
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (E d) := Convexity.ConvexSpace.ofModule
local instance {d : ℕ} : Convexity.IsModuleConvexSpace ℝ (E d) := Convexity.IsModuleConvexSpace.ofModule

/-- Standard deviation of the unscaled contrast under a covariance matrix. -/
def scale {d : ℕ} (a : E d) (V : Mat d) : ℝ :=
  Real.sqrt (inner ℝ a (toEuclideanCLM (𝕜 := ℝ) V a))

private theorem root_selfAdjoint {d : ℕ} (V : Mat d) :
    (toEuclideanCLM (𝕜:=ℝ) (psdRoot V)).adjoint = toEuclideanCLM (𝕜:=ℝ) (psdRoot V) := by
  apply IsSelfAdjoint.adjoint_eq
  rw [IsSelfAdjoint, ← map_star]
  exact congrArg _ (CFC.sqrt_nonneg V).isSelfAdjoint.star_eq

theorem scale_eq_norm {d : ℕ} (a : E d) (V : Mat d) (hV : V.PosSemidef) :
    scale a V = ‖toEuclideanCLM (𝕜:=ℝ) (psdRoot V) a‖ := by
  let R := toEuclideanCLM (𝕜:=ℝ) (psdRoot V)
  have hr := root_selfAdjoint V
  have h : inner ℝ (R a) (R a) = inner ℝ a (toEuclideanCLM (𝕜:=ℝ) V a) := by
    rw [← R.adjoint_inner_right,show R.adjoint = R from hr]
    congr 1
    change (toEuclideanCLM (𝕜:=ℝ) (psdRoot V) * toEuclideanCLM (𝕜:=ℝ) (psdRoot V)) a = _
    rw [← map_mul,← sq,psdRoot_sq hV]
  rw [scale,← h,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem scale_pos {d : ℕ} (a : E d) (ha : a ≠ 0) (V : Mat d) (hV : V.PosDef) :
    0 < scale a V := by
  rw [scale_eq_norm a V hV.posSemidef]
  let e := bentkusWhiteningEquiv V hV
  exact norm_pos_iff.mpr ((map_ne_zero_iff e.symm e.symm.injective).mpr ha)

def contrastDirection {d : ℕ} (a : E d) (V : Mat d) : E d :=
  (scale a V)⁻¹ • toEuclideanCLM (𝕜:=ℝ) (psdRoot V) a

theorem contrastDirection_norm {d : ℕ} (a : E d) (ha : a ≠ 0) (V : Mat d) (hV : V.PosDef) :
    ‖contrastDirection a V‖ = 1 := by
  rw [contrastDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (scale_pos a ha V hV)),
    ← scale_eq_norm a V hV.posSemidef,inv_mul_cancel₀ (scale_pos a ha V hV).ne']

theorem projectedWhitening {d : ℕ} (a y : E d) (V : Mat d) (hV : V.PosDef) :
    inner ℝ (contrastDirection a V) (bentkusWhiteningCLM V y) = inner ℝ a y / scale a V := by
  let R := toEuclideanCLM (𝕜:=ℝ) (psdRoot V)
  let e := bentkusWhiteningEquiv V hV
  change inner ℝ ((scale a V)⁻¹ • R a) (e y) = _
  rw [real_inner_smul_left,← R.adjoint_inner_right,show R.adjoint = R from root_selfAdjoint V]
  change (scale a V)⁻¹ * inner ℝ a (e.symm (e y)) = _
  rw [e.symm_apply_apply,div_eq_inv_mul]

def normalCDF (z : ℝ) : ℝ := (gaussianReal 0 1).real (Iio z)

theorem projectedCDF {d : ℕ} (v : E d) (hv : ‖v‖ = 1) (z : ℝ) :
    (stdGaussian (E d)).real {x | inner ℝ v x < z} = normalCDF z := by
  let f := innerSL ℝ v
  have hf : ‖f‖ = 1 := (innerSL_apply_norm ℝ v).trans hv
  have law : (stdGaussian (E d)).map f = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,hf]
    norm_num
  rw [normalCDF,← law]
  simp only [Measure.real,Measure.map_apply f.continuous.measurable measurableSet_Iio]
  rfl

private theorem halfspace_convex {d : ℕ} (v : E d) (z : ℝ) :
    Convexity.IsConvexSet ℝ {x | inner ℝ v x < z} := by
  apply Convexity.IsConvexSet.of_convexCombPair_mem
  intro a b ha hb hab x hx y hy
  change inner ℝ v _ < z
  rw [Convexity.convexCombPair_eq_sum,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change inner ℝ v x < z at hx
  change inner ℝ v y < z at hy
  calc
    _ ≤ a * max (inner ℝ v x) (inner ℝ v y) + b * max (inner ℝ v x) (inner ℝ v y) := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max (inner ℝ v x) (inner ℝ v y) := by rw [← add_mul,hab,one_mul]
    _ < z := max_lt hx hy

/-- All cutoffs may be tested at the same error by projecting a multivariate
convex-set bound onto a unit contrast. -/
theorem projectionR1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (Z : Ω → E d)
    {η : ℝ} (near : ∀ A : Set (E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
      |P.real (Z ⁻¹' A) - (stdGaussian (E d)).real A| ≤ η)
    (v : E d) (hv : ‖v‖ = 1) (z : ℝ) :
    |P.real {w | inner ℝ v (Z w) < z} - normalCDF z| ≤ η := by
  exact (projectedCDF v hv z) ▸ near {x | inner ℝ v x < z}
    (measurableSet_lt (innerSL ℝ v).continuous.measurable measurable_const) (halfspace_convex v z)

/-- An additive perturbation of a scalar contrast inherits the Gaussian boundary
bound in the vector theorem. Move the vector along the unit contrast direction
so that its projection is exactly the proposed statistic. -/
theorem perturbProjection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (Z : Ω → E d) {η : ℝ}
    (near : ∀ A : Set (E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
      |P.real (Z ⁻¹' A) - (stdGaussian (E d)).real A| ≤ η)
    (v : E d) (hv : ‖v‖ = 1) (X : Ω → ℝ) (r : ℝ) (hr : 0 < r) (z : ℝ) :
    |P.real {w | X w < z} - normalCDF z| ≤ η + ballGaussianPerimeterConstant d*r +
      P.real {w | r ≤ |X w - inner ℝ v (Z w)|} := by
  let T := fun w => Z w + (X w - inner ℝ v (Z w)) • v
  have val (w) : inner ℝ v (T w) = X w := by
    simp [T,inner_add_right,real_inner_smul_right,hv]
  have dis (w) : dist (Z w) (T w) = |X w - inner ℝ v (Z w)| := by
    simp [T, dist_eq_norm, norm_smul, hv]
  have base := GaussianOLS.perturbConvexGaussian P Z T η near r hr
    {x | inner ℝ v x < z} (measurableSet_lt (innerSL ℝ v).continuous.measurable measurable_const)
    (halfspace_convex v z)
  have pre : T ⁻¹' {x | inner ℝ v x < z} = {w | X w < z} := by ext w; change inner ℝ v (T w) < z ↔ X w < z; rw [val]
  simpa only [pre,dis,projectedCDF v hv z] using base

private theorem normal_large_interval (p : ℝ) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ (gaussianReal 0 1).real (Iio (-M)) +
      (1 - (gaussianReal 0 1).real (Iio M)) ≤ p := by
  let G := gaussianReal 0 1
  have t : Tendsto (fun n : ℕ => G (Iio (n:ℝ))) atTop (nhds (G univ)) := by
    have hi : (⋃ n : ℕ, Iio (n:ℝ)) = univ := by
      ext x; simp only [mem_iUnion,Set.mem_Iio,Set.mem_univ,iff_true]; exact exists_nat_gt x
    rw [← hi]
    exact tendsto_measure_iUnion_atTop (fun i j h _ hx => lt_of_lt_of_le hx (Nat.cast_le.mpr h : (i:ℝ) ≤ (j:ℝ)))
  have b : Tendsto (fun n : ℕ => G (Iio (-(n:ℝ)))) atTop (nhds 0) := by
    have hi : (⋂ n : ℕ, Iio (-(n:ℝ))) = ∅ := by
      ext x
      simp only [mem_iInter,Set.mem_Iio,mem_empty_iff_false,iff_false,not_forall,not_lt]
      obtain ⟨N,hN⟩ := exists_nat_gt (-x)
      exact ⟨N,by linarith⟩
    rw [← measure_empty (μ:=G),← hi]
    exact tendsto_measure_iInter_atTop (fun n => measurableSet_Iio.nullMeasurableSet)
      (fun i j h _ hx => lt_of_lt_of_le hx (neg_le_neg (Nat.cast_le.mpr h : (i:ℝ) ≤ (j:ℝ))))
      ⟨0,measure_ne_top _ _⟩
  have tt := (ENNReal.tendsto_toReal (measure_ne_top G univ)).comp t
  have bb := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp b
  have a : Tendsto (fun n : ℕ => G.real (Iio (-(n:ℝ))) + (1-G.real (Iio (n:ℝ)))) atTop (nhds 0) := by
    simpa [Measure.real,Function.comp_def] using bb.add (tendsto_const_nhds.sub tt : Tendsto _ _ (nhds (1-(G univ).toReal)))
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and (a.eventually_lt_const hp)).exists
  exact ⟨n,by exact_mod_cast hn,hn'.le⟩

/-- A scalar statistic whose cdf is uniformly near the standard normal cdf is
tight with the same bound for every conditional law in the class. -/
theorem referenceTail (p : ℝ) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Y : Ω → ℝ) (mY : Measurable Y) (η : ℝ),
      (∀ z, |P.real {w | Y w < z} - normalCDF z| ≤ η) →
       P.real {w | M < |Y w|} ≤ p + 2*η := by
  obtain ⟨M,hM,gauss⟩ := normal_large_interval p hp
  refine ⟨M,hM,?_⟩
  intro Ω _ P _ Y mY η near
  let A := {w | Y w < -M}
  let B := {w | Y w < M}
  have incl : {w | M < |Y w|} ⊆ A ∪ Bᶜ := by
    intro w hw
    change M < |Y w| at hw
    rcases lt_abs.mp hw with h|h
    · exact Or.inr (not_lt.mpr h.le)
    · exact Or.inl (by change Y w < -M; linarith)
  have tail := (measureReal_mono (μ:=P) incl).trans (measureReal_union_le _ _)
  have comp : P.real Bᶜ = 1-P.real B := by rw [measureReal_compl (show MeasurableSet B from measurableSet_lt mY measurable_const),probReal_univ]
  rw [comp] at tail
  change P.real {w | M < |Y w|} ≤ P.real {w | Y w < -M}+ (1-P.real {w | Y w < M}) at tail
  change normalCDF (-M) + (1-normalCDF M) ≤ p at gauss
  linarith [(abs_le.mp (near (-M))).2,(abs_le.mp (near M)).1]

end
end GenericML.Village
