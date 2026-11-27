import GenericMLGaussian.ConditionalLeastSquares
import GenericMLGaussian.MatrixStudentization
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Conditional Gaussian limits for either conventional OLS standardizer.
The empirical multiplier is compared to its population value after division
by that population multiplier. This lets us use tightness of the standardized
score without introducing a bound on the inverse of every empirical matrix. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
open scoped Matrix.Norms.Elementwise
namespace GenericML.GaussianOLS
open MatrixStudentization
noncomputable section
local instance convexSpaceOLSStudentizedLaw {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

/-- Both statistics use the empirical Gram. The Boolean selects the empirical
residual sandwich (true) or the population sandwich (false). -/
def fittedMultiplier {d : ℕ} (feasible : Bool) (u v : Mat d × Mat d) : Mat d :=
  if feasible then multiplier v else invRoot (sandwich u) * v.1⁻¹

private theorem fitted_self {d : ℕ} (b : Bool) (u : Mat d × Mat d) :
    fittedMultiplier b u u = multiplier u := by cases b <;> rfl

theorem multiplier_det_unit {d : ℕ} (u : Mat d × Mat d) (hQ : u.1.PosDef)
    (hJ : u.2.PosDef) : IsUnit (multiplier u).det := by
  have v := sandwich_pd u hQ hJ
  have hr : IsUnit (psdRoot (sandwich u)).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hh := congrArg Matrix.det (psdRoot_sq v.posSemidef)
    rw [det_pow,h] at hh
    exact v.det_pos.ne' (by simpa using hh.symm)
  rw [multiplier, Matrix.det_mul]
  exact ((psdRoot (sandwich u)).isUnit_nonsing_inv_det hr).mul
    (u.1.isUnit_nonsing_inv_det hQ.det_pos.ne'.isUnit)

def relativeMultiplierError {d : ℕ} (b : Bool) (u v : Mat d × Mat d) : ℝ :=
  ‖toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) (fittedMultiplier b u v * (multiplier u)⁻¹ - 1)‖

/-- On the compact class of regular population pairs, closeness of the two
input matrices controls the operator norm for either form of studentization. -/
theorem uniformRelativeMultiplier (d : ℕ) (B c : ℝ) (hc : 0<c) (b : Bool)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ (conditioned d B c) ×ˢ conditioned d B c,
      ∀ v : Mat d × Mat d, v.2.PosSemidef → dist u v < r →
        relativeMultiplierError b u v < ε := by
  let K := (conditioned d B c) ×ˢ conditioned d B c
  let diag := fun u : Mat d × Mat d => (u,u)
  let D := {p : (Mat d × Mat d) × (Mat d × Mat d) | p.1.2.PosSemidef ∧ p.2.2.PosSemidef}
  let f := fun p : (Mat d × Mat d) × (Mat d × Mat d) => relativeMultiplierError b p.1 p.2
  have comp : IsCompact K := (compact_conditioned B c).prod (compact_conditioned B c)
  have co := comp.image (f:=diag) (continuous_id.prodMk continuous_id)
  have incl : diag '' K ⊆ D := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(posDef_of_conditioned hc hu.2).posSemidef,(posDef_of_conditioned hc hu.2).posSemidef⟩
  have cont : ∀ p ∈ diag '' K, ContinuousWithinAt f D p := by
    rintro _ ⟨u,hu,rfl⟩
    have hQ := posDef_of_conditioned hc hu.1
    have hJ := posDef_of_conditioned hc hu.2
    have M := multiplier_cwa u hQ hJ
    have cf : ContinuousWithinAt Prod.fst D (diag u) := continuous_fst.continuousWithinAt
    have cs : ContinuousWithinAt Prod.snd D (diag u) := continuous_snd.continuousWithinAt
    have c1 : ContinuousWithinAt (fun p : (Mat d × Mat d) × (Mat d × Mat d) =>
        multiplier p.1) D (diag u) :=
      M.comp_of_eq cf (show MapsTo Prod.fst D {v | v.2.PosSemidef} from fun _ h => h.1) rfl
    have c2 : ContinuousWithinAt (fun p : (Mat d × Mat d) × (Mat d × Mat d) =>
        multiplier p.2) D (diag u) :=
      M.comp_of_eq cs (show MapsTo Prod.snd D {v | v.2.PosSemidef} from fun _ h => h.2) rfl
    have cinv := (matrixInverse_continuousAt _ (multiplier_det_unit u hQ hJ).ne_zero).comp_continuousWithinAt_of_eq c1 rfl
    have cv := (invRoot_continuousWithinAt _ (sandwich_pd u hQ hJ)).comp
      (sandwich_ca u hQ).continuousWithinAt (fun v hv => sandwich_psd v hv)
    have root : ContinuousWithinAt (fun p : (Mat d × Mat d) × (Mat d × Mat d) =>
        invRoot (sandwich p.1)) D (diag u) :=
      cv.comp_of_eq cf (show MapsTo Prod.fst D {v | v.2.PosSemidef} from fun _ h => h.1) rfl
    have gram : ContinuousWithinAt (fun p : (Mat d × Mat d) × (Mat d × Mat d) =>
        p.2.1⁻¹) D (diag u) :=
      (matrixInverse_continuousAt _ hQ.det_pos.ne').comp_continuousWithinAt_of_eq
        ((continuous_fst.comp continuous_snd).continuousWithinAt (s:=D) (x:=diag u)) rfl
    have fit : ContinuousWithinAt (fun p : (Mat d × Mat d) × (Mat d × Mat d) =>
        fittedMultiplier b p.1 p.2) D (diag u) := by
      cases b
      · exact root.mul gram
      · exact c2
    have op : Continuous (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)) :=
      (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (op.continuousAt.comp_continuousWithinAt ((fit.mul cinv).sub continuousWithinAt_const)).norm
  obtain ⟨r,hr,h⟩ := uniformNearWithin f _ D co incl cont hε
  refine ⟨r,hr,?_⟩
  intro u hu v hv huv
  have hQ := posDef_of_conditioned hc hu.1
  have hJ := posDef_of_conditioned hc hu.2
  have h' := h (diag u) ⟨u,hu,rfl⟩ (u,v) ⟨hJ.posSemidef,hv⟩
    (show dist (diag u) (u,v) < r by simpa [diag,Prod.dist_eq,hr] using huv)
  have eq : f (diag u) = 0 := by
    change ‖toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) (fittedMultiplier b u u * (multiplier u)⁻¹ - 1)‖ = 0
    rw [fitted_self,Matrix.mul_nonsing_inv _ (multiplier_det_unit u hQ hJ),sub_self,map_zero,norm_zero]
  have pos : 0 ≤ f (u,v) := norm_nonneg _
  rw [eq,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg pos] at h'
  exact h'

/-- Pointwise relative perturbation for the same evaluation sample. -/
theorem multiplier_distance {d : ℕ} (b : Bool) (u v : Mat d × Mat d)
    (unit : IsUnit (multiplier u).det) (S : EuclideanSpace ℝ (Fin d)) :
    dist (toEuclideanCLM (𝕜:=ℝ) (multiplier u) S)
        (toEuclideanCLM (𝕜:=ℝ) (fittedMultiplier b u v) S) ≤
      relativeMultiplierError b u v * ‖toEuclideanCLM (𝕜:=ℝ) (multiplier u) S‖ := by
  let A := multiplier u
  let B := fittedMultiplier b u v
  let op := toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)
  have eq : op (B*A⁻¹-1) (op A S) = op B S-op A S := by
    rw [show op (B*A⁻¹-1) (op A S) = op ((B*A⁻¹-1)*A) S by rw [map_mul]; rfl,
      sub_mul,Matrix.nonsing_inv_mul_cancel_right _ _ unit,one_mul,map_sub]
    rfl
  rw [dist_comm,dist_eq_norm]
  exact eq ▸ (op (B*A⁻¹-1)).le_opNorm (op A S)

section Array
variable {d : ℕ} {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → Mat d × Mat d) (v : ∀ i, Ω i → Mat d × Mat d)
    (S T : ∀ i, Ω i → EuclideanSpace ℝ (Fin d))

/-- The conditional law for either estimated coefficient statistic. Its inputs
are the Gaussian limit of the standardized scores, consistency of the Gram
and residual meat, and the exceptional probability for the sample identities. -/
theorem studentizedOLSConvexLimit (feasible : Bool) (B c : ℝ) (hc : 0<c)
    (reg : ∀ i, u i ∈ (conditioned d B c) ×ˢ conditioned d B c)
    (meat : ∀ i ω, (v i ω).2.PosSemidef)
    (estimate : ∀ r p : ℝ, 0<r → 0<p → ∀ᶠ i in l, (μ i).real {ω | r≤dist (u i) (v i ω)}≤p)
    (bad : ∀ i, Set (Ω i)) (rare : ∀ p : ℝ, 0<p → ∀ᶠ i in l, (μ i).real (bad i)≤p)
    (fit : ∀ i ω, ω ∉ bad i → T i ω = toEuclideanCLM (𝕜:=ℝ) (fittedMultiplier feasible (u i) (v i ω)) (S i ω))
    (hw : ∀ i, AEMeasurable (fun ω => toEuclideanCLM (𝕜:=ℝ) (multiplier (u i)) (S i ω)) (μ i))
    (weak : Tendsto (fun i => rowLaw (μ i) _ (hw i)) l
      (𝓝 (⟨stdGaussian _,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
    (e : ℝ) (he : 0<e) :
    ∀ᶠ i in l, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Convexity.IsConvexSet ℝ A → |(μ i).real (T i ⁻¹' A)-(stdGaussian _).real A| < e := by
  let W := fun i ω => toEuclideanCLM (𝕜:=ℝ) (multiplier (u i)) (S i ω)
  let err := fun i ω => relativeMultiplierError feasible (u i) (v i ω)
  apply studentizedConvexLimit μ W hw T weak _ e he
  refine perturbationTendsToZero μ W hw T weak bad err ?_ rare ?_
  · intro i ω ok
    rw [fit i ω ok]
    exact multiplier_distance feasible _ _ (multiplier_det_unit _ (posDef_of_conditioned hc (reg i).1)
      (posDef_of_conditioned hc (reg i).2)) _
  · intro q p hq hp
    obtain ⟨r,hr,h⟩ := uniformRelativeMultiplier d B c hc feasible q hq
    filter_upwards [estimate r p hr hp] with i hi
    refine (measureReal_mono (μ:=μ i) ?_).trans hi
    intro ω herr
    by_contra no
    exact (not_lt_of_ge herr) (h _ (reg i) _ (meat i ω) (lt_of_not_ge no))
end Array
end
end GenericML.GaussianOLS
