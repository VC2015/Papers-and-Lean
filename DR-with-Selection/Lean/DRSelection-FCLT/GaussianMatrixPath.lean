import MatrixPathMap
import JointCenteredTarget
import InferenceAlgebra

open MeasureTheory ProbabilityTheory Set Matrix
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace DRSelection.JointScore

/-- A covariance kernel specifies the centered Gaussian law of every finite
list of coordinate evaluations, even for singular covariance matrices. -/
noncomputable def GaussianKernelLaw {d : ℕ} (ν : Measure (Fin d → C(Interval,ℝ)))
    (Γ : Interval → Interval → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin d) (t : Fin n → Interval),
    ∃ hV : Matrix.PosSemidef (fun j l => Γ (t j) (t l) (a j) (a l)),
      ν.map (fun u j => u (a j) (t j)) = gridGaussianLaw hV.sqrt

noncomputable def pathMatrix {k d : ℕ} (B : Fin k → Fin d → C(Interval,ℝ)) (t : Interval) :
    Matrix (Fin k) (Fin d) ℝ := fun j i => B j i t

noncomputable def sandwichKernel {k d : ℕ} (B : Fin k → Fin d → C(Interval,ℝ))
    (Γ : Interval → Interval → Matrix (Fin d) (Fin d) ℝ) (s t : Interval) :
    Matrix (Fin k) (Fin k) ℝ := pathMatrix B s * Γ s t * (pathMatrix B t)ᵀ

private theorem gram_cov {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    gridCov A = A * Aᴴ := by
  ext i j
  simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem cov_root {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef) :
    gridCov hV.sqrt = V := by
  rw [gram_cov,hV.posSemidef_sqrt.isHermitian,hV.sqrt_mul_self]

private theorem weight_cov {k d p m : ℕ} (A : Fin p → Fin m → ℝ) (a : Fin k → Fin d → Fin p)
    (w : Fin k → Fin d → ℝ) (j l : Fin k) :
    gridCov (fun j x => ∑ i, w j i*A (a j i) x) j l =
      ∑ i, ∑ h, w j i*gridCov A (a j i) (a l h)*w l h := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [gridCov, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem weight_gaussian {k d p m : ℕ} (A : Fin p → Fin m → ℝ) (a : Fin k → Fin d → Fin p)
    (w : Fin k → Fin d → ℝ) :
    (gridGaussianLaw A).map (fun x j => ∑ i, w j i*x (a j i)) =
      gridGaussianLaw (fun j l => ∑ i, w j i*A (a j i) l) := by
  let L := fun (x : Fin p → ℝ) (j : Fin k) => ∑ i, w j i*x (a j i)
  have mL : Measurable L := by dsimp [L]; fun_prop
  rw [gridGaussianLaw,Measure.map_map mL (gridTransform_measurable A), gridGaussianLaw]
  congr 1
  funext z j
  change (∑ i, w j i * (∑ l, A (a j i) l*z l)) = ∑ l, (∑ i, w j i*A (a j i) l)*z l
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- A continuous threshold-dependent matrix maps a jointly Gaussian path
law to another such law. The two thresholds contribute different matrix
factors to its covariance. Every cross-coordinate term is retained. -/
theorem matrix_gaussian_kernel {d k : ℕ} (ν : Measure (Fin d → C(Interval,ℝ)))
    (Γ : Interval → Interval → Matrix (Fin d) (Fin d) ℝ) (law : GaussianKernelLaw ν Γ)
    (B : Fin k → Fin d → C(Interval,ℝ)) :
    GaussianKernelLaw (ν.map (matrixPathMap B)) (sandwichKernel B Γ) := by
  intro n c t
  let dec := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).symm
  let sel (j : Fin n) (i : Fin d) := finProdFinEquiv (i,j)
  let ev (u : Fin d → C(Interval,ℝ)) (q : Fin (d*n)) := u (dec q).1 (t (dec q).2)
  let w (j : Fin n) (i : Fin d) := B (c j) i (t j)
  let L (x : Fin (d*n) → ℝ) (j : Fin n) := ∑ i, w j i*x (sel j i)
  let ev' (u : Fin k → C(Interval,ℝ)) (j : Fin n) := u (c j) (t j)
  have mE : Measurable ev := measurable_pi_lambda _ fun q =>
    (continuous_eval_const (F := C(Interval,ℝ)) (t (dec q).2)).measurable.comp (measurable_pi_apply _)
  have mE' : Measurable ev' := measurable_pi_lambda _ fun j =>
    (continuous_eval_const (F := C(Interval,ℝ)) (t j)).measurable.comp (measurable_pi_apply _)
  have mL : Measurable L := by unfold L; fun_prop
  have eq : ev' ∘ (matrixPathMap B) = L ∘ ev := by
    funext x j
    change matrixPathMap B x (c j) (t j) = ∑ i, w j i * x (dec (sel j i)).1 (t (dec (sel j i)).2)
    simp only [matrixPathMap_cont_apply, w, dec, sel, Equiv.symm_apply_apply]
  obtain ⟨hV,hG⟩ := law (d*n) (fun q => (dec q).1) (fun q => t (dec q).2)
  let A (j : Fin n) (l : Fin (d*n)) := ∑ i, w j i * hV.sqrt (sel j i) l
  have hg : (ν.map (matrixPathMap B)).map ev' = gridGaussianLaw A := by
    rw [Measure.map_map mE' (matrixPathMap B).continuous.measurable, eq, ← Measure.map_map mL mE]
    change (ν.map (fun u q => u (dec q).1 (t (dec q).2))).map L = _
    rw [hG]
    exact weight_gaussian _ _ _
  let K : Matrix (Fin n) (Fin n) ℝ := fun j l => sandwichKernel B Γ (t j) (t l) (c j) (c l)
  have hcov : gridCov A = K := by
    funext j l
    rw [show gridCov A j l = _ from weight_cov hV.sqrt sel w j l,cov_root hV]
    change (∑ i, ∑ h, w j i*Γ (t (dec (sel j i)).2) (t (dec (sel l h)).2)
      (dec (sel j i)).1 (dec (sel l h)).1 * w l h) = _
    simp only [dec,sel,Equiv.symm_apply_apply, w, K,sandwichKernel,pathMatrix,Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hK : K.PosSemidef := by
    rw [← hcov,gram_cov]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact ⟨hK,hg.trans (gridGaussianLaw_eq_of_cov _ _ (hcov.trans (cov_root hK).symm))⟩

/-- The matrix transform on bounded paths has an explicit continuous-path
representation under the target law. -/
theorem matrixPathMap_embedded_law {d k : ℕ} (ν : Measure (Fin d → C(Interval,ℝ)))
    (B : Fin k → Fin d → C(Interval,ℝ)) :
    (ν.map (vectorEmbed d)).map (matrixPathMap (fun j i => embed (B j i))) =
      (ν.map (matrixPathMap B)).map (vectorEmbed k) := by
  rw [Measure.map_map (matrixPathMap _).continuous.measurable (vectorEmbed_continuous d).measurable,
    Measure.map_map (vectorEmbed_continuous k).measurable (matrixPathMap B).continuous.measurable]
  exact congrArg (Measure.map · ν) (funext (matrixPathMap_embed B))

theorem matrixPathMap_ae_continuous {d k : ℕ} (ν : Measure (Fin d → C(Interval,ℝ)))
    (B : Fin k → Fin d → C(Interval,ℝ)) :
    ∀ᵐ x ∂(ν.map (vectorEmbed d)).map (matrixPathMap (fun j i => embed (B j i))),
      ∀ j, Continuous (fun t : Interval => x j ⟨t⟩) := by
  rw [matrixPathMap_embedded_law]
  have inj : Function.Injective (vectorEmbed k) := by
    intro x y e
    exact funext fun j => isometry_embed.injective (congrFun e j)
  have hr := ((vectorEmbed_continuous k).measurableEmbedding inj).measurableSet_range
  filter_upwards [ae_map_mem_range _ hr (ν.map (matrixPathMap B))] with x hx
  obtain ⟨g,rfl⟩ := hx
  exact fun j => (g j).continuous

noncomputable def scoreKernel {W : Type*} [MeasurableSpace W] {d : ℕ} (P : Measure W)
    (S : Fin d → Interval → W → ℝ) (s t : Interval) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => (∫ z, S a s z*S b t z ∂P) - (∫ z, S a s z ∂P)*(∫ z, S b t z ∂P)

/-- Apply the threshold-dependent operator to the actual population score
target. Its transformed law is tight on continuous paths and its covariance
is the two-sided sandwich of the raw population cross-covariances. -/
theorem transformed_score_target {W : Type*} [MeasurableSpace W] {d k : ℕ}
    (P : Measure W) [IsProbabilityMeasure P] (S : Fin d → Interval → W → ℝ)
    (hS : ∀ c t, Measurable (S c t)) (hLp : ∀ c t, MemLp (S c t) 2 P) (C : Fin d → ℝ)
    (inc : ∀ c (s t : Interval), (∫ z, (S c s z-S c t z)^2 ∂P) ≤ C c*|s.val-t.val|)
    (B : Fin k → Fin d → C(Interval,ℝ)) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      GaussianKernelLaw ν (scoreKernel P S) ∧
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ))).map (matrixPathMap B)} ∧
      GaussianKernelLaw ((ν : Measure (Fin d → C(Interval,ℝ))).map (matrixPathMap B))
        (sandwichKernel B (scoreKernel P S)) := by
  obtain ⟨ν,hT,hG⟩ := joint_curve_target_cov P S hS hLp C inc
  have h : GaussianKernelLaw ν (scoreKernel P S) := hG
  letI : IsProbabilityMeasure ((ν : Measure (Fin d → C(Interval,ℝ))).map (matrixPathMap B)) :=
    isProbabilityMeasure_map (matrixPathMap B).continuous.measurable.aemeasurable
  exact ⟨ν,hT,h,isTightMeasureSet_singleton,matrix_gaussian_kernel ν _ h B⟩

end DRSelection.JointScore
