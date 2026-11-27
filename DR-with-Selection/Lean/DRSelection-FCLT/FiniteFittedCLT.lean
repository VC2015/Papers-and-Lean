import FiniteFitMatrix
import JointGridLaw

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.Fit DRSelection.Model DRSelection.StochasticZ DRSelection.JointScore DRSelection.CLT
open DRSelection.OuterWeak DRSelection.TwoStep
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d m k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

noncomputable def sampleScore (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dir : Fin m → Vec d) (reg : Z → Vec k) (y : Fin m → ℝ)
    (n : ℕ) (o : O) (x : Vec d) (i : Fin m) : ℝ :=
  DRSelection.FCLT.BracketULLN.average X (row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y x i) n o

omit [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W] in
theorem sampleScore_derivative (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dir : Fin m → Vec d) (reg : Z → Vec k) (y : Fin m → ℝ)
    (n : ℕ) (o : O) (x : Vec d) :
    HasFDerivAt (sampleScore X D Y A a s dir reg y n o)
      (matrixPathMap (sampleJacobian X D Y A a s dir reg y (n,o) x)) x := by
  apply hasFDerivAt_pi''
  intro i
  have H := sample_score_fderiv (A i) (a i) (fun _ : Fin 1 => s i) (fun _ => [dir i]) reg D Y (y i) x X n o
  have HH := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt.comp x H
  exact HH

omit [MeasurableSpace O] in
private theorem scaled_score_eq {S : Type*} [MeasurableSpace S] (P : Measure S)
    (X : ℕ → O → S) (ψ : Fin d → S → ℝ) (zero : ∀ i, (∫ w, ψ i w ∂P) = 0) (n : ℕ) (o : O) :
    Real.sqrt n • (fun i => DRSelection.FCLT.BracketULLN.average X (ψ i) n o) =
      scaledGridSum (fun i => jointRow P ψ ∘ X i) n o := by
  funext i
  rw [Pi.smul_apply]
  unfold scaledGridSum DRSelection.FCLT.BracketULLN.average
  simp only [smul_eq_mul,Function.comp_apply,jointRow,zero,sub_zero,Fin.sum_univ_eq_sum_range]
  by_cases hn : n = 0
  · simp [hn]
  · have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have eq := Real.sq_sqrt pos.le
    rw [← Fin.sum_univ_eq_sum_range (fun l => ψ i (X l o))]
    field_simp [pos.ne',(Real.sqrt_pos.mpr pos).ne']
    linear_combination (∑ j : Fin n, ψ i (X j.val o))*eq

private theorem finite_grid_upper {S : Type*} [MeasurableSpace S] (μ : ProbabilityMeasure O)
    (P : Measure S) [IsProbabilityMeasure P] (X : ℕ → O → S) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X (μ : Measure O)) (law : ∀ i, (μ : Measure O).map (X i) = P)
    (ψ : Fin d → S → ℝ) (mψ : ∀ i, Measurable (ψ i)) (hψ : ∀ i, MemLp (ψ i) 2 P) (g : Vec d →ᵇ ℝ) :
    Tendsto (fun n => upper μ (fun o => g (scaledGridSum (fun i => jointRow P ψ ∘ X i) n o))) atTop
      (𝓝 (∫ z, g z ∂(jointGridLaw P ψ mψ hψ : Measure _))) := by
  let x := fun i => jointRow P ψ ∘ X i
  have mm (i : ℕ) : Measurable (x i) := (measurable_jointRow P ψ mψ).comp (mx i)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_grid_clt (μ : Measure O) P X mx ind law ψ mψ hψ) g
  apply h.congr
  intro n
  have m := measurable_scaledGridSum x mm n
  change (∫ z, g z ∂(μ : Measure O).map (scaledGridSum x n)) = _
  rw [integral_map m.aemeasurable g.continuous.aestronglyMeasurable]
  exact (expectations_of_measurable _ _ (g.continuous.measurable.comp m)
    ((integrable_const ‖g‖).mono' (g.continuous.measurable.comp m).aestronglyMeasurable
      (.of_forall (fun o => g.norm_coe_le_norm _)))).1.symm

theorem matrix_left_inverse (H : Matrix (Fin d) (Fin d) ℝ) (det : H.det ≠ 0) :
    Function.LeftInverse (matrixPathMap ((H⁻¹) : Matrix (Fin d) (Fin d) ℝ)) (matrixPathMap H) := by
  intro x
  have he (B : Matrix (Fin d) (Fin d) ℝ) (z : Vec d) : matrixPathMap B z = B.mulVec z :=
    funext fun i => matrixPathMap_apply _ _ i
  rw [he,he]
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),Matrix.one_mulVec]

/-- A finite system of Gaussian likelihood score equations converges jointly
to the signed inverse-Jacobian transform of its centered Gaussian score law.
The thresholds are arbitrary and their distributions may have atoms. -/
theorem finite_fitted_asymptotics (μ : ProbabilityMeasure O) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X (μ : Measure O)) (law : ∀ i, (μ : Measure O).map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S) (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ)
    (fit : ℕ × O → Vec d) (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)) (𝓝 θ))
    (center : ∀ i, (∫ w, row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ i w ∂P) = 0)
    (roots : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure),
      sampleScore X D Y A a s dir reg y p.1 p.2 (fit p) = 0)
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0) :
    let ψ := row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ
    let ν := jointGridLaw P ψ (row_measurable D hD Y hY A a s _ reg mr y θ)
      (row_memLp P D hD Y hY A a s _ reg mr S hS supp y θ bx)
    let M := matrixPathMap (((jacobian P D Y A a s dir reg y θ)⁻¹) : Matrix (Fin d) (Fin d) ℝ)
    let Z := fun (n : ℕ) o => Real.sqrt n • (fit (n,o)-θ)
    Tendsto (fun p : ℕ × O => Z p.1 p.2 + M (scaledGridSum (fun i => jointRow P ψ ∘ X i) p.1 p.2))
      (outerFilter atTop (fun _ => (μ : Measure O).toOuterMeasure)) (𝓝 0) ∧
    ∀ g : Vec d →ᵇ ℝ,
      Tendsto (fun n => upper μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g (-M z) ∂(ν : Measure _))) ∧
      Tendsto (fun n => lower μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g (-M z) ∂(ν : Measure _))) := by
  intro ψ ν M Z
  let H := jacobian P D Y A a s dir reg y θ
  let B := sampleJacobian X D Y A a s dir reg y
  let q := sampleScore X D Y A a s dir reg y
  let l := outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)
  let X₀ := fun i => jointRow P ψ ∘ X i
  obtain ⟨e,h0,elim,bound⟩ := model_segment_error (μ : Measure O) P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con
  apply (fitted_equation_hj μ ν q (fun n o => fit (n,o)) θ (scaledGridSum X₀) (matrixPathMap H) M
    (matrix_left_inverse _ det) (fun n o => d*e (n,o)) (fun n o => mul_nonneg (Nat.cast_nonneg _) (h0 _))
    (by simpa using elim.const_mul (d:ℝ)) (scaled_score_eq P X ψ center) ?_ ?_ ?_)
  · apply tendsto_const_nhds.congr'
    filter_upwards [roots] with p hp
    change 0 = ‖Real.sqrt p.1 • sampleScore X D Y A a s dir reg y p.1 p.2 (fit p)‖
    rw [hp,smul_zero,norm_zero]
  · filter_upwards [bound] with p hp
    exact ⟨fun x => matrixPathMap (B p x),fun x hx =>
      ⟨(sampleScore_derivative X D Y A a s dir reg y p.1 p.2 x).hasFDerivWithinAt,matrix_norm_error _ H _ (h0 p) (hp x hx)⟩⟩
  · exact finite_grid_upper μ P X mx ind law ψ _ _

/-- The finite coefficient process limit, projected from its joint linear representation. -/
theorem finite_fitted_clt (μ : ProbabilityMeasure O) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X (μ : Measure O)) (law : ∀ i, (μ : Measure O).map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S) (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ)
    (fit : ℕ × O → Vec d) (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)) (𝓝 θ))
    (center : ∀ i, (∫ w, row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ i w ∂P) = 0)
    (roots : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure),
      sampleScore X D Y A a s dir reg y p.1 p.2 (fit p) = 0)
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0) :
    let ψ := row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ
    let ν := jointGridLaw P ψ (row_measurable D hD Y hY A a s _ reg mr y θ)
      (row_memLp P D hD Y hY A a s _ reg mr S hS supp y θ bx)
    let M := matrixPathMap (((jacobian P D Y A a s dir reg y θ)⁻¹) : Matrix (Fin d) (Fin d) ℝ)
    let Z := fun (n : ℕ) o => Real.sqrt n • (fit (n,o)-θ)
    ∀ g : Vec d →ᵇ ℝ,
      Tendsto (fun n => upper μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g (-M z) ∂(ν : Measure _))) ∧
      Tendsto (fun n => lower μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g (-M z) ∂(ν : Measure _))) := by
  exact (finite_fitted_asymptotics μ P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx
    fit fbox con center roots det).2

end DRSelection.FiniteThreshold
