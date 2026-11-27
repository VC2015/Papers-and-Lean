import DonskerUnionInterval
import DonskerMultiplierGeneral
import DonskerCanonicalLaw

/-! A covariate class with an ordinary Donsker limit on
the canonical iid sample has the joint sampling and Gaussian multiplier
limits required by the distribution-regression delta methods. -/

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.JointScore
open DRSelection.IntervalDR DRSelection.DonskerMultiplier
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
set_option maxHeartbeats 500000

variable {Z I : Type*} [MeasurableSpace Z] [TopologicalSpace I] [DiscreteTopology I]

/-- The scaled ordinary empirical process on the canonical product sample. -/
noncomputable def canonicalCovariateProcess (m : Z → (I →ᵇ ℝ)) (M : I →ᵇ ℝ)
    (n : ℕ) (x : Fin n → Z) : I →ᵇ ℝ :=
  (Real.sqrt n)⁻¹ • ∑ i, (m (x i) - M)

variable [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
    {r q k : ℕ} [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- The canonical ordinary Donsker hypothesis alone implies both joint
limits on the data experiment. Covariate rows may be nonmeasurable in the
supremum norm. Their coordinates are measurable. -/
theorem interval_union_from_donsker (s : Design μ P κ r q k)
    (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
    (m : Z → I →ᵇ ℝ) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let M := populationClass P m bounded
    (∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m M n x))) atTop (𝓝 (∫ z, h z ∂(νB : Measure _)))) →
    ∃ ν : ProbabilityMeasure (ClassState (r+q) I), IsTightMeasureSet {(ν : Measure (ClassState (r+q) I))} ∧
      (∃ Λ : ProbabilityMeasure (Fin (r+q) → C(Interval,ℝ)),
        (ν : Measure (ClassState (r+q) I)).map Prod.fst = (Λ : Measure (Fin (r+q) → C(Interval,ℝ))).map (vectorEmbed (r+q))) ∧
      (ν : Measure (ClassState (r+q) I)).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => h (ordinaryPaths (P ⊗ₘ κ) G s.X n o,
          empiricalClass s m M n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n)
        (fun v => (oracleStack G s.X o (w n) v, multiplierClass s m (w n) o v)) (ν : Measure _)) := by
  intro M hj
  obtain ⟨g,ρ,lawρ⟩ := FiniteIndexNets.exists_of_tight_law (I:=I) (νB : Measure (I →ᵇ ℝ)) tightB
  let Wz := fun i (o : Ω) => (s.X i o).1
  have mwz (i : ℕ) : Measurable (Wz i) := measurable_fst.comp (s.measurableX i)
  have iz : iIndepFun Wz (μ : Measure Ω) := s.iid.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have lawz (i : ℕ) : (μ : Measure Ω).map (Wz i) = P := by
    rw [show (μ : Measure Ω).map (Wz i) = ((μ : Measure Ω).map (s.X i)).map Prod.fst from
      (Measure.map_map measurable_fst (s.measurableX i)).symm,s.law i]
    exact Measure.fst_compProd P κ
  have obs (h : (I →ᵇ ℝ) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (empiricalClass s m M n o))) atTop
        (𝓝 (∫ z, h (g.support.view z) ∂(ρ : Measure _))) := by
    rw [← integral_map g.support.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable,lawρ]
    exact iid_hj_from_canonical _ (μ : Measure Ω) _ (sample_preserves (μ : Measure Ω) P Wz mwz iz lawz)
      (canonicalCovariateProcess m M) (νB : Measure _) hj h
  let F := fun z => fuse (m z) (0 : Unit →ᵇ ℝ)
  let c := fuse M (0 : Unit →ᵇ ℝ)
  have can (n : ℕ) (x : Fin n → Z) :
      blockPath Sum.inl (canonicalSum F c n x) = canonicalCovariateProcess m M n x := by
    ext i
    change canonicalSum F c n x (.inl i) = _
    simp only [canonicalSum,canonicalCovariateProcess,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.sub_apply]
    rfl
  have hcov (h : (I →ᵇ ℝ) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
        (fun x => h (blockPath Sum.inl (canonicalSum F c n x)))) atTop
        (𝓝 (∫ z, h (g.support.view z) ∂(ρ : Measure _))) := by
    simp only [can]
    rw [← integral_map g.support.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable,lawρ]
    exact hj h
  have net := canonical_donsker_multiplier_approx g ρ Sum.inl (μ : Measure Ω) P Wz mwz iz lawz F c
    hcov Q w hw hN
  have point (n : ℕ) (o : Ω) (v : V n) (i : I) :
      sharedSum (fun j : Fin n => F (Wz j.val o)) (w n) v (.inl i) = multiplierClass s m (w n) o v i := by
    simp only [sharedSum,multiplierClass,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]
    rfl
  have result := interval_union_from_covariate_net s G g.support (ρ : Measure _) m meas lp
    bounded Q w hw hi hN obs
  rw [← lawρ]
  apply result
  intro δ κ₀ η hd he hη
  simpa only [blockError,point] using net δ κ₀ η hd he hη

end DRSelection.TwoClass
