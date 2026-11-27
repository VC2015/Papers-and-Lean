import ProbabilityApproximation.ConvexGeometry.GaussianShellCoarea
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Weak convergence to the standard multivariate Gaussian implies simultaneous
convergence over all Borel convex sets. This step is independent of the CLT used
to prove weak convergence and does not require a third moment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace GenericML.GaussianOLS
noncomputable section

local instance convexSpaceWeakConvex {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

theorem convexErrorOfProkhorov {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (r : ℝ) (hr : 0 < r)
    (hp : levyProkhorovEDist ν (stdGaussian (EuclideanSpace ℝ (Fin d))) < ENNReal.ofReal r)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hm : MeasurableSet A)
    (hc : Convexity.IsConvexSet ℝ A) :
    |ν.real A-(stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
      (1 + ballGaussianPerimeterConstant d)*r := by
  let G := stdGaussian (EuclideanSpace ℝ (Fin d))
  let O := Metric.cthickening r (closure A)
  let I := convexInnerParallel A r
  have incO : A ⊆ O := subset_closure.trans (Metric.self_subset_cthickening _)
  have incI : I ⊆ A := convexInnerParallel_subset A hr
  have thickO : Metric.thickening r A ⊆ O :=
    (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_subset_of_subset _ subset_closure)
  have thickI : Metric.thickening r I ⊆ A := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp hx
    exact (mem_convexInnerParallel_iff_ball_subset.mp hy) hd
  have shell := stdGaussian_shell_pair_le_ball hc hr.le
  have su : G.real O-G.real A ≤ ballGaussianPerimeterConstant d*r := by
    rw [← measureReal_sdiff incO hm]; exact shell.1
  have sl : G.real A-G.real I ≤ ballGaussianPerimeterConstant d*r := by
    rw [← measureReal_sdiff incI (measurableSet_convexInnerParallel _ _)]; exact shell.2
  have a := left_measure_le_of_levyProkhorovEDist_lt hp hm
  have b := right_measure_le_of_levyProkhorovEDist_lt hp (measurableSet_convexInnerParallel A r)
  simp only [ENNReal.toReal_ofReal hr.le] at a b
  have a' : ν A ≤ G O + ENNReal.ofReal r := a.trans (add_le_add (measure_mono thickO) le_rfl)
  have b' : G I ≤ ν A + ENNReal.ofReal r := b.trans (add_le_add (measure_mono thickI) le_rfl)
  have ua := ENNReal.toReal_mono (by finiteness) a'
  have lb := ENNReal.toReal_mono (by finiteness) b'
  simp only [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ← Measure.real_def] at ua lb
  change |ν.real A-G.real A| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The error bound is uniform in the test region, even for lower-dimensional
convex sets and unbounded ones. The index can be an arbitrary filter. -/
theorem weakGaussianUniformConvex {d : ℕ} {ι : Type*} {l : Filter ι}
    (ν : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hweak : Tendsto ν l (𝓝 (⟨stdGaussian _,inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))) (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in l, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Convexity.IsConvexSet ℝ A →
      |(ν i).toMeasure.real A-(stdGaussian (EuclideanSpace ℝ (Fin d))).real A| < e := by
  let G : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨stdGaussian _,inferInstance⟩
  let K := ballGaussianPerimeterConstant d
  have hK : 0 ≤ K := by unfold K ballGaussianPerimeterConstant; positivity
  let r := e/(2*(1+K))
  have hr : 0 < r := by dsimp [r]; positivity
  have hh := LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hweak
  have hd := Metric.tendsto_nhds.mp hh r hr
  filter_upwards [hd] with i hi
  intro A ha hA
  change levyProkhorovDist (ν i).toMeasure G.toMeasure < r at hi
  have hlt : levyProkhorovEDist (ν i).toMeasure G.toMeasure < ENNReal.ofReal r := by
    rw [← ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le]
    exact hi
  have bd := convexErrorOfProkhorov (ν i).toMeasure r hr hlt A ha hA
  apply bd.trans_lt
  change (1+K)*r < e
  have eq : (1+K)*r = e/2 := by
    dsimp [r]
    field_simp [show 1+K≠0 by linarith]
  linarith

end
end GenericML.GaussianOLS
