import GenericMLGaussian.GaussianOLSMoments
import GenericMLGaussian.MatrixStudentization

/-! Uniform consistency of the fitted sample residual sandwich from raw joint
moments of the evaluation observations. -/
open MeasureTheory ProbabilityTheory Finset Set Filter Matrix
open GenericML.GaussianOLSLLN
open scoped Topology
namespace GenericML.GaussianOLSMoments
noncomputable section
variable {d : ℕ}

theorem continuousAt_fit (m : Moments d) (inv : (gram m).det ≠ 0) :
    ContinuousAt fit m := by
  have cg : ContinuousAt (gram (d:=d)) m := continuous_gram.continuousAt
  have ci : ContinuousAt (fun t : Moments d => (gram t)⁻¹) m :=
    (MatrixStudentization.matrixInverse_continuousAt (gram m) inv).comp cg
  have cc : ContinuousAt (cross (d:=d)) m := continuous_cross.continuousAt
  have cp : ContinuousAt (fun t : Moments d => ((gram t)⁻¹,cross t)) m := ci.prodMk cc
  have cm : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => q.1 *ᵥ q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact cm.continuousAt.comp cp

private theorem continuousAt_fitPair {E F G H : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H] (m : E)
    (q : E → F) (b : E → G) (j : E × G → H) (hq : ContinuousAt q m)
    (hb : ContinuousAt b m) (hj : ContinuousAt j (m,b m)) :
    ContinuousAt (fun t => (q t, j (t,b t))) m :=
  hq.prodMk (ContinuousAt.comp (f:=fun t => (t,b t)) (x:=m) hj (continuousAt_id.prodMk hb))

theorem continuousAt_estimatedPair (m : Moments d) (inv : (gram m).det ≠ 0) :
    ContinuousAt estimatedPair m :=
  continuousAt_fitPair m gram fit (fun p => meat p.1 p.2) continuous_gram.continuousAt
    (continuousAt_fit m inv) continuous_meat.continuousAt

open scoped Matrix.Norms.L2Operator
open scoped Matrix.Norms.Elementwise

/-- On any uniformly nonsingular population Gram class, raw moment consistency
implies consistency of the Gram and the residual meat computed at estimated OLS
coefficients. The bound is uniform over the conditional input probability laws. -/
theorem estimatedPair_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w,weight δ w ∂P) ≤ C)
      (_ : gram (population P) ∈ MatrixStudentization.conditioned d (1+C) c),
      μ.real {ω | ε ≤ dist (estimatedPair (population P)) (estimatedPair (empirical n W ω))} ≤ p := by
  let K : Set (Moments d) := Metric.closedBall 0 (1+C) ∩
    gram ⁻¹' MatrixStudentization.conditioned d (1+C) c
  have comp : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((MatrixStudentization.compact_conditioned (d:=d) (1+C) c).isClosed.preimage continuous_gram)
  have cont (m : Moments d) (hm : m∈K) : ContinuousWithinAt estimatedPair univ m :=
    (continuousAt_estimatedPair m (MatrixStudentization.posDef_of_conditioned hc hm.2).det_pos.ne').continuousWithinAt
  obtain ⟨r,hr,continuity⟩ := MatrixStudentization.uniformNearWithin estimatedPair K univ comp
    (subset_univ _) cont hε
  obtain ⟨N,hN⟩ := rawMoments_concentrate d (C:=C) hδ (half_pos hr) hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ
  have mem : population P ∈ K :=
    ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using population_norm_le P hδ iw hw,hQ⟩
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw)
  intro ω bad
  by_contra! no
  have dist' : dist (population P) (empirical n W ω) < r := by
    rw [dist_comm,dist_eq_norm]
    change ¬ r/2 < ‖empirical n W ω - population P‖ at no
    linarith
  exact (not_lt_of_ge bad) (continuity _ mem _ (mem_univ _) dist')

/-- Lower eigenvalue condition in quadratic-form language. -/
def lowerForm (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin d→ℝ, c*(∑ i, (v i)^2) ≤ dotProduct (star v) (A *ᵥ v)

theorem populationGram_class (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ C c : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) (hw : (∫ w,weight δ w ∂P) ≤ C)
    (hQ : lowerForm (gram (population P)) c) :
    gram (population P) ∈ MatrixStudentization.conditioned d (1+C) c := by
  refine ⟨?_,Matrix.IsHermitian.ext ?_,hQ⟩
  · intro i _ j _
    exact abs_le.mp ((norm_le_pi_norm (population P) ![some (some i),some (some j),none,none]).trans (population_norm_le P hδ iw hw))
  · intro i j
    simp only [star_trivial,population_formula_gram]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))

private def classBox (d : ℕ) (C c : ℝ) : Set (Moments d) :=
  Metric.closedBall 0 (1+C) ∩ gram ⁻¹' MatrixStudentization.conditioned d (1+C) c

private theorem compactBox (d : ℕ) (C c : ℝ) : IsCompact (classBox d C c) :=
  (isCompact_closedBall _ _).inter_right
    ((MatrixStudentization.compact_conditioned (d:=d) (1+C) c).isClosed.preimage continuous_gram)

/-- A uniform degree-four moment envelope and a Gram eigenvalue floor bound
the coordinates of the population meat, although the population slope varies. -/
theorem uniformConditioned (d : ℕ) (δ C c : ℝ) (hδ : 0<δ) (hc : 0<c) :
    ∃ B : ℝ, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      estimatedPair (population P) ∈ (MatrixStudentization.conditioned d B c) ×ˢ
        (MatrixStudentization.conditioned d B c) := by
  have cont : ContinuousOn (fun m : Moments d => (estimatedPair m).2) (classBox d C c) :=
    fun m hm => (continuous_snd.continuousAt.comp (continuousAt_estimatedPair m
      (MatrixStudentization.posDef_of_conditioned hc hm.2).det_pos.ne')).continuousWithinAt
  obtain ⟨D,hD⟩ := (compactBox d C c).exists_bound_of_continuousOn cont
  refine ⟨max (1+C) D,?_⟩
  intro P _ iw hw hQ hJ
  let m := population P
  have Qmem := populationGram_class P hδ iw hw hQ
  have mem : m ∈ classBox d C c :=
    ⟨by simpa [m,Metric.mem_closedBall] using population_norm_le P hδ iw hw,Qmem⟩
  refine ⟨⟨?_,Qmem.2⟩,⟨?_,Matrix.IsHermitian.ext ?_,hJ⟩⟩
  · intro i _ j _
    exact abs_le.mp ((abs_le.mpr (Qmem.1 i trivial j trivial)).trans (le_max_left _ _))
  · intro i _ j _
    exact abs_le.mp ((Matrix.norm_entry_le_entrywise_sup_norm ((estimatedPair m).2)).trans
      ((hD m mem).trans (le_max_right _ _)))
  · intro i j
    simp only [estimatedPair,star_trivial,population_meat P hδ iw]
    exact integral_congr_ae (ae_of_all _ (fun _ => by ring))

/-- Conditional, uniform consistency of the relative residual-based OLS sandwich,
starting with iid rows, the original moment envelope and the eigenvalue floors. -/
theorem relativeSandwich_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      μ.real {ω | ε ≤ dist (1 : Matrix (Fin d) (Fin d) ℝ)
        (MatrixStudentization.sandwich (estimatedPair (empirical n W ω)) *
           (MatrixStudentization.sandwich (estimatedPair (population P)))⁻¹)} ≤ p := by
  obtain ⟨B,hB⟩ := uniformConditioned d δ C c hδ hc
  obtain ⟨r,hr,hrel⟩ := MatrixStudentization.uniformRelativeSandwich d B c hc hε
  obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ hJ
  have mem := hB P iw hw hQ hJ
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw (populationGram_class P hδ iw hw hQ))
  intro ω bad
  by_contra no
  exact (not_lt_of_ge bad) (hrel _ mem (estimatedPair (empirical n W ω)) (lt_of_not_ge no))

/-- On the same class, the fitted standardizing matrix and sandwich themselves
converge jointly. This supplies the multiplier in the studentized score identity. -/
theorem multiplier_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      let pair := fun u : MatrixStudentization.Mat d × MatrixStudentization.Mat d =>
        (MatrixStudentization.sandwich u, MatrixStudentization.multiplier u)
      μ.real {ω | ε ≤ dist (pair (estimatedPair (population P))) (pair (estimatedPair (empirical n W ω)))} ≤ p := by
  obtain ⟨B,hB⟩ := uniformConditioned d δ C c hδ hc
  obtain ⟨r,hr,hrel⟩ := MatrixStudentization.uniformSandwichMultiplier d B c hc hε
  obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ hJ
  have mem := hB P iw hw hQ hJ
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw (populationGram_class P hδ iw hw hQ))
  intro ω bad
  by_contra no
  exact (not_lt_of_ge bad) (hrel _ mem (estimatedPair (empirical n W ω)) (empirical_meat_psd W ω _) (lt_of_not_ge no))

end
end GenericML.GaussianOLSMoments
