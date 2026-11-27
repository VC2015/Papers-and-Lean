import GenericMLGaussian.OLSStatistic
import GenericMLGaussian.OLSBridge
import GenericMLGaussian.OLSStudentizedLaw
import GenericMLGaussian.FittedScoreCLTInputs
import GenericMLGaussian.TriangularCLT

/-! Lemma D.1 for the regular conditional evaluation law. The same error bound
works for every conditional observation distribution in the stated class. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter Finset
open scoped Topology MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace GenericML.GaussianOLS
open GaussianOLSMoments MatrixStudentization
noncomputable section

local instance paperD1Convex {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

structure RegularLaw (d : ℕ) (δ c C : ℝ) where
  law : Measure (Obs d)
  prob : IsProbabilityMeasure law
  iy : Integrable (fun w : Obs d => |w.1|^((4:ℝ)+δ)) law
  ix : Integrable (fun w => ‖obsVector w‖^((4:ℝ)+δ)) law
  moment : (∫ w : Obs d, |w.1|^((4:ℝ)+δ) ∂law) + (∫ w, ‖obsVector w‖^((4:ℝ)+δ) ∂law) ≤ C
  gramLower : lowerForm (gram (population law)) c
  meatLower : lowerForm (estimatedPair (population law)).2 c

attribute [instance] RegularLaw.prob

theorem regularSequence {d : ℕ} {δ c C : ℝ} (hδ : 0<δ) (hc : 0<c) (hC : 0≤C)
    (P : ℕ → RegularLaw d δ c C) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (W : ∀ n, Fin n → Ω n → Obs d) (ind : ∀ n, iIndepFun (W n) (μ n))
    (idlaw : ∀ n i, IdentDistrib (W n i) id (μ n) (P n).law)
    (b : Bool) {e : ℝ} (he : 0<e) :
    ∀ᶠ n in atTop, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Convexity.IsConvexSet ℝ A →
      |(μ n).real (coefficientStatistic b (P n).law (W n) ⁻¹' A) -
        (stdGaussian _).real A| < e := by
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (by linarith)
  have hηδ : 2*η ≤ δ := by linarith [min_le_right (1:ℝ) (δ/2)]
  obtain ⟨M,hM⟩ := uniformFittedScoreCLTInputs d hδ hη hηδ hc hC
  obtain ⟨D,hD⟩ := uniformConditioned d δ C c hδ hc
  let u := fun n => estimatedPair (population (P n).law)
  let v := fun n ω => estimatedPair (empirical n (W n) ω)
  let raw := fun n => fittedRaw (fit (population (P n).law))
  let op := fun n => toEuclideanCLM (𝕜:=ℝ) (multiplier (u n))
  let y := fun n w => op n (raw n w)
  let S := fun (n : ℕ) (ω : Ω n) => (Real.sqrt n)⁻¹ • ∑ i, raw n (W n i ω)
  have inputs n := hM (P n).law (P n).iy (P n).ix (P n).moment (P n).gramLower (P n).meatLower
  have prim n := euclidPrimitiveWeight (P n).law hδ (P n).iy (P n).ix (P n).moment
  have cont n : Continuous (y n) := by
    apply (op n).continuous.comp
    exact (PiLp.continuous_toLp 2 _).comp
      ((continuous_fst.sub (continuous_snd.dotProduct continuous_const)).smul continuous_snd)
  have meas n i : IdentDistrib (fun ω => y n (W n i ω)) (y n) (μ n) (P n).law :=
    (idlaw n i).comp (cont n).measurable
  have clt := GenericMLGaussian.triangularIIDWeak μ (fun n => (P n).law)
    (fun n i ω => y n (W n i ω)) y
    (fun n => (ind n).comp (fun _ => y n) (fun _ => (cont n).measurable)) meas
    (fun n => (inputs n).1) (fun n => (inputs n).2.1) (fun n => (inputs n).2.2.1)
    hη (min_le_left _ _) (fun n => (inputs n).2.2.2.1) (fun n => (inputs n).2.2.2.2)
  have eqn (n : ℕ) : (fun ω => op n (S n ω)) =
      (fun ω => (Real.sqrt n)⁻¹ • ∑ i, y n (W n i ω)) := by
    funext ω
    simp only [S,y,map_smul,map_sum]
  have hw n : AEMeasurable (fun ω => op n (S n ω)) (μ n) := by
    rw [eqn]
    exact (Finset.aemeasurable_fun_sum _ (fun i _ => (meas n i).aemeasurable_fst)).const_smul ((Real.sqrt (n:ℝ))⁻¹)
  apply studentizedOLSConvexLimit μ u v S (fun n => coefficientStatistic b (P n).law (W n))
    b D c hc (fun n => hD (P n).law (prim n).1 (prim n).2 (P n).gramLower (P n).meatLower)
    (fun n ω => empirical_meat_psd (W n) ω _) _ (fun n => {ω | (gram (empirical n (W n) ω)).det=0}) _
    (fun n ω ok => statistic_eq_score b (P n).law (W n) ω ok) hw _ e he
  · intro r p hr hp
    obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn (P n).law (μ n) (W n) (idlaw n) (fun _ _ ne => (ind n).indepFun ne)
      (prim n).1 (prim n).2 (populationGram_class (P n).law hδ (prim n).1 (prim n).2 (P n).gramLower)
  · intro p hp
    obtain ⟨N,hN⟩ := singularGram_concentrate d (C:=C) hδ hc hp
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn (P n).law (μ n) (W n) (idlaw n) (fun _ _ ne => (ind n).indepFun ne)
      (prim n).1 (prim n).2 (P n).gramLower
  · convert clt using 1
    funext n
    apply Subtype.ext
    change (μ n).map (fun ω => op n (S n ω)) = _
    rw [eqn]

abbrev rowSample (d n : ℕ) := Fin n → Obs d
def sampleLaw {d : ℕ} (n : ℕ) (P : Measure (Obs d)) := Measure.pi (fun _ : Fin n => P)

theorem uniformRegularGaussian (d : ℕ) {δ c C : ℝ} (hδ : 0<δ) (hc : 0<c) (hC : 0≤C)
    (b : Bool) {e : ℝ} (he : 0<e) :
    ∀ᶠ n in atTop, ∀ r : RegularLaw d δ c C,
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Convexity.IsConvexSet ℝ A →
      |(sampleLaw n r.law).real (coefficientStatistic b r.law (fun i w => w i) ⁻¹' A) -
        (stdGaussian _).real A| < e := by
  classical
  by_cases ne : Nonempty (RegularLaw d δ c C)
  · letI := ne
    apply uniformFromSelections
    intro rows
    apply regularSequence hδ hc hC rows (fun n => Measure.pi (fun _ : Fin n => (rows n).law))
      (fun _ i w => w i) _ _ b he
    · exact fun n => iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)
    · intro n i
      have ev := measurePreserving_eval (fun _ : Fin n => (rows n).law) i
      exact ⟨ev.measurable.aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using ev.map_eq⟩
  · exact Filter.Eventually.of_forall (fun _ r => (ne ⟨r⟩).elim)

end
end GenericML.GaussianOLS
