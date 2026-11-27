import LikelihoodMatrix

/-! The population Jacobian differentiates the genuine expectations of the
observed stage-specific scores. On a compact parameter neighborhood the
operator norms of all branch derivatives share an integrable constant bound. -/
open MeasureTheory Filter Set
open DRSelection.JointScore
open scoped Topology ContDiff
noncomputable section
namespace DRSelection.Model
variable {d k r : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

theorem differentiable_population_entry (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (hm : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (support : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (y : ℝ) (θ : Vec d) :
    DifferentiableAt ℝ (fun s' => ∫ w, observedEntry A a s dirs reg D Y y s' w ∂P) θ := by
  classical
  let e := likelihoodEntry A a s dirs
  let g := fun (i : Fin 3) (p : Vec d × Vec k) => fderiv ℝ (fun t => e i (t,p.2)) p.1
  have hg (i : Fin 3) : Continuous (g i) := by
    have h : ContDiff ℝ ∞ (fun wt : (Vec d × Vec k) × Vec d => e i (wt.2,wt.1.2)) :=
      (smooth_likelihoodEntry A a s dirs i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (h.fderiv contDiff_fst (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuous
  let F := observedEntry A a s dirs reg D Y y
  let G := fun x (w : Z × W) => if w.2 ∈ D then
    (if Y w.2 ≤ y then g 0 (x,reg w.1) else g 1 (x,reg w.1)) else g 2 (x,reg w.1)
  have hmG (x : Vec d) : StronglyMeasurable (G x) := by
    have piece (i : Fin 3) : StronglyMeasurable (fun w : Z × W => g i (x,reg w.1)) :=
      ((hg i).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable (hm.comp measurable_fst)
    apply StronglyMeasurable.ite (hD.preimage measurable_snd) _ (piece 2)
    exact StronglyMeasurable.ite (measurableSet_le (hY.comp measurable_snd) measurable_const) (piece 0) (piece 1)
  let K := Metric.closedBall θ 1
  have hk : IsCompact ((univ : Set (Fin 3)) ×ˢ (K ×ˢ S)) := isCompact_univ.prod ((isCompact_closedBall _ _).prod hS)
  have hnorm : Continuous (fun b : Fin 3 × Vec d × Vec k => ‖g b.1 b.2‖) :=
    continuous_prod_of_discrete_left.2 fun i => (hg i).norm
  obtain ⟨C,hC⟩ := hk.bddAbove_image hnorm.continuousOn
  have dom : ∀ᵐ w ∂P, ∀ x ∈ Metric.ball θ 1, ‖G x w‖ ≤ C := by
    apply ae_of_all
    intro w x hx
    have each (i : Fin 3) : ‖g i (x,reg w.1)‖ ≤ C :=
      hC ⟨(i,x,reg w.1),⟨mem_univ _,Metric.ball_subset_closedBall hx,support _⟩,rfl⟩
    dsimp only [G]
    split_ifs <;> apply each
  have hd (w : Z × W) (x : Vec d) : HasFDerivAt (fun u => F u w) (G x w) x := by
    have each (i : Fin 3) : HasFDerivAt (fun u => e i (u,reg w.1)) (g i (x,reg w.1)) x :=
      (((smooth_likelihoodEntry A a s dirs i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasFDerivAt
    by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
      simp only [F,G,observedEntry,ScoreIncrements.score,hd,hy,if_true,if_false] <;> apply each
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P) (F := F) (F' := G) zero_lt_one
    (.of_forall fun x => (measurable_observedEntry A a s dirs reg hm D hD Y hY y x).aestronglyMeasurable)
    (integrable_observedEntry P A a s dirs reg hm S hS support D hD Y hY y θ)
    (hmG θ).aestronglyMeasurable dom (integrable_const C)
    (.of_forall fun w x _ => hd w x)).differentiableAt

theorem population_score_fderiv (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stages : Fin r → Stage) (dirs : Fin r → List (Vec d)) (reg : Z → Vec k) (hm : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (support : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (y : ℝ) (θ : Vec d) :
    HasFDerivAt (fun t i => ∫ w, observedEntry A a (stages i) (dirs i) reg D Y y t w ∂P)
      (matrixPathMap (fun i j => ∫ w, observedEntry A a (stages i)
        (Pi.single j (1:ℝ)::dirs i) reg D Y y θ w ∂P)) θ := by
  classical
  let q := fun i t => ∫ w, observedEntry A a (stages i) (dirs i) reg D Y y t w ∂P
  have derivative (i : Fin r) : HasFDerivAt (q i) (fderiv ℝ (q i) θ) θ :=
    (differentiable_population_entry P A a (stages i) (dirs i) reg hm S hS support D hD Y hY y θ).hasFDerivAt
  apply matrix_of_partials q θ _ derivative
  intro i j
  let v : Vec d := Pi.single j 1
  have path : HasDerivAt (fun u : ℝ => θ+u • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ)
  have h : HasFDerivAt (q i) (fderiv ℝ (q i) θ) (θ + (0:ℝ) • v) := by simpa using derivative i
  have line := h.comp_hasDerivAt 0 path
  exact line.unique
    (population_entry_derivative P A a (stages i) (dirs i) reg hm S hS support D hD Y hY y θ v)

end DRSelection.Model
