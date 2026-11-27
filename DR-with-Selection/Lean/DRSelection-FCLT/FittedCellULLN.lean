import OuterScoreULLN
import ScoreULLN
import UniformHessianInverse

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.ScoreIncrements DRSelection.FCLT.Brackets DRSelection.FCLT.BracketULLN
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

noncomputable def InBox (x : Fin d → ℝ) := ∀ i, x i ∈ Icc 0 1

/-- Each component may be a likelihood, a score, or an entry of a Hessian
or cross-Jacobian. Bounds apply only on the chosen parameter box. -/
structure CellRegular (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) where
  B : ℝ
  L : ℝ
  hB : 0 ≤ B
  hL : 0 ≤ L
  measurable : ∀ j θ, InBox θ → Measurable (c j θ)
  bounded : ∀ j θ, InBox θ → ∀ z, |c j θ z| ≤ B
  lipschitz : ∀ j θ φ, InBox θ → InBox φ → ∀ z, |c j θ z-c j φ z| ≤ L*dist θ φ

noncomputable def boxValue (x : Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact if InBox x then x else 0

theorem boxValue_mem (x : Fin d → ℝ) : InBox (boxValue x) := by
  classical
  unfold boxValue
  split_ifs with h
  · exact h
  · intro i
    simp

theorem boxValue_eq {x : Fin d → ℝ} (h : InBox x) : boxValue x = x := by
  classical
  simp [boxValue,h]

private theorem bounded_integrable {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : S → ℝ) (hf : Measurable f) (B : ℝ) (bound : ∀ x, |f x| ≤ B) : Integrable f P :=
  ((MemLp.of_bound (p := 2) hf.aestronglyMeasurable B (ae_of_all _ bound)).integrable (by norm_num))

omit [MeasurableSpace W] in
theorem fixed_cell_lipschitz (D : Set W) (Y : W → ℝ)
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c)
    (y : ℝ) (θ φ : Fin d → ℝ) (hθ : InBox θ) (hφ : InBox φ) (w : Z × W) :
    |score D Y c y θ w - score D Y c y φ w| ≤ h.L*dist θ φ := by
  classical
  unfold score
  split_ifs <;> exact h.lipschitz _ _ _ hθ hφ w.1

theorem cell_integrable (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W)
    (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c)
    (y : ℝ) (θ : Fin d → ℝ) (hθ : InBox θ) : Integrable (score D Y c y θ) P := by
  classical
  refine bounded_integrable P _ ?_ h.B ?_
  · apply Measurable.ite (hD.preimage measurable_snd)
      (Measurable.ite (measurableSet_le (hY.comp measurable_snd) measurable_const)
        ((h.measurable 0 θ hθ).comp measurable_fst) ((h.measurable 1 θ hθ).comp measurable_fst))
      ((h.measurable 2 θ hθ).comp measurable_fst)
  · intro w
    unfold score
    split_ifs <;> exact h.bounded _ θ hθ w.1

/-- Uniform law of large numbers for the three observed cells. Measurability
is required only for individual observations at each fixed parameter. -/
theorem cell_outer_law (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (same : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (M : ℝ) (hM : 0 ≤ M) (stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l))
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c) :
    ∀ ε > (0:ℝ), ∀ᶠ p in DRSelection.StochasticZ.outerFilter atTop (fun _ => μ.toOuterMeasure),
      ∀ θ, InBox θ → ∀ y ∈ Icc (0:ℝ) 1,
      |average X (score D Y c y θ) p.1 p.2 - ∫ w, score D Y c y θ w ∂P| < ε := by
  classical
  let base (x : Fin d → ℝ) (w : Z × W) :=
    if w.2 ∈ D then c 1 (boxValue x) w.1 else c 2 (boxValue x) w.1
  let jump (x : Fin d → ℝ) (w : Z × W) := c 0 (boxValue x) w.1 - c 1 (boxValue x) w.1
  have bm (x : Fin d → ℝ) : Measurable (base x) :=
    ((h.measurable 1 _ (boxValue_mem x)).comp measurable_fst).ite (hD.preimage measurable_snd)
      ((h.measurable 2 _ (boxValue_mem x)).comp measurable_fst)
  have jm (x : Fin d → ℝ) : Measurable (jump x) :=
    ((h.measurable 0 _ (boxValue_mem x)).comp measurable_fst).sub
      ((h.measurable 1 _ (boxValue_mem x)).comp measurable_fst)
  have bb (x : Fin d → ℝ) (w : Z × W) : |base x w| ≤ h.B := by
    dsimp [base]
    split_ifs <;> exact h.bounded _ _ (boxValue_mem _) _
  have jb (x : Fin d → ℝ) (w : Z × W) : |jump x w| ≤ 2*h.B :=
    (abs_sub _ _).trans (by linarith [h.bounded 0 _ (boxValue_mem x) w.1,h.bounded 1 _ (boxValue_mem x) w.1])
  have rep (x : Fin d → ℝ) (hx : InBox x) (y : ℝ) :
      score D Y c y x = marked (base x) (jump x) (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) y := by
    funext w
    by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
      simp [score,marked,base,jump,hd,hy,boxValue_eq hx,Function.comp_apply]
  have raw := uniform_score_outer_law μ P X ind same law d base jump (Prod.snd ⁻¹' D) (Y ∘ Prod.snd)
    (hD.preimage measurable_snd) (hY.comp measurable_snd) (2*h.L) (2*h.B) M
    (mul_nonneg (by norm_num) h.hL) (mul_nonneg (by norm_num) h.hB) hM ?_ (fun x _ w _ => jb x w)
    stripMass (fun x => ⟨bm x,jm x⟩) (fun x => ⟨bounded_integrable P _ (bm x) _ (bb x),
      bounded_integrable P _ (jm x) _ (jb x)⟩)
  · intro ε he
    filter_upwards [raw ε he] with p hp θ hθ y hy
    rw [rep θ hθ y]
    exact hp θ hθ y hy
  · intro x z hx hz e he hc w
    have close : dist x z ≤ e := (dist_pi_le_iff he).mpr hc
    have one (i : Fin 3) : |c i x w.1-c i z w.1| ≤ h.L*e :=
      (h.lipschitz i _ _ hx hz w.1).trans (mul_le_mul_of_nonneg_left close h.hL)
    have le2 : h.L*e ≤ 2*h.L*e := by nlinarith [mul_nonneg h.hL he]
    constructor
    · dsimp [base]
      rw [boxValue_eq hx,boxValue_eq hz]
      split_ifs <;> exact (one _).trans le2
    · dsimp [jump]
      rw [boxValue_eq hx,boxValue_eq hz]
      rw [show c 0 x w.1-c 1 x w.1-(c 0 z w.1-c 1 z w.1) =
        (c 0 x w.1-c 0 z w.1) - (c 1 x w.1-c 1 z w.1) by ring]
      exact (abs_sub _ _).trans (by linarith [one 0,one 1])

end DRSelection.Fit
