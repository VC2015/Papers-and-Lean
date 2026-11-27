import TwoClassGrid

/-! A covariate class and a score class may use different deterministic
grids. Separate approximation bounds suffice for their joint ordinary
process once a shared target has been identified. The mixed grid law is the
Gaussian law of the whole centered observation row. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Bootstrap DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
variable {A B S O : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
variable [MeasurableSpace S] [MeasurableSpace O]

/-- The contribution of one block to the oscillation on its grid. -/
noncomputable def blockError {I : Type*} (ix : I → A ⊕ B) {k : ℕ} (a : Fin k → I) (u : I → Fin k)
    (z : PairPath A B) (δ : ℝ) : Prop := ∃ x, δ < |z (ix x) - z (ix (a (u x)))|

/-- Uniform approximation on each block implies uniform approximation on
the disjoint union for almost every draw from the target law. -/
theorem target_approx (ν : ProbabilityMeasure (PairPath A B)) (k l : ℕ → ℕ)
    (a : ∀ m, Fin (k m) → A) (b : ∀ m, Fin (l m) → B) (u : ∀ m, A → Fin (k m)) (v : ∀ m, B → Fin (l m))
    (hA : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inl (a m) (u m) z δ)
    (hB : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inr (b m) (v m) z δ) :
    ∀ᵐ z ∂(ν : Measure (PairPath A B)), Tendsto (fun m =>
      extendGrid (joinAnchor (u m) (v m)) (readGrid (joinPoint (a m) (b m)) z)) atTop (𝓝 z) := by
  filter_upwards [hA,hB] with z h₁ h₂
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [h₁ (δ/2) (half_pos hδ),h₂ (δ/2) (half_pos hδ)] with m t s
  rw [dist_comm]
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  exact not_lt.mp (fun x => ((error_iff _ _ _ _ z (half_pos hδ).le).mp x).elim t s)

theorem ordinary_two_class_hj (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : A ⊕ B → S → ℝ) (mg : ∀ t, Measurable (G t)) (h2 : ∀ t, MemLp (G t) 2 P)
    (F : ℕ → O → PairPath A B) (values : ∀ n o t, F n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G t (W i.val o) - ∫ s, G t s ∂P))
    (k l : ℕ → ℕ) (a : ∀ m, Fin (k m) → A) (b : ∀ m, Fin (l m) → B)
    (u : ∀ m, A → Fin (k m)) (v : ∀ m, B → Fin (l m))
    (ν : ProbabilityMeasure (PairPath A B))
    (matchGrid : ∀ m, (ν : Measure (PairPath A B)).map (readGrid (joinPoint (a m) (b m))) =
      (jointGridLaw P (fun j => G (joinPoint (a m) (b m) j)) (fun _ => mg _) (fun _ => h2 _) : Measure _))
    (νA : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inl (a m) (u m) z δ)
    (νB : ∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inr (b m) (v m) z δ)
    (oscA : ∀ δ η : ℝ, 0<δ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real
      {o | blockError Sum.inl (a m) (u m) (F n o) δ} < η)
    (oscB : ∀ δ η : ℝ, 0<δ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real
      {o | blockError Sum.inr (b m) (v m) (F n o) δ} < η)
    (test : PairPath A B →ᵇ ℝ) :
    Tendsto (fun n => OuterWeak.upper μ (fun o => test (F n o))) atTop (𝓝 (∫ z, test z ∂(ν : Measure _))) ∧
    Tendsto (fun n => OuterWeak.lower μ (fun o => test (F n o))) atTop (𝓝 (∫ z, test z ∂(ν : Measure _))) := by
  let points m := joinPoint (a m) (b m)
  let anchors m := joinAnchor (u m) (v m)
  let ψ m j := G (points m j)
  have grid (m n : ℕ) : readGrid (points m) ∘ F n = CLT.scaledGridSum (fun i => jointRow P (ψ m) ∘ W i) n := by
    funext o j
    exact values _ _ _
  have hSample (m n : ℕ) : Measurable (readGrid (points m) ∘ F n) := by
    rw [grid]
    exact CLT.measurable_scaledGridSum _ (fun i => (measurable_jointRow P (ψ m) (fun j => mg _)).comp (mw i)) n
  apply OuterWeak.hj_from_finite_grids (fun _ => ⟨μ,inferInstance⟩) F ν (fun m => k m+l m)
    (fun m => readGrid (points m)) (fun m => extendGrid (anchors m)) (fun m => (readGrid_lipschitz _).continuous.measurable)
    (fun m => (extendGrid_lipschitz _).continuous) hSample _ (target_approx ν k l a b u v νA νB) _ test
  · intro m
    have e : ν.map (readGrid_lipschitz (points m)).continuous.measurable.aemeasurable =
        jointGridLaw P (ψ m) (fun j => mg _) (fun j => h2 _) := ProbabilityMeasure.toMeasure_injective (matchGrid m)
    rw [e]
    apply (joint_grid_clt μ P W mw iid law (ψ m) (fun j => mg _) (fun j => h2 _)).congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (fun f => μ.map f) (grid m n).symm
  · intro δ η hδ hη
    filter_upwards [oscA _ _ (half_pos hδ) (half_pos hη),oscB _ _ (half_pos hδ) (half_pos hη)] with m left right
    filter_upwards [left,right] with n hl hr
    let L := {o | blockError Sum.inl (a m) (u m) (F n o) (δ/2)}
    let R := {o | blockError Sum.inr (b m) (v m) (F n o) (δ/2)}
    have cover : {o | δ ≤ dist (extendGrid (anchors m) (readGrid (points m) (F n o))) (F n o)} ⊆ L ∪ R := by
      intro o ho
      apply (error_iff _ _ _ _ (F n o) (half_pos hδ).le).mp
      rw [dist_comm]
      exact (half_lt_self hδ).trans_le ho
    exact lt_of_le_of_lt ((measureReal_mono (μ:=μ) cover).trans (measureReal_union_le _ _))
      (by dsimp [L,R]; linarith)

end DRSelection.TwoClass
