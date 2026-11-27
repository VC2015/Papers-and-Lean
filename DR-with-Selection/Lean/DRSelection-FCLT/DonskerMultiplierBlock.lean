import DonskerMultiplierCanonical
import DonskerCenterGrid

/-! An ordinary marginal Donsker limit on the canonical product laws
supplies the ordinary grid estimates used in the Gaussian comparison. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.TwoClass
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {A B I S : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)] [MeasurableSpace S]

/-- The centered empirical process on its canonical n-observation sample. -/
def canonicalSum (G : S → PairPath A B) (center : PairPath A B) (n : ℕ) (z : Fin n → S) :
    PairPath A B := (Real.sqrt n)⁻¹ • ∑ i, (G (z i)-center)

theorem canonical_block_tails (g : FiniteIndexNets I) (ν : ProbabilityMeasure g.approximable)
    (ix : I → A ⊕ B) (P : Measure S) [IsProbabilityMeasure P] (G : S → PairPath A B)
    (center : PairPath A B)
    (hj : ∀ φ : (I →ᵇ ℝ) →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
        (fun z => φ (blockPath ix (canonicalSum G center n z)))) atTop
        (𝓝 (∫ z, φ (g.support.view z) ∂(ν : Measure _))))
    {δ η : ℝ} (hd : 0<δ) (he : 0<η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, (Measure.pi (fun _ : Fin n => P)).real
      {z | δ < ‖∑ i, residualBlock ix (g.point m) (g.anchor m) (G (z i)-center)‖ / Real.sqrt n} < η := by
  let ν' := ν.map g.support.continuous_view.measurable.aemeasurable
  let J m := extendGrid (g.anchor m) ∘ readGrid (g.point m)
  let Z := fun n z => blockPath ix (canonicalSum G center n z)
  have weak (φ : (I →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
    (fun z => φ (Z n z))) atTop (𝓝 (∫ x, φ x ∂(ν':Measure _))) := by
    rw [show (ν' : Measure _) = (ν:Measure _).map g.support.view from rfl,integral_map
      g.support.continuous_view.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    exact hj φ
  have appr : ∀ᵐ x ∂(ν':Measure _), x ∈ g.approximable := by
    apply (ae_map_iff g.support.continuous_view.measurable.aemeasurable g.isClosed_approximable.measurableSet).mpr
    exact ae_of_all _ fun z => z.property
  have cont m : Continuous (J m) := (extendGrid_lipschitz _).continuous.comp (readGrid_lipschitz _).continuous
  filter_upwards [canonical_grid_tails P Z ν' weak J cont appr hd he] with m hm
  filter_upwards [hm] with n hn
  apply (measureReal_mono (μ:=Measure.pi (fun _ : Fin n => P)) ?_).trans_lt hn
  intro z hz
  have hb := (ordinary_blockError_iff ix (g.point m) (g.anchor m) (fun j => G (z j)) center hd.le).mpr hz
  exact ((grid_error_exceeds_iff (g.point m) (g.anchor m) (Z n z) hd.le).mpr hb).le

end DRSelection.DonskerMultiplier
