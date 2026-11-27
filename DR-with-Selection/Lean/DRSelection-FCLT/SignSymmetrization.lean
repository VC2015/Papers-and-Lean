import GhostSymmetrization
import SignMaximal
import Mathlib.MeasureTheory.Constructions.Pi

/-! Random-sign symmetrization by positionwise exchange of an iid sample and its ghost. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace DRSelection.Empirical

variable {W T : Type*} [MeasurableSpace W] [Countable T] {n : ℕ}

/-- Raw weighted sum of n observations. The multiplier c can be 1/√n. -/
noncomputable def signedSum (c : ℝ) (s : Fin n → ℝ) (f : W → ℝ) (x : Fin n → W) : ℝ :=
  c * ∑ i, s i * f (x i)

private theorem measurable_signedSum (c : ℝ) (s : Fin n → ℝ) (f : W → ℝ) (hf : Measurable f) :
    Measurable (signedSum c s f) := by
  apply measurable_const.mul
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hf.comp (measurable_pi_apply i)))

/-- The ghost-difference event is dominated by the sum of two single-sample
events after swapping the two observations in every row with sign −1. The
finite product law is unchanged by every such coordinatewise exchange. -/
theorem ghost_le_two_fixed_sign (P : Measure W) [IsProbabilityMeasure P]
    (f : T → W → ℝ) (hf : ∀ t, Measurable (f t)) (c u : ℝ) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    let M := Measure.pi (fun _ : Fin n => P)
    (M.prod M).real {z | ∃ t, u < |signedSum c 1 (f t) z.1 - signedSum c 1 (f t) z.2|} ≤
      2 * M.real {x | ∃ t, u/2 < |signedSum c s (f t) x|} := by
  classical
  let M := Measure.pi (fun _ : Fin n => P)
  let L := Measure.pi (fun _ : Fin n => P.prod P)
  let e := MeasurableEquiv.arrowProdEquivProdArrow W W (Fin n)
  let flip (i : Fin n) : W × W → W × W := if s i = 1 then id else Prod.swap
  let φ := e ∘ (fun z : Fin n → W × W => fun i => flip i (z i)) ∘ e.symm
  have he : MeasurePreserving e L (M.prod M) :=
    measurePreserving_arrowProdEquivProdArrow W W (Fin n) _ _
  have hflip (i : Fin n) : MeasurePreserving (flip i) (P.prod P) (P.prod P) := by
    dsimp [flip]
    split
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have hφ : MeasurePreserving φ (M.prod M) (M.prod M) :=
    he.comp ((measurePreserving_pi _ _ hflip).comp (MeasurePreserving.symm e he))
  let B : Set ((Fin n → W) × (Fin n → W)) :=
    {z | ∃ t, u < |signedSum c 1 (f t) z.1 - signedSum c 1 (f t) z.2|}
  let A : Set (Fin n → W) := {x | ∃ t, u/2 < |signedSum c s (f t) x|}
  have hB : MeasurableSet B := by
    rw [show B = ⋃ t, {z | u < |signedSum c 1 (f t) z.1 - signedSum c 1 (f t) z.2|} from setOf_exists _]
    refine MeasurableSet.iUnion (fun t => measurableSet_lt measurable_const ?_)
    have hm := measurable_signedSum (n := n) c 1 _ (hf t)
    exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).norm
  have signed (t : T) (z : (Fin n → W) × (Fin n → W)) :
      signedSum c 1 (f t) (φ z).1 - signedSum c 1 (f t) (φ z).2 =
      signedSum c s (f t) z.1 - signedSum c s (f t) z.2 := by
    simp only [signedSum, Pi.one_apply, one_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change f t (flip i (z.1 i,z.2 i)).1 - f t (flip i (z.1 i,z.2 i)).2 = _
    rcases hs i with h|h <;> norm_num [flip,h]
  have hsub : φ ⁻¹' B ⊆ (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    rintro z ⟨t,ht⟩
    by_cases hlarge : u/2 < |signedSum c s (f t) z.1|
    · exact Or.inl ⟨⟨t,hlarge⟩,mem_univ _⟩
    · refine Or.inr ⟨mem_univ _,⟨t,?_⟩⟩
      rw [signed] at ht
      linarith [abs_sub (signedSum c s (f t) z.1) (signedSum c s (f t) z.2)]
  change (M.prod M).real B ≤ 2 * M.real A
  have hmass : (M.prod M).real (φ ⁻¹' B) = (M.prod M).real B :=
    congrArg ENNReal.toReal (hφ.measure_preimage hB.nullMeasurableSet)
  rw [← hmass]
  refine ((measureReal_mono (μ := M.prod M) hsub).trans (measureReal_union_le _ _)).trans ?_
  simp [measureReal_prod_prod,two_mul]

/-- Integrating the row-exchange bound with respect to an independent sign
sample bounds the original centered empirical probability by four times the
joint data-sign probability. Rademacher dependence across rows is unnecessary
for this symmetrization identity; it enters the subsequent chaining bound. -/
theorem ghost_to_random_signs {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure W) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (w : Fin n → Ξ → ℝ) (hw : ∀ i, Measurable (w i))
    (hs : ∀ᵐ η ∂R, ∀ i, w i η = 1 ∨ w i η = -1)
    (f : T → W → ℝ) (hf : ∀ t, Measurable (f t)) (c : ℝ) (a : T → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ t, MemLp (fun x => signedSum c (1 : Fin n → ℝ) (f t) x - a t) 2
      (Measure.pi (fun _ : Fin n => P)))
    (hmean : ∀ t, (∫ x, signedSum c (1 : Fin n → ℝ) (f t) x - a t ∂(Measure.pi (fun _ : Fin n => P))) = 0)
    (hvar : ∀ t, variance (fun x => signedSum c (1 : Fin n → ℝ) (f t) x - a t)
      (Measure.pi (fun _ : Fin n => P)) ≤ ε^2/8) :
    let M := Measure.pi (fun _ : Fin n => P)
    M.real {x | ∃ t, ε ≤ |signedSum c 1 (f t) x - a t|} ≤
      4 * (R.prod M).real {z | ∃ t, ε/4 < |signedSum c (fun i => w i z.1) (f t) z.2|} := by
  let M := Measure.pi (fun _ : Fin n => P)
  let G := fun t x => signedSum c (1 : Fin n → ℝ) (f t) x - a t
  have hm (t) : Measurable (G t) := (measurable_signedSum c 1 _ (hf t)).sub measurable_const
  have first := ghost_symmetrization_variance M G hm hL hmean hε hvar
  let B : Set (Ξ × (Fin n → W)) := {z | ∃ t, ε/4 < |signedSum c (fun i => w i z.1) (f t) z.2|}
  have hB : MeasurableSet B := by
    rw [show B = ⋃ t, {z | ε/4 < |signedSum c (fun i => w i z.1) (f t) z.2|} from setOf_exists _]
    apply MeasurableSet.iUnion
    intro t
    apply measurableSet_lt measurable_const
    change Measurable (fun a : Ξ × (Fin n → W) => ‖signedSum c (fun i => w i a.1) (f t) a.2‖)
    apply Measurable.norm
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun i _ =>
      ((hw i).comp measurable_fst).mul ((hf t).comp ((measurable_pi_apply i).comp measurable_snd)))
  let A := {z : (Fin n → W) × (Fin n → W) | ∃ t, ε/2 <
    |signedSum c 1 (f t) z.1 - signedSum c 1 (f t) z.2|}
  have simpG : {z : (Fin n → W) × (Fin n → W) | ∃ t, ε/2 < |G t z.1 - G t z.2|} = A := by
    ext z
    simp [G,A,sub_sub_sub_cancel_right]
  rw [simpG] at first
  have point : ∀ᵐ η ∂R, (M.prod M).real A ≤ 2 * M.real (Prod.mk η ⁻¹' B) := by
    filter_upwards [hs] with η hη
    simpa only [show ε/2/2 = ε/4 by ring] using ghost_le_two_fixed_sign P f hf c (ε/2) (fun i => w i η) hη
  have hle := integral_mono_ae (integrable_const _)
    ((Measure.integrable_measure_prodMk_left hB (measure_ne_top (R.prod M) _)).const_mul 2) point
  have valB : (∫ η, M.real (Prod.mk η ⁻¹' B) ∂R) = (R.prod M).real B := by
    change (∫ η, (M (Prod.mk η ⁻¹' B)).toReal ∂R) = ((R.prod M) B).toReal
    rw [integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _)),Measure.prod_apply hB]
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,valB] at hle
  change M.real {x | ∃ t, ε ≤ |G t x|} ≤ 4 * (R.prod M).real B
  linarith

end DRSelection.Empirical

