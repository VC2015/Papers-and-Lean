import IidSymmetrization
open MeasureTheory ProbabilityTheory Set
open DRSelection.Inference
open scoped ENNReal
noncomputable section
namespace DRSelection.Empirical

/-- The empirical symmetrization inequality on any sample space carrying the
actual measurable iid sequence, rather than only on its finite product law. -/
theorem sample_symmetrization {Ω W T : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [Countable T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → Ω → W) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (f : T → W → ℝ) (hf : ∀ t, Measurable (f t))
    (hLp : ∀ t, MemLp (f t) 2 P) {ε : ℝ} (hε : 0 < ε) (hvar : ∀ t, variance (f t) P ≤ ε^2/8)
    {n : ℕ} (hn : 0 < n) :
    let c := (Real.sqrt (n:ℝ))⁻¹
    let R := Measure.pi (fun _ : Fin n => signLaw)
    μ.real {ω | ∃ t, ε ≤ |signedSum c (1 : Fin n → ℝ) (f t) (fun i => X i.val ω) - c * n * (∫ y, f t y ∂P)|} ≤
      4 * (R.prod μ).real {z | ∃ t, ε/4 < |signedSum c z.1 (f t) (fun i => X i.val z.2)|} := by
  let c := (Real.sqrt (n:ℝ))⁻¹
  let R := Measure.pi (fun _ : Fin n => signLaw)
  let M := Measure.pi (fun _ : Fin n => P)
  let vec := fun ω (i : Fin n) => X i.val ω
  have hm : Measurable vec := measurable_pi_lambda _ (fun i => hX i.val)
  have hvec : MeasurePreserving vec μ M := by
    refine ⟨hm,?_⟩
    have law := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hX i.val).aemeasurable)).mp
      (hi.precomp (Fin.val_injective (n := n)))
    simpa [vec,M,hlaw] using law
  let a := fun t => c * n * ∫ y, f t y ∂P
  let A := {x | ∃ t, ε ≤ |signedSum c (1 : Fin n → ℝ) (f t) x - a t|}
  let B := {z : (Fin n → ℝ) × (Fin n → W) | ∃ t, ε/4 < |signedSum c z.1 (f t) z.2|}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ t, {x | ε ≤ |signedSum c (1 : Fin n → ℝ) (f t) x - a t|} from setOf_exists _]
    apply MeasurableSet.iUnion
    intro t
    apply measurableSet_le measurable_const
    exact (((measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
      measurable_const.mul ((hf t).comp (measurable_pi_apply i))))) : Measurable (signedSum c (1 : Fin n → ℝ) (f t))).sub_const _).norm
  have hB : MeasurableSet B := by
    rw [show B = ⋃ t, {z : (Fin n → ℝ) × (Fin n → W) | ε/4 < |signedSum c z.1 (f t) z.2|} from setOf_exists _]
    apply MeasurableSet.iUnion
    intro t
    apply measurableSet_lt measurable_const
    have m : Measurable (fun z : (Fin n → ℝ) × (Fin n → W) => signedSum c z.1 (f t) z.2) :=
      measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul ((hf t).comp ((measurable_pi_apply i).comp measurable_snd))))
    exact m.norm
  change μ.real (vec ⁻¹' A) ≤ 4 * (R.prod μ).real (Prod.map id vec ⁻¹' B)
  rw [show μ.real (vec ⁻¹' A) = M.real A from congrArg ENNReal.toReal (hvec.measure_preimage hA.nullMeasurableSet),
    show (R.prod μ).real (Prod.map id vec ⁻¹' B) = (R.prod M).real B from
      congrArg ENNReal.toReal (((MeasurePreserving.id R).prod hvec).measure_preimage hB.nullMeasurableSet)]
  exact iid_symmetrization P f hf hLp hε hvar hn

end DRSelection.Empirical
