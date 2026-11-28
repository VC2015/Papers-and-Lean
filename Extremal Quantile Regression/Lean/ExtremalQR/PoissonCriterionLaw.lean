import ExtremalQR.StoppedArrivals
import ExtremalQR.CompactWindowTests

/-! The compact-window convergence proof uses independent uniform locations.
Its limit is precisely the criterion sum along the exponential arrivals
in (4.6), jointly at all the included coefficients. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

/-- Mixing over the independent Poisson count recovers the law of the
reference criterion used in the compact-window convergence theorem. -/
theorem uniform_window_sum_law {Ω E V : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommMonoid V] [MeasurableSpace V] [MeasurableAdd₂ V]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : Measure E) [IsProbabilityMeasure ν]
    (r : ℝ≥0) (Y : ℕ → Ω → E) (hY : ∀ i, MeasurePreserving (Y i) Q ν)
    (ind : iIndepFun Y Q) (g : E → V) (mg : Measurable g) :
    (Q.prod (poissonMeasure r)).map (windowSum Y g) =
      Measure.sum (fun n : ℕ => (ENNReal.ofReal (poissonPMFReal r n) •
        Measure.pi (fun _ : Fin n => ν)).map (fun z => ∑ i, g (z i))) := by
  have mW := measurable_windowSum (fun i => (hY i).measurable) mg
  ext B mB
  rw [Measure.map_apply mW mB,Measure.prod_apply_symm (mW mB),lintegral_countable',
    Measure.sum_apply _ mB]
  apply tsum_congr
  intro n
  let row := fun (w : Ω) (i : Fin n) => Y i.val w
  let F := fun z : Fin n → E => ∑ i, g (z i)
  have mr : Measurable row := measurable_pi_lambda _ fun i => (hY i.val).measurable
  have mf : Measurable F := Finset.measurable_sum _ fun i _ => mg.comp (measurable_pi_apply i)
  have law := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hY i.val).measurable.aemeasurable)).mp
    (ind.precomp (Fin.val_injective (n := n)))
  change Q.map row = _ at law
  simp only [(hY _).map_eq] at law
  have paths : (fun w => windowSum Y g (w,n)) = F ∘ row := by
    funext w
    exact (Fin.sum_univ_eq_sum_range (fun i => g (Y i w)) n).symm
  have eq : Q ((fun w => windowSum Y g (w,n)) ⁻¹' B) = (Measure.pi (fun _ : Fin n => ν)) (F ⁻¹' B) := by
    rw [paths]
    change Q (row ⁻¹' (F ⁻¹' B)) = _
    rw [← Measure.map_apply mr (mf mB),law]
  change Q ((fun w => windowSum Y g (w,n)) ⁻¹' B) * poissonMeasure r {n} = _
  rw [eq,Measure.map_apply mf mB,Measure.smul_apply,smul_eq_mul,mul_comm,
    poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- The joint finite-window criterion has the same law in the two
representations, including the event of no arrivals. -/
theorem canonical_window_sum_law {Ω Ω' D V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (T : ℝ) (hT : 0 < T) (Y : ℕ → Ω' → ℝ × D)
    (hY : ∀ i, MeasurePreserving (Y i) Q (windowLocation ν 0 T)) (indY : iIndepFun Y Q)
    (g : ℝ → D → V) (mg : Measurable (Function.uncurry g))
    (cg : ∀ x, Continuous fun u => g u x) (H : ℝ) (hg : ∀ u x, ‖g u x‖ ≤ H) :
    P.map (fun w => stoppedArrivalSum g T (fun i => Z i w)) =
      (Q.prod (poissonMeasure ⟨T,hT.le⟩)).map (windowSum Y (Function.uncurry g)) := by
  letI : IsProbabilityMeasure (windowLocation ν 0 T) := by
    rw [← (hY 0).map_eq]
    exact isProbabilityMeasure_map (hY 0).measurable.aemeasurable
  rw [stopped_arrival_law P ν Z mZ ind law T hT g mg cg H hg,
    uniform_window_sum_law Q _ _ Y hY indY _ mg]
  rfl

end
end ExtremalQR.PointProcess
