import ExtremalQR.SequentialTransfer
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Spacings
noncomputable section

/-- The dyadic delta method on the original probability space. Weak
convergence of the projected score vector and convergence in probability
of the spacing ratios and centering bias suffice. -/
theorem raw_pickands_from_weak {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (ξ : ℝ) (s : ℕ → ℝ) (small : Tendsto s atTop (𝓝 0)) (nonzero : ∀ᶠ n in atTop, s n ≠ 0)
    (q qh : Fin 3 → ℕ → Ω → ℝ) (d : Fin 3 → ℕ → ℝ) (mh : ∀ j n, Measurable (qh j n))
    (z : ℕ → Ω → Fin 3 → ℝ) (mz : ∀ n, Measurable (z n)) (G : ProbabilityMeasure (Fin 3 → ℝ))
    (weak : Tendsto (fun n => P.map (mz n).aemeasurable) atTop (𝓝 G))
    (standard : ∀ᶠ n in atTop, ∀ w j, (qh j n w-q j n w)/(s n*d j n) = z n w j)
    (ratio : ∀ j, Converges P.toMeasure (fun n w => d j n/(q 1 n w-q 0 n w))
      ((![1,(2:ℝ)^(-ξ),((2:ℝ)^(-ξ))^2] : Fin 3 → ℝ) j))
    (bias : Converges P.toMeasure (fun n w => ((q 2 n w-q 1 n w)/(q 1 n w-q 0 n w)-(2:ℝ)^(-ξ))/s n) 0) :
    let y := fun n w => (rawPickands (fun j => qh j n w)-ξ)/s n
    let contrast := fun z : Fin 3 → ℝ => -(z 0-(1+(2:ℝ)^(-ξ))*z 1+(2:ℝ)^(-ξ)*z 2)/Real.log 2
    ∃ (my : ∀ n, Measurable (y n)) (mc : Measurable contrast),
      Tendsto (fun n => P.map (my n).aemeasurable) atTop (𝓝 (G.map mc.aemeasurable)) := by
  intro y contrast
  let t := (2:ℝ)^(-ξ)
  have tp : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have logt : Real.log t/Real.log 2 = -ξ := by
    dsimp only [t]; rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  let R := fun n w j => d j n/(q 1 n w-q 0 n w)
  let r : Fin 3 → ℝ := ![1,t,t^2]
  let b := fun n w => ((q 2 n w-q 1 n w)/(q 1 n w-q 0 n w)-t)/s n
  have joint : Converges P.toMeasure R r := Curvature.IntermediateSample.jointly_close _ R (fun _ _ => r) ratio
  let U := fun n w => (R n w,b n w)
  have cu : Converges P.toMeasure U (r,0) := pair_const joint bias
  have mc : Continuous contrast := by dsimp only [contrast]; fun_prop
  have my n : Measurable (y n) := by dsimp only [y,rawPickands]; fun_prop
  let c := fun n w => contrast (z n w)
  have mC n : Measurable (c n) := mc.measurable.comp (mz n)
  have wc : Tendsto (fun n => P.map (mC n).aemeasurable) atTop (𝓝 (G.map mc.measurable.aemeasurable)) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ G weak mc).congr
    intro n; apply Subtype.ext; exact Measure.map_map mc.measurable (mz n)
  refine ⟨my,mc.measurable,StochasticArgmin.weak_of_close P y c my mC _ wc ?_⟩
  let D := fun n w => y n w-c n w
  have rem := sequential_remainder P.toMeasure z U (r,0) D (StochasticArgmin.tight_of_weak P z mz G weak) cu
  have cv : Converges P.toMeasure D 0 := by
    apply rem
    intro j hj w v zv uv
    have ratios i : Tendsto (fun n => R (j n) (w n) i) atTop (𝓝 (r i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp uv
    have bt : Tendsto (fun n => b (j n) (w n)) atTop (𝓝 0) := continuous_snd.continuousAt.tendsto.comp uv
    have r0 : r 0 ≠ 0 := by simp [r]
    have gap : ∀ᶠ n in atTop, q 1 (j n) (w n)-q 0 (j n) (w n) ≠ 0 :=
      ((ratios 0).eventually_ne r0).mono fun n hn he => hn (by simp [R,he])
    have ze i : Tendsto (fun n => (qh i (j n) (w n)-q i (j n) (w n))/(s (j n)*d i (j n))) atTop (𝓝 (v i)) := by
      apply ((continuous_apply i).continuousAt.tendsto.comp zv).congr'
      filter_upwards [hj.eventually standard] with n hn using (hn (w n) i).symm
    have yl := raw_pickands_limit tp (small.comp hj) (hj.eventually nonzero)
      (q := fun i n => q i (j n) (w n)) (qh := fun i n => qh i (j n) (w n))
      (d := fun i n => d i (j n)) gap ratios bt ze
    have cy := mc.continuousAt.tendsto.comp zv
    have yl' : Tendsto (fun n => y (j n) (w n)) atTop (𝓝 (contrast v)) := by
      simpa only [y,logt,sub_eq_add_neg] using yl
    simpa only [D,c,sub_self] using yl'.sub cy
  intro ε he
  simpa only [D,Real.dist_eq,sub_zero] using cv ε he
end
end ExtremalQR.Spacings
