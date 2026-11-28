import ExtremalQR.MixedCriterionTests
import ExtremalQR.RegressionNormalization
import ExtremalQR.CutoffCriterion
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical BoundedContinuousFunction
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

def poissonValue {D : Type*} (J : ℕ → ℝ) (mark : ℕ → D) (v : D → ℝ) (mean k δ : ℝ) : EReal :=
  Tightness.criterion (fun _ : Unit => mean) (fun i _ => v (mark i)) J k () -
    ((∑' i, hinge (J i) (-δ) : ℝ) : EReal)

theorem paper_finite_open {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    ∀ (I : Finset (Fin d)),
    (A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ j ∈ I, ∀ x, v j x < 0)) →
    ∀ (τ : Fin d → ℕ → ℝ) (k : Fin d → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    let J := fun w i => A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2))
    let X := fun n w j => sampleValue n (fun i => (norm n (Z i w)).1) (fun i => (Z i w).2) (v j) (τ j n) δ
    let Q := fun w j => poissonValue (J w) (fun i => (Y i w).2) (v j) (∫ z, v j z.2 ∂ν) (k j) δ
    (∀ i ∉ I, ∀ b : ℝ, Tendsto (fun n => P {w | X n w i ≤ b}) atTop (𝓝 0)) →
    (∀ᵐ w ∂ R, ∀ i ∉ I, Q w i = ⊤) →
    ∀ U : Set (Fin d → EReal), IsOpen U →
      R (Q ⁻¹' U) ≤ liminf (fun n => P {w | (fun j => (X n w j : EReal)) ∈ U}) atTop := by
  classical
  intro norm sample δ v cv I dom τ k rank J X Q ext inf U op
  let v' := fun j => if j ∈ I then v j else (fun _ : D => (-1:ℝ))
  have cv' j : Continuous (v' j) := by
    by_cases h : j ∈ I <;> simp [v',h,cv,continuous_const]
  have dom' : A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ j x, v' j x < 0) := by
    rcases dom with h | h | ⟨ξ,p,h,t,neg⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨ξ,p,h,t,?_⟩)
    intro j x
    by_cases hj : j ∈ I <;> simp [v',hj,neg]
  obtain ⟨mA,mY',escape,weak⟩ := paper_joint_criterion_data P ν Z marg μ G mG conditional A r q hq K H bounded r1
    mK pK R Y mY indY law sample δ v' cv' dom' τ k rank
  let g := fun (z : ℝ × D) (j : Fin d) => cutHinge δ z.1 (v' j z.2)
  let marks := fun w i => (Y i w).2
  let h := fun w i => g (J w i,marks w i)
  let Y' := fun w => (∑' i, h w i) - (fun j => k j * ∫ z, v' j z.2 ∂ν)
  let X' := fun n w => windowSum (fun i => norm n ∘ Z i) g (w,n) -
    (fun j => τ j n * ∑ i ∈ Finset.range n, v' j (Z i w).2)
  have eq (n w j) : X' n w j = sampleValue n (fun i => (norm n (Z i w)).1)
      (fun i => (Z i w).2) (v' j) (τ j n) δ := by
    simp only [X',windowSum,Pi.sub_apply,Finset.sum_apply,g,sampleValue,Function.comp_apply]; rfl
  have mx (n) : Measurable (X n) := by
    apply measurable_pi_lambda
    intro j
    have mres i : Measurable (fun w => (norm n (Z i w)).1) :=
      ((marg i).measurable.fst.sub_const _).div_const _
    have mv i := (cv j).measurable.comp (marg i).measurable.snd
    exact (Finset.measurable_sum (Finset.range n) fun i _ =>
      (cutHinge_continuous δ).measurable.comp ((mres i).prodMk (mv i))).sub
      ((Finset.measurable_sum (Finset.range n) fun i _ => mv i).const_mul _)
  apply mixed_open_tests (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) (⟨R,inferInstance⟩ : ProbabilityMeasure Ω')
    I X' X Y' Q mA mx mY' weak _ ext _ U op
  · intro n w i hi
    rw [eq]
    simp [X,v',hi]
  · filter_upwards [escape,inf] with w active infinity
    intro j
    by_cases hj : j ∈ I
    · rw [if_pos hj]
      have hv : v' j = v j := if_pos hj
      obtain ⟨N,hN⟩ := eventually_atTop.mp active
      have off (i) (hi : i ∉ Finset.range N) : h w i = 0 := by
        have hh := hN i (by simpa using hi)
        exact funext fun t => cutHinge_right δ _ _ (hh.2 t) hh.1
      have eval : (∑' i, h w i) j = ∑' i, cutHinge δ (J w i) (v j (marks w i)) := by
        rw [tsum_eq_sum off,Finset.sum_apply,tsum_eq_sum (s := Finset.range N) (fun i hi =>
          show cutHinge δ (J w i) (v j (marks w i)) = 0 by
            rw [← hv]; exact congrFun (off i hi) j)]
        simp [h,g,hv]
      change poissonValue _ _ _ _ _ _ = (( (∑' i, h w i) j - k j * ∫ z, v' j z.2 ∂ν : ℝ) : EReal)
      rw [poissonValue,cutoff_criterion_value _ _ _ _ _ _ (active.mono fun i hi => hv ▸ hi.2 j)
        (active.mono fun i hi => hi.1),eval,hv]
      congr 1
      ring
    · simpa [hj] using infinity j hj
end
end ExtremalQR.Extreme
