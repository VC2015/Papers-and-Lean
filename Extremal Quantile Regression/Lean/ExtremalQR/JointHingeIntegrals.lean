import ExtremalQR.WindowCoordinates

/-! Equation (9.35) compares the sample criterion evaluated at several
coefficients with the complete sums along the same marked arrival process.
The proof uses one common intensity window for these coefficients. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
namespace ExtremalQR.Extreme
open PointProcess
noncomputable section

/-- Joint convergence of the cut hinges in (9.35), for observations
represented in positive marked intensity time. On the sample side the
inputs are scalar marked-set means and either independent rows or the
scalar void limits. There is no process coupling in the hypotheses. -/
theorem joint_hinge_integrals {Ω Ω' D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace D] [TopologicalSpace D] [CompactSpace D] [SecondCountableTopology D]
    [BorelSpace D] {l : ℕ} (P : Measure Ω) (R : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] (ν : Measure D) [IsProbabilityMeasure ν]
    (A : ℕ → Ω' → ℝ × D) (mA : ∀ i, Measurable (A i)) (ind : iIndepFun A R)
    (law : ∀ i, R.map (A i) = (expMeasure 1).prod ν)
    (Z : ℕ → ℕ → Ω → ℝ × D) (mZ : ∀ n i, Measurable (Z n i))
    (pos : ∀ n, ∀ᵐ w ∂P, ∀ i, 0 < (Z n i w).1)
    {J : ℝ → ℝ} {lo hi : ℝ} (win : TailWindow J lo hi) (K : D → ℝ) (cK : Continuous K)
    (hK : ∀ x, 0 < K x) (M : ℝ) (hM : 0 < M) (boundK : ∀ x, K x ≤ M)
    (δ : ℝ) (v : Fin l → D → ℝ) (cv : ∀ i, Continuous (v i))
    (low : ∀ i x, lo ≤ v i x) (high : ∀ i x, v i x ≤ hi) (dl : lo ≤ -δ) (dh : -δ ≤ hi) :
    let T := M*win.horizon
    let W := (Icc (-1) T) ×ˢ (univ : Set D)
    ∀ (S : Set (Set (ℝ × D))), (∀ B ∈ S, MeasurableSet B) → ∅ ∈ S →
      (∀ B ∈ S, ∀ C ∈ S, B ∪ C ∈ S) → (∀ B ∈ S, ∀ C ∈ S, B \ C ∈ S) →
      (∀ B ∈ S, ∀ a b, B ∩ (gridTime T ⁻¹' Ioc a b) ∈ S) → W ∈ S →
      (∀ (x : W) (O : Set W), O ∈ 𝓝 x → ∃ B ∈ S,
        B ⊆ W ∧ ((Subtype.val ⁻¹' B : Set W) ∈ 𝓝 x) ∧ (Subtype.val ⁻¹' B : Set W) ⊆ O) →
      ∀ p : ℕ → Set (ℝ × D) → ℝ, (∀ B ∈ S, ∀ n i, P.real (Z n i ⁻¹' B) = p n B) →
      (∀ B ∈ S, Tendsto (fun n : ℕ => (n:ℝ)*p n B) atTop (𝓝 (T*(windowLocation ν 0 T).real B))) →
      ((∀ n, iIndepFun (Z n) P) ∨ (∀ B ∈ S, Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Bᶜ))
        atTop (𝓝 (Real.exp (-(T*(windowLocation ν 0 T).real B)))))) →
      ∀ f : EuclideanSpace ℝ (Fin l) →ᵇ ℝ,
        Tendsto (fun n => ∫ w, f ((WithLp.equiv 2 (Fin l → ℝ)).symm
          (fun i => ∑ j ∈ Finset.range n,
            cutHinge δ (J ((Z n j w).1/K (Z n j w).2)) (v i (Z n j w).2))) ∂P) atTop
        (𝓝 (∫ w, f ((WithLp.equiv 2 (Fin l → ℝ)).symm (fun i =>
          ∑' j, cutHinge δ (J (markedArrivalTime (fun a => A a w) (j+1)/K (A j w).2)) (v i (A j w).2))) ∂ R)) := by
  intro T W S meas empty union diff slices adm basis p marg rate sampling f
  obtain ⟨G,cont,compact,off,same,hs⟩ := joint_hinge_window R ν A mA ind law win K cK hK M hM boundK δ v cv low high dl dh
  have hT : 0 < T := mul_pos hM win.positive
  have limits := empirical_arrival_integrals P R ν A mA ind law T hT Z mZ S meas empty union diff
    (gridTime T) slices (T+3) (fun a b _ h _ => grid_time_intensity ν hT h) p marg rate sampling W adm
    compact (grid_window_within hT) basis (Function.curry G) cont.measurable
    (fun x => cont.comp (continuous_id.prodMk continuous_const)) cont.continuousOn off f
  have target := integral_congr_ae (hs.mono (fun w h => congrArg f
    (show stoppedArrivalSum (Function.curry G) T (fun i => A i w) =
      (WithLp.equiv 2 (Fin l → ℝ)).symm (fun i => ∑' j,
        cutHinge δ (J (markedArrivalTime (fun a => A a w) (j+1)/K (A j w).2)) (v i (A j w).2)) from
        PiLp.ext fun i => h i)))
  rw [← target]
  apply limits.congr
  intro n
  apply integral_congr_ae
  filter_upwards [pos n] with w hw
  apply congrArg f
  ext i
  change (∑ j ∈ Finset.range n, G (Z n j w)) i = _
  calc
    _ = ∑ j ∈ Finset.range n, G (Z n j w) i :=
      map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l => ℝ) i) (fun j => G (Z n j w)) _
    _ = _ := Finset.sum_congr rfl fun j _ => same _ (hw j) _ i

end
end ExtremalQR.Extreme
