import ExtremalQR.WindowIntegrals
import ExtremalQR.Extreme

/-! On a compact window, a basis of admissible marked cells gives uniform
step approximations. The cut hinge of Section 9.3 is constant in the response
below a common lower cutoff. This allows all its finite response coordinates
to be clipped on the left before applying the compact argument. -/
open Filter Set MeasureTheory ProbabilityTheory Metric
open scoped Topology NNReal Function BoundedContinuousFunction
namespace ExtremalQR.PointProcess

/-- Disjointize a finite cover chosen on the compact window. Every resulting
cell inherits the oscillation bound of the original neighborhood. -/
theorem compact_window_steps {E V : Type*} [TopologicalSpace E] [NormedAddCommGroup V]
    (W : Set E) (compact : IsCompact W) (g : E → V) (continuous : ContinuousOn g W)
    (off : ∀ x ∉ W, g x = 0) (S : Set (Set E)) (empty : ∅ ∈ S)
    (union : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S) (diff : ∀ A ∈ S, ∀ B ∈ S, A \ B ∈ S)
    (basis : ∀ (x : W) (O : Set W), O ∈ 𝓝 x → ∃ A ∈ S,
      A ⊆ W ∧ ((Subtype.val ⁻¹' A : Set W) ∈ 𝓝 x) ∧ (Subtype.val ⁻¹' A : Set W) ⊆ O)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (B : Fin k → Set E) (v : Fin k → V), Pairwise (Disjoint on B) ∧
      (∀ i, B i ∈ S ∧ B i ⊆ W) ∧ ∀ y,
      ‖g y - ∑ j, (B j).indicator (fun _ => v j) y‖ ≤ W.indicator (fun _ => η) y := by
  classical
  letI : CompactSpace W := isCompact_iff_compactSpace.mp compact
  have pick (x : W) : ∃ A ∈ S, A ⊆ W ∧ (Subtype.val ⁻¹' A : Set W) ∈ 𝓝 x ∧
      ∀ y ∈ A, ‖g y - g x‖ < η := by
    let O : Set W := (fun y : W => g y) ⁻¹' ball (g x) η
    have ho : O ∈ 𝓝 x := (continuousOn_iff_continuous_restrict.mp continuous).continuousAt
      (ball_mem_nhds _ hη)
    obtain ⟨A,hs,hw,hn,sub⟩ := basis x O ho
    refine ⟨A,hs,hw,hn,fun y hy => ?_⟩
    simpa only [O,Set.mem_preimage,mem_ball,dist_eq_norm] using
      (sub (a := (⟨y,hw hy⟩ : W)) hy)
  choose U adm sub nh close using pick
  obtain ⟨t,cover⟩ := CompactSpace.elim_nhds_subcover (fun x : W => Subtype.val ⁻¹' U x) nh
  let e := Fintype.equivFin (↑t : Type _)
  let centers := fun j => ((e.symm j).1 : W)
  let A := fun j => U (centers j)
  let B := disjointed A
  have hcovered (x : W) : (x:E) ∈ ⋃ i, B i := by
    rw [show (⋃ i, B i) = ⋃ i, A i from iUnion_disjointed]
    have hit : x ∈ ⋃ z ∈ t, (Subtype.val ⁻¹' U z : Set W) := by rw [cover]; trivial
    obtain ⟨z,hz,hit⟩ := Set.mem_iUnion₂.mp hit
    exact Set.mem_iUnion.mpr ⟨e ⟨z,hz⟩, by simpa [A,centers] using hit⟩
  have admB (i) : B i ∈ S := by
    change disjointed A i ∈ S
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact diff _ (adm _) _ (admissible_unions empty union A (fun _ => adm _) (Finset.Iio i))
  have subB (i) : B i ⊆ W := (disjointed_le A i).trans (sub _)
  refine ⟨_, B, fun i => g (centers i), disjoint_disjointed A, fun i => ⟨admB i, subB i⟩, ?_⟩
  intro y
  by_cases hy : y ∈ W
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcovered ⟨y,hy⟩)
    rw [Finset.sum_eq_single i]
    · simpa [hi,hy] using (close (centers i) y (disjointed_le A i hi)).le
    · intro j _ hji
      have hnot : y ∉ B j := fun h => Set.disjoint_left.mp (disjoint_disjointed A hji) h hi
      simp [hnot]
    · simp
  · have hnone (j) : y ∉ B j := fun h => hy (subB j h)
    simp [hnone,hy,off y hy]


/-- On a compact window, the intensity and void estimates for the admissible
marked sets imply joint convergence of all continuous criterion integrals.
The limit uses an independent Poisson window size and independent locations
with law ν. The sample row may instead satisfy stationary blocking estimates. -/
theorem compact_integrals_of_void_intensity {Ω Ω' E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup V] [ProperSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure E) [IsProbabilityMeasure ν] (r : ℝ≥0)
    (Z : ℕ → ℕ → Ω → E) (hZ : ∀ n i, Measurable (Z n i)) (Y : ℕ → Ω' → E)
    (hY : ∀ i, MeasurePreserving (Y i) Q ν) (indep : iIndepFun Y Q)
    (S : Set (Set E)) (meas : ∀ A ∈ S, MeasurableSet A) (empty : ∅ ∈ S)
    (union : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S) (diff : ∀ A ∈ S, ∀ B ∈ S, A \ B ∈ S)
    (time : E → ℝ) (slices : ∀ A ∈ S, ∀ a b, A ∩ (time ⁻¹' Ioc a b) ∈ S)
    (L : ℝ) (density : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (r:ℝ)*ν.real (time ⁻¹' Ioc a b) ≤ L*(b-a))
    (p : ℕ → Set E → ℝ) (marg : ∀ A ∈ S, ∀ n i, P.real (Z n i ⁻¹' A) = p n A)
    (rate : ∀ A ∈ S, Tendsto (fun n : ℕ => (n:ℝ)*p n A) atTop (𝓝 (r*ν.real A)))
    (void : ∀ A ∈ S, Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Aᶜ))
      atTop (𝓝 (Real.exp (-(r*ν.real A)))))
    (W : Set E) (admW : W ∈ S) (compact : IsCompact W) (within : W ⊆ time ⁻¹' Ioc 0 1)
    (basis : ∀ (x : W) (O : Set W), O ∈ 𝓝 x → ∃ A ∈ S,
      A ⊆ W ∧ ((Subtype.val ⁻¹' A : Set W) ∈ 𝓝 x) ∧ (Subtype.val ⁻¹' A : Set W) ⊆ O)
    (g : E → V) (hg : Measurable g) (cont : ContinuousOn g W) (off : ∀ x ∉ W, g x = 0)
    (f : V →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, f (windowSum (Z n) g (w,n)) ∂P) atTop
      (𝓝 (∫ z, f (windowSum Y g z) ∂Q.prod (poissonMeasure r))) := by
  classical
  obtain ⟨H,hH⟩ := (compact.image_of_continuousOn cont.norm).bddAbove
  let good := fun (k : ℕ) (B : Fin k → Set E) =>
    Pairwise (Disjoint on B) ∧ ∀ i, B i ∈ S ∧ B i ⊆ W
  apply window_integrals_limit P Q r Z hZ Y (fun i => (hY i).measurable) W (meas W admW)
    g hg (max H 0) (le_max_right _ _) _ (r*ν.real W+1) _ good _ _ f
  · intro y
    by_cases hy : y ∈ W
    · simpa [hy] using (hH (Set.mem_image_of_mem _ hy)).trans (le_max_left H 0)
    · simp [hy,off y hy]
  · have h := (rate W admW).eventually_le_const (show (r:ℝ)*ν.real W < r*ν.real W+1 by linarith)
    filter_upwards [h] with n hn
    simpa only [mean_fixed_windowCount P (hZ n) (meas W admW) (marg _ admW n)] using hn
  · intro k B hb F M bound
    apply marked_window_limit P Q ν r Z hZ Y hY indep S meas p marg rate void B _ F M bound
    exact intensity_grid ν r time B hb.1 (fun j => (hb.2 j).2.trans within) L density S empty union
      (fun j => slices _ (hb.2 j).1)
  · intro η hη
    obtain ⟨k,B,v,hd,hm,err⟩ := compact_window_steps W compact g cont off S empty union diff basis hη
    exact ⟨k,B,v,⟨hd,hm⟩,fun j => meas _ (hm j).1,err⟩

end ExtremalQR.PointProcess

namespace ExtremalQR.Extreme

/-- All responses below the common lower breakpoint have the same cut hinge.
This identity holds simultaneously at finitely many regression coefficients. -/
theorem clip_cutHinge_left (δ lo u v : ℝ) (hl : lo ≤ -δ) (hv : lo ≤ v) :
    cutHinge δ (max u lo) v = cutHinge δ u v := by
  rcases le_total u lo with h | h
  · rw [max_eq_right h, cutHinge_left _ _ _ hv hl, cutHinge_left _ _ _ (h.trans hv) (h.trans hl)]
  · rw [max_eq_left h]

theorem joint_cutHinge_continuous {D : Type*} [TopologicalSpace D] {l : ℕ} (δ : ℝ)
    (v : Fin l → D → ℝ) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun z : ℝ × D => fun i => cutHinge δ z.1 (v i z.2)) := by
  apply continuous_pi
  intro i
  exact (cutHinge_continuous δ).comp (continuous_fst.prodMk ((hv i).comp continuous_snd))

end ExtremalQR.Extreme
