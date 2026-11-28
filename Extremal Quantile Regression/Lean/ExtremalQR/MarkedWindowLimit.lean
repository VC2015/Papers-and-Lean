import ExtremalQR.PoissonWindow
import ExtremalQR.JointCellCounts

/-! Counts on marked sets can be recovered by adding the counts on disjoint
measurable cells. On a finite window this turns the scalar conditions of
Lemma 9.5 into a joint limit under the marked Poisson law. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal Function
namespace ExtremalQR.PointProcess

theorem windowCount_union {Ω E I : Type*} (Y : ℕ → Ω → E) (C : I → Set E)
    (hC : Pairwise (Disjoint on C)) (s : Finset I) (z : Ω × ℕ) :
    windowCount Y (⋃ i ∈ s, C i) z = ∑ i ∈ s, windowCount Y (C i) z := by
  unfold windowCount
  simp_rw [s.indicator_biUnion_apply C (fun _ _ _ _ h => hC h)]
  exact Finset.sum_comm

private theorem no_hits_union {Ω E I : Type*} (Y : ℕ → Ω → E) (C : I → Set E)
    (hC : Pairwise (Disjoint on C)) (s : Finset I) (z : Ω × ℕ) :
    (∀ i ∈ s, windowCount Y (C i) z = 0) ↔ windowCount Y (⋃ i ∈ s, C i) z = 0 := by
  rw [windowCount_union _ _ hC, Finset.sum_eq_zero_iff]

private theorem measurable_fixed_count {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i)) {B : Set E} (hB : MeasurableSet B) (n : ℕ) :
    Measurable (fun w => windowCount Y B (w,n)) :=
  (measurable_windowCount hY hB).comp (measurable_id.prodMk measurable_const)

theorem integrable_fixed_count {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i))
    {B : Set E} (hB : MeasurableSet B) (n : ℕ) :
    Integrable (fun w => (windowCount Y B (w,n) : ℝ)) P := by
  apply (integrable_const (n : ℝ)).mono'
    (((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_fixed_count hY hB n)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro w
  change ‖(windowCount Y B (w,n) : ℝ)‖ ≤ (n:ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => B.indicator_le_self (fun _ => (1:ℕ)) _
    _ = n := by simp

/-- Each coarse marked set is a union of fine cells. The class (S) consists
of the sets for which the paper gives the scalar rare-event estimates. -/
structure WindowPartition {E J : Type*} (B : J → Set E) (S : Set (Set E)) where
  size : ℕ
  cell : Fin size → Set E
  disjoint : Pairwise (Disjoint on cell)
  group : J → Finset (Fin size)
  covers : ∀ j, B j = ⋃ i ∈ group j, cell i
  admissible : ∀ s : Finset (Fin size), (⋃ i ∈ s, cell i) ∈ S

/-- The two scalar limits in Lemma 9.3, verified on the sets (S), yield
joint count convergence to a Poisson number of independent marked locations.
The sample observations within a row may be dependent. -/
theorem marked_window_limit {Ω Ω' E J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ν : Measure E) [IsProbabilityMeasure ν] (r : ℝ≥0)
    (Z : ℕ → ℕ → Ω → E) (hZ : ∀ n i, Measurable (Z n i)) (Y : ℕ → Ω' → E)
    (hY : ∀ i, MeasurePreserving (Y i) Q ν) (indep : iIndepFun Y Q)
    (S : Set (Set E)) (meas : ∀ C ∈ S, MeasurableSet C) (p : ℕ → Set E → ℝ)
    (marg : ∀ C ∈ S, ∀ n i, P.real (Z n i ⁻¹' C) = p n C)
    (rate : ∀ C ∈ S, Tendsto (fun n : ℕ => (n:ℝ)*p n C) atTop (𝓝 (r*ν.real C)))
    (void : ∀ C ∈ S, Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Cᶜ))
      atTop (𝓝 (Real.exp (-(r*ν.real C)))))
    (B : J → Set E) (fine : ∀ δ > 0, ∃ G : WindowPartition B S,
      ∑ i, ((r:ℝ)*ν.real (G.cell i))^2 < δ)
    (f : (J → ℕ) → ℝ) (M : ℝ) (bounded : ∀ v, |f v| ≤ M) :
    Tendsto (fun n => ∫ w, f (fun j => windowCount (Z n) (B j) (w,n)) ∂P) atTop
      (𝓝 (∫ z, f (fun j => windowCount Y (B j) z) ∂Q.prod (poissonMeasure r))) := by
  classical
  apply joint_counts_of_void_mean P (Q.prod (poissonMeasure r)) _ _ _ f M bounded
  intro δ hδ
  obtain ⟨G,small⟩ := fine δ hδ
  have hc (i) : G.cell i ∈ S := by simpa using G.admissible {i}
  have hm (i) := meas _ (hc i)
  have my := fun i => (hY i).measurable
  have yy (C : Set E) (hmC : MeasurableSet C) (i : ℕ) : Q.real (Y i ⁻¹' C) = ν.real C :=
    congrArg ENNReal.toReal ((hY i).measure_preimage hmC.nullMeasurableSet)
  let G' : CountRefinement P (Q.prod (poissonMeasure r))
      (fun n w j => windowCount (Z n) (B j) (w,n)) (fun z j => windowCount Y (B j) z) := {
    cells := G.size
    empirical := fun n w i => windowCount (Z n) (G.cell i) (w,n)
    limit := fun z i => windowCount Y (G.cell i) z
    aggregate := fun v j => ∑ i ∈ G.group j, v i
    sample_eq := fun n w => funext fun j => by
      rw [G.covers j, windowCount_union _ G.cell G.disjoint]
    limit_eq := fun w => funext fun j => by
      rw [G.covers j, windowCount_union _ G.cell G.disjoint]
    mass := fun i => r * ν.real (G.cell i)
    nonneg := fun i => mul_nonneg r.coe_nonneg measureReal_nonneg
    measurable_empirical := fun n i => measurable_fixed_count (hZ n) (hm i) n
    measurable_limit := fun i => measurable_windowCount my (hm i)
    integrable_empirical := fun n i => integrable_fixed_count P (hZ n) (hm i) n
    integrable_limit := fun i => integrable_windowCount Q r my (hm i)
    mean := fun i => by
      simpa only [mean_fixed_windowCount P (hZ _) (hm i) (marg _ (hc i) _)] using rate _ (hc i)
    target_mean := fun i => mean_windowCount Q r my (hm i) (yy _ (hm i))
    target_void := fun i => void_windowCount Q r my indep (hm i) (yy _ (hm i))
    void := fun s => by
      let C := ⋃ i ∈ s, G.cell i
      change Tendsto (fun n => P.real {w | ∀ i ∈ s, windowCount (Z n) (G.cell i) (w,n) = 0})
        atTop (𝓝 ((Q.prod (poissonMeasure r)).real {z | ∀ i ∈ s, windowCount Y (G.cell i) z = 0}))
      have e₁ (n) : {w | ∀ i ∈ s, windowCount (Z n) (G.cell i) (w,n) = 0} =
          {w | windowCount (Z n) C (w,n) = 0} := Set.ext fun w => no_hits_union (Z n) G.cell G.disjoint s (w,n)
      have e₂ : {z | ∀ i ∈ s, windowCount Y (G.cell i) z = 0} =
          {z | windowCount Y C z = 0} := Set.ext fun z => no_hits_union Y G.cell G.disjoint s z
      simp_rw [e₁, e₂]
      have hmC : MeasurableSet C := meas _ (G.admissible s)
      rw [void_windowCount Q r my indep hmC (yy C hmC)]
      simpa only [fixed_window_no_hits] using void C (G.admissible s)
  }
  exact ⟨G', small⟩

/-- For independent sample rows the intensity limit alone supplies the
finite-union void probabilities, including for zero-intensity sets. -/
theorem iid_window_void {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → ℕ → Ω → E)
    (hZ : ∀ n i, Measurable (Z n i)) (indep : ∀ n, iIndepFun (Z n) P)
    {C : Set E} (hC : MeasurableSet C) (p : ℕ → ℝ)
    (marg : ∀ n i, P.real (Z n i ⁻¹' C) = p n) (intensity : ℝ)
    (rate : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 intensity)) :
    Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Cᶜ))
      atTop (𝓝 (Real.exp (-intensity))) := by
  have hp n : p n ∈ Icc 0 1 := by
    rw [← marg n 0]
    exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq (by simp)⟩
  have hr : 0 ≤ intensity := le_of_tendsto_of_tendsto' tendsto_const_nhds rate
    (fun n => mul_nonneg (Nat.cast_nonneg _) (hp n).1)
  apply (tendsto_noHitPower p intensity hr hp rate).congr
  intro n
  rw [measureReal_def, (indep n).measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => Cᶜ) (fun _ _ => hC.compl), ENNReal.toReal_prod]
  have hc (i : ℕ) : (P (Z n i ⁻¹' Cᶜ)).toReal = 1-p n := by
    change P.real ((Z n i ⁻¹' C)ᶜ) = _
    rw [measureReal_compl (hZ n i hC), measureReal_univ_eq_one, marg]
  simp only [hc, Finset.prod_const, Finset.card_range]

end ExtremalQR.PointProcess
