import ExtremalQR.BandCountGeometry
import ExtremalQR.JointCellCounts

/-! Refine each of finitely many coarse counts at the same dyadic depth.
Summing the squared cell intensities divides the original sum by two at
each refinement. Thus occupancy controls every bounded function of the
coarse counts, including indicators of specified multiplicities. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem band_counts_from_grids {Ω Ω' D J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace D] [Fintype J] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Measure Ω') [IsProbabilityMeasure R] (μ : Measure D) (K : D → ℝ)
    (shape : ℝ → ℝ) (mono : StrictMono shape)
    (b : J → MarkedBand D) (dis : Pairwise fun i j => Disjoint ((b i).region shape) ((b j).region shape))
    (eligible : MarkedBand D → Prop) (ok : ∀ j d w, eligible ((b j).leaf d w))
    (X : ℕ → MarkedBand D → Ω → ℕ) (Y : MarkedBand D → Ω' → ℕ)
    (addX : ∀ j d n w, (∑ v : Fin d → Bool, X n ((b j).leaf d v) w) = X n (b j) w)
    (addY : ∀ j d w, (∑ v : Fin d → Bool, Y ((b j).leaf d v) w) = Y (b j) w)
    (mx : ∀ a n, Measurable (X n a)) (my : ∀ a, Measurable (Y a))
    (ix : ∀ a n, Integrable (fun w => (X n a w:ℝ)) P)
    (mean : ∀ a, eligible a → Tendsto (fun n => ∫ w, (X n a w:ℝ) ∂P) atTop (𝓝 (a.mass μ K)))
    (target : ∀ a, eligible a → Integrable (fun w => (Y a w:ℝ)) R ∧
      (∫ w, (Y a w:ℝ) ∂ R) = a.mass μ K ∧ R.real {w | Y a w = 0} = Real.exp (-(a.mass μ K)))
    (void : ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, eligible (a i)) →
      (Pairwise fun i j => Disjoint ((a i).region shape) ((a j).region shape)) →
      ∀ s : Finset (Fin m), Tendsto (fun n => P.real {w | ∀ i ∈ s, X n (a i) w = 0})
        atTop (𝓝 (R.real {w | ∀ i ∈ s, Y (a i) w = 0})))
    (f : (J → ℕ) → ℝ) (M : ℝ) (hf : ∀ v, |f v| ≤ M) :
    Tendsto (fun n => ∫ w, f (fun j => X n (b j) w) ∂P) atTop
      (𝓝 (∫ w, f (fun j => Y (b j) w) ∂ R)) := by
  classical
  apply joint_counts_of_void_mean P R _ _ _ f M hf
  intro δ hd
  let total := ∑ j, ((b j).mass μ K)^2
  have lim : Tendsto (fun d : ℕ => total / (2:ℝ)^d) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,← inv_pow,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul total)
  obtain ⟨d,small⟩ := (lim.eventually_lt_const hd).exists
  let e := Fintype.equivFin (J × (Fin d → Bool))
  let leaf := fun i => (b (e.symm i).1).leaf d (e.symm i).2
  have valid (i) : eligible (leaf i) := ok _ _ _
  have separate : Pairwise fun i j => Disjoint ((leaf i).region shape) ((leaf j).region shape) := by
    intro i j ne
    by_cases h : (e.symm i).1 = (e.symm j).1
    · have tails : (e.symm i).2 ≠ (e.symm j).2 := fun ht => ne (e.symm.injective (Prod.ext h ht))
      dsimp only [leaf]
      rw [h]
      exact ((b _).leaf_partition shape mono.monotone d).2 tails
    · have incl (i) : (leaf i).region shape ⊆ (b (e.symm i).1).region shape := by
        rw [← ((b (e.symm i).1).leaf_partition shape mono.monotone d).1]
        exact subset_iUnion (fun v => ((b (e.symm i).1).leaf d v).region shape) _
      exact (dis h).mono (incl i) (incl j)
  let G : CountRefinement P R (fun n w j => X n (b j) w) (fun w j => Y (b j) w) := {
    cells := Fintype.card (J × (Fin d → Bool))
    empirical := fun n w i => X n (leaf i) w
    limit := fun w i => Y (leaf i) w
    aggregate := fun z j => ∑ v : Fin d → Bool, z (e (j,v))
    sample_eq := fun n w => funext fun j => by simpa [leaf] using addX j d n w
    limit_eq := fun w => funext fun j => by simpa [leaf] using addY j d w
    mass := fun i => (leaf i).mass μ K
    nonneg := fun i => (target _ (valid i)).2.1 ▸ integral_nonneg (fun _ => Nat.cast_nonneg _)
    measurable_empirical := fun n i => mx _ _
    measurable_limit := fun i => my _
    integrable_empirical := fun n i => ix _ _
    integrable_limit := fun i => (target _ (valid i)).1
    mean := fun i => mean _ (valid i)
    target_mean := fun i => (target _ (valid i)).2.1
    void := void _ leaf valid separate
    target_void := fun i => (target _ (valid i)).2.2 }
  refine ⟨G,?_⟩
  change (∑ i, ((leaf i).mass μ K)^2) < δ
  rw [← e.sum_comp]
  convert small using 1
  simp [leaf,Fintype.sum_prod_type,MarkedBand.leaf_mass,Fintype.card_pi,total,
    div_pow,← Finset.sum_div,← Finset.mul_sum]
  field_simp
  ring

end
end ExtremalQR.PointProcess
