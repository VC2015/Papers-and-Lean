import DonskerCenter

/-! Translate ordinary and multiplier sums of centered grid increments
into the block oscillations used in the joint-process convergence theorem. -/
open Filter Set Finset MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
open DRSelection.DonskerMultiplier

variable {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace I] [DiscreteTopology I]

noncomputable def residualBlock (ix : I → A ⊕ B) {k : ℕ} (a : Fin k → I) (u : I → Fin k) :
    PairPath A B →L[ℝ] (I →ᵇ ℝ) :=
  restrictBlock ix - restrictBlock (fun t => ix (a (u t)))

theorem residualBlock_apply (ix : I → A ⊕ B) {k : ℕ} (a : Fin k → I) (u : I → Fin k) (z : PairPath A B) (i : I) :
    residualBlock ix a u z i = z (ix i)-z (ix (a (u i))) := rfl

theorem residualBlock_norm_le (ix : I → A ⊕ B) {k : ℕ} (a : Fin k → I) (u : I → Fin k) (z : PairPath A B) :
    ‖residualBlock ix a u z‖ ≤ 2*‖z‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro i
  rw [residualBlock_apply]
  exact (norm_sub_le _ _).trans (by linarith [z.norm_coe_le_norm (ix i), z.norm_coe_le_norm (ix (a (u i)))])

theorem blockError_iff_residual (ix : I → A ⊕ B) {k : ℕ} (a : Fin k → I) (u : I → Fin k)
    (z : PairPath A B) {δ : ℝ} (hδ : 0 ≤ δ) :
    blockError ix a u z δ ↔ δ < ‖residualBlock ix a u z‖ := by
  constructor
  · rintro ⟨i,hi⟩
    exact hi.trans_le ((residualBlock ix a u z).norm_coe_le_norm i)
  · intro h
    by_contra bad
    apply not_le_of_gt h
    apply (BoundedContinuousFunction.norm_le hδ).2
    intro i
    exact le_of_not_gt (fun ex => bad ⟨i,ex⟩)

private theorem centered_weights_sum {n : ℕ} (w : Fin n → ℝ) : ∑ i, (w i-weightMean w) = 0 := by
  by_cases hn : n = 0
  · subst n; simp
  · simp [weightMean,sum_sub_distrib,← mul_assoc,Nat.cast_ne_zero.mpr hn]

private theorem sqrt_inv (n : ℕ) : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | h
  · norm_num
  · have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0<(n:ℝ))).ne'
    field_simp

theorem sharedSum_population_center {n : ℕ} {V : Type*} (rows : Fin n → PairPath A B)
    (center : PairPath A B) (w : Fin n → V → ℝ) (v : V) :
    sharedSum rows w v = (Real.sqrt n)⁻¹ • ∑ i, (w i v-weightMean (fun h => w h v)) • (rows i-center) := by
  have cancel : (∑ i, (w i v-weightMean (fun j => w j v)) • center) = 0 := by
    rw [←sum_smul,centered_weights_sum,zero_smul]
  simp only [smul_sub,sum_sub_distrib,cancel,sub_zero,smul_sum,smul_smul]
  unfold sharedSum weightMean
  simp only [sqrt_inv]

omit [DiscreteTopology I] in
private theorem normalized_norm {n : ℕ} (z : I →ᵇ ℝ) : ‖(Real.sqrt (n:ℝ))⁻¹ • z‖ = ‖z‖ / Real.sqrt n := by
  have e := norm_smul (Real.sqrt (n:ℝ))⁻¹ z
  simpa only [Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_inv_mul] using e

theorem shared_blockError_iff {n k : ℕ} {V : Type*} (ix : I → A ⊕ B) (a : Fin k → I) (u : I → Fin k)
    (rows : Fin n → PairPath A B) (center : PairPath A B) (w : Fin n → V → ℝ) (v : V) {δ : ℝ} (hd : 0≤δ) :
    blockError ix a u (sharedSum rows w v) δ ↔
      δ < ‖∑ i, (w i v-weightMean (fun j => w j v)) • residualBlock ix a u (rows i-center)‖ / Real.sqrt n := by
  rw [blockError_iff_residual _ _ _ _ hd, sharedSum_population_center rows center, map_smul, map_sum]
  simp only [map_smul]
  change δ < ‖(Real.sqrt (n:ℝ))⁻¹ • (∑ i, (w i v-weightMean (fun h => w h v)) • residualBlock ix a u (rows i-center))‖ ↔ _
  rw [normalized_norm]

theorem ordinary_blockError_iff {n k : ℕ} (ix : I → A ⊕ B) (a : Fin k → I) (u : I → Fin k)
    (rows : Fin n → PairPath A B) (center : PairPath A B) {δ : ℝ} (hd : 0≤δ) :
    blockError ix a u ((Real.sqrt n)⁻¹ • ∑ i, (rows i - center)) δ ↔
      δ < ‖∑ i, residualBlock ix a u (rows i-center)‖ / Real.sqrt n := by
  rw [blockError_iff_residual _ _ _ _ hd,map_smul,map_sum]
  change δ < ‖(Real.sqrt (n:ℝ))⁻¹ • (∑ i, residualBlock ix a u (rows i-center))‖ ↔ _
  rw [normalized_norm]

/-- On each grid block this is the centering step required to use the
conditional CLT with the actual shared Gaussian multiplier update. -/
theorem shared_net_of_raw {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i)) (law : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    (rows : ∀ n, Fin n → O → PairPath A B) (center : PairPath A B)
    (ix : I → A ⊕ B) {k : ℕ → ℕ} (a : ∀ m, Fin (k m) → I) (u : ∀ m, I → Fin (k m))
    (ordinary : ∀ δ η : ℝ, 0<δ → 0<η → ∀ᶠ m in atTop, ∀ᶠ (n : ℕ) in atTop, μ.real
      {o | blockError ix (a m) (u m) ((Real.sqrt n)⁻¹ • ∑ i, (rows n i o-center)) δ} < η)
    (raw : ∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ (n : ℕ) in atTop, μ.real
      {o | κ < (Q n).real {v | δ < ‖∑ i, w n i v • residualBlock ix (a m) (u m) (rows n i o-center)‖/ Real.sqrt n}} < η) :
    ∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ (n : ℕ) in atTop, μ.real
      {o | κ < (Q n).real {v | blockError ix (a m) (u m) (sharedSum (fun i => rows n i o) (w n) v) δ}} < η := by
  let x := fun m n i o => residualBlock ix (a m) (u m) (rows n i o-center)
  have unweighted (δ η : ℝ) (hd : 0<δ) (he : 0<η) :
      ∀ᶠ m in atTop, ∀ᶠ (n : ℕ) in atTop, μ.real {o | δ < ‖∑ i, x m n i o‖/ Real.sqrt n}<η := by
    simpa only [x,ordinary_blockError_iff _ _ _ _ _ hd.le] using ordinary δ η hd he
  intro δ κ η hd hk he
  have c := centered_conditional_net μ Q w x (fun _ hp => gaussian_means_tight Q w mw law hp) unweighted raw δ κ η hd hk he
  simpa only [shared_blockError_iff _ _ _ _ center _ _ hd.le,x] using c

end DRSelection.TwoClass
