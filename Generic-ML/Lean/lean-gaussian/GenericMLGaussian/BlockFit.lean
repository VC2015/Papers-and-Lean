import GenericMLGaussian.BlockMatrices
import GenericMLGaussian.OLSStudentizedLaw
import GenericMLGaussian.GramBounds
import Mathlib.Topology.MetricSpace.Thickening

/-! The pooled normal equations and their studentization for a single regular
conditional law. All radii and tail bounds are uniform in the number of blocks. -/
open MeasureTheory Matrix Set Finset
open scoped Topology MatrixOrder
open scoped Matrix.Norms.Elementwise

namespace GenericML.BlockFit
open GenericML.MatrixStudentization GenericML.GaussianOLS
noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d g : ℕ}

open scoped Matrix.Norms.L2Operator in
private def opDist (A B : Mat d) := dist A B

private theorem opDist_eq (A B : Mat d) : opDist A B = BlockSandwich.opSize (A-B) := by
  change dist (toEuclideanCLM (𝕜:=ℝ) A) (toEuclideanCLM (𝕜:=ℝ) B) = _
  rw [dist_eq_norm, ← map_sub]
  rfl

private theorem entryDist_le_opDist (A B : Mat d) : dist A B ≤ opDist A B := by
  rw [opDist_eq,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun j => BlockSandwich.entry_le_opSize _ i j

private theorem entryPairRadius (d : ℕ) (r : ℝ) (hr : 0<r) :
    ∃ s > (0:ℝ), ∀ u v : Mat d × Mat d, dist u v < s →
      max (opDist u.1 v.1) (opDist u.2 v.2) < r := by
  let f := (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap
  let F : (Fin d → Fin d → ℝ) →L[ℝ] (Vec d →L[ℝ] Vec d) := f.toContinuousLinearMap
  let k := ‖F‖+1
  have hk : 0<k := by dsimp [k]; positivity
  have step (A B : Mat d) : opDist A B ≤ k*dist A B := by
    rw [opDist_eq,dist_eq_norm]
    exact (F.le_opNorm (A-B)).trans (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) (norm_nonneg _))
  refine ⟨r/k,div_pos hr hk,?_⟩
  intro u v h
  rw [Prod.dist_eq, max_lt_iff] at h
  exact max_lt ((step _ _).trans_lt (by simpa only [mul_comm k] using (lt_div_iff₀ hk).mp h.1))
    ((step _ _).trans_lt (by simpa only [mul_comm k] using (lt_div_iff₀ hk).mp h.2))

private theorem probUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B C : Set Ω} (h : A ⊆ B ∪ C) :
    P.real A ≤ P.real B + P.real C :=
  (measureReal_mono h).trans (measureReal_union_le _ _)

/-- A single neighborhood of the population Gram class consists of invertible
matrices whose inverses have bounded Euclidean operator norm. -/
theorem uniformGramInverse (d : ℕ) (B c : ℝ) (hc : 0 < c) :
    ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ Q ∈ conditioned d B c, ∀ A : Mat d,
      dist Q A < r → A.det ≠ 0 ∧ ‖toEuclideanCLM (𝕜:=ℝ) A⁻¹‖ ≤ L := by
  obtain ⟨L,hL,hbound⟩ := populationOperatorBounds d B c hc
  let K := conditioned d B c
  let U := {A : Mat d | A.det ≠ 0}
  have hopen : IsOpen U := isOpen_ne.preimage continuous_id.matrix_det
  obtain ⟨s,hs,good⟩ := (compact_conditioned (d:=d) B c).exists_thickening_subset_open
    hopen (show K ⊆ U from fun _ h => (posDef_of_conditioned hc h).det_pos.ne')
  let f := fun A : Mat d => ‖toEuclideanCLM (𝕜:=ℝ) A⁻¹‖
  have op : Continuous (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)) :=
    (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨t,ht,near⟩ := uniformNearWithin f K Set.univ (compact_conditioned B c)
    (Set.subset_univ _) (fun Q hQ => (op.continuousAt.comp
      (matrixInverse_continuousAt Q (posDef_of_conditioned hc hQ).det_pos.ne')).norm.continuousWithinAt)
    (show (0:ℝ)<1 by norm_num)
  refine ⟨L+1,by linarith,min s t,lt_min hs ht,?_⟩
  intro Q hQ A close
  have regular := good (Metric.mem_thickening_iff.mpr
    ⟨Q,hQ,(dist_comm A Q).trans_lt ((lt_min_iff.mp close).1)⟩)
  refine ⟨regular,?_⟩
  have h := near Q hQ A (Set.mem_univ _) (lt_min_iff.mp close).2
  have h₀ := (hbound (Q,Q) ⟨hQ,hQ⟩).1
  change f Q ≤ L at h₀
  change f A ≤ L+1
  rw [Real.dist_eq,abs_lt] at h
  linarith [h.1]

/-- The empirical cross product and Gram determine the fitted coefficient.
The block scores on the right are evaluated at any reference coefficient b. -/
theorem sampleFitIdentity (g : ℕ) (A : Mat d) (cross b : Vec d) (U : Fin g → Vec d)
    (reg : A.det ≠ 0) (scores : (g:ℝ)⁻¹ • ∑ i, U i = cross - toEuclideanCLM (𝕜:=ℝ) A b) :
    Real.sqrt g • (toEuclideanCLM (𝕜:=ℝ) A⁻¹ cross - b) =
      toEuclideanCLM (𝕜:=ℝ) A⁻¹ ((Real.sqrt g)⁻¹ • ∑ i, U i) := by
  have inv : toEuclideanCLM (𝕜:=ℝ) A⁻¹ (toEuclideanCLM (𝕜:=ℝ) A b) = b := by
    rw [show toEuclideanCLM (𝕜:=ℝ) A⁻¹ (toEuclideanCLM (𝕜:=ℝ) A b) =
        toEuclideanCLM (𝕜:=ℝ) (A⁻¹*A) b by rw [map_mul]; rfl]
    rw [Matrix.nonsing_inv_mul _ reg.isUnit, map_one]
    rfl
  have idb := congrArg (toEuclideanCLM (𝕜:=ℝ) A⁻¹) scores
  rw [map_sub,inv] at idb
  rw [← idb, map_smul, map_smul, smul_smul]
  congr 1
  rcases eq_or_ne g 0 with rfl|hn
  · simp
  · have hpos : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith [Real.sq_sqrt hpos.le]

/-- A small Gram error and tightness of the normalized score imply tightness
of the root-g coefficient error, including any convention at singular samples. -/
theorem rootFitTail (d : ℕ) (B c : ℝ) (hc : 0 < c) :
    ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ Q ∈ conditioned d B c,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : Ω → Mat d) (S Δ : Ω → Vec d) (g : ℕ) (H : ℝ),
      (∀ ω, (A ω).det ≠ 0 → Real.sqrt g • Δ ω = toEuclideanCLM (𝕜:=ℝ) (A ω)⁻¹ (S ω)) →
      P.real {ω | L*H ≤ Real.sqrt g * ‖Δ ω‖} ≤
        P.real {ω | r ≤ dist Q (A ω)} + P.real {ω | H ≤ ‖S ω‖} := by
  obtain ⟨L,hL,r,hr,near⟩ := uniformGramInverse d B c hc
  refine ⟨L,hL,r,hr,?_⟩
  intro Q hQ Ω _ P _ A S Δ g H identity
  apply probUnion
  intro ω bad
  by_cases small : r ≤ dist Q (A ω)
  · exact Or.inl small
  · right
    by_contra! tiny
    have h := near Q hQ (A ω) (lt_of_not_ge small)
    have eq := congrArg norm (identity ω h.1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at eq
    have lower : L*H ≤ ‖toEuclideanCLM (𝕜:=ℝ) (A ω)⁻¹ (S ω)‖ := eq ▸ bad
    have upper := ((toEuclideanCLM (𝕜:=ℝ) (A ω)⁻¹).le_opNorm (S ω)).trans
      (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _))
    exact (not_lt_of_ge (lower.trans upper)) (mul_lt_mul_of_pos_left (lt_of_not_ge tiny) hL)


/-- The statistic is computed from the estimated coefficient and the selected
covariance. The population and empirical covariance matrices need not commute. -/
def statistic (feasible : Bool) (u v : Mat d × Mat d) (g : ℕ) (Δ : Vec d) : Vec d :=
  toEuclideanCLM (𝕜:=ℝ) (invRoot (sandwich (if feasible then v else u))) (Real.sqrt g • Δ)

theorem statistic_eq (feasible : Bool) (u v : Mat d × Mat d) (g : ℕ) (Δ S : Vec d)
    (fit : Real.sqrt g • Δ = toEuclideanCLM (𝕜:=ℝ) v.1⁻¹ S) :
    statistic feasible u v g Δ =
      toEuclideanCLM (𝕜:=ℝ) (fittedMultiplier feasible u v) S := by
  cases feasible <;>
    simp only [statistic, fittedMultiplier, multiplier, Bool.false_eq_true, if_true, if_false,
      fit, map_mul, mul_apply_eq_comp]

/-- A uniform finite-row perturbation bound. For the population-standardized
statistic one can put the population meat in v.2, since v.2 does not enter
the statistic in that case. -/
theorem studentizedTail (d : ℕ) (B c : ℝ) (hc : 0 < c) (feasible : Bool)
    (e H : ℝ) (he : 0<e) (hH : 0<H) :
    ∃ r > (0:ℝ), ∀ u ∈ (conditioned d B c) ×ˢ conditioned d B c,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Mat d × Mat d) (S Δ : Ω → Vec d) (g : ℕ),
      (∀ ω, (v ω).2.PosSemidef) →
      (∀ ω, (v ω).1.det ≠ 0 → Real.sqrt g • Δ ω = toEuclideanCLM (𝕜:=ℝ) (v ω).1⁻¹ (S ω)) →
      P.real {ω | e ≤ dist (toEuclideanCLM (𝕜:=ℝ) (multiplier u) (S ω))
        (statistic feasible u (v ω) g (Δ ω))} ≤
        P.real {ω | r ≤ dist u (v ω)} + P.real {ω | H ≤ ‖S ω‖} := by
  obtain ⟨L,hL,bound⟩ := populationOperatorBounds d B c hc
  let M := (L+1)*H
  have hM : 0<M := mul_pos (by linarith) hH
  obtain ⟨rOp,hrOp,herr⟩ := uniformRelativeMultiplier d B c hc feasible (e/M) (div_pos he hM)
  obtain ⟨r,hr,convertDist⟩ := entryPairRadius d rOp hrOp
  obtain ⟨_,_,s,hs,good⟩ := uniformGramInverse d B c hc
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro u hu Ω _ P _ v S Δ g hPSD fit
  apply probUnion
  intro ω bad
  by_cases far : min r s ≤ dist u (v ω)
  · exact Or.inl far
  · right
    by_contra tiny
    have normS : ‖S ω‖ < H := lt_of_not_ge tiny
    obtain ⟨nearR,nearS⟩ := lt_min_iff.mp (lt_of_not_ge far)
    have gramClose : dist u.1 (v ω).1 < s :=
      (le_max_left (dist u.1 (v ω).1) (dist u.2 (v ω).2)).trans_lt nearS
    have reg := (good u.1 hu.1 (v ω).1 gramClose).1
    have identity := statistic_eq feasible u (v ω) g (Δ ω) (S ω) (fit ω reg)
    have clos := multiplier_distance feasible u (v ω)
      (multiplier_det_unit _ (posDef_of_conditioned hc hu.1) (posDef_of_conditioned hc hu.2)) (S ω)
    have uS := ((toEuclideanCLM (𝕜:=ℝ) (multiplier u)).le_opNorm (S ω)).trans
      (mul_le_mul (bound u hu).2.2 normS.le (norm_nonneg _) hL)
    have ub : ‖toEuclideanCLM (𝕜:=ℝ) (multiplier u) (S ω)‖ ≤ M := by
      change _ ≤ (L+1)*H
      linarith [uS]
    have epos : 0 ≤ relativeMultiplierError feasible u (v ω) := norm_nonneg _
    have small := (mul_le_mul_of_nonneg_left ub epos).trans_lt
      (mul_lt_mul_of_pos_right (herr u hu (v ω) (hPSD ω) (convertDist _ _ nearR)) hM)
    rw [div_mul_cancel₀ _ hM.ne'] at small
    exact (not_lt_of_ge bad) (identity ▸ clos.trans_lt small)

/-- Absolute and relative covariance consistency have the same good event.
The empirical covariance can be singular away from that event. -/
theorem covarianceTail (d : ℕ) (B c : ℝ) (hc : 0 < c) (e : ℝ) (he : 0<e) :
    ∃ r > (0:ℝ), ∀ u ∈ (conditioned d B c) ×ˢ conditioned d B c,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Mat d × Mat d), (∀ ω, (v ω).2.PosSemidef) →
      P.real {ω | e ≤ dist (sandwich u) (sandwich (v ω)) ∨
          e ≤ dist (1 : Mat d) (sandwich (v ω)*(sandwich u)⁻¹)} ≤
        P.real {ω | r ≤ dist u (v ω)} := by
  obtain ⟨rOp,hrOp,hAbs⟩ := uniformSandwichMultiplier d B c hc he
  obtain ⟨sOp,hsOp,hRel⟩ := uniformRelativeSandwich d B c hc he
  obtain ⟨r,hr,convertAbs⟩ := entryPairRadius d rOp hrOp
  obtain ⟨s,hs,convertRel⟩ := entryPairRadius d sOp hsOp
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro u hu Ω _ P _ v hPSD
  apply measureReal_mono (μ:=P) _ (measure_ne_top _ _)
  intro ω bad
  by_contra far
  change ¬ min r s ≤ dist u (v ω) at far
  obtain ⟨nearR,nearS⟩ := lt_min_iff.mp (lt_of_not_ge far)
  have absolute := hAbs u hu (v ω) (hPSD ω) (convertAbs _ _ nearR)
  have relative := hRel u hu (v ω) (convertRel _ _ nearS)
  exact bad.elim (fun h => (not_lt_of_ge h) ((entryDist_le_opDist _ _).trans_lt ((le_max_left _ _).trans_lt absolute)))
    (fun h => (not_lt_of_ge h) ((entryDist_le_opDist _ _).trans_lt relative))

section Empirical
open GenericML.BlockSandwich
variable {Ω : Type*}

/-- Empirical Gram, expressed as an average of matrices before applying it to
the reference coefficient. -/
theorem empGram_eq (K : Fin g → Ω → Mat d) (w : Ω) :
    empGram K w = (g:ℝ)⁻¹ • ∑ i, K i w := by
  ext j k
  simp [empGram, Matrix.smul_apply, Matrix.sum_apply, div_eq_inv_mul]

def crossMean (Y : Fin g → Ω → Vec d) (w : Ω) : Vec d := (g:ℝ)⁻¹ • ∑ i, Y i w

def blockCoefficient (K : Fin g → Ω → Mat d) (Y : Fin g → Ω → Vec d) (w : Ω) : Vec d :=
  toEuclideanCLM (𝕜:=ℝ) (empGram K w)⁻¹ (crossMean Y w)

theorem pooledFitIdentity (K : Fin g → Ω → Mat d) (Y : Fin g → Ω → Vec d)
    (b : Vec d) (w : Ω) (reg : (empGram K w).det ≠ 0) :
    Real.sqrt g • (blockCoefficient K Y w - b) =
        toEuclideanCLM (𝕜:=ℝ) (empGram K w)⁻¹
          (GenericML.BlockScore.normalizedSum (fun i z => Y i z - toEuclideanCLM (𝕜:=ℝ) (K i z) b) w) := by
  apply sampleFitIdentity g (empGram K w) (crossMean Y w) b _ reg
  rw [Finset.sum_sub_distrib, smul_sub, empGram_eq]
  congr 1
  simp only [map_smul, map_sum, _root_.smul_apply, _root_.sum_apply]

/-- Every sample meat, including the fitted version, is positive semidefinite. -/
theorem rawMeatPSD (U : Fin g → Ω → Vec d) (w : Ω) : (rawMeat U w).PosSemidef := by
  let X : Matrix (Fin g) (Fin d) ℝ := fun i j => U i w j / Real.sqrt g
  suffices eq : rawMeat U w = X.conjTranspose * X by
    rw [eq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  ext j k
  change (∑ i, U i w j * U i w k)/(g:ℝ) = _
  rw [Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change _ / (g:ℝ) = (U i w j / Real.sqrt g) * (U i w k / Real.sqrt g)
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg g)]

theorem fittedMeatPSD (K : Fin g → Ω → Mat d) (U : Fin g → Ω → Vec d)
    (Δ : Ω → Vec d) (w : Ω) : (fittedMeat K U Δ w).PosSemidef :=
  rawMeatPSD _ w
end Empirical

end
end GenericML.BlockFit
