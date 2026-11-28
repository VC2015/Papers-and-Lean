import ExtremalQR.ExtremeHingeLimit

/-! For a Fréchet tail the minimizing coefficient can lie on the boundary.
Lowering the intercept by (t) moves every fitted value below the boundary.
The hinges decrease, and the linear term increases by exactly (kt). -/
open Filter Set
open scoped Topology
namespace ExtremalQR.Extreme

/-- The uncentered criterion at the shifted coefficient increases by at most
the change in its linear term. The bound covers an infinite sum of hinges. -/
theorem lower_intercept_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : E →ₗ[ℝ] ℝ) (X : ℕ → E →ₗ[ℝ] ℝ) (J : ℕ → ℝ) (k : ℝ) (e c : E)
    (he : m e = 1) (hx : ∀ i, X i e = 1) {t b : ℝ} (ht : 0 ≤ t)
    (hc : Tightness.criterion m (fun i => X i) J k c ≤ b) :
    Tightness.criterion m (fun i => X i) J k (c - t • e) ≤ ((b+k*t : ℝ) : EReal) := by
  apply iSup_le
  intro s
  apply EReal.coe_le_coe_iff.mpr
  have old := EReal.coe_le_coe_iff.mp ((le_iSup (fun s =>
    (Tightness.partialCriterion m (fun i => X i) J k s c : EReal)) s).trans hc)
  have comp : ∑ i ∈ s, max (X i (c - t • e) - J i) 0 ≤ ∑ i ∈ s, max (X i c - J i) 0 := by
    apply Finset.sum_le_sum
    intro i _
    simp only [map_sub, map_smul, hx, smul_eq_mul, mul_one]
    exact max_le_max (by linarith) le_rfl
  simp only [Tightness.partialCriterion, map_sub, map_smul, he, hx, smul_eq_mul, mul_one] at old comp ⊢
  linarith

/-- At any finite minimizer in the closed type 2 design domain, convergence
of the sample criterion at strictly interior coefficients yields a recovery
sequence, including when infinitely many limit hinges are present. -/
theorem type2_recovery {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : E →ₗ[ℝ] ℝ) (X : D → E →ₗ[ℝ] ℝ) (marks : ℕ → D) (J : ℕ → ℝ)
    (k : ℝ) (e c : E) (q : ℕ → E → ℝ) (b : ℝ)
    (he : m e = 1) (hx : ∀ d, X d e = 1) (closed : ∀ d, X d c ≤ 0)
    (hc : Tightness.criterion m (fun i => X (marks i)) J k c = b)
    (minimizes : ∀ z, (b : EReal) ≤ Tightness.criterion m (fun i => X (marks i)) J k z)
    (interior : ∀ z, (∃ a < (0:ℝ), ∀ d, X d z ≤ a) →
      Tendsto (fun n => (q n z : EReal)) atTop
        (𝓝 (Tightness.criterion m (fun i => X (marks i)) J k z))) :
    ∃ base : ℕ → E, Tendsto base atTop (𝓝 c) ∧
      Tendsto (fun n => (q n (base n) : EReal)) atTop (𝓝 (b : EReal)) := by
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  let a := fun j => c - t j • e
  let Q := Tightness.criterion m (fun i => X (marks i)) J k
  have ht (j) : 0 < t j := inv_pos.mpr (by positivity)
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have pos : Tendsto a atTop (𝓝 c) := by
    simpa [a] using (tendsto_const_nhds (x := c)).sub (ht0.smul (tendsto_const_nhds (x := e)))
  have upper (j) : Q (a j) ≤ ((b + k*t j : ℝ) : EReal) :=
    lower_intercept_bound m (fun i => X (marks i)) J k e c he (fun i => hx _) (ht j).le hc.le
  have repr (j) : ((Q (a j)).toReal : EReal) = Q (a j) :=
    EReal.coe_toReal ((upper j).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (minimizes (a j))).ne'
  apply recovery_of_interior q a (fun j => (Q (a j)).toReal) c b pos
  · have topLimit : Tendsto (fun j => b + k*t j) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add (ht0.const_mul k)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds topLimit
    · intro j
      exact EReal.coe_le_coe_iff.mp ((minimizes (a j)).trans (repr j).ge)
    · intro j
      exact EReal.coe_le_coe_iff.mp ((repr j).le.trans (upper j))
  · intro j
    apply EReal.tendsto_coe.mp
    rw [repr]
    apply interior
    refine ⟨-t j, neg_lt_zero.mpr (ht j), fun d => ?_⟩
    simp only [a, map_sub, map_smul, hx, smul_eq_mul, mul_one]
    linarith [closed d]

end ExtremalQR.Extreme
