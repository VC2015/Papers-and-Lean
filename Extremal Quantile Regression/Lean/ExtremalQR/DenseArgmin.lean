import ExtremalQR.DenseCriterion

/-! The limiting hinge objective is a supremum of finite convex partial
sums. A single interior ball with bounded criterion gives recovery even at a
boundary minimizer. Together with the dense-test lower bound this proves
the deterministic selection statement used by the probabilistic transfer. -/
open Set Filter Metric
open scoped Topology
namespace ExtremalQR.Extreme

theorem dense_convex_argmin {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (q : ℕ → E → ℝ) (part : ι → E → ℝ) (Q : E → EReal)
    (repr : ∀ z, Q z = ⨆ i, (part i z : EReal))
    (cont : ∀ i, Continuous (part i)) (conv : ∀ i, ConvexOn ℝ univ (part i))
    (sample : ∀ n, ConvexOn ℝ univ (q n)) (S : Set E) (dense : Dense S)
    (values : ∀ z ∈ S, Tendsto (fun n => (q n z : EReal)) atTop (𝓝 (Q z)))
    (a : E) (r M : ℝ) (hr : 0 < r) (bound : ∀ v ∈ ball a r, Q v ≤ M)
    (upper : ∀ᶠ n in atTop, ∀ v ∈ ball a r, q n v ≤ M)
    (c : E) (b : ℝ) (hc : Q c = b) (unique : ∀ z, z ≠ c → Q c < Q z)
    (x : ℕ → E) (minim : ∀ n z, q n (x n) ≤ q n z) : Tendsto x atTop (𝓝 c) := by
  classical
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  have pos (j) : 0 < t j := inv_pos.mpr (by positivity)
  have small (j) : t j ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have zero : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let p := fun j => (1-t j) • c + t j • a
  have pc : Tendsto p atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub zero).smul (tendsto_const_nhds (x := c))).add
      (zero.smul (tendsto_const_nhds (x := a)))
  have pick (j) : ∃ z ∈ S, dist z (p j) < t j ∧ Q z ≤ (((1-t j)*b+t j*M : ℝ) : EReal) := by
    let f := fun z : E => (t j)⁻¹ • (z-(1-t j) • c)
    have cf : Continuous f := continuous_const.smul (continuous_id.sub continuous_const)
    have center : f (p j) = a := by simp [f,p,smul_smul,(pos j).ne']
    obtain ⟨z,hz,inside,near⟩ := dense.exists_mem_open
      ((isOpen_ball.preimage cf).inter (isOpen_ball (x := p j) (ε := t j)))
      ⟨p j,show f (p j) ∈ ball a r by rw [center]; exact mem_ball_self hr,mem_ball_self (pos j)⟩
    refine ⟨z,hz,near,?_⟩
    rw [repr z]
    apply iSup_le
    intro i
    have h₁ : part i c ≤ b := EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (part i c : EReal)) i).trans_eq
      ((repr c).symm.trans hc))
    have h₂ : part i (f z) ≤ M := EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (part i (f z) : EReal)) i).trans
      ((repr _).ge.trans (bound _ inside)))
    have iden : (1-t j) • c + t j • f z = z := by simp [f,smul_smul,(pos j).ne']
    have B := (conv i).2 (mem_univ c) (mem_univ (f z)) (sub_nonneg.mpr (small j)) (pos j).le (sub_add_cancel 1 (t j))
    rw [iden] at B
    exact EReal.coe_le_coe_iff.mpr (B.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (small j)))
      (mul_le_mul_of_nonneg_left h₂ (pos j).le)))
  choose z hz near cap using pick
  have zc : Tendsto z atTop (𝓝 c) := pc.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun j => by simpa [dist_comm] using (near j).le) zero)
  have low (j) : (b:EReal) ≤ Q (z j) := by
    rw [←hc]
    by_cases h : z j = c
    · rw [h]
    · exact (unique _ h).le
  have realQ (j) : ((Q (z j)).toReal : EReal) = Q (z j) := EReal.coe_toReal
    ((cap j).trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le (low j)).ne'
  have heights : Tendsto (fun j => (Q (z j)).toReal) atTop (𝓝 b) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => (1-t j)*b+t j*M) atTop (𝓝 b) by
        simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub zero).mul_const b).add (zero.mul_const M))
    · exact fun j => EReal.coe_le_coe_iff.mp ((low j).trans (realQ j).ge)
    · exact fun j => EReal.coe_le_coe_iff.mp ((realQ j).le.trans (cap j))
  obtain ⟨base,bc,bv⟩ := recovery_of_interior q z _ c b zc heights (fun j =>
    EReal.tendsto_coe.mp ((realQ j).symm ▸ values _ (hz j)))
  have lsc : LowerSemicontinuous Q := by
    rw [funext repr]
    exact lowerSemicontinuous_iSup fun i => (continuous_coe_real_ereal.comp (cont i)).lowerSemicontinuous
  apply argmin_of_epi q Q c x base unique _ bc (hc.symm ▸ bv)
    (fun n => by simpa using (sample n).convex_le (q n (base n))) (fun n => minim n _)
  intro φ hφ u y hy
  exact epi_lower_of_dense (q ∘ φ) Q lsc S dense (fun n => sample _) (fun v hv =>
    (values v hv).comp hφ.tendsto_atTop) a r M hr (hφ.tendsto_atTop.eventually upper) y u hy
end ExtremalQR.Extreme
