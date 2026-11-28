import ExtremalQR.BoundaryRecovery
import Mathlib.Topology.Semicontinuous

/-! A ball with a common upper bound allows convex interpolation to turn
dense criterion evaluations into the epi lower bound, including at points
where the Fréchet criterion takes the value infinity. -/
open Set Filter Metric
open scoped Topology
namespace ExtremalQR.Extreme

theorem epi_lower_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℕ → E → ℝ) (Q : E → EReal) (lsc : LowerSemicontinuous Q)
    (S : Set E) (dense : Dense S) (conv : ∀ n, ConvexOn ℝ univ (q n))
    (values : ∀ z ∈ S, Tendsto (fun n => (q n z : EReal)) atTop (𝓝 (Q z)))
    (a : E) (r M : ℝ) (hr : 0 < r)
    (upper : ∀ᶠ n in atTop, ∀ v ∈ ball a r, q n v ≤ M)
    (z : E) (u : ℕ → E) (hu : Tendsto u atTop (𝓝 z)) :
    Q z ≤ liminf (fun n => (q n (u n) : EReal)) atTop := by
  by_contra! fail
  obtain ⟨b,hb,bq⟩ := EReal.exists_between_coe_real fail
  obtain ⟨c,bc,cq⟩ := EReal.exists_between_coe_real bq
  have ltbc : b < c := EReal.coe_lt_coe_iff.mp bc
  let p := fun t : ℝ => (1-t) • z + t • a
  have cp : Continuous p := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), (c:EReal) < Q (p t) :=
    (show Tendsto p (𝓝 0) (𝓝 z) by simpa [p] using (cp.continuousAt (x := 0)).tendsto).eventually (lsc z c cq)
  have cost : ∀ᶠ t in 𝓝 (0:ℝ), (1-t)*b+t*M < c :=
    (isOpen_lt ((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)) continuous_const).mem_nhds (by simpa using ltbc)
  obtain ⟨t,ht,pt,ct,one⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (near.and (cost.and (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))))).exists
  change 0 < t at ht
  let anchor := fun (y x : E) => t⁻¹ • (y-(1-t) • x)
  have center : anchor (p t) z = a := by simp [anchor,p,smul_smul,ht.ne']
  have ca : Continuous (fun y => anchor y z) := continuous_const.smul (continuous_id.sub continuous_const)
  let U := (fun y => anchor y z) ⁻¹' ball a r ∩ Q ⁻¹' Ioi (c:EReal)
  have op : IsOpen U := (isOpen_ball.preimage ca).inter (lsc.isOpen_preimage _)
  obtain ⟨y,hS,hy⟩ := dense.exists_mem_open op ⟨p t,by exact ⟨show anchor (p t) z ∈ ball a r by rw [center]; exact mem_ball_self hr,pt⟩⟩
  have inball : ∀ᶠ n in atTop, anchor y (u n) ∈ ball a r :=
    ((tendsto_const_nhds.smul (tendsto_const_nhds.sub (tendsto_const_nhds.smul hu))) :
      Tendsto (fun n => anchor y (u n)) atTop (𝓝 (anchor y z))).eventually (isOpen_ball.mem_nhds hy.1)
  have freq := frequently_lt_of_liminf_lt (u := fun n => (q n (u n) : EReal)) (b := (b:EReal)) (by isBoundedDefault) hb
  obtain ⟨n,low,up,inside,high⟩ := (freq.and_eventually (upper.and (inball.and
    ((values y hS).eventually_const_lt hy.2)))).exists
  have iden : (1-t) • u n + t • anchor y (u n) = y := by simp [anchor,smul_smul,ht.ne']
  have bound := (conv n).2 (mem_univ (u n)) (mem_univ (anchor y (u n)))
    (sub_nonneg.mpr one.le) ht.le (sub_add_cancel 1 t)
  rw [iden] at bound
  change q n y ≤ (1-t)*q n (u n)+t*q n (anchor y (u n)) at bound
  have h := add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp low).le (sub_nonneg.mpr one.le))
    (mul_le_mul_of_nonneg_left (up _ inside) ht.le)
  exact (not_lt_of_ge (EReal.coe_lt_coe_iff.mp high).le) ((bound.trans h).trans_lt ct)

end ExtremalQR.Extreme
