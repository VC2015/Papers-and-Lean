import PopulationLikelihoodMatrix
import IdentifiedRootCurve
import CellPopulation
import PointwisePathInverse
import ConditionalOperator

/-! Global score identification on the compact parameter set gives continuity
of the true root. To compare nearby roots, we control the Jacobian on the
surrounding unit box, so the identified set itself need not be convex. -/
open Set MeasureTheory Filter
open DRSelection.JointScore DRSelection.GaussianDyadic DRSelection.Fit DRSelection.FCLT.Brackets
open scoped Topology NNReal
noncomputable section
namespace DRSelection.Model

private theorem continuous_matrix_op {d : ℕ} :
    Continuous (matrixPathMap : (Fin d → Fin d → ℝ) → (Vec d →L[ℝ] Vec d)) := by
  apply LipschitzWith.continuous (K := (d : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simpa only [dist_eq_norm,NNReal.coe_natCast] using JointBootstrap.matrixPathMap_sub_bound A B

/-- The smallest singular value is uniformly separated from zero along the
compact threshold path, expressed here using the inverse in the operator norm. -/
private theorem lower_jacobian {d : ℕ} (H : Fin d → Fin d → C(Interval,ℝ))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0) :
    ∃ κ > 0, ∀ t v, κ*‖v‖ ≤ ‖matrixPathMap (pathMatrix H t) v‖ := by
  let G := fun t => matrixPathMap (pathMatrix (inversePathField H hn) t)
  have cont : Continuous G := continuous_matrix_op.comp (pathMatrix_continuous _)
  obtain ⟨C,hC,bd⟩ := (isCompact_range cont).isBounded.exists_pos_norm_le
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro t v
  apply RootCurve.jacobian_lower_of_left_inverse _ (G t) _ hC (bd _ ⟨t,rfl⟩)
  intro w
  have mul (B : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) : matrixPathMap B x = B.mulVec x :=
    funext fun j => matrixPathMap_apply B x j
  dsimp only [G]
  rw [pathMatrix_inversePathField,mul,mul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn t)),Matrix.one_mulVec]

noncomputable abbrev rootRow {d k : ℕ} {Z : Type*} (A : Fin 3 → Fin k → Fin d → ℝ)
    (a : Fin 3 → Fin k → ℝ) (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) :=
  fun i θ z => likelihoodEntry A a s dirs i (θ,reg z)

theorem gaussian_root_lipschitz {d k : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W) (hD : MeasurableSet D)
    (Y : W → ℝ) (hY : Measurable Y) (M : ℝ) (hM : 0 ≤ M)
    (stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l))
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (cs : IsCompact S) (support : ∀ z, reg z ∈ S)
    (K : Set (Vec d)) (hK : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (θ : Interval → Vec d) (inside : ∀ t, θ t ∈ K)
    (center : ∀ t i, population P D Y (rootRow A a (stage i) [dir i] reg) t (θ t) = 0)
    (unique : ∀ t x, x ∈ K → (∀ i, population P D Y (rootRow A a (stage i) [dir i] reg) t x = 0) → x = θ t)
    (nonsing : ∀ t, Matrix.det (fun i j => population P D Y
      (rootRow A a (stage i) [Pi.single j 1,dir i] reg) t (θ t)) ≠ 0) :
    ∃ C : ℝ≥0, LipschitzWith C θ := by
  classical
  let B := fun i j => rootRow A a (stage i) [Pi.single j 1,dir i] reg
  let c := fun i => rootRow A a (stage i) [dir i] reg
  have hc (i) : CellRegular (c i) := regular_likelihood_entries A a (stage i) [dir i] reg mr S cs support
  have hB (i j) : CellRegular (B i j) := regular_likelihood_entries A a (stage i) _ reg mr S cs support
  let score := fun t x i => population P D Y (c i) t x
  let H := fun t x i j => population P D Y (B i j) t x
  let J := fun t x => matrixPathMap (H t x)
  let U : Set (Vec d) := univ.pi (fun _ => Icc (0:ℝ) 1)
  have ucompact : IsCompact U := isCompact_univ_pi fun _ => isCompact_Icc
  letI : CompactSpace U := isCompact_iff_compactSpace.mp ucompact
  have convex : Convex ℝ U := convex_pi fun _ _ => convex_Icc _ _
  have θbox (t) : InBox (θ t) := box _ (inside t)
  have θU (t) : θ t ∈ U := fun i _ => θbox t i
  have subjoint (l) (hl : CellRegular l) (V : Set (Vec d)) (hv : ∀ x ∈ V, InBox x) :
      Continuous (fun p : Interval × V => population P D Y l p.1 (p.2 : Vec d)) :=
    (population_continuousOn P D hD Y hY M hM stripMass l hl).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨mem_univ _,hv _ p.2.2⟩)
  have scorejoint : Continuous (fun p : Interval × K => score p.1 (p.2 : Vec d)) :=
    continuous_pi fun i => subjoint (c i) (hc i) K box
  have root (t) : score t (θ t) = 0 := funext (center t)
  have con := RootCurve.continuous_of_unique_root hK score scorejoint θ inside root
    (fun t x hx eq => unique t x hx (congrFun eq))
  let hpath : Fin d → Fin d → C(Interval,ℝ) := fun i j =>
    ⟨fun t => H t (θ t) i j, (population_continuousOn P D hD Y hY M hM stripMass (B i j) (hB i j)).comp_continuous
      (continuous_id.prodMk con) (fun t => ⟨mem_univ _,θbox t⟩)⟩
  obtain ⟨κ,hκ,lower⟩ := lower_jacobian hpath nonsing
  have Jjoint : Continuous (fun p : Interval × U => J p.1 (p.2 : Vec d)) :=
    continuous_matrix_op.comp (continuous_pi fun i => continuous_pi fun j =>
      subjoint (B i j) (hB i j) U (fun x hx l => hx l (mem_univ _)))
  obtain ⟨η,hη,jclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Jjoint) (κ/2) (half_pos hκ)
  obtain ⟨r,hr,roots⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous con) η hη
  let bound := fun i => 2*(hc i).B*M
  have pos i : 0 ≤ bound i := mul_nonneg (mul_nonneg (by norm_num) (hc i).hB) hM
  let L := ∑ i, bound i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => pos i)
  apply RootCurve.lipschitz_of_root_segments θ con score J root hκ hL hr lower
  · intro t u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL dist_nonneg)).2
    intro i
    have b := population_threshold P D hD Y hY M stripMass (c i) (hc i) u t (θ t) (θbox _)
    have le : bound i ≤ L := Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)
    rw [dist_comm u t] at b
    exact (show |score u (θ t) i-score t (θ t) i| ≤ bound i*dist t u from b).trans
      (mul_le_mul_of_nonneg_right le dist_nonneg)
  · intro t u close z hz
    have der := population_score_fderiv P A a stage (fun i => [dir i]) reg mr S cs support D hD Y hY u z
    refine ⟨der.hasFDerivWithinAt,?_⟩
    have zU := convex.segment_subset (θU u) (θU t) hz
    have hball : segment ℝ (θ u) (θ t) ⊆ Metric.ball (θ u) η :=
      (convex_ball _ _).segment_subset (Metric.mem_ball_self hη) (Metric.mem_ball.mpr (roots close))
    have hdist : dist ((u,⟨z,zU⟩) : Interval × U) (u,⟨θ u,θU u⟩) < η := by
      simpa only [Prod.dist_eq,dist_self,Subtype.dist_eq,max_eq_right dist_nonneg] using Metric.mem_ball.mp (hball hz)
    exact (jclose hdist).le

end DRSelection.Model
