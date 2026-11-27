import ThresholdMesh
import JointThresholdGrid
import ThresholdAlgorithm

/-! The centered bounded marked-threshold process satisfies the process
approximation condition for increasingly fine deterministic grids. -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open DRSelection.Inference
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

theorem joint_uniform_grid_approximation {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i))
    (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (Y : S → ℝ) (hY : Measurable Y) {M : ℝ}
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (Y ⁻¹' Ioo l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (b : (n : ℕ) → O → Fin n → ℝ) (mb : ∀ n i, Measurable (fun d => b n d i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n d i, |b n d i| ≤ B)
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (μ.prod (Q n)).real {p | ∃ t ∈ Set.Icc (0:ℝ) 1,
        δ < |centered (sampleY W Y n p.1) (b n p.1) (w n) t p.2 -
          centered (sampleY W Y n p.1) (b n p.1) (w n) (unitAnchor m t) p.2|} < κ := by
  let C := 1024*B^4/δ^4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N,hN'⟩ := exists_nat_gt (C*M^2/κ)
  have hn : 0 < (N:ℝ) := (div_nonneg (mul_nonneg hC (sq_nonneg _)) hκ.le).trans_lt hN'
  filter_upwards [eventually_ge_atTop N] with m hm
  have hnm : (N:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < m := by exact_mod_cast hn.trans_le hnm
  let l (j : Fin m) := (j.val:ℝ)/m
  let u (j : Fin m) := ((j.val:ℝ)+1)/m
  have hf : C * ∑ j, (P.real (Y ⁻¹' Ioo (l j) (u j)))^2 < κ := by
    apply (mul_le_mul_of_nonneg_left (uniform_mesh_mass_bound P Y strips hm') hC).trans_lt
    rw [←mul_div_assoc,div_lt_iff₀ (hn.trans_le hnm)]
    have hh := (div_lt_iff₀ hκ).mp (hN'.trans_le hnm)
    linarith
  have lim := empirical_mass_bound_limit μ P W mw ind same law Y hY l u hC
  filter_upwards [lim.eventually_lt_const hf] with n hh
  have h := joint_grid_bound μ (Q n) (sampleY W Y n) (b n) (fun i => hY.comp (mw i.val))
    (mb n) (w n) (hw n) (hi n) (hN n) hB (hb n) hδ l u
    (fun t : Set.Icc (0:ℝ) 1 => t.val) (fun t => unitAnchor m t.val)
    (fun t => unitAnchor_cover hm' t.property)
  have sub : {p : O × V n | ∃ t ∈ Set.Icc (0:ℝ) 1, δ < |centered (sampleY W Y n p.1) (b n p.1)
        (w n) t p.2 - centered (sampleY W Y n p.1) (b n p.1) (w n) (unitAnchor m t) p.2|} ⊆
      {p : O × V n | ∃ t : Set.Icc (0:ℝ) 1, δ < |centered (sampleY W Y n p.1) (b n p.1)
        (w n) t.val p.2 - centered (sampleY W Y n p.1) (b n p.1) (w n) (unitAnchor m t.val) p.2|} := by
    rintro p ⟨t,ht,he⟩
    exact ⟨⟨t,ht⟩,he⟩
  exact ((measureReal_mono sub).trans h).trans_lt hh

end DRSelection.ThresholdLimit
