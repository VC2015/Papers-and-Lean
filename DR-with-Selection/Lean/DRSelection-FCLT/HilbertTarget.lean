import CountableProcess
import GaussianTargetLaw

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.Inference
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace DRSelection.CountableGaussian

noncomputable def nodeAt (i : ℕ) : ℝ := grid (Nat.unpair i).1 (Nat.unpair i).2
noncomputable def nodeIndex (s : ℝ) : ℕ := open Classical in
  if h : ∃ i, nodeAt i = s then h.choose else 0

theorem node_at_index (m j : ℕ) : nodeAt (nodeIndex (grid m j)) = grid m j := by
  have h : ∃ i, nodeAt i = grid m j := ⟨Nat.pair m j,by simp [nodeAt]⟩
  simp [nodeIndex,dif_pos h,h.choose_spec]

private noncomputable def hilbertTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] hilbertTargetLocalInstance0
private noncomputable def hilbertTargetLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] hilbertTargetLocalInstance1

/-- Reconstruct a score coordinate inside a prescribed countable Gram family.
The common feature sequence and draw law may be reused across coordinates;
only the lookup of threshold nodes changes. -/
theorem continuous_coordinate_from_codes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℕ → H) (code : ℝ → ℕ) (f : ℝ → H)
    (hcode : ∀ m j, g (code (grid m j)) = f (grid m j))
    (C : ℝ) (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f s-f t‖^2 ≤ C * |s-t|) :
    ∃ F : (ℕ → ℝ) → C(Interval,ℝ), AEMeasurable F draws ∧
      IsProbabilityMeasure (draws.map F) ∧ IsTightMeasureSet {draws.map F} ∧
      (∀ᵐ w ∂draws, ∀ m j (hj : j ≤ 32^m), F w (gridNode m j hj) = path g (code (grid m j)) w) := by
  let V := fun (m : ℕ) (j : Fin (32^m)) =>
    (⟨‖f (grid m (j.val+1)) - f (grid m j)‖^2,sq_nonneg _⟩ : ℝ≥0)
  have hN (m : ℕ) (j : Fin (32^m)) : draws.map (DRSelection.GaussianDyadic.increment (fun s => path g (code s)) m j) = gaussianReal 0 (V m j) := by
    simpa only [DRSelection.GaussianDyadic.increment,hcode,V] using
      path_increment g (code (grid m (j.val+1))) (code (grid m j))
  have hrate (m : ℕ) (j : Fin (32^m)) : (V m j : ℝ) ≤ C*(1/32:ℝ)^m := by
    have hh := hr _ (gridNode m (j.val+1) j.isLt).property _ (gridNode m j.val j.isLt.le).property
    apply hh.trans_eq
    congr 1
    change |(↑(j.val+1) : ℝ)/(32:ℝ)^m - (j.val:ℝ)/(32:ℝ)^m| = _
    push_cast
    rw [←sub_div]
    simp only [add_sub_cancel_right,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(32:ℝ)^m),one_div,inv_pow]
    exact abs_of_nonneg (by positivity)
  obtain ⟨F,hF,hP,hT,hm,_⟩ := continuous_grid_law draws (fun s => path g (code s)) C V
    (fun m j _ => measurable_path g _) hN hrate
  exact ⟨F,hF,hP,hT,hm⟩

/-- A Hilbert-valued score curve with squared increments bounded by C|s-t|
induces a tight continuous random path. Every finite selection of mesh points
has its joint Gaussian law with the actual Gram covariance of the scores. -/
theorem continuous_gram_target {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℝ → H) (C : ℝ) (hr : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖f s - f t‖^2 ≤ C * |s-t|) :
    ∃ F : (ℕ → ℝ) → C(Interval,ℝ), AEMeasurable F draws ∧
      IsProbabilityMeasure (draws.map F) ∧ IsTightMeasureSet {draws.map F} ∧
      ∀ (k : ℕ) (a b : Fin k → ℕ) (ab : ∀ j, b j ≤ 32^(a j)),
        ∃ (N : ℕ) (A : Fin k → Fin N → ℝ),
          draws.map (fun w j => F w (gridNode (a j) (b j) (ab j))) = gridGaussianLaw A ∧
          ∀ j l, gridCov A j l = inner (f (grid (a j) (b j))) (f (grid (a l) (b l))) := by
  let g := f ∘ nodeAt
  obtain ⟨F,hF,hP,hT,hgrid⟩ := continuous_coordinate_from_codes g nodeIndex f
    (fun m j => by simp [g,node_at_index]) C hr
  refine ⟨F,hF,hP,hT,?_⟩
  intro k a b ab
  let i := fun j : Fin k => nodeIndex (grid (a j) (b j))
  let N := Finset.univ.sup i + 1
  have hi (j : Fin k) : i j < N := Nat.lt_succ_of_le (Finset.le_sup (s := Finset.univ) (f := i) (Finset.mem_univ j))
  refine ⟨N, fun j (l : Fin N) => loading g (i j) l,?_,?_⟩
  · apply (Measure.map_congr ?_).trans (path_grid_law g i hi)
    filter_upwards [hgrid] with w hw
    funext j
    exact hw _ _ (ab j)
  · intro j l
    simpa only [g,Function.comp_apply,i,node_at_index,gridCov] using
      (gram_loading (f := g) (hi j) (hi l))

end DRSelection.CountableGaussian
