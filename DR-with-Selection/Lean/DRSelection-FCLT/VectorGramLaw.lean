import IntervalGramLaw

/-! Encoding a coordinate and its grid node together places every feature
vector in one countable Gram family. The continuous coordinate paths then
use the same independent normal draws. Thus mixed evaluations inherit the
covariance between different score coordinates as well as between thresholds.
-/

open MeasureTheory ProbabilityTheory Set
open DRSelection.Inference DRSelection.CountableGaussian
open scoped Topology RealInnerProductSpace

noncomputable section
namespace DRSelection.GaussianDyadic

private noncomputable def vectorGramLawLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] vectorGramLawLocalInstance0
private noncomputable def vectorGramLawLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] vectorGramLawLocalInstance1

/-- The coordinatewise squared-increment bounds yield a single tight vector
of continuous centered Gaussian paths. Any finite list of coordinate and
threshold pairs has its full Gram covariance, including repeated pairs. -/
theorem vector_interval_gram_law {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (f : Fin d → ℝ → H) (C : Fin d → ℝ)
    (hr : ∀ c, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f c s-f c t‖^2 ≤ C c*|s-t|) :
    ∃ F : (ℕ → ℝ) → Fin d → C(Interval,ℝ), AEMeasurable F draws ∧
      IsProbabilityMeasure (draws.map F) ∧ IsTightMeasureSet {draws.map F} ∧
      ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
        draws.map (fun w j => F w (c j) (t j)) =
          gridGaussianLaw (featureGram (fun j => f (c j) (t j))).property.sqrt := by
  classical
  let g : ℕ → H := fun i => if h : i.unpair.1 < d then f ⟨_,h⟩ (nodeAt i.unpair.2) else 0
  let code (c : Fin d) (s : ℝ) := Nat.pair c.val (nodeIndex s)
  have decode (c : Fin d) (m j : ℕ) : g (code c (grid m j)) = f c (grid m j) := by
    simp [g,code,node_at_index,c.isLt]
  choose G hG _ _ hGrid using fun c => continuous_coordinate_from_codes g (code c) (f c)
    (decode c) (C c) (hr c)
  let F := fun w c => G c w
  have hF : AEMeasurable F draws := aemeasurable_pi_lambda _ hG
  have hP : IsProbabilityMeasure (draws.map F) := isProbabilityMeasure_map hF
  refine ⟨F,hF,hP,isTightMeasureSet_singleton,?_⟩
  intro k c t
  apply off_grid_coordinate_law draws (fun j => G (c j)) (fun j => hG (c j))
    (fun j u => f (c j) u) (fun j => (feature_uniform_continuous _ _ (hr (c j))).continuous) _ t
  intro m a
  let codeAt (j : Fin k) := code (c j) (grid m (a j))
  let N := Finset.univ.sup codeAt + 1
  have hi (j : Fin k) : codeAt j < N := Nat.lt_succ_of_le
    (Finset.le_sup (s := Finset.univ) (f := codeAt) (Finset.mem_univ j))
  let A := fun (j : Fin k) (l : Fin N) => loading g (codeAt j) l
  have matchGrid : ∀ᵐ w ∂draws, ∀ q : Fin d, ∀ p i (hi : i ≤ 32^p),
      G q w (gridNode p i hi) = path g (code q (grid p i)) w := ae_all_iff.mpr hGrid
  have probLaw : draws.map (fun w (j : Fin k) => G (c j) w (gridNode m (a j) (Nat.le_of_lt_succ (a j).isLt))) =
      gridGaussianLaw A := by
    apply (Measure.map_congr ?_).trans (path_grid_law g codeAt hi)
    filter_upwards [matchGrid] with w hw
    funext j
    exact hw _ _ _ _
  apply probLaw.trans (gaussian_law_of_feature_cov A _ ?_)
  intro j l
  simpa only [A,gridCov,codeAt,decode] using (gram_loading (f := g) (hi j) (hi l))

end DRSelection.GaussianDyadic
