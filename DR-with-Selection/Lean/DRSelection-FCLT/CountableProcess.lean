import CountableGram
import CountableNormal
open MeasureTheory ProbabilityTheory Finset
open DRSelection.Inference
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DRSelection.CountableGaussian
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def path (f : ℕ → H) (m : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range (m+1), loading f m i * w i

theorem measurable_path (f : ℕ → H) (m : ℕ) : Measurable (path f m) := by
  unfold path
  fun_prop

theorem path_as_sum (f : ℕ → H) {m N : ℕ} (hm : m < N) (w : ℕ → ℝ) :
    path f m w = ∑ i : Fin N, loading f m i * w i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => loading f m i*w i)]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have hm : m < i := by simpa using hi
  simp [loading_above f hm]

theorem path_grid_law (f : ℕ → H) {k N : ℕ} (a : Fin k → ℕ) (ha : ∀ j, a j < N) :
    draws.map (fun w j => path f (a j) w) =
      gridGaussianLaw (fun j (i : Fin N) => loading f (a j) i) := by
  let W := fun (w : ℕ → ℝ) (i : Fin N) => w i
  have hW : Measurable W := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hi := independent_coordinates.precomp (Fin.val_injective (n := N))
  have hprod := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin N =>
    (measurable_pi_apply (X := fun _ : ℕ => ℝ) i.val).aemeasurable)).mp hi
  simp_rw [normal_coordinate] at hprod
  let A := fun j (i : Fin N) => loading f (a j) i
  have rep : (fun w j => path f (a j) w) = gridTransform A ∘ W :=
    funext fun w => funext fun j => path_as_sum f (ha j) w
  rw [rep,← Measure.map_map (gridTransform_measurable A) hW,gridGaussianLaw]
  exact congrArg (Measure.map (gridTransform A)) hprod

/-- Differences between any two grid coordinates are centered Gaussian with
variance equal to the squared Hilbert distance of their score functions. -/
theorem path_increment (f : ℕ → H) (m l : ℕ) :
    draws.map (fun w => path f m w - path f l w) =
      gaussianReal 0 (⟨‖f m - f l‖^2,sq_nonneg _⟩ : ℝ≥0) := by
  let N := max m l + 1
  have hm : m < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hl : l < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  let b := fun i : Fin N => loading f m i - loading f l i
  have rep : (fun w => path f m w - path f l w) = (fun w => ∑ i : Fin N, b i*w i) := by
    funext w
    rw [path_as_sum f hm,path_as_sum f hl,←sum_sub_distrib]
    simp [b,sub_mul]
  rw [rep,gaussian_projection draws (fun (i : Fin N) w => w i) (fun i => measurable_pi_apply i.val)
    (independent_coordinates.precomp Fin.val_injective) (fun i => normal_coordinate i.val) b]
  congr 1
  apply Subtype.ext
  change (∑ i : Fin N, (loading f m i - loading f l i)^2) = ‖f m - f l‖^2
  simp_rw [show ∀ a b : ℝ, (a-b)^2 = a*a - a*b - b*a + b*b by intros; ring]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,gram_loading hm hm,
    gram_loading hm hl,gram_loading hl hm,gram_loading hl hl,←real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right]
  ring

end DRSelection.CountableGaussian
