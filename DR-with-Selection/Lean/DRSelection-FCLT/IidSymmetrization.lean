import SignSymmetrization
import Mathlib.Probability.IdentDistrib
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Inference
open scoped ENNReal
noncomputable section
namespace DRSelection.Empirical
variable {W T : Type*} [MeasurableSpace W] [Countable T] {n : ℕ}

theorem iid_coordinate_law (P : Measure W) [IsProbabilityMeasure P] (i : Fin n) :
    (Measure.pi (fun _ : Fin n => P)).map (fun x => x i) = P := by
  classical
  ext s hs
  rw [Measure.map_apply (show Measurable (fun x : Fin n → W => x i) from measurable_pi_apply i) hs]
  change Measure.pi (fun _ : Fin n => P) ((Function.eval i : (Fin n → W) → W) ⁻¹' s) = _
  rw [← univ_pi_update_univ (α := fun _ : Fin n => W) i s, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

theorem iid_coordinate_independent (P : Measure W) [IsProbabilityMeasure P] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : Fin n → W) => x i) (Measure.pi (fun _ : Fin n => P)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
  simp only [iid_coordinate_law]
  exact Measure.map_id

noncomputable instance signLaw_probability : IsProbabilityMeasure signLaw := by
  constructor
  simp [signLaw]
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

theorem signLaw_ae_sign : ∀ᵐ x ∂signLaw, x = 1 ∨ x = -1 := by
  rw [ae_iff]
  simp [signLaw,Measure.add_apply,Measure.dirac_apply_of_mem,Set.indicator_of_not_mem]

/-- The symmetrization bound for the centered, normalized iid empirical process,
under the per-mark population variance condition. The right side integrates the
uncentered signed process against independent standard signs and actual iid data. -/
theorem iid_symmetrization (P : Measure W) [IsProbabilityMeasure P]
    (f : T → W → ℝ) (hf : ∀ t, Measurable (f t)) (hLp : ∀ t, MemLp (f t) 2 P)
    {ε : ℝ} (hε : 0 < ε) (hvar : ∀ t, variance (f t) P ≤ ε^2/8) (hn : 0 < n) :
    let M := Measure.pi (fun _ : Fin n => P)
    let R := Measure.pi (fun _ : Fin n => signLaw)
    let c := (Real.sqrt (n:ℝ))⁻¹
    M.real {x | ∃ t, ε ≤ |signedSum c 1 (f t) x - c * n * (∫ y, f t y ∂P)|} ≤
      4 * (R.prod M).real {z | ∃ t, ε/4 < |signedSum c z.1 (f t) z.2|} := by
  let M := Measure.pi (fun _ : Fin n => P)
  let R := Measure.pi (fun _ : Fin n => signLaw)
  let c := (Real.sqrt (n:ℝ))⁻¹
  let a := fun t => c * n * (∫ y, f t y ∂P)
  let Y := fun t (i : Fin n) (x : Fin n → W) => f t (x i)
  have lp t i : MemLp (Y t i) 2 M := by
    have h := hLp t
    rw [← iid_coordinate_law P i] at h
    exact h.comp_of_map (measurable_pi_apply _).aemeasurable
  have law t i : IdentDistrib (Y t i) (f t) M P := by
    refine ⟨((hf t).comp (measurable_pi_apply _)).aemeasurable,(hf t).aemeasurable,?_⟩
    change M.map (f t ∘ Function.eval i) = P.map (f t)
    rw [← Measure.map_map (hf t) (measurable_pi_apply i), iid_coordinate_law]
  have sm t : signedSum c 1 (f t) = fun x => c * (∑ i : Fin n, Y t i) x := by
    funext x
    simp [signedSum,Y,Finset.sum_apply]
  have lsum t : MemLp (∑ i : Fin n, Y t i) 2 M :=
    memLp_finset_sum' _ (fun i _ => lp t i)
  have lraw t : MemLp (signedSum c 1 (f t)) 2 M := sm t ▸ (lsum t).const_mul c
  have mraw t : ∫ x, signedSum c 1 (f t) x ∂M = a t := by
    rw [sm,integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (lp t i).integrable one_le_two)]
    simp [fun i => (law t i).integral_eq, a, mul_assoc]
  have mean t : (∫ x, signedSum c 1 (f t) x - a t ∂M) = 0 := by
    rw [integral_sub ((lraw t).integrable one_le_two) (integrable_const _), mraw]
    simp
  have hsign : ∀ᵐ η ∂R, ∀ i : Fin n, η i = 1 ∨ η i = -1 :=
    ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => signLaw) (i := i)).eventually signLaw_ae_sign)
  apply ghost_to_random_signs P R (fun i η => η i) (fun i => measurable_pi_apply i) hsign
    f hf c a hε (fun t => (lraw t).sub (memLp_const _)) mean
  intro t
  rw [variance_of_integral_eq_zero ((lraw t).aestronglyMeasurable.aemeasurable.sub_const _) (mean t),
    ← mraw, ← variance_eq_integral (lraw t).aestronglyMeasurable.aemeasurable, sm, variance_mul]
  have hind := (iid_coordinate_independent P n).comp (fun _ => f t) (fun _ => hf t)
  rw [IndepFun.variance_sum (X := Y t) (s := Finset.univ) (fun i _ => lp t i)
    (fun i _ j _ hij => hind.indepFun hij)]
  have vind (i : Fin n) : variance (Y t i) M = variance (f t) P := (law t i).variance_eq
  simp only [vind,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp [c]
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, inv_mul_cancel₀ hn0,one_mul]
  exact hvar t

end DRSelection.Empirical
