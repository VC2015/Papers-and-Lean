import GaussianLikelihood
import FittedCellULLN

/-! In a rectangular neighborhood the original coefficients can be affine
functions of unit-box coordinates. The index array below accommodates that
change of coordinates and lets the selection equation use excluded regressors.
Directional derivatives in the parameter slot yield likelihood, score, Hessian
and cross-Jacobian entries, with a common envelope across the three cells. -/
open Set
open scoped ContDiff
noncomputable section
namespace DRSelection.Model
open DRSelection.Fit

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Row `i` assigns the coefficients of the observed regressor vector in
the outcome, selection and sorting indices, respectively. -/
noncomputable def predictor {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (i : Fin 3) (p : Vec d × Vec k) : ℝ :=
  ∑ j, p.2 j * (a i j + ∑ l, A i j l * p.1 l)

noncomputable def indices {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (p : Vec d × Vec k) : Index := (predictor A a 0 p,predictor A a 1 p,predictor A a 2 p)

theorem smooth_indices {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ) :
    ContDiff ℝ ∞ (indices A a) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (predictor A a i) := by
    apply ContDiff.sum
    intro j _
    apply ((contDiff_apply ℝ ℝ j).comp contDiff_snd).mul
    apply contDiff_const.add
    exact ContDiff.sum fun l _ => contDiff_const.mul ((contDiff_apply ℝ ℝ l).comp contDiff_fst)
  exact (h 0).prodMk ((h 1).prodMk (h 2))

abbrev Stage := Bool
namespace Stage
noncomputable abbrev selection : Stage := false
noncomputable abbrev outcome : Stage := true
end Stage

/-- The first step uses the same selected contribution on both sides of
the wage threshold. The second step assigns zero to an unselected observation. -/
noncomputable def contribution (s : Stage) (i : Fin 3) : Index → ℝ :=
  if s = Stage.selection then (if i = 2 then logProbability .unselected else logProbability .selected)
  else if i = 0 then logProbability .below else if i = 1 then logProbability .above
    else fun _ => 0

theorem smooth_contribution (s : Stage) (i : Fin 3) : ContDiff ℝ ∞ (contribution s i) := by
  unfold contribution
  split_ifs <;> first | exact smooth_logProbability _ | exact contDiff_const

/-- Repeated parameter derivatives hold the regressors fixed. Choosing
coordinate directions from distinct blocks gives a cross-Jacobian entry. -/
noncomputable def parameterEntry {d k : ℕ} (f : Vec d × Vec k → ℝ) : List (Vec d) → Vec d × Vec k → ℝ
  | [], p => f p
  | h::hs, p => fderiv ℝ (fun t => parameterEntry f hs (t,p.2)) p.1 h

theorem smooth_parameterEntry {d k : ℕ} {f : Vec d × Vec k → ℝ} (hf : ContDiff ℝ ∞ f)
    (dirs : List (Vec d)) : ContDiff ℝ ∞ (parameterEntry f dirs) := by
  induction dirs with
  | nil => exact hf
  | cons v vs ih =>
    have H : ContDiff ℝ ∞ (fun wt : (Vec d × Vec k) × Vec d => parameterEntry f vs (wt.2,wt.1.2)) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact H.fderiv_apply contDiff_fst contDiff_const (by simp)

noncomputable def likelihoodEntry {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (i : Fin 3) : Vec d × Vec k → ℝ :=
  parameterEntry ((contribution s i) ∘ (indices A a)) dirs

theorem smooth_likelihoodEntry {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (i : Fin 3) : ContDiff ℝ ∞ (likelihoodEntry A a s dirs i) :=
  smooth_parameterEntry ((smooth_contribution s i).comp (smooth_indices A a)) dirs

/-- On compact coefficient and regressor sets the strictly positive cell
masses have one common positive lower bound. -/
theorem compact_probability_floor {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ)
    (a : Fin 3 → Fin k → ℝ) (K : Set (Vec d)) (S : Set (Vec k))
    (hK : IsCompact K) (hS : IsCompact S) :
    ∃ c > 0, ∀ i θ z, θ ∈ K → z ∈ S → c ≤ probability i (indices A a (θ,z)) := by
  let prob := fun i (p : Vec d × Vec k) => probability i (indices A a p)
  have hs (i : Cell) : Continuous (prob i) :=
    ((smooth_probability i).comp (smooth_indices A a)).continuous
  let m := fun p => min (min (prob .selected p) (prob .unselected p))
    (min (prob .below p) (prob .above p))
  have hm : Continuous m := ((hs _).min (hs _)).min ((hs _).min (hs _))
  by_cases ne : (K ×ˢ S).Nonempty
  · obtain ⟨p,hp,hl⟩ := (hK.prod hS).exists_isMinOn ne hm.continuousOn
    refine ⟨m p,lt_min (lt_min (probability_pos _ _) (probability_pos _ _))
      (lt_min (probability_pos _ _) (probability_pos _ _)),?_⟩
    intro i θ z hθ hz
    apply (show m p ≤ m (θ,z) from hl ⟨hθ,hz⟩).trans
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact ⟨1,zero_lt_one,fun _ θ z h₁ h₂ => (ne ⟨(θ,z),h₁,h₂⟩).elim⟩

/-- All three observation-specific branches satisfy the coefficient hypotheses
used by the uniform law for the fitted sample Hessian. -/
noncomputable def regular_likelihood_entries {d k : ℕ} {Z : Type*} [MeasurableSpace Z]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (z : Z → Vec k) (hm : Measurable z)
    (S : Set (Vec k)) (hS : IsCompact S) (support : ∀ w, z w ∈ S) :
    CellRegular (fun i θ w => likelihoodEntry A a s dirs i (θ,z w)) := by
  classical
  apply Classical.choice
  let E := likelihoodEntry A a s dirs
  let K : Set (Vec d) := univ.pi (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ K := convex_pi fun _ _ => convex_Icc _ _
  have box {θ : Vec d} (hθ : InBox θ) : θ ∈ K := fun i _ => hθ i
  have he (i : Fin 3) : ContDiff ℝ ∞ (E i) := smooth_likelihoodEntry A a s dirs i
  have hder (i : Fin 3) : Continuous (fun p : Vec d × Vec k =>
      fderiv ℝ (fun t => E i (t,p.2)) p.1) := by
    have H : ContDiff ℝ ∞ (fun wt : (Vec d × Vec k) × Vec d => E i (wt.2,wt.1.2)) :=
      (he i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (H.fderiv contDiff_fst (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuous
  have hb : Continuous (fun p : Fin 3 × Vec d × Vec k => |E p.1 p.2|) :=
    continuous_prod_of_discrete_left.2 fun i => (he i).continuous.abs
  have hd : Continuous (fun p : Fin 3 × Vec d × Vec k =>
      ‖fderiv ℝ (fun t => E p.1 (t,p.2.2)) p.2.1‖) :=
    continuous_prod_of_discrete_left.2 fun i => (hder i).norm
  have dif (i : Fin 3) (v : Vec k) : Differentiable ℝ (fun t => E i (t,v)) :=
    ((he i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have compact : IsCompact ((univ : Set (Fin 3)) ×ˢ (K ×ˢ S)) := isCompact_univ.prod (hK.prod hS)
  obtain ⟨b,hbnd⟩ := compact.bddAbove_image hb.continuousOn
  obtain ⟨l,hlip⟩ := compact.bddAbove_image hd.continuousOn
  constructor
  refine ⟨max b 0,max l 0,le_max_right _ _,le_max_right _ _,?_,?_,?_⟩
  · intro i θ _
    exact ((he i).continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp hm
  · intro i θ hθ w
    exact (hbnd ⟨(i,θ,z w),⟨mem_univ _,box hθ,support w⟩,rfl⟩).trans (le_max_left _ _)
  · intro i θ φ hθ hφ w
    apply DRSelection.ScoreIncrements.coefficient_lipschitz hconv
      (fun t _ => dif i (z w) t) _ (box hθ) (box hφ)
    intro t ht
    exact (hlip ⟨(i,t,z w),⟨mem_univ _,ht,support w⟩,rfl⟩).trans (le_max_left _ _)

end DRSelection.Model
