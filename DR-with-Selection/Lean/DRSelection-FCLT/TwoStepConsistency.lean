import FittedHessianField

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.FCLT.Brackets DRSelection.GaussianDyadic DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d r k : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]
variable (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)

/-- A global population maximum, together with the assumed uniqueness of the
population score zero, excludes additional maximizers on the compact set. -/
theorem maximizer_unique_of_score {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → ℝ) (θ : E) (K : Set E) (hm : ∀ x, Q x ≤ Q θ)
    (hu : ∀ x ∈ K, fderiv ℝ Q x = 0 → x = θ) (x : E) (hx : x ∈ K) (he : Q x = Q θ) : x = θ := by
  apply hu x hx
  have glob : IsMaxOn Q univ x := fun z _ => he ▸ hm z
  exact (glob.isLocalMax univ_mem).fderiv_eq_zero

theorem append_inBox (a : Fin r → ℝ) (b : Fin k → ℝ) (ha : InBox a) (hb : InBox b) :
    InBox (Fin.append a b) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa using ha i
  | right i => simpa using hb i

theorem append_dist (u v : Fin r → ℝ) (x y : Fin k → ℝ) :
    dist (Fin.append u x) (Fin.append v y) ≤ max (dist u v) (dist x y) := by
  apply (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr
  intro i
  induction i using Fin.addCases with
  | left i => simpa using (dist_le_pi_dist u v i).trans (le_max_left (dist u v) (dist x y))
  | right i => simpa using (dist_le_pi_dist x y i).trans (le_max_right (dist u v) (dist x y))

theorem continuous_append {I : Type*} [TopologicalSpace I] {f : I → Fin r → ℝ} {g : I → Fin k → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun i => Fin.append (f i) (g i) := by
  apply continuous_pi
  intro j
  induction j using Fin.addCases with
  | left i => simpa using (continuous_apply i).comp hf
  | right i => simpa using (continuous_apply i).comp hg

include data in
/-- Compact maximization of a three-cell empirical criterion gives uniform
consistency from the iid data and uniqueness of the population maximizers. -/
theorem cell_argmax_consistency (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : CellRegular c)
    (K : Set (Fin d → ℝ)) (hk : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, θ t ∈ K)
    (hmax : ∀ t x, x ∈ K → population P D Y c t x ≤ population P D Y c t (θ t))
    (hu : ∀ t x, x ∈ K → population P D Y c t x = population P D Y c t (θ t) → x = θ t)
    (fit : ℕ × O → Interval → Fin d → ℝ) (hf : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, fit p t ∈ K)
    (opt : ∀ ε > (0:ℝ), ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t,
       empiricalCell X D Y c p t (θ t) - empiricalCell X D Y c p t (fit p t) < ε) :
    TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  apply uniform_consistency_of_maximization atTop (fun _ : ℕ => μ.toOuterMeasure) K hk
    (fun q => population P D Y c q.1 q.2) ?_ θ hθ hmax hu (empiricalCell X D Y c) fit hf ?_ opt
  · exact (population_continuousOn P D data.hD Y data.hY data.M data.hM data.stripMass c hc).mono
      (fun _ h => ⟨h.1,box _ h.2⟩)
  · intro ε he
    filter_upwards [cell_outer_law μ P X data.ind data.same data.law D data.hD Y data.hY
      data.M data.hM data.stripMass c hc ε he] with p hp t x hx
    exact hp x (box x hx) t t.prop

include data in
/-- For the second likelihood the nuisance parameter is estimated on the
same sample. Uniform continuity in that parameter transfers the likelihood
law to the fitted first step before maximizing over the second step. -/
theorem plugin_cell_argmax_consistency
    (c : Fin 3 → (Fin (r+k) → ℝ) → Z → ℝ) (hc : CellRegular c)
    (η : Interval → Fin r → ℝ) (hη : ∀ t, InBox (η t)) (ct : Continuous η)
    (ηhat : ℕ × O → Interval → Fin r → ℝ) (hb : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (ηhat p t))
    (first : TendstoUniformly ηhat η (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (K : Set (Fin k → ℝ)) (hk : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (θ : Interval → Fin k → ℝ) (hθ : ∀ t, θ t ∈ K)
    (hmax : ∀ t x, x ∈ K → population P D Y c t (Fin.append (η t) x) ≤
      population P D Y c t (Fin.append (η t) (θ t)))
    (hu : ∀ t x, x ∈ K → population P D Y c t (Fin.append (η t) x) =
      population P D Y c t (Fin.append (η t) (θ t)) → x = θ t)
    (fit : ℕ × O → Interval → Fin k → ℝ) (hf : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, fit p t ∈ K)
    (opt : ∀ ε > (0:ℝ), ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t,
      empiricalCell X D Y c p t (Fin.append (ηhat p t) (θ t)) -
      empiricalCell X D Y c p t (Fin.append (ηhat p t) (fit p t)) < ε) :
    Continuous θ ∧ TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) ∧
      TendstoUniformly (fun p t => Fin.append (ηhat p t) (fit p t))
        (fun t => Fin.append (η t) (θ t)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  let Q (q : Interval × (Fin k → ℝ)) := population P D Y c q.1 (Fin.append (η q.1) q.2)
  let Qhat (p : ℕ × O) (t : Interval) (x : Fin k → ℝ) := empiricalCell X D Y c p t (Fin.append (ηhat p t) x)
  have hQ : ContinuousOn Q (univ ×ˢ K) :=
    (population_continuousOn P D data.hD Y data.hY data.M data.hM data.stripMass c hc).comp
      (continuous_fst.prodMk (continuous_append (ct.comp continuous_fst) continuous_snd)).continuousOn
      (fun p hp => ⟨mem_univ _,append_inBox _ _ (hη p.1) (box _ hp.2)⟩)
  have conv : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
    apply uniform_consistency_of_maximization atTop (fun _ : ℕ => μ.toOuterMeasure) K hk Q hQ θ hθ hmax hu
      Qhat fit hf ?_ opt
    intro ε he
    have dd : 0 < ε/(2*(hc.L+1)) := div_pos he (by linarith [hc.hL])
    filter_upwards [cell_outer_law μ P X data.ind data.same data.law D data.hD Y data.hY
      data.M data.hM data.stripMass c hc (ε/2) (half_pos he),hb,Metric.tendstoUniformly_iff.mp first _ dd]
      with p ll on close t x hx
    let a := Fin.append (ηhat p t) x
    let b := Fin.append (η t) x
    have ha := append_inBox _ _ (on t) (box _ hx)
    have hparam := population_param P D data.hD Y data.hY c hc t a b ha (append_inBox _ _ (hη _) (box _ hx))
    have d : dist a b ≤ dist (η t) (ηhat p t) := by
      simpa only [a,b,dist_self,max_eq_left dist_nonneg,dist_comm (ηhat p t)] using append_dist (ηhat p t) (η t) x x
    have ds := hparam.trans (mul_le_mul_of_nonneg_left d hc.hL)
    have bound := (lt_div_iff₀ (by linarith [hc.hL] : 0 < 2*(hc.L+1))).mp (close t)
    have split := dist_triangle (Qhat p t x) (population P D Y c t a) (Q (t,x))
    have sample : dist (Qhat p t x) (population P D Y c t a) < ε/2 := ll a ha t t.prop
    change dist (Qhat p t x) (Q (t,x)) < ε
    change dist (population P D Y c t a) (Q (t,x)) ≤ _ at ds
    linarith [dist_nonneg (x := η t) (y := ηhat p t)]
  refine ⟨continuous_unique_maximizer K hk Q hQ θ hθ hmax hu,conv,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp first ε he,Metric.tendstoUniformly_iff.mp conv ε he] with p h1 h2 t
  exact (append_dist _ _ _ _).trans_lt (max_lt (h1 t) (h2 t))

end DRSelection.Fit
