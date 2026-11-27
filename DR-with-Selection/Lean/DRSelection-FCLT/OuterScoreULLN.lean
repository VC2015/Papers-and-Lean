import OuterBracketULLN
import ScoreMeshes

/-! The threshold score LLN in the outer-probability filter. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Function
noncomputable section
namespace DRSelection.FCLT.Brackets

/-- The finite parameter and threshold meshes control the outer probability
of a uniform score error on the compact unit parameter and threshold box. -/
theorem uniform_score_outer_law {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → Ω → W) (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hstrip : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (hmeas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    (hint : ∀ x, Integrable (a x) P ∧ Integrable (b x) P) :
    ∀ ε > (0:ℝ), ∀ᶠ p in DRSelection.StochasticZ.outerFilter atTop (fun _ => μ.toOuterMeasure),
      ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ y ∈ Icc (0:ℝ) 1,
        |BracketULLN.average X (marked (a x) (b x) D Y y) p.1 p.2 -
          ∫ w, marked (a x) (b x) D Y y w ∂P| < ε := by
  classical
  let T := {x : Fin d → ℝ // ∀ i, x i ∈ Icc 0 1} × Icc (0:ℝ) 1
  let F (t : T) := marked (a t.1.val) (b t.1.val) D Y t.2.val
  have mf (t : T) : Measurable (F t) := (hmeas _).1.add
    (Measurable.ite (hD.inter (measurableSet_le hY measurable_const)) (hmeas _).2 measurable_const)
  intro ε hε
  apply Filter.Eventually.mono (BracketULLN.uniform_outer_of_finite_L2_bracketing
    μ P X hindep hiid law F mf ?_ ε hε)
  · intro p hn
    intro x hx y hy
    exact hn (⟨x,hx⟩,⟨y,hy⟩)
  · intro δ hδ
    let C := 32*L^2 + 8*B^2*M
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C/δ^2))
    have hn' : 1 < (n:ℝ) := (le_max_left _ _).trans_lt hn
    have npos : 0 < n := by exact_mod_cast (zero_lt_one.trans hn')
    have nn : 0 < (n:ℝ) := zero_lt_one.trans hn'
    have scale : C/(n:ℝ)^2 ≤ δ^2 := by
      have raw := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_right _ _).trans_lt hn)
      apply (div_le_iff₀ (sq_pos_of_pos nn)).2
      nlinarith only [raw,mul_nonneg (sq_nonneg δ) (mul_nonneg nn.le (sub_nonneg.mpr hn'.le))]
    have mesh_coeff (x z : Fin d → ℝ) (hx : ∀ i, x i ∈ Icc 0 1)
        (hz : ∀ i, z i ∈ Icc 0 1) (near : ∀ i, |x i-z i| ≤ 1/n) (w : W) :
        |a x w-a z w| ≤ L/n ∧ |b x w-b z w| ≤ L/n := by
      simpa only [mul_one_div] using coeff x z hx hz (1/n) (one_div_nonneg.mpr nn.le) near w
    obtain ⟨lower,upper,hm,covers,sz,integr⟩ :=
      finite_score_brackets P d n npos a b D Y hD hY L B M hL hB
        mesh_coeff bound hstrip hM hmeas hint
    let e := Fintype.equivFin (Mesh d n)
    refine ⟨_, fun j => lower (e.symm j), fun j => upper (e.symm j), ?_, ?_, ?_, ?_⟩
    · exact fun j => ⟨(hm _).1,(integr _).1⟩
    · exact fun j => ⟨(hm _).2,(integr _).2.1⟩
    · intro t
      obtain ⟨j,hj⟩ := covers t.1.val t.1.prop t.2.val t.2.prop
      exact ⟨e j,by simpa only [Equiv.symm_apply_apply] using hj⟩
    · exact fun j => ⟨(integr _).2.2,(sz _).trans scale⟩

/-- A finite stack of scalar score LLNs gives the vector LLN used in the
estimating-equation argument, with the maximum norm on score coordinates. -/
theorem uniform_vector_of_coordinates {A T : Type*} {l : Filter A} {k : ℕ}
    (H : A → T → Fin k → ℝ) (h : T → Fin k → ℝ)
    (coordinate : ∀ j ε, 0 < ε → ∀ᶠ p in l, ∀ t, |H p t j - h t j| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ t, dist (H p t) (h t) < ε := by
  intro ε hε
  filter_upwards [Filter.eventually_all.mpr (fun j => coordinate j ε hε)] with p hp t
  apply (dist_pi_lt_iff hε).mpr
  exact fun j => hp j t

end DRSelection.FCLT.Brackets
