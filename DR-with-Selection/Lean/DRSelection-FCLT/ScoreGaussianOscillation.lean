import GaussianOscillation

/-! # Uniform conditional equicontinuity of the Gaussian score process

Fix any data array, with no restrictions on the ties in its outcomes.
The constants below depend on the parameter dimension, coefficient
Lipschitz bound and mark bound. They are independent of the observations
and of their number. The argument constructs its own empirical-rank nets. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
universe u
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

abbrev ScoreIndex (d : ℕ) := {x : Fin d → ℝ // ∀ i, x i ∈ Icc 0 1} × ℝ

noncomputable def scoreVector {d N : ℕ} (a b : (Fin d → ℝ) → Fin N → ℝ)
    (D : Set (Fin N)) (Y : Fin N → ℝ) (t : ScoreIndex d) := marked (a t.1.val) (b t.1.val) D Y t.2

noncomputable def scoreRadius (L B : ℝ) := 1+8*L^2+2*B^2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite-sample probability bound for the supremum of differences of
a score projection over all empirically nearby pairs.
The right-hand side and oscillation tolerance both tend to zero with K. -/
theorem projection_score_oscillation (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (Z : (Fin N → ℝ) → Ω → ℝ) (control : ProjectionControl Q Z)
    (d : ℕ) (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B) (K : ℕ) :
    let f := scoreVector a b D Y
    let R := scoreRadius L B
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
      oscillationRate d R K < |Z (f t) ω-Z (f s) ω|} ≤ oscillationFailure K := by
  classical
  let f := scoreVector a b D Y
  let R := scoreRadius L B
  have pos : 0 < R := by dsimp [R,scoreRadius]; positivity
  have net (k : ℕ) : ∃ g : Level d k → Fin N → ℝ, ∀ t : ScoreIndex d,
      ∃ j, sampleSq (g j-f t) ≤ (R*weight k)^2 := by
    let n : ℕ := 2^k
    have hn : 0 < n := pow_pos (by decide) _
    have lip (x z : Fin d → ℝ) (hx : ∀ i, x i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
        (near : ∀ i, |x i-z i| ≤ 1/n) (i : Fin N) :
        |a x i-a z i| ≤ L/n ∧ |b x i-b z i| ≤ L/n := by
      simpa only [mul_one_div] using coeff x z hx hz (1/n)
        (one_div_nonneg.mpr (Nat.cast_nonneg _)) near i
    obtain ⟨grid,_,cover⟩ := empirical_rank_cover N hN d n hn a b D Y L B hL hB lip bound
    refine ⟨fun j => marked (a (grid j).1) (b (grid j).1) D Y (grid j).2,?_⟩
    intro t
    obtain ⟨j,hj⟩ := cover t.1.val t.1.prop t.2
    refine ⟨j,?_⟩
    rw [sampleSq_symm]
    apply hj.trans
    have C : 0 ≤ 8*L^2+2*B^2 := by positivity
    have large : 8*L^2+2*B^2 ≤ R^2 := by
      dsimp [R,scoreRadius]
      nlinarith only [C,sq_nonneg (8*L^2+2*B^2)]
    calc
      _ = (8*L^2+2*B^2)*(weight k)^2 := by
        simp only [n,Nat.cast_pow,Nat.cast_ofNat,weight,div_pow,one_pow]
        ring
      _ ≤ R^2*(weight k)^2 := mul_le_mul_of_nonneg_right large (sq_nonneg _)
      _ = _ := (mul_pow ..).symm
  choose g π close using net
  exact projection_local_oscillation Q Z control d f g π R pos close K

theorem gaussian_score_oscillation (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hG : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (d : ℕ) (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B) (K : ℕ) :
    let f := scoreVector a b D Y
    let R := scoreRadius L B
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
      oscillationRate d R K < |projection (f t) w ω-projection (f s) w ω|} ≤ oscillationFailure K :=
  projection_score_oscillation Q hN _ (gaussian_projectionControl Q hN w hw hi hG) d a b D Y L B hL hB coeff bound K


/-- At any tolerance and failure probability there is a positive empirical
distance working for every sample size and every observed score array with
these coefficient bounds. -/
theorem uniform_projection_score_modulus
    (d : ℕ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ > (0 : ℝ),
    ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (_ : 0 < N) (Z : (Fin N → ℝ) → Ω → ℝ) (_ : ProjectionControl Q Z)
    (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (_ : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (_ : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B),
    let f := scoreVector a b D Y
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ δ^2 ∧
      ε < |Z (f t) ω-Z (f s) ω|} < α := by
  let R := scoreRadius L B
  have hR : 0 < R := by dsimp [R,scoreRadius]; positivity
  obtain ⟨K,hr,hp⟩ := (((oscillationRate_zero d R).eventually (gt_mem_nhds hε)).and
    (oscillationFailure_zero.eventually (gt_mem_nhds hα))).exists
  refine ⟨R*weight K,mul_pos hR (weight_pos K),?_⟩
  intro Ω mΩ Q hpQ N hN Z control a b D Y coeff bound
  have tail := projection_score_oscillation Q hN Z control d a b D Y L B hL hB coeff bound K
  apply lt_of_le_of_lt (le_trans (measureReal_mono (μ:=Q) ?_) tail) hp
  rintro ω ⟨t,s,near,ex⟩
  exact ⟨t,s,near,lt_trans hr ex⟩

theorem uniform_gaussian_score_modulus (Q : Measure Ω) [IsProbabilityMeasure Q]
    (d : ℕ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ > (0 : ℝ),
    ∀ {N : ℕ} (_ : 0 < N) (w : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (w i))
    (_ : iIndepFun w Q) (_ : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (_ : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (_ : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B),
    let f := scoreVector a b D Y
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ δ^2 ∧
      ε < |projection (f t) w ω-projection (f s) w ω|} < α := by
  obtain ⟨δ,hδ,modulus⟩ := uniform_projection_score_modulus.{_} d L B hL hB hε hα
  refine ⟨δ,hδ,?_⟩
  intro N hN w hw hi hG
  exact modulus Q hN _ (gaussian_projectionControl Q hN w hw hi hG)


end DRSelection.FCLT.Chaining
