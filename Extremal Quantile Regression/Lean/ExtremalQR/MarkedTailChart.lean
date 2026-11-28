import ExtremalQR.TailQuantiles
import ExtremalQR.PointProcess

/-! Integrating the uniform conditional CDF comparison in R1 against the
design law gives the marked marginal intensity. The envelope follows
from the same uniform comparison and boundedness of K. -/
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
open TailQuantiles
noncomputable section

/-- At the reference quantile chart's threshold indexed by s, the limiting
mass in any fixed measurable mark cell is exp(s) times the integral of K
over that cell. The identity for the rectangle probability is the defining
property of the conditional CDF of the response given the mark. -/
theorem marked_chart_intensity {D : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {F : ℝ → ℝ} (C : TailChart ℕ atTop F)
    (level : ∀ᶠ n : ℕ in atTop, C.p n = (n:ℝ)⁻¹)
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H) (s : ℝ)
    (r1 : TendstoUniformly (fun n x => G x (C.center n + C.scale n*C.shape s) /
      F (C.center n + C.scale n*C.shape s)) K atTop)
    (B : Set D) (mB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (C.center n+C.scale n*C.shape s) ×ˢ B))
      atTop (𝓝 (Real.exp s * ∫ x in B, K x ∂μ)) := by
  let t := fun n => C.center n+C.scale n*C.shape s
  let R := fun n x => G x (t n)/F (t n)
  have rlim : Tendsto (fun n => ∫ x in B, R n x ∂μ) atTop (𝓝 (∫ x in B, K x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1+H)
      (.of_forall fun n => ((mG (t n)).div_const _).aestronglyMeasurable) _ (integrable_const _)
      (.of_forall fun x => r1.tendsto_at x)
    filter_upwards [Metric.tendstoUniformly_iff.mp r1 1 zero_lt_one] with n hn
    apply Filter.Eventually.of_forall
    intro x
    have h := hn x
    rw [dist_comm] at h
    change dist (R n x) (K x) < 1 at h
    change |R n x| ≤ 1+H
    rw [Real.dist_eq] at h
    calc
      _ = |R n x - K x + K x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h.le (bounded x))
  have ref : Tendsto (fun n : ℕ => (n:ℝ)*F (t n)) atTop (𝓝 (Real.exp s)) := by
    simpa [t] using C.poissonIntensity (fun n : ℕ => (n:ℝ)) level C.selfRatio s
  apply (ref.mul rlim).congr'
  filter_upwards [ref.eventually_const_lt (Real.exp_pos s)] with n hn
  have ne : F (t n) ≠ 0 := by intro h; simp [h] at hn
  rw [conditional _ _ mB]
  change (n:ℝ)*F (t n)*(∫ x in B, R n x ∂μ) = (n:ℝ)*(∫ x in B, G x (t n) ∂μ)
  rw [mul_assoc,← integral_const_mul]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by dsimp [R]; field_simp)

open Classification Inversion

/-- For all three domains, a half-open rectangle in the normalized response
coordinate has intensity equal to the difference of the endpoint masses.
The proof allows atoms in the finite-sample response or mark law. -/
theorem domain_marked_rectangle {D : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (a b : ℝ) (hab : a ≤ b) (B : Set D) (mB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (n:ℝ)*ν.real {y | (y.1-A.center (q n))/A.scale (q n) ∈
      Ioc (A.shape a) (A.shape b) ∧ y.2 ∈ B})
      atTop (𝓝 ((Real.exp b-Real.exp a) * ∫ x in B, K x ∂μ)) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  let C := A.atQuantile r hp hq
  let t := fun n s => A.center (q n)+A.scale (q n)*A.shape s
  have rate (s : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (t n s) ×ˢ B))
      atTop (𝓝 (Real.exp s * ∫ x in B, K x ∂μ)) := by
    have ht := ((r.test (Real.exp_pos s) (A.test s)).comp (quantileToEndpoint r hp hq))
    exact marked_chart_intensity ν μ G mG conditional C (.of_forall fun _ => rfl) K H bounded s
      (Metric.tendstoUniformly_iff.mpr fun ε hε => ht.eventually (Metric.tendstoUniformly_iff.mp r1 ε hε)) B mB
  rw [sub_mul]
  apply ((rate b).sub (rate a)).congr'
  filter_upwards [C.scale_pos] with n hn
  change 0 < A.scale (q n) at hn
  have order : t n a ≤ t n b := add_le_add_left (mul_le_mul_of_nonneg_left (A.mono.monotone hab) hn.le) _
  have sub : Iic (t n a) ×ˢ B ⊆ Iic (t n b) ×ˢ B :=
    fun y hy => ⟨hy.1.trans order,hy.2⟩
  have eq : {y : ℝ × D | (y.1-A.center (q n))/A.scale (q n) ∈ Ioc (A.shape a) (A.shape b) ∧ y.2 ∈ B}
      = (Iic (t n b) ×ˢ B) \ (Iic (t n a) ×ˢ B) := by
    ext y
    simp only [mem_setOf_eq,mem_Ioc,lt_div_iff₀ hn,div_le_iff₀ hn,mem_diff,mem_prod,mem_Iic,t]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      refine ⟨⟨by linarith [mul_comm (A.shape b) (A.scale (q n))],h₃⟩,?_⟩
      rintro ⟨h₄,_⟩
      linarith [mul_comm (A.shape a) (A.scale (q n))]
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      have h₄ := lt_of_not_ge (fun h => h₃ ⟨h,h₂⟩)
      exact ⟨⟨by linarith [mul_comm (A.shape a) (A.scale (q n))],
        by linarith [mul_comm (A.shape b) (A.scale (q n))]⟩,h₂⟩
  rw [eq,measureReal_diff sub (measurableSet_Iic.prod mB) (measure_ne_top ν _),mul_sub]

/-- Specialize the rectangle intensity to the actual Fréchet normalization.
At the cutoff δ q_n the limiting multiplier is δ^(-1/ξ). -/
theorem frechet_marked_intensity {D : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {F : ℝ → ℝ} (r : Reference .negInf F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (ξ : ℝ) (hξ : 0 < ξ) (domain : ∀ v : ℝ, 0 < v →
      Tendsto (fun z => F (v*z)/F z) atBot (𝓝 (v ^ (-1/ξ))))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K atBot)
    (δ : ℝ) (hd : 0 < δ) (B : Set D) (mB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (δ*q n) ×ˢ B))
      atTop (𝓝 (δ ^ (-1/ξ) * ∫ x in B, K x ∂μ)) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ) < (n:ℝ) by exact_mod_cast hn))⟩
  let E := Domain.power (F := F) (e := .negInf) ξ (-1) (Or.inr ⟨rfl,hξ⟩)
    (show ∀ᶠ z : ℝ in atBot, 0 < -1*z by simpa using eventually_lt_atBot (0:ℝ)) domain
  let C := E.atQuantile r hp hq
  let s := Real.log δ * (-1/ξ)
  have es : Real.exp s = δ ^ (-1/ξ) := (Real.rpow_def_of_pos hd _).symm
  have eq (n) : C.center n+C.scale n*C.shape s = δ*q n := by
    change 0+(-1*q n)*(-1*Real.exp (-ξ*s)) = _
    have h : -ξ*s = Real.log δ := by dsimp [s]; field_simp
    rw [h,Real.exp_log hd]
    ring
  have qt : Tendsto q atTop atBot := quantileToEndpoint r hp hq
  have lim : Tendsto (fun n => δ*q n) atTop atBot := (tendsto_const_mul_atBot_of_pos hd).mpr qt
  have rat : TendstoUniformly (fun n x => G x (C.center n+C.scale n*C.shape s) /
      F (C.center n+C.scale n*C.shape s)) K atTop := by
    simp_rw [eq]
    exact Metric.tendstoUniformly_iff.mpr (fun e he => lim.eventually (Metric.tendstoUniformly_iff.mp r1 e he))
  simpa only [eq,es] using marked_chart_intensity ν μ G mG conditional C (.of_forall fun _ => rfl)
    K H bounded s rat B mB

end
end ExtremalQR.PointProcess
