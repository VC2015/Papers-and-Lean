import ExtremalQR.CompactLevels
import ExtremalQR.CoordinateLimits
open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open Classification Inversion Tails TailQuantiles
noncomputable section
variable {U X : Type*} [TopologicalSpace U] [CompactSpace U] [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} {row : X → Fin d → ℝ} {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ}
    {K : X → ℝ} {μ : X} {b : ℝ → Fin d → ℝ}
    (model : Model (designMap row) e F G K μ b) (reference : G μ = F)
    (rank : Function.Injective (designMap row)) (hrow : Continuous row) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (i₀ : Fin d) (intercept : ∀ x, row x i₀ = 1)
    (s l m : U → ℝ) (cs : Continuous s) (cl : Continuous l) (cm : Continuous m)
    (hs : ∀ u, 0 < s u) (hl : ∀ u, 0 < l u) (hm : ∀ u, 0 < m u) (ne : ∀ u, m u ≠ 1)

def DesignRatioLimit (row : X → Fin d → ℝ) (b : ℝ → Fin d → ℝ) (s l m target : U → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u x, dist (target u)
    (designMap row (b (l u*(s u*z))-b (s u*z)) x/designMap row (b (m u*(s u*z))-b (s u*z)) x) < ε

include model reference rank hrow B bound intercept cs cl cm hs hl hm ne in
/-- The classified Gumbel coefficient gives all the compact-uniform
coordinate and design limits in Lemma 9.1(iii)–(vi). -/
theorem lemma_9_1_gumbel (aux : ℝ → ℝ) (pos : ∀ᶠ z in e.filter, 0 < aux z)
    (dom : ∀ t : ℝ, Tendsto (fun z => F (z+aux z*t)/F z) e.filter (𝓝 (Real.exp t))) :
    ∃ c, designMap row c μ = 0 ∧ (∀ x, K x = Real.exp (-(designMap row c x))) ∧
      CoordinateLimits row μ b i₀ s m (fun u => Real.log (m u)) c (Pi.single i₀ 1) ∧
      DesignRatioLimit row b s l m (fun u => Real.log (l u)/Real.log (m u)) := by
  obtain ⟨c,avg,tail,limits⟩ := gumbel_coordinate_limits model rank B bound i₀ intercept s m cs cm hs hm ne reference aux pos dom
  refine ⟨c,avg,tail,limits,?_⟩
  let one : Fin d → ℝ := Pi.single i₀ 1
  have ho x : designMap row one x = 1 := by simp [one,designMap,Pi.single_apply,mul_ite,intercept]
  simpa [DesignRatioLimit,Domain.gumbel] using compact_three_multiplier_ratios model rank B bound one ho s cs hs
    (Domain.gumbel aux pos dom) gumbelSpacingShift hrow reference l m cl cm hl hm ne

include model reference rank hrow B bound intercept cs cl cm hs hl hm ne in
/-- The same classified coefficient c supplies the power-domain slope,
reference-quantile, deviation, and spacing limits of Lemma 9.1. -/
theorem lemma_9_1_power (ξ t : ℝ) (types : (t = 1 ∧ ξ < 0) ∨ (t = -1 ∧ 0 < ξ))
    (sign : ∀ᶠ z in e.filter, 0 < t*z)
    (dom : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    ∃ c, designMap row c μ = 1 ∧ (∀ x, 0 < designMap row c x ∧ K x = (designMap row c x)^(1/ξ)) ∧
      CoordinateLimits row μ b i₀ s m (fun u => (m u)^(-ξ)-1) c c ∧
      TendstoUniformly (fun z u => (designMap row (b (s u*z)) μ)⁻¹ • b (s u*z)) (fun _ => c) (𝓝[>] (0:ℝ)) ∧
      DesignRatioLimit row b s l m (fun u => if ξ < 0 then ((l u)^(-ξ)-1)/((m u)^(-ξ)-1)
        else (1-(l u)^(-ξ))/(1-(m u)^(-ξ))) := by
  obtain ⟨c,avg,tail,limits⟩ := power_coordinate_limits model rank B bound i₀ intercept s m cs cm hs hm ne reference ξ t types sign dom
  refine ⟨c,avg,tail,limits,power_reference_coefficients model rank s cs hs reference ξ t types sign dom c tail,?_⟩
  let one : Fin d → ℝ := Pi.single i₀ 1
  have ho x : designMap row one x = 1 := by simp [one,designMap,Pi.single_apply,mul_ite,intercept]
  have h := compact_three_multiplier_ratios model rank B bound one ho s cs hs
    (Domain.power ξ t types sign dom) (powerSpacingShift t ξ) hrow reference l m cl cm hl hm ne
  have ht : t ≠ 0 := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  intro ε he
  filter_upwards [h ε he] with z hz u x
  have g := hz u x
  simp only [Domain.power,powerShapeRatio _ _ _ _ ht (hl u) (hm u)] at g
  split_ifs
  · exact g
  · rwa [← neg_sub (l u^(-ξ)) 1,← neg_sub (m u^(-ξ)) 1,neg_div_neg_eq]
end
end ExtremalQR.RegressionTails
