import GaussianCutoffs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Rank

/-! At a fixed outcome threshold the finite-instrument moments are one
Gaussian cell probability per support point. Full column rank separates
the true parameter from every other point in a neighborhood, even when
the number of cells exceeds the number of parameters. -/

open Filter Set
open scoped Topology
noncomputable section

namespace DRSelection.DiscreteInstruments

/-- The first parameter is the outcome cutoff; the remaining parameters
index the sorting correlation separately at each instrument support point. -/
noncomputable def moments {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (p : Fin (d+1) → ℝ) (i : Fin k) : ℝ :=
  Gaussian.curve (p 0) (v i) (ρ i (Fin.tail p))

/-- Write the derivative of the entire moment map in standard coordinates,
with one row per observed cell. -/
noncomputable def jacobian {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (p : Fin (d+1) → ℝ) : Matrix (Fin k) (Fin (d+1)) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (moments v ρ) p).toLinearMap

/-- A linear lower bound on the derivative dominates its first-order
remainder. Thus the value of the map at the base point has an isolated
preimage there. -/
theorem isolated_fiber_of_injective_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E}
    {A : E →L[ℝ] F} (hd : HasFDerivAt f A a) (hi : Function.Injective A) :
    ∀ᶠ x in 𝓝 a, f x = f a → x = a := by
  obtain ⟨K, hK, hlower⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  have pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hsmall := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound
    (show 0 < (2 * (K : ℝ))⁻¹ by positivity)
  have ht : Tendsto (fun x : E => x-a) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_id.sub (tendsto_const_nhds : Tendsto (fun _ : E => a) (𝓝 a) (𝓝 a)) : Tendsto (fun x : E => x-a) (𝓝 a) (𝓝 (a-a)))
  filter_upwards [ht.eventually hsmall] with x h
  intro e
  have he : a + (x-a) = x := by abel
  simp only [he,e,sub_self,zero_sub,norm_neg] at h
  have ha := hlower.le_mul_dist (x-a) 0
  change dist (x-a) 0 ≤ (K : ℝ) * dist (A (x-a)) (A 0) at ha
  simp only [map_zero,dist_zero_right] at ha
  have hb := mul_le_mul_of_nonneg_left h pos.le
  rw [← mul_assoc, show (K:ℝ) * (2*(K:ℝ))⁻¹ = 1/2 by field_simp; ring] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-a)]))

/-- Lemma A.4 (local identification). If the true parameter produces the
observed cell vector and the moment Jacobian has full column rank there,
some open neighborhood contains exactly one solution of the observed
equations. -/
theorem local_identification {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (p₀ : Fin (d+1) → ℝ) (R : Fin k → ℝ) (truth : moments v ρ p₀ = R)
    (rank : (jacobian v ρ p₀).rank = d+1) :
    ∃ U : Set (Fin (d+1) → ℝ), IsOpen U ∧ p₀ ∈ U ∧
      ∀ p ∈ U, (moments v ρ p = R ↔ p = p₀) := by
  classical
  let A := fderiv ℝ (moments v ρ) p₀
  have rankA : Module.finrank ℝ (LinearMap.range A.toLinearMap) = d+1 := by
    change Module.finrank ℝ (LinearMap.range (LinearMap.toMatrix' A.toLinearMap).mulVecLin) = d+1 at rank
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix'] at rank
    exact rank
  have sum := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  rw [Module.finrank_pi,Fintype.card_fin,rankA] at sum
  have inj : Function.Injective A := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have diff : DifferentiableAt ℝ (moments v ρ) p₀ := by
    by_contra h
    have az : A = 0 := fderiv_zero_of_not_differentiableAt h
    have eq := inj (a₁ := (0 : Fin (d+1) → ℝ)) (a₂ := 1) (by rw [az]; rfl)
    have bad := congrFun eq 0
    norm_num at bad
  obtain ⟨U,hu,hU,mem⟩ := mem_nhds_iff.mp (isolated_fiber_of_injective_derivative diff.hasFDerivAt inj)
  refine ⟨U,hU,mem,fun p hp => ⟨fun eq => hu hp (eq.trans truth.symm), ?_⟩⟩
  rintro rfl
  exact truth

/-- Every solution of the overidentified system is a solution of its
projection. Injectivity of the projected map on the parameter set
therefore yields global identification in the original system. -/
theorem identification_of_projected_injOn {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (P : Set (Fin (d+1) → ℝ))
    (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (hB : InjOn (fun p => B.mulVec (moments v ρ p)) P)
    (p₀ : Fin (d+1) → ℝ) (hp₀ : p₀ ∈ P) (R : Fin k → ℝ) (truth : moments v ρ p₀ = R) :
    ∀ p ∈ P, moments v ρ p = R ↔ p = p₀ := by
  intro p hp
  constructor
  · exact fun h => hB hp hp₀ (congrArg B.mulVec (h.trans truth.symm))
  · rintro rfl
    exact truth

end DRSelection.DiscreteInstruments
