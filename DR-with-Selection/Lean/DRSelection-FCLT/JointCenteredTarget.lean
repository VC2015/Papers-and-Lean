import JointGridLaw
import CenteredCurveTarget
import VectorGramLaw

/-! Each coordinate may follow its own score curve. Centering all the curves
in the same population Hilbert space retains the covariances between
coordinates, including at unequal thresholds. -/

open MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.CountableGaussian DRSelection.Inference
open DRSelection.ScoreLimit
open scoped Topology RealInnerProductSpace

noncomputable section
namespace DRSelection.JointScore
variable {W : Type*} [MeasurableSpace W] {d : ℕ}
variable (P : Measure W) [IsProbabilityMeasure P]

private theorem centeredFeature_cov (f g : W → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner (centeredFeature P f hf) (centeredFeature P g hg) =
      (∫ z, f z*g z ∂P) - (∫ z, f z ∂P)*(∫ z, g z ∂P) := by
  rw [← integral_centered_product P f g hf hg, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hh (v : W → ℝ) (hv : MemLp v 2 P) :
      (centeredFeature P v hv : W → ℝ) =ᵐ[P] fun z => v z - ∫ u, v u ∂P :=
    (hv.sub (memLp_const _)).coeFn_toLp
  filter_upwards [hh f hf,hh g hg] with z h₁ h₂
  change centeredFeature P g hg z * centeredFeature P f hf z = _
  rw [h₁,h₂,mul_comm]

theorem centered_features_law {k : ℕ} (ψ : Fin k → W → ℝ) (hψ : ∀ j, Measurable (ψ j))
    (hLp : ∀ j, MemLp (ψ j) 2 P) :
    gridGaussianLaw (featureGram (fun j => centeredFeature P (ψ j) (hLp j))).property.sqrt =
      (jointGridLaw P ψ hψ hLp : Measure _) := by
  let V := featureGram (fun j => centeredFeature P (ψ j) (hLp j))
  have eq : V.val = GridConsistency.popCov P ψ :=
    funext fun j => funext fun l => centeredFeature_cov P _ _ (hLp j) (hLp l)
  have hV := popCov_psd P ψ hψ hLp
  have heq : V = ⟨_,hV⟩ := Subtype.ext eq
  change gridGaussianLaw V.property.sqrt = _
  rw [heq]
  exact (jointGridLaw_eq P ψ hψ hLp hV).symm

private noncomputable def jointCenteredTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] jointCenteredTargetLocalInstance0
private noncomputable def jointCenteredTargetLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] jointCenteredTargetLocalInstance1

/-- A finite family of square-integrable score curves admits a joint tight
Gaussian law on continuous paths whenever each raw squared increment has a
linear threshold bound. Arbitrary coordinate–time lists, with repetitions,
have the Gaussian law of the corresponding centered observation vector. -/
theorem joint_curve_target (S : Fin d → Interval → W → ℝ)
    (hS : ∀ c t, Measurable (S c t)) (hLp : ∀ c t, MemLp (S c t) 2 P) (C : Fin d → ℝ)
    (inc : ∀ c (s t : Interval), (∫ z, (S c s z-S c t z)^2 ∂P) ≤ C c*|s.val-t.val|) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
        (ν : Measure (Fin d → C(Interval,ℝ))).map (fun u j => u (c j) (t j)) =
          (jointGridLaw P (fun j => S (c j) (t j)) (fun j => hS (c j) (t j))
            (fun j => hLp (c j) (t j)) : Measure _) := by
  let v (c : Fin d) (t : Interval) := centeredFeature P (S c t) (hLp c t)
  let f (c : Fin d) (x : ℝ) := v c (projIcc (0:ℝ) 1 zero_le_one x)
  have agree (c : Fin d) (t : Interval) : f c t.val = v c t := by
    dsimp only [f]
    rw [projIcc_of_mem _ t.property]
  have hr : ∀ c, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f c s - f c t‖^2 ≤ C c*|s-t| := by
    intro c s hs t ht
    let a : Interval := ⟨s,hs⟩
    let b : Interval := ⟨t,ht⟩
    change ‖f c a.val - f c b.val‖^2 ≤ _
    rw [agree,agree]
    exact (centered_feature_increment P _ _ (hLp c a) (hLp c b)).trans (inc c a b)
  obtain ⟨F,hF,hP,hT,hgrid⟩ := vector_interval_gram_law f C hr
  let ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)) := ⟨draws.map F,hP⟩
  refine ⟨ν,hT,?_⟩
  intro k c t
  let ev (u : Fin d → C(Interval,ℝ)) := fun j => u (c j) (t j)
  have hm : Measurable ev := measurable_pi_lambda _ fun j =>
    (continuous_eval_const (F := C(Interval,ℝ)) (t j)).measurable.comp (measurable_pi_apply (c j))
  have map := AEMeasurable.map_map_of_aemeasurable (g := ev) (f := F) hm.aemeasurable hF
  have eq : (fun j => f (c j) (t j).val) = fun j => v (c j) (t j) := funext fun j => agree _ _
  have gram := (hgrid k c t).trans (congrArg (fun x => gridGaussianLaw (featureGram x).property.sqrt) eq)
  exact map.trans (gram.trans (centered_features_law P _ _ _))

/-- The covariance of each finite projection is the full population covariance
matrix of the selected score functions, across both coordinates and times. -/
theorem joint_curve_target_cov (S : Fin d → Interval → W → ℝ)
    (hS : ∀ c t, Measurable (S c t)) (hLp : ∀ c t, MemLp (S c t) 2 P) (C : Fin d → ℝ)
    (inc : ∀ c (s t : Interval), (∫ z, (S c s z-S c t z)^2 ∂P) ≤ C c*|s.val-t.val|) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
        ∃ hV : Matrix.PosSemidef (GridConsistency.popCov P (fun j => S (c j) (t j))),
          (ν : Measure (Fin d → C(Interval,ℝ))).map (fun u j => u (c j) (t j)) =
            gridGaussianLaw hV.sqrt := by
  obtain ⟨ν,hT,hG⟩ := joint_curve_target P S hS hLp C inc
  refine ⟨ν,hT,fun k c t => ?_⟩
  let ψ j := S (c j) (t j)
  have m : ∀ j, Measurable (ψ j) := fun j => hS _ _
  have p : ∀ j, MemLp (ψ j) 2 P := fun j => hLp _ _
  have hV := popCov_psd P ψ m p
  exact ⟨hV,(hG k c t).trans (jointGridLaw_eq P ψ m p hV)⟩

/-- Pack a rectangular table in coordinate-major order. Each coordinate may
use its own threshold grid. A common grid is the special case in which
`times c j` is independent of `c`. -/
theorem joint_curve_target_packed (S : Fin d → Interval → W → ℝ)
    (hS : ∀ c t, Measurable (S c t)) (hLp : ∀ c t, MemLp (S c t) 2 P) (C : Fin d → ℝ)
    (inc : ∀ c (s t : Interval), (∫ z, (S c s z-S c t z)^2 ∂P) ≤ C c*|s.val-t.val|) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      ∀ (m : ℕ) (times : Fin d → Fin m → Interval),
        let ix := (finProdFinEquiv : Fin d × Fin m ≃ Fin (d*m)).symm
        let c := fun q => (ix q).1
        let t := fun q => times (c q) (ix q).2
        (ν : Measure (Fin d → C(Interval,ℝ))).map (fun u q => u (c q) (t q)) =
          (jointGridLaw P (fun q => S (c q) (t q)) (fun q => hS (c q) (t q))
            (fun q => hLp (c q) (t q)) : Measure _) := by
  obtain ⟨ν,hT,hG⟩ := joint_curve_target P S hS hLp C inc
  exact ⟨ν,hT,fun m times => hG (d*m) _ _⟩

end DRSelection.JointScore
