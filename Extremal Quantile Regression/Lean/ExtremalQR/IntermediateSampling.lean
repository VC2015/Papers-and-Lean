import ExtremalQR.StationaryJointScore
import ExtremalQR.StationaryRegressionRemainder
import ExtremalQR.StationaryDesignLaw
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace ExtremalQR.Curvature
open PointProcess TailQuantiles Classification Inversion
noncomputable section

/-- The stationary clause for intermediate regression, expressed on the
residual and design process. The level sequence enters only the rate in
Lemma 9.6(ii). -/
structure StationaryIntermediate {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (μ : Measure X) (κ : Kernel X ℝ) (Q : ℝ → ℝ) (K : X → ℝ)
    (Z : ℕ → Ω → X × ℝ) (p : ℕ → ℝ) where
  marginal : ∀ i, MeasurePreserving (Z i) P (μ ⊗ₘ κ)
  stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)
  e : Endpoint
  F : ℝ → ℝ
  domain : Domain e F
  reference : Reference e F
  cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v)
  r1 : TendstoUniformly (fun z x => (κ x).real (Iic z)/F z) K e.filter
  C : ℝ
  M : ℝ
  γ : ℝ
  φ : ℝ
  hC : 0 ≤ C
  hM : 0 ≤ M
  gamma_pos : 0 < γ
  gamma_lt : γ < 1
  decay : 2 < φ
  crossing_decay : 1/(1-γ) < φ
  rate : Tendsto (fun n : ℕ => p n^(1-2/γ)/(n:ℝ)) atTop (𝓝 0)
  mix : ∀ i s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+s))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ)
  pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
    P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*((μ ⊗ₘ κ).real {z | z.2 ≤ u})^2

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {μ : Measure X} {κ : Kernel X ℝ} {Q : ℝ → ℝ} {K : X → ℝ} {Z : ℕ → Ω → X × ℝ} {p : ℕ → ℝ}

def StationaryIntermediate.atLevel (S : StationaryIntermediate P μ κ Q K Z p)
    (hp : ∀ᶠ n in atTop, 0 < p n) (l : ℝ) (hl : 0 < l) :
    StationaryIntermediate P μ κ Q K Z (fun n => p n*l) := { S with
  rate := by
    apply (show Tendsto (fun n : ℕ => p n^(1-2/S.γ)/n*l^(1-2/S.γ)) atTop (𝓝 0) by
      simpa using S.rate.mul_const (l^(1-2/S.γ))).congr'
    filter_upwards [hp] with n hn
    rw [Real.mul_rpow hn.le hl.le]; ring }

inductive IntermediateSamplingMode | iid | stationary

/-- An independent triangular row, or the first T observations of the
stationary series. Under the latter clause, n indexes the sample size T. -/
def IntermediateSampling (mode : IntermediateSamplingMode) (P : Measure Ω) (μ : Measure X)
    (κ : Kernel X ℝ) (Q : ℝ → ℝ) (K : X → ℝ)
    (p : ℕ → ℝ) (T : ℕ → ℕ) (Y : ∀ n, Fin (T n) → Ω → X × ℝ) : Prop :=
  match mode with
  | .iid => ∀ n, iIndepFun (Y n) P
  | .stationary => ∃ Z : ℕ → Ω → X × ℝ, (∀ n, T n = n) ∧
      (∀ n i, Y n i = Z i.val) ∧ Nonempty (StationaryIntermediate P μ κ Q K Z p)

theorem IntermediateSampling.atLevel {mode} {T : ℕ → ℕ} {Y : ∀ n, Fin (T n) → Ω → X × ℝ}
    (h : IntermediateSampling mode P μ κ Q K p T Y) (hp : ∀ᶠ n in atTop, 0 < p n)
    (l : ℝ) (hl : 0 < l) : IntermediateSampling mode P μ κ Q K (fun n => p n*l) T Y := by
  cases mode with
  | iid => exact h
  | stationary =>
    obtain ⟨z,sz,row,⟨s⟩⟩ := h
    exact ⟨z,sz,row,⟨s.atLevel hp l hl⟩⟩
end
end ExtremalQR.Curvature
