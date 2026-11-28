import ExtremalQR.LemmaNineThree
import ExtremalQR.RegressionUnionVoid
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal symmDiff
namespace ExtremalQR.PointProcess
noncomputable section
/-- The same block lengths witness the Meyer conditions and the triangular-row
interpolation hypothesis of the corrected Lemma 9.4. -/
def MeyerWithInterpolation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → ℕ → Set Ω) : Prop :=
  ∃ (p q : ℕ → ℕ) (α : ℕ → ℝ) (r : ℝ),
    (∀ n, 0 < p n) ∧
    Tendsto (fun n => (q n:ℝ)/p n) atTop (𝓝 0) ∧
    Tendsto (fun n => (p (n+1):ℝ)/p n) atTop (𝓝 1) ∧
    (∀ n, 0 ≤ α n) ∧ 1 ≤ r ∧
    Tendsto (fun n : ℕ => (n:ℝ)^r * α n) atTop (𝓝 0) ∧
    let t := fun n => n*(p n+q n)
    (∀ n k U, MeasurableSet[hitField (A (t n)) (Iic k)] U →
      ∀ V, MeasurableSet[hitField (A (t n)) (Ici (k+q n))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α n) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1):ℕ):ℝ)*P.real (A (t n) 0 ∩ A (t n) (l+1))) atTop (𝓝 0) ∧
    Tendsto (fun T => ∑ i ∈ Finset.range (t (precedingBlockIndex t T)),
      P.real (A T i ∆ A (t (precedingBlockIndex t T)) i)) atTop (𝓝 0)

def eventIndicator {Ω : Type*} (a : Set Ω) : Ω → ℕ := a.indicator (fun _ => 1)

theorem measurable_eventIndicator {Ω : Type*} [MeasurableSpace Ω] {a : Set Ω}
    (ma : MeasurableSet a) : Measurable (eventIndicator a) := measurable_const.indicator ma

theorem indicator_one_preimage {Ω : Type*} (a : Set Ω) : eventIndicator a ⁻¹' {1} = a := by
  classical
  ext w; by_cases h : w ∈ a <;> simp [eventIndicator,h]

/-- The assumed stationarity is rowwise stationarity of the hit
indicators for the basis set under test. -/
def RowStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → ℕ → Set Ω) :=
  ∀ n k, P.map (fun w i => eventIndicator (A n (k+i)) w) =
    P.map (fun w i => eventIndicator (A n i) w)

theorem stationary_hit_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → ℕ → Set Ω) (mA : ∀ n i, MeasurableSet (A n i)) (stat : RowStationary P A) (n i : ℕ) :
    P.real (A n i) = P.real (A n 0) := by
  have h := stationary_chunk P (fun i => eventIndicator (A n i)) (fun i => measurable_eventIndicator (mA n i))
    (stat n) {1} (measurableSet_singleton 1) i 1
  simp only [indicator_one_preimage,chunkVoid,Finset.range_one,Finset.set_biUnion_singleton,Nat.add_zero] at h
  simpa [measureReal_compl (mA n i),measureReal_compl (mA n 0)] using h

/-- Full-sequence Poisson void probability for a triangular stationary row
of indicators, with the shared-row control in Lemma 9.4. -/
theorem meyer_event_void {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → ℕ → Set Ω) (mA : ∀ n i, MeasurableSet (A n i)) (stat : RowStationary P A)
    (mix : MeyerWithInterpolation P A) (r : ℝ) (hr : 0 ≤ r)
    (rate : Tendsto (fun n : ℕ => (n:ℝ)*P.real (A n 0)) atTop (𝓝 r)) :
    Tendsto (fun n => P.real (chunkVoid (A n) 0 n)) atTop (𝓝 (Real.exp (-r))) := by
  obtain ⟨p,q,α,t,hp,gap,succ,nn,ht,decay,dep,pairs,shared⟩ := mix
  let b := fun n => n*(p n+q n)
  let d := fun n l => P.real (A (b n) 0 ∩ A (b n) l)
  apply meyer_full_sequence_void P A mA p q hp gap succ _ α d r hr (stationary_hit_marginal P A mA stat) rate
  · intro n i j hij
    simpa only [indicator_one_preimage,d] using
      stationary_pair_lag P (fun i => eventIndicator (A (b n) i)) (fun i => measurable_eventIndicator (mA _ i))
        (stat _) {1} (measurableSet_singleton 1) i j hij.le
  · intro n j
    simpa only [indicator_one_preimage] using stationary_chunk P (fun i => eventIndicator (A (b n) i))
      (fun i => measurable_eventIndicator (mA _ i)) (stat _) {1} (measurableSet_singleton 1) (j*(p n+q n)) (p n)
  · exact fun n j _ => indicator_block_mixing P _ _ _ _ (nn n) (dep n) j
  · exact linear_mixing_rate_of_power α nn t ht decay
  · exact pairs
  · exact shared
end
end ExtremalQR.PointProcess
