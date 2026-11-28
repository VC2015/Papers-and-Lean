import ExtremalQR.Meyer
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Strict stationarity gives the block and lag identities used by Meyer.
The mixing coefficient is taken for the hit indicators in the particular
row, so the rate in condition (a) only concerns those indicators. -/
open Filter Set MeasureTheory
open scoped Topology symmDiff Classical
namespace ExtremalQR.PointProcess
noncomputable section

/-- Sigma field of the indicators of the events A_i at the indicated indices. -/
def hitField {Ω : Type*} (A : ℕ → Set Ω) (I : Set ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {B | ∃ i ∈ I, B = A i}

private theorem chunk_measurable_in {Ω : Type*} (A : ℕ → Set Ω) (I : Set ℕ)
    (s p : ℕ) (incl : ∀ i < p, s+i ∈ I) :
    MeasurableSet[hitField A I] (chunkVoid A s p) := by
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro hi
  exact MeasurableSpace.measurableSet_generateFrom ⟨s+i,incl i (Finset.mem_range.mp hi),rfl⟩

theorem indicator_block_mixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) (p q : ℕ) (α : ℝ) (nn : 0 ≤ α)
    (mix : ∀ k U, MeasurableSet[hitField A (Iic k)] U →
      ∀ V, MeasurableSet[hitField A (Ici (k+q))] V →
      |P.real (U ∩ V) - P.real U * P.real V| ≤ α) (j : ℕ) :
    |P.real (retainedVoid A p q j ∩ chunkVoid A (j*(p+q)) p) -
      P.real (retainedVoid A p q j) * P.real (chunkVoid A (j*(p+q)) p)| ≤ α := by
  cases j with
  | zero => simpa [retainedVoid] using nn
  | succ j =>
    let k := j*(p+q)+p
    apply mix k
    · apply MeasurableSet.iInter
      intro l
      apply MeasurableSet.iInter
      intro hl
      apply chunk_measurable_in
      intro i hi
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hl))) hi.le
    · apply chunk_measurable_in
      intro i _
      change j*(p+q)+p+q ≤ (j+1)*(p+q)+i
      rw [Nat.succ_mul]; omega

/-- The path-law formulation of strict stationarity lets us shift any
measurable configuration of finitely many full observations. -/
theorem stationary_path_event {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (Z : ℕ → Ω → D) (mZ : ∀ i, Measurable (Z i))
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (B : Set (ℕ → D)) (mB : MeasurableSet B) (k : ℕ) :
    P.real ((fun w i => Z (k+i) w) ⁻¹' B) = P.real ((fun w i => Z i w) ⁻¹' B) := by
  unfold Measure.real
  rw [← Measure.map_apply (measurable_pi_lambda _ fun i => mZ (k+i)) mB,stationary,
    Measure.map_apply (measurable_pi_lambda _ mZ) mB]

theorem stationary_pair_lag {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (Z : ℕ → Ω → D) (mZ : ∀ i, Measurable (Z i))
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (B : Set D) (mB : MeasurableSet B) (i j : ℕ) (hij : i ≤ j) :
    P.real (Z i ⁻¹' B ∩ Z j ⁻¹' B) = P.real (Z 0 ⁻¹' B ∩ Z (j-i) ⁻¹' B) := by
  let E := {z : ℕ → D | z 0 ∈ B ∧ z (j-i) ∈ B}
  have eq := stationary_path_event P Z mZ stationary E
    (((measurable_pi_apply 0) mB).inter ((measurable_pi_apply (j-i)) mB)) i
  change P.real (Z (i+0) ⁻¹' B ∩ Z (i+(j-i)) ⁻¹' B) = _ at eq
  simpa only [Nat.add_zero,show i+(j-i)=j by omega] using eq

theorem stationary_chunk {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (Z : ℕ → Ω → D) (mZ : ∀ i, Measurable (Z i))
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (B : Set D) (mB : MeasurableSet B) (s p : ℕ) :
    P.real (chunkVoid (fun i => Z i ⁻¹' B) s p) = P.real (chunkVoid (fun i => Z i ⁻¹' B) 0 p) := by
  let E := (⋃ i ∈ Finset.range p, (fun z : ℕ → D => z i) ⁻¹' B)ᶜ
  have eq := stationary_path_event P Z mZ stationary E
    ((MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (measurable_pi_apply i) mB).compl) s
  simpa [chunkVoid,E,preimage_iInter,preimage_iUnion,preimage_preimage,Function.comp_def] using eq

end
end ExtremalQR.PointProcess
