import ClosedPSD
import RootEntryBound
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Sequences

open Matrix Set Filter Topology
noncomputable section
namespace DRSelection.Inference

/-- Square roots of real positive semidefinite covariance matrices depend
continuously on their entries, also when rank changes. A convergent sequence of
covariances bounds the square roots entrywise. Every convergent subsequence of
roots then has the unique positive semidefinite square root as its limit. -/
private theorem continuous_root_of_entry_bound {k : ℕ}
    (bound : ∀ (A : Matrix (Fin k) (Fin k) ℝ) (h : A.PosSemidef) (i j : Fin k),
      |h.sqrt i j| ≤ Real.sqrt (A i i)) :
    Continuous (fun A : {A : Matrix (Fin k) (Fin k) ℝ // A.PosSemidef} => A.property.sqrt) := by
  classical
  letI : FirstCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  letI : PartialOrder (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (PartialOrder (Fin k → Fin k → ℝ))
  letI : CompactIccSpace (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (CompactIccSpace (Fin k → Fin k → ℝ))
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro x hx
  have hmat : Tendsto (fun n => (x n).val) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp hx
  have hdiag (i : Fin k) : Tendsto (fun n => (x n).val i i) atTop (𝓝 (a.val i i)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i)) i
  choose K hK using fun i => (hdiag i).bddAbove_range
  let U : Matrix (Fin k) (Fin k) ℝ := fun i _ => Real.sqrt (K i)
  let root (n : ℕ) := (x n).property.sqrt
  have hb (n : ℕ) : root n ∈ Icc (-U) U := by
    have hr (i j : Fin k) : |root n i j| ≤ U i j :=
      (bound _ (x n).property i j).trans (Real.sqrt_le_sqrt (hK i (mem_range_self n)))
    exact ⟨fun i j => (abs_le.mp (hr i j)).1,fun i j => (abs_le.mp (hr i j)).2⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨b,_,ms,hms,hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => hb (ns n))
  let f (n : ℕ) := root (ns (ms n))
  have hf : Tendsto f atTop (𝓝 b) := hlim
  have hpsd := psd_of_tendsto (fun n => (x (ns (ms n))).property.posSemidef_sqrt) hf
  have hs : Tendsto (fun n => f n * f n) atTop (𝓝 (b*b)) := hf.mul hf
  have orig := hmat.comp (hns.comp hms.tendsto_atTop)
  have heq (n : ℕ) : f n * f n = (x (ns (ms n))).val := (x _).property.sqrt_mul_self
  simp_rw [heq] at hs
  have eqsq : b*b = a.val := tendsto_nhds_unique hs orig
  have eqroot : b = a.property.sqrt := hpsd.eq_sqrt_of_sq_eq a.property (by simpa [pow_two] using eqsq)
  refine ⟨ms,?_⟩
  change Tendsto f atTop (𝓝 a.property.sqrt)
  rwa [← eqroot]

theorem continuous_psd_sqrt {k : ℕ} :
    Continuous (fun A : {A : Matrix (Fin k) (Fin k) ℝ // A.PosSemidef} => A.property.sqrt) :=
  continuous_root_of_entry_bound fun _ h i j => psd_sqrt_entry_le h i j

end DRSelection.Inference
