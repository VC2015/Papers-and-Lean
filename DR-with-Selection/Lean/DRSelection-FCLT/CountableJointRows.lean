import JointCenteredTarget
import Mathlib.MeasureTheory.Constructions.Projective

/-! A countable family of grid scores can use one sequence of independent
standard normals. Gram–Schmidt on the population-centered rows then gives
the correct covariance on every finite mixed list of grid points. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.CountableGaussian DRSelection.Inference DRSelection.ScoreLimit DRSelection.JointScore
open scoped RealInnerProductSpace
noncomputable section
namespace DRSelection.TwoClass
variable {W : Type*} [MeasurableSpace W]

theorem countable_gaussian_rows {I : Type*} [Countable I] (P : Measure W) [IsProbabilityMeasure P]
    (S : I → W → ℝ) (hm : ∀ i, Measurable (S i)) (hlp : ∀ i, MemLp (S i) 2 P) :
    ∃ Z : (ℕ → ℝ) → I → ℝ, Measurable Z ∧ ∀ (k : ℕ) (index : Fin k → I),
      draws.map (fun w j => Z w (index j)) =
        (jointGridLaw P (fun j => S (index j)) (fun _ => hm _) (fun _ => hlp _) : Measure _) := by
  classical
  letI := Encodable.ofCountable I
  let F := fun i => centeredFeature P (S i) (hlp i)
  let g := fun n => ((Encodable.decode (α:=I) n).map F).getD 0
  have atCode (i : I) : g (Encodable.encode i)=F i := by simp [g]
  let Z := fun (w : ℕ → ℝ) (i : I) => path g (Encodable.encode i) w
  refine ⟨Z,measurable_pi_lambda _ (fun i => measurable_path g _),?_⟩
  intro k index
  let a := fun j => Encodable.encode (index j)
  let N := Finset.univ.sup a + 1
  have hN (j : Fin k) : a j < N := Nat.lt_succ_of_le (Finset.le_sup (s:=Finset.univ) (f:=a) (Finset.mem_univ j))
  apply (path_grid_law g a hN).trans
  apply (gaussian_law_of_feature_cov _ (fun j => F (index j)) ?_).trans
    (centered_features_law P (fun j => S (index j)) (fun _ => hm _) (fun _ => hlp _))
  intro j l
  simpa only [a,atCode,gridCov] using (gram_loading (f:=g) (hN j) (hN l))

/-- Equality on finite coordinate lists determines the whole array law on
the product sigma algebra. -/
theorem array_law_ext {I : Type*} (μ ν : Measure (I → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (finite : ∀ (k : ℕ) (i : Fin k → I), μ.map (fun x j => x (i j)) = ν.map (fun x j => x (i j))) : μ=ν := by
  classical
  let M := fun J : Finset I => μ.map J.restrict
  have mJ (J : Finset I) : Measurable (J.restrict : (I → ℝ) → J → ℝ) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.val
  letI (J : Finset I) : IsProbabilityMeasure (M J) := isProbabilityMeasure_map (mJ J).aemeasurable
  have hν : IsProjectiveLimit ν M := by
    intro J
    let e := Fintype.equivFin J
    let i := fun (q : Fin (Fintype.card J)) => (e.symm q).val
    let repro := fun (z : Fin (Fintype.card J) → ℝ) (j : J) => z (e j)
    let get := fun (z : I → ℝ) (q : Fin (Fintype.card J)) => z (i q)
    have hm : Measurable repro := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hg : Measurable get := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have eq := congrArg (Measure.map repro) (finite _ i).symm
    change (ν.map get).map repro = (μ.map get).map repro at eq
    rw [Measure.map_map hm hg,Measure.map_map hm hg] at eq
    have rec : repro ∘ get = J.restrict := by funext z j; simp [repro,get,i]
    simpa only [rec] using eq
  exact IsProjectiveLimit.unique (P:=M) (fun _ => rfl) hν

end DRSelection.TwoClass
