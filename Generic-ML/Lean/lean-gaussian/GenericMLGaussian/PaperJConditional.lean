import GenericMLGaussian.PaperJDesign
import GenericMLGaussian.PaperJRegular
import GenericMLGaussian.ZeroDimGaussian

/-! Lemma J.1 for random designs. The primitive row contains the empirical
Gram, block scores, least-squares normal equation and the population moment
and eigenvalue bounds. Only its exact representation on regular designs is
needed to pass to the conditional and joint laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace GenericML.BlockPaper
noncomputable section
universe u
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (BlockScore.E d) := Convexity.ConvexSpace.ofModule

variable {d : ℕ} {c C : ℝ} {ι : Type*} {l : Filter ι}

theorem paperJGaussian (s : Design ι l) (hd : 0<d) (hc : 0<c) (hC : 0≤C) (b : Bool)
    (bound : ∀ i, s.H i → ℝ) (mb : ∀ i, Measurable (bound i))
    (small : b = true → ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ bound i h} ≤ p)
    (T : ∀ i, s.H i × s.X i → BlockScore.E d) (mT : ∀ i, Measurable (T i))
    (data : s.Represents b bound T (fun r : Row.{u} d c C => r.statistic b))
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | ∃ A : Set (BlockScore.E d), MeasurableSet A ∧ Convexity.IsConvexSet ℝ A ∧
        e < |(s.κ i h).real ((fun z => T i (h,z)) ⁻¹' A) - (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (BlockScore.E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((s.μ i ⊗ₘ s.κ i).map (T i)).real A - (stdGaussian _).real A| ≤ e := by
  let Sets := {A : Set (BlockScore.E d) // MeasurableSet A ∧ Convexity.IsConvexSet ℝ A}
  have result := s.liftRegular (fun A : Sets => A.val) (fun A => A.property.1)
    (fun A => (stdGaussian _).real A.val) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    b bound mb small T mT _ data (fun z hz => by
      obtain ⟨N,η,hη,finiteRow⟩ := regularGaussian d c C hd hc hC b z hz
      exact ⟨N,η,hη,fun r many drift A => finiteRow r many drift A.val A.property.1 A.property.2⟩)
    e p he hp
  filter_upwards [result] with i hi
  refine ⟨(measureReal_mono (μ:=s.μ i) ?_).trans hi.1,fun A mA cA => hi.2 ⟨A,mA,cA⟩⟩
  rintro h ⟨A,mA,cA,err⟩
  exact ⟨⟨A,mA,cA⟩,err⟩

theorem paperJGaussianAllDimensions (s : Design ι l) (hc : 0<c) (hC : 0≤C) (b : Bool)
    (bound : ∀ i, s.H i → ℝ) (mb : ∀ i, Measurable (bound i))
    (small : b = true → ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ bound i h} ≤ p)
    (T : ∀ i, s.H i × s.X i → BlockScore.E d) (mT : ∀ i, Measurable (T i))
    (data : s.Represents b bound T (fun r : Row.{u} d c C => r.statistic b))
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | ∃ A : Set (BlockScore.E d), MeasurableSet A ∧ Convexity.IsConvexSet ℝ A ∧
        e < |(s.κ i h).real ((fun z => T i (h,z)) ⁻¹' A) - (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (BlockScore.E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((s.μ i ⊗ₘ s.κ i).map (T i)).real A - (stdGaussian _).real A| ≤ e := by
  by_cases hd : 0<d
  · exact paperJGaussian s hd hc hC b bound mb small T mT data e p he hp
  · have empty : d=0 := Nat.eq_zero_of_not_pos hd
    subst d
    filter_upwards with i
    refine ⟨?_,?_⟩
    · have bad : {h | ∃ A : Set (BlockScore.E 0), MeasurableSet A ∧ Convexity.IsConvexSet ℝ A ∧
          e < |(s.κ i h).real ((fun z => T i (h,z)) ⁻¹' A) - (stdGaussian _).real A|} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro h ⟨A,_,_,err⟩
        rw [zeroDimensionGaussian (s.κ i h) _ A,sub_self,abs_zero] at err
        exact (not_lt_of_ge he.le) err
      simpa only [bad,measureReal_empty] using hp.le
    · intro A hmA _
      rw [Measure.real,Measure.map_apply (mT i) hmA]
      change |(s.μ i ⊗ₘ s.κ i).real ((T i) ⁻¹' A) - (stdGaussian _).real A| ≤ e
      rw [zeroDimensionGaussian _ _ A,sub_self,abs_zero]
      exact he.le

/-- Conditional and joint consistency of the observed sandwich. The absolute
version uses the Euclidean operator norm. The relative version controls the
maximum entry of the estimated sandwich times the inverse population sandwich
minus the identity. -/
theorem paperJCovariance (s : Design ι l) (hc : 0<c) (hC : 0≤C) (relative : Bool)
    (bound : ∀ i, s.H i → ℝ) (mb : ∀ i, Measurable (bound i))
    (small : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ bound i h} ≤ p)
    (T : ∀ i, s.H i × s.X i → ℝ) (mT : ∀ i, Measurable (T i))
    (data : s.Represents true bound T (fun r : Row.{u} d c C => r.covError relative))
    (threshold e p : ℝ) (hthr : 0<threshold) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | e < (s.κ i h).real {w | threshold ≤ T i (h,w)}} ≤ p ∧
      ((s.μ i ⊗ₘ s.κ i).map (T i)).real (Ici threshold) ≤ e := by
  have result := s.liftRegular (fun _ : Unit => Ici threshold) (fun _ => measurableSet_Ici)
    (fun _ => (0:ℝ)) (fun _ => ⟨le_rfl, zero_le_one⟩)
    true bound mb (fun _ => small) T mT _ data (fun z hz => by
      obtain ⟨N,η,hη,finiteRow⟩ := regularCovariance d c C hc hC relative threshold z hthr hz
      refine ⟨N,η,hη,fun r many drift _ => ?_⟩
      rw [sub_zero,abs_of_nonneg measureReal_nonneg]
      exact finiteRow r many (drift rfl))
    e p he hp
  filter_upwards [result] with i hi
  refine ⟨(measureReal_mono (μ:=s.μ i) ?_).trans hi.1,?_⟩
  · intro h err
    refine ⟨(),?_⟩
    rw [sub_zero,abs_of_nonneg measureReal_nonneg]
    exact err
  · simpa only [sub_zero,abs_of_nonneg measureReal_nonneg] using hi.2 ()

end
end GenericML.BlockPaper
