import ExtremalQR.ContinuityClassVoid

/-! The test rectangles of Remark 9.1 may overlap. Compute the rate of a
finite union before applying the Meyer conditions to that union. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical symmDiff
namespace ExtremalQR.PointProcess
noncomputable section

structure TestBox (D : Type*) [MeasurableSpace D] where
  lo : ℝ
  hi : ℝ
  marks : Set D
  meas : MeasurableSet marks

namespace TestBox
variable {D : Type*} [MeasurableSpace D]

def closedRow (b : TestBox D) (h : ℝ → ℝ) := Ioc (h b.lo) (h b.hi) ×ˢ b.marks
def openRow (b : TestBox D) (h : ℝ → ℝ) := Ioo (h b.lo) (h b.hi) ×ˢ b.marks
def meet (b c : TestBox D) : TestBox D :=
  ⟨max b.lo c.lo,min b.hi c.hi,b.marks ∩ c.marks,b.meas.inter c.meas⟩

theorem meet_row (b c : TestBox D) (h : ℝ → ℝ) (mh : Monotone h) :
    (b.meet c).closedRow h = b.closedRow h ∩ c.closedRow h := by
  ext z
  simp only [closedRow,meet,mem_prod,mem_inter_iff,mem_Ioc,mh.map_max,mh.map_min,max_lt_iff,le_min_iff]
  tauto

theorem marked_rows (b : TestBox D) (cut : ℕ → ℝ → ℝ) :
    MarkedRows cut (fun n => b.closedRow (cut n)) := by
  convert (MarkedRows.endpoint b.hi b.marks b.meas (cut := cut)).diff (MarkedRows.endpoint b.lo b.marks b.meas) using 1
  funext n
  ext z
  change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ ¬ (_ ∧ _))
  constructor
  · rintro ⟨⟨hl,hh⟩,hm⟩
    exact ⟨⟨hh,hm⟩,fun h => (not_le_of_gt hl) h.1⟩
  · rintro ⟨⟨hh,hm⟩,hn⟩
    exact ⟨⟨lt_of_not_ge (fun hl => hn ⟨hl,hm⟩),hh⟩,hm⟩

theorem ae_faces (ν : Measure (ℝ × D)) (b : TestBox D) (h : ℝ → ℝ)
    (face : ∀ᵐ z ∂ν, z.1 ≠ h b.hi) : b.openRow h =ᵐ[ν] b.closedRow h := by
  filter_upwards [face] with z hz
  apply propext
  change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
  exact and_congr_left fun _ => and_congr_right fun _ => ⟨le_of_lt,fun hh => lt_of_le_of_ne hh hz⟩

theorem has_rate (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (cut : ℕ → ℝ → ℝ)
    (order : ∀ᶠ n in atTop, Monotone (cut n))
    (endpoint : ∀ s B, MeasurableSet B → ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ B)) atTop (𝓝 c))
    (b : TestBox D) : ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (b.closedRow (cut n))) atTop (𝓝 c) := by
  obtain ⟨a,ha⟩ := endpoint b.lo _ b.meas
  obtain ⟨c,hc⟩ := endpoint b.hi _ b.meas
  rcases le_total b.lo b.hi with h | h
  · refine ⟨c-a,(hc.sub ha).congr' ?_⟩
    filter_upwards [order] with n hn
    have eq : b.closedRow (cut n) = (Iic (cut n b.hi) ×ˢ b.marks) \ (Iic (cut n b.lo) ×ˢ b.marks) := by
      ext z
      simp only [closedRow,mem_prod,mem_diff,mem_Iic,mem_Ioc]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,hm⟩; exact ⟨⟨h₂,hm⟩,fun p => (not_le_of_gt h₁) p.1⟩
      · rintro ⟨⟨h₂,hm⟩,p⟩; exact ⟨⟨lt_of_not_ge (fun h₁ => p ⟨h₁,hm⟩),h₂⟩,hm⟩
    rw [eq,measureReal_diff (Set.prod_mono (Iic_subset_Iic.mpr (hn h)) Subset.rfl)
      (measurableSet_Iic.prod b.meas) (measure_ne_top ν _),mul_sub]
  · refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [order] with n hn
    simp [closedRow,Ioc_eq_empty_of_le (hn h)]

end TestBox

theorem box_union_rate {D ι : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (cut : ℕ → ℝ → ℝ)
    (order : ∀ᶠ n in atTop, Monotone (cut n))
    (endpoint : ∀ s B, MeasurableSet B → ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ B)) atTop (𝓝 c))
    (s : Finset ι) (b : ι → TestBox D) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (n:ℝ)*ν.real (⋃ j ∈ s, (b j).closedRow (cut n))) atTop (𝓝 c) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := (b i).has_rate ν cut order endpoint
    obtain ⟨v,hv⟩ := ih b
    obtain ⟨w,hw⟩ := ih (fun j => (b i).meet (b j))
    refine ⟨a+v-w,((ha.add hv).sub hw).congr' ?_⟩
    filter_upwards [order] with n hn
    simp only [TestBox.meet_row _ _ _ hn,← inter_iUnion,Finset.set_biUnion_insert]
    rw [← mul_add,← mul_sub]
    congr 1
    have m := measureReal_union_add_inter' (μ := ν) (t := ⋃ j ∈ s, (b j).closedRow (cut n))
      (((b i).marked_rows cut).meas n)
    linarith

end
end ExtremalQR.PointProcess
