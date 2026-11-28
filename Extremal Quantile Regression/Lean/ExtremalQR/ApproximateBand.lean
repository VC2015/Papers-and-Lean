import ExtremalQR.BasisApproximation
import ExtremalQR.OpenRectangleRows

/-! Choose the two response faces from the allowed dense set and the mark
set from the finite unions of the designated design basis. The row error
is measured after multiplication by sample size. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology symmDiff Classical
namespace ExtremalQR.PointProcess
noncomputable section

def lowerFace (a : Option ℝ) (h : ℝ → ℝ) : Set ℝ := a.elim ∅ (fun v => Iic (h v))

theorem choose_chart_face {D : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (cut : ℕ → ℝ → ℝ)
    (c : ℝ) (ep : ∀ s, Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ (univ : Set D)))
      atTop (𝓝 (Real.exp s*c))) {F : Set ℝ} (dense : Dense F) (a : Option ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ b ∈ F, ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*ν.real ((lowerFace a (cut n) ∆ Iic (cut n b)) ×ˢ (univ : Set D)) < ε := by
  cases a with
  | none =>
    have vanish : Tendsto (fun t => Real.exp t*c) atBot (𝓝 0) := by simpa using Real.tendsto_exp_atBot.mul_const c
    obtain ⟨t,ht⟩ := eventually_atBot.mp (vanish.eventually_lt_const he)
    obtain ⟨b,hF,hb⟩ := dense.exists_le t
    exact ⟨b,hF,by simpa [lowerFace,Set.symmDiff_def] using (ep b).eventually_lt_const (ht b hb)⟩
  | some a =>
    let f := fun t => Real.exp t*c
    have cont : Continuous (fun t => |f a-f t|) := (continuous_const.sub (Real.continuous_exp.mul continuous_const)).abs
    obtain ⟨b,hF,hb⟩ := dense.exists_mem_open (isOpen_lt cont continuous_const)
      (show {t | |f a-f t| < ε}.Nonempty from ⟨a,by simpa using he⟩)
    have lim := ((ep a).sub (ep b)).abs
    refine ⟨b,hF,(lim.eventually_lt_const hb).mono fun n hn => ?_⟩
    let R := fun t => Iic (cut n t) ×ˢ (univ : Set D)
    have eq : ((lowerFace (some a) (cut n) ∆ Iic (cut n b)) ×ˢ (univ : Set D)) = R a ∆ R b := by
      ext z; simp [lowerFace,R,Set.mem_symmDiff]
    have val (x y : ℝ) (xy : cut n x ≤ cut n y) :
        ν.real (R x ∆ R y) = ν.real (R y) - ν.real (R x) := by
      have sub : R x ⊆ R y := Set.prod_mono (Iic_subset_Iic.mpr xy) Subset.rfl
      rw [symmDiff_of_le sub,measureReal_diff sub (measurableSet_Iic.prod MeasurableSet.univ)]
    change |(n:ℝ)*ν.real (R a) - (n:ℝ)*ν.real (R b)| < ε at hn
    rw [eq]
    rcases le_total (cut n a) (cut n b) with h | h
    · rw [val _ _ h,mul_sub]; linarith [(abs_lt.mp hn).1]
    · rw [symmDiff_comm,val _ _ h,mul_sub]; exact (abs_lt.mp hn).2

def BasisUnion {D : Type*} (basis : Set (Set D)) (S : Set D) : Prop :=
  ∃ t : Finset (Set D), (∀ U ∈ t, U ∈ basis) ∧ S = ⋃ U ∈ t, U

theorem approximate_marked_band {D : Type*} [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (ν : Measure (ℝ × D)) [IsFiniteMeasure ν]
    (κ : Measure D) [IsFiniteMeasure κ] (cut : ℕ → ℝ → ℝ)
    (ep : ∀ s B, MeasurableSet B → Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ B))
      atTop (𝓝 (Real.exp s*κ.real B))) {F : Set ℝ} (dense : Dense F)
    {B : Set (Set D)} (base : TopologicalSpace.IsTopologicalBasis B)
    (b : MarkedBand D) {ε : ℝ} (he : 0 < ε) :
    ∃ a : TestBox D, a.lo ∈ F ∧ a.hi ∈ F ∧ BasisUnion B a.marks ∧
      ∀ᶠ n : ℕ in atTop, (n:ℝ)*ν.real (b.region (cut n) ∆ a.closedRow (cut n)) < ε := by
  classical
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨l,hl,el⟩ := choose_chart_face ν cut _ (fun s => ep s univ MeasurableSet.univ) dense b.lo h3
  obtain ⟨u,hu,eu⟩ := choose_chart_face ν cut _ (fun s => ep s univ MeasurableSet.univ) dense (some b.hi) h3
  obtain ⟨t,ht,small⟩ := approximate_mark_by_basis κ base b.measurable_marks
    (div_pos h3 (Real.exp_pos u))
  let M := ⋃ U ∈ t, U
  have mM : MeasurableSet M := MeasurableSet.biUnion t.countable_toSet fun U h => (base.isOpen (ht U h)).measurableSet
  let a : TestBox D := ⟨l,u,M,mM⟩
  have em := (ep u (b.marks ∆ M) (b.measurable_marks.symmDiff mM)).eventually_lt_const
    (show Real.exp u*κ.real (b.marks ∆ M) < ε/3 by
      rw [mul_comm]; exact (lt_div_iff₀ (Real.exp_pos _)).mp small)
  refine ⟨a,hl,hu,⟨t,ht,rfl⟩,?_⟩
  filter_upwards [el,eu,em] with n hn₁ hn₂ hn₃
  let L := (lowerFace b.lo (cut n) ∆ Iic (cut n l)) ×ˢ (univ : Set D)
  let U := (Iic (cut n b.hi) ∆ Iic (cut n u)) ×ˢ (univ : Set D)
  let V := Iic (cut n u) ×ˢ (b.marks ∆ M)
  have sub : b.region (cut n) ∆ a.closedRow (cut n) ⊆ L ∪ U ∪ V := by
    intro z hz
    by_contra bad
    have unchanged {A C : Set ℝ} (hn : z ∉ (A ∆ C) ×ˢ (univ : Set D)) : z.1 ∈ A ↔ z.1 ∈ C := by
      have hh : z.1 ∉ A ∆ C := fun h => hn ⟨h,trivial⟩
      simp only [Set.mem_symmDiff] at hh
      tauto
    have leq := unchanged (fun h => bad (Or.inl (Or.inl h) : z ∈ L ∪ U ∪ V))
    have ueq := unchanged (fun h => bad (Or.inl (Or.inr h) : z ∈ L ∪ U ∪ V))
    have veq (hh : z.1 ≤ cut n u) : z.2 ∈ b.marks ↔ z.2 ∈ M := by
      have hm : z.2 ∉ b.marks ∆ M := fun hm => bad (Or.inr ⟨hh,hm⟩)
      simp only [Set.mem_symmDiff] at hm
      tauto
    have orig : z ∈ b.region (cut n) ↔ z.1 ∈ Iic (cut n b.hi) ∧ z.1 ∉ lowerFace b.lo (cut n) ∧ z.2 ∈ b.marks := by
      cases h : b.lo with
      | none => simp [MarkedBand.region,h,lowerFace,Set.mem_prod]
      | some t =>
        simp only [MarkedBand.region,h,lowerFace,Option.elim_some,mem_diff,mem_prod,mem_Iic]
        constructor
        · rintro ⟨⟨hh,hm⟩,hn⟩
          exact ⟨hh,fun hl => hn ⟨hl,hm⟩,hm⟩
        · rintro ⟨hh,hl,hm⟩
          exact ⟨⟨hh,hm⟩,fun hp => hl hp.1⟩
    rw [Set.mem_symmDiff] at hz
    simp only [orig,leq,ueq,TestBox.closedRow,a,mem_prod,mem_Ioc,mem_Iic,not_le] at hz
    by_cases hh : z.1 ≤ cut n u
    · have hm := veq hh
      rw [hm] at hz
      clear * - hz
      tauto
    · clear * - hh hz
      tauto
  have estimate := (measureReal_mono (μ := ν) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  have e := mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  change (n:ℝ)*ν.real L < _ at hn₁
  change (n:ℝ)*ν.real U < _ at hn₂
  change (n:ℝ)*ν.real V < _ at hn₃
  simp only [mul_add] at e
  linarith only [hn₁,hn₂,hn₃,e]
end
end ExtremalQR.PointProcess
