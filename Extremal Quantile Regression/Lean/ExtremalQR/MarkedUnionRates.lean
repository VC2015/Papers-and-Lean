import ExtremalQR.MarkedMeyerVoid

/-! The disjoint rectangle decomposition in (9.40) yields the marginal
rate for the whole union and its membership in the ring on which the
shared-observation interpolation proof applies. -/
open Filter Set MeasureTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

/-- The endpoints are indexed by the log of the reference intensity.
An absent lower endpoint includes the entire lower response tail. -/
structure MarkedBand (D : Type*) [MeasurableSpace D] where
  hi : ℝ
  lo : Option ℝ
  ordered : ∀ a, lo = some a → a ≤ hi
  marks : Set D
  measurable_marks : MeasurableSet marks

namespace MarkedBand
variable {D : Type*} [MeasurableSpace D]

def region (b : MarkedBand D) (h : ℝ → ℝ) : Set (ℝ × D) :=
  (Iic (h b.hi) ×ˢ b.marks) \ b.lo.elim ∅ (fun a => Iic (h a) ×ˢ b.marks)

def mass (b : MarkedBand D) (μ : Measure D) (K : D → ℝ) : ℝ :=
  (Real.exp b.hi - b.lo.elim 0 Real.exp) * ∫ x in b.marks, K x ∂μ

theorem rows (b : MarkedBand D) (cut : ℕ → ℝ → ℝ) :
    MarkedRows cut (fun n => b.region (cut n)) := by
  apply MarkedRows.diff (MarkedRows.endpoint _ _ b.measurable_marks)
  cases h : b.lo with
  | none => simpa [h] using (MarkedRows.empty (cut := cut))
  | some a => simpa [h] using (MarkedRows.endpoint (cut := cut) a _ b.measurable_marks)

theorem rate (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (μ : Measure D)
    (K : D → ℝ) (cut : ℕ → ℝ → ℝ) (order : ∀ᶠ n in atTop, Monotone (cut n))
    (endpoint : ∀ v B, MeasurableSet B →
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n v) ×ˢ B)) atTop
        (𝓝 (Real.exp v * ∫ x in B, K x ∂μ))) (b : MarkedBand D) :
    Tendsto (fun n : ℕ => (n:ℝ)*ν.real (b.region (cut n))) atTop (𝓝 (b.mass μ K)) := by
  have hi := endpoint b.hi _ b.measurable_marks
  cases h : b.lo with
  | none => simpa [region,mass,h] using hi
  | some a =>
    simp only [region,mass,h,Option.elim_some,sub_mul]
    apply (hi.sub (endpoint a _ b.measurable_marks)).congr'
    filter_upwards [order] with n hn
    have incl : Iic (cut n a) ×ˢ b.marks ⊆ Iic (cut n b.hi) ×ˢ b.marks :=
      fun y hy => ⟨hy.1.trans (hn (b.ordered a h)),hy.2⟩
    rw [measureReal_diff incl (measurableSet_Iic.prod b.measurable_marks) (measure_ne_top ν _),mul_sub]

end MarkedBand

theorem marked_union_rows {D : Type*} [MeasurableSpace D] {ι : Type*}
    (J : Finset ι) (b : ι → MarkedBand D) (cut : ℕ → ℝ → ℝ) :
    MarkedRows cut (fun n => ⋃ j ∈ J, (b j).region (cut n)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using (MarkedRows.empty (cut := cut))
  | @insert j J hj ih => simpa only [Finset.set_biUnion_insert] using ((b j).rows cut).union ih

/-- Equations (9.40)–(9.42) for any finite disjoint family, allowing absent
lower endpoints. The fixed normalized sets can be disjoint even when
their mark projections overlap. -/
theorem domain_marked_union {D ι : Type*} [MeasurableSpace D]
    (ν : Measure (ℝ × D)) [IsFiniteMeasure ν] (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (J : Finset ι) (b : ι → MarkedBand D)
    (disjoint : PairwiseDisjoint (J : Set ι) (fun j => (b j).region A.shape)) :
    let cut := fun n s => A.center (q n)+A.scale (q n)*A.shape s
    (∀ v B, MeasurableSet B → Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n v) ×ˢ B))
      atTop (𝓝 (Real.exp v * ∫ x in B, K x ∂μ))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*ν.real (⋃ j ∈ J, (b j).region (cut n)))
      atTop (𝓝 (∑ j ∈ J, (b j).mass μ K)) := by
  intro cut
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  let C := A.atQuantile r hp hq
  have endpoint (s B) (mB : MeasurableSet B) : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ B))
      atTop (𝓝 (Real.exp s * ∫ x in B, K x ∂μ)) := by
    have ht := ((r.test (Real.exp_pos s) (A.test s)).comp (quantileToEndpoint r hp hq))
    exact marked_chart_intensity ν μ G mG conditional C (.of_forall fun _ => rfl) K H bounded s
      (Metric.tendstoUniformly_iff.mpr fun ε hε => ht.eventually (Metric.tendstoUniformly_iff.mp r1 ε hε)) B mB
  refine ⟨endpoint,?_⟩
  have order : ∀ᶠ n in atTop, Monotone (cut n) :=
    C.scale_pos.mono fun n hn _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left (A.mono.monotone h) hn.le) _
  apply (tendsto_finset_sum J (fun j _ => (b j).rate ν μ K cut order endpoint)).congr'
  filter_upwards [C.scale_pos] with n hn
  change 0 < A.scale (q n) at hn
  let norm := fun y : ℝ × D => ((y.1-A.center (q n))/A.scale (q n),y.2)
  have eq (j) : (b j).region (cut n) = norm ⁻¹' (b j).region A.shape := by
    have cutEq (v) : Iic (cut n v) ×ˢ (b j).marks = norm ⁻¹' (Iic (A.shape v) ×ˢ (b j).marks) := by
      ext y
      change (y.1 ≤ A.center (q n)+A.scale (q n)*A.shape v ∧ _) ↔
        ((y.1-A.center (q n))/A.scale (q n) ≤ A.shape v ∧ _)
      rw [div_le_iff₀ hn,mul_comm (A.shape v)]
      constructor <;> rintro ⟨h,m⟩ <;> exact ⟨by linarith,m⟩
    cases h : (b j).lo <;> simp [MarkedBand.region,h,cutEq,preimage_diff]
  have dis : PairwiseDisjoint (J : Set ι) (fun j => (b j).region (cut n)) := by
    intro i hi j hj ne
    change Disjoint ((b i).region (cut n)) ((b j).region (cut n))
    rw [eq,eq]
    exact Disjoint.preimage norm (disjoint hi hj ne)
  rw [measureReal_biUnion_finset dis (fun j _ => ((b j).rows cut).meas n) (fun _ _ => measure_ne_top ν _),
    Finset.mul_sum]

end
end ExtremalQR.PointProcess
