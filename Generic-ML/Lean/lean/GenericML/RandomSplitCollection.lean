import GenericML.MedianEndpointRisk
import Mathlib.Data.Nat.Factorial.Basic

/-! The size of a realized split collection can be random. Equal replication
gives a common index for every collection of bounded size, while preserving
the joint law of a uniform split and all the central quantiles in Section 4. -/
open MeasureTheory Finset Filter
open scoped Topology
namespace GenericML.RandomSplitCollection
open FiniteSplits MedianTests MedianSplitSymmetry
noncomputable section

private theorem count_le {k : ℕ} (x : Fin k → ℝ) (t : ℝ) (r : Fin k) :
    ordered x r ≤ t ↔ r.val < Fintype.card {i // x i ≤ t} := by
  let e : {i // ordered x i ≤ t} ≃ {i // x i ≤ t} :=
    (Tuple.sort x).subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (ordered x) t (Tuple.monotone_sort x) r).symm

private theorem fraction_eq_count {k : ℕ} (x : Fin k → ℝ) (t : ℝ) :
    fraction (fun i => x i ≤ t) = (Fintype.card {i // x i ≤ t}:ℝ)/k := by
  classical
  unfold fraction average
  rw [Fintype.card_subtype, ← Finset.sum_boole (α:=ℝ) _ univ]

private theorem lower_test {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (u : ℝ) (hu : 0<u)
    (hu' : u<1) (t : ℝ) :
    ordered x (loRank hk u hu hu') ≤ t ↔ u ≤ fraction (fun i => x i ≤ t) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hceil : 0 < ⌈u*k⌉₊ := Nat.ceil_pos.mpr (mul_pos hu hk')
  rw [count_le,fraction_eq_count, le_div_iff₀ hk', ← Nat.ceil_le]
  change ⌈u*k⌉₊-1 < _ ↔ _
  omega

private theorem upper_test {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (u : ℝ) (hu : 0<u)
    (hu' : u<1) (t : ℝ) :
    ordered x (hiRank hk u hu hu') ≤ t ↔ u < fraction (fun i => x i ≤ t) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  rw [count_le, fraction_eq_count, lt_div_iff₀ hk']
  exact Nat.floor_lt (mul_pos hu hk').le

private theorem midpoint_ranks {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (u : ℝ) (hu : 0<u)
    (hu' : u<1) : quantile hk x u hu hu' =
      (ordered x (loRank hk u hu hu') + ordered x (hiRank hk u hu hu'))/2 := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have pos : 0 < ⌈u*k⌉₊ := Nat.ceil_pos.mpr (mul_pos hu hk')
  by_cases eq : ⌊u*k⌋₊ = ⌈u*k⌉₊
  · have hw : weight k u = 1/2 := by
      unfold weight
      rw [eq]
      have cp : (0:ℝ)<⌈u*k⌉₊ := by exact_mod_cast pos
      field_simp
      ring
    rw [quantile,hw]
    ring
  · have same : loRank hk u hu hu' = hiRank hk u hu hu' := by
      apply Fin.ext
      change ⌈u*k⌉₊-1 = ⌊u*k⌋₊
      have := Nat.ceil_le_floor_add_one (u*k)
      have := Nat.floor_le_ceil (u*k)
      omega
    rw [quantile,same]
    ring

/-- The lower and upper ranks are determined by weak and strict comparisons of
the same empirical CDF. At a jump both ranks coincide; across a flat piece the
paper's interpolant uses their midpoint. -/
theorem quantile_of_same_cdf {j k : ℕ} (hj : 0<j) (hk : 0<k) (x : Fin j → ℝ) (y : Fin k → ℝ)
    (cdf : ∀ t : ℝ, fraction (fun i => x i ≤ t) = fraction (fun i => y i ≤ t))
    (u : ℝ) (hu : 0<u) (hu' : u<1) : quantile hj x u hu hu' = quantile hk y u hu hu' := by
  have lo : ordered x (loRank hj u hu hu') = ordered y (loRank hk u hu hu') :=
    eq_of_forall_ge_iff fun t => by rw [lower_test,lower_test,cdf t]
  have hi : ordered x (hiRank hj u hu hu') = ordered y (hiRank hk u hu hu') :=
    eq_of_forall_ge_iff fun t => by rw [upper_test,upper_test,cdf t]
  rw [midpoint_ranks,midpoint_ranks,lo,hi]

private theorem equalMultiplicity {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (f : Fin k → ℝ) :
    average (fun q : Fin (k*m) => f (finProdFinEquiv.symm q).1) = average f := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold average
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin k × Fin m => f p.1),
    Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,Nat.cast_mul]
  field_simp
  ring

/-- At size k, each split is copied M!/k times. Thus existing theorems for
a fixed number of indices apply directly to every allowed realized collection. -/
theorem commonIndex (M k : ℕ) (hk : 0<k) (leM : k≤M) :
    ∃ rep : Fin M.factorial → Fin k, ∀ f : Fin k → ℝ, average (f ∘ rep) = average f := by
  obtain ⟨m,eq⟩ := Nat.dvd_factorial hk leM
  have hm : 0 < m := by
    have h := Nat.factorial_pos M
    rw [eq] at h
    exact Nat.pos_of_mul_pos_left h
  let e := finCongr eq
  refine ⟨fun i => (finProdFinEquiv.symm (e i)).1,?_⟩
  intro f
  unfold average
  rw [show (∑ i, (f ∘ fun i => (finProdFinEquiv.symm (e i)).1) i) =
      ∑ i, f (finProdFinEquiv.symm i).1 from e.sum_comp (fun i : Fin (k*m) => f (finProdFinEquiv.symm i).1)]
  simpa only [eq,average] using equalMultiplicity hk hm f

/-- The same selector works for every scalar readout of a split and every
threshold, hence also for endpoint quantiles and median p-values. -/
theorem commonQuantiles (M k : ℕ) (hk : 0<k) (leM : k≤M) :
    ∃ rep : Fin M.factorial → Fin k,
      (∀ f : Fin k → ℝ, average (f ∘ rep) = average f) ∧
      (∀ T : Fin k → ℝ, ∀ u : ℝ, ∀ hu : 0<u, ∀ hu' : u<1,
        quantile (Nat.factorial_pos M) (T ∘ rep) u hu hu' = quantile hk T u hu hu') := by
  classical
  obtain ⟨rep,avg⟩ := commonIndex M k hk leM
  refine ⟨rep,avg,?_⟩
  intro T u hu hu'
  apply quantile_of_same_cdf _ _
  intro t
  unfold fraction
  exact avg (fun i => if T i ≤ t then 1 else 0)

/-- A fixed slot selects a split by a deterministic function of the realized
cardinality. Values outside the range of admissible cardinalities are unused. -/
def slot (M k : ℕ) (i : Fin M.factorial) : ℕ :=
  if h : 0<k ∧ k≤M then ((commonQuantiles M k h.1 h.2).choose i).val else 0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One common representation preserves both the conditional expectation of
every split readout and its conditional central quantile, sample by sample.
Measurability holds for every readout with measurable enumerated coordinates. -/
theorem randomReindex (M : ℕ) (k : Ω → ℕ) (mk : Measurable k) (hk : ∀ ω, 0<k ω)
    (cap : ∀ ω, k ω ≤ M) (x : Ω → ℕ → ℝ) (mx : ∀ n, Measurable (fun ω => x ω n)) :
    (∀ i : Fin M.factorial, Measurable (fun ω => x ω (slot M (k ω) i))) ∧
    ∀ ω, average (fun i => x ω (slot M (k ω) i)) = average (fun j : Fin (k ω) => x ω j.val) ∧
      ∀ u, ∀ hu : 0<u, ∀ hu' : u<1, quantile (Nat.factorial_pos M)
        (fun i => x ω (slot M (k ω) i)) u hu hu' =
        quantile (hk ω) (fun j => x ω j.val) u hu hu' := by
  constructor
  · intro i
    have f : Measurable (fun t : Ω × ℕ => x t.1 t.2) := measurable_from_prod_countable mx
    have m : Measurable (fun n : ℕ => slot M n i) := Measurable.of_discrete
    exact f.comp (measurable_id.prodMk (m.comp mk))
  intro ω
  have repr := (commonQuantiles M (k ω) (hk ω) (cap ω)).choose_spec
  simp only [slot, dif_pos (show 0<k ω ∧ k ω ≤ M from ⟨hk ω,cap ω⟩)]
  exact ⟨repr.1 (fun j => x ω j.val),fun u hu hu' => repr.2 (fun j => x ω j.val) u hu hu'⟩

/-- Direct integration also works for split counts without a common cap. -/
theorem expectedRisk (μ : Measure Ω) (k : Ω → ℕ) (hk : ∀ ω, 0<k ω)
    (x : ∀ ω, Fin (k ω) → ℝ) (t : Ω → ℝ)
    (m : AEStronglyMeasurable (fun ω => |median (hk ω) (x ω)-t ω|) μ)
    (iA : Integrable (fun ω => average (fun i => |x ω i-t ω|)) μ) :
    (∫ ω, |median (hk ω) (x ω)-t ω| ∂μ) ≤
      2*(∫ ω, average (fun i => |x ω i-t ω|) ∂μ) := by
  have hi := iA.const_mul 2
  have bound (ω) : |median (hk ω) (x ω)-t ω| ≤ 2*average (fun i => |x ω i-t ω|) :=
    medianAbsoluteError (hk ω) (x ω) (t ω)
  rw [←integral_const_mul]
  exact integral_mono (hi.mono' m (.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_abs] using bound ω)) hi bound

theorem expectedPrediction (μ : Measure Ω) (k : Ω → ℕ) (hk : ∀ ω, 0<k ω)
    (x : ∀ ω, Fin (k ω) → ℝ)
    (m : AEStronglyMeasurable (fun ω => deviation (x ω) (central (hk ω) (x ω))) μ)
    (iP : Integrable (fun ω => pairedDeviation (x ω)) μ) :
    (∫ ω, deviation (x ω) (central (hk ω) (x ω)) ∂μ) ≤
      ∫ ω, pairedDeviation (x ω) ∂μ := by
  have bound (ω) := (medianStability (hk ω) (x ω) 0).trans (min_le_left _ _)
  have nonneg (ω) : 0 ≤ deviation (x ω) (central (hk ω) (x ω)) :=
    div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (Nat.cast_nonneg _)
  exact integral_mono (iP.mono' m (.of_forall fun ω => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg ω)] using bound ω)) iP bound

/-- Pairs and their discrepancy radius can vary with the data and the split
collection. Applying this additive bound to the endpoints separately uses the
larger single-split risk as the denominator in the existing relative theorem. -/
theorem expectedPairedRisk (μ : Measure Ω) (j : Ω → ℕ) (hj : ∀ ω, 0<j ω)
    (x : ∀ ω, Fin (2*j ω) → ℝ) (t c r : Ω → ℝ)
    (π : ∀ ω, Equiv.Perm (Fin (2*j ω))) (invol : ∀ ω, Function.Involutive (π ω))
    (pairs : ∀ᵐ ω ∂μ, ∀ i, |(x ω i+x ω (π ω i))/2-c ω| ≤ r ω)
    (m : AEStronglyMeasurable (fun ω => |median (by have := hj ω; omega) (x ω)-t ω|) μ)
    (iA : Integrable (fun ω => average (fun i => |x ω i-t ω|)) μ) (ir : Integrable r μ) :
    (∫ ω, |median (by have := hj ω; omega) (x ω)-t ω| ∂μ) ≤
      (∫ ω, average (fun i => |x ω i-t ω|) ∂μ) + 2*(∫ ω, r ω ∂μ) := by
  have bound := pairs.mono fun ω h => complementaryRisk (hj ω) (x ω) (π ω) (invol ω) h (t ω)
  have hi := iA.add (ir.const_mul 2)
  have il := hi.mono' m (bound.mono fun ω h => by simpa only [Real.norm_eq_abs,abs_abs] using h)
  have h := integral_mono_ae il hi bound
  simp only [Pi.add_apply] at h
  rwa [integral_add iA (ir.const_mul 2),integral_const_mul] at h


/-- If the number of repeated draws has no deterministic bound, alter the
collection only on the event where its size exceeds M. Every probability
readout (including a conditional split fraction) changes by at most the
probability of this one event, independently of the readout. -/
theorem probabilityTruncation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : Ω → ℕ) (mk : Measurable k) (M : ℕ) (f v : Ω → ℝ)
    (mf : Measurable f) (mv : Measurable v)
    (unitF : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) (unitV : ∀ ω, v ω ∈ Set.Icc (0:ℝ) 1)
    (same : ∀ ω, k ω ≤ M → f ω = v ω) :
    |(∫ ω, f ω ∂μ)-(∫ ω, v ω ∂μ)| ≤ μ.real {ω | M < k ω} := by
  classical
  have integ (F : Ω → ℝ) (mF : Measurable F) (h : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) : Integrable F μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' mF.aestronglyMeasurable (.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (h ω).1] using (h ω).2)
  let bad := {ω | M < k ω}
  have mb : MeasurableSet bad := measurableSet_lt measurable_const mk
  have point (ω : Ω) : ‖f ω-v ω‖ ≤ bad.indicator (fun _ => (1:ℝ)) ω := by
    by_cases h : M < k ω
    · rw [Set.indicator_of_mem (show ω ∈ bad from h), Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(unitF ω).1,(unitV ω).2],by linarith [(unitF ω).2,(unitV ω).1]⟩
    · rw [Set.indicator_of_not_mem (show ω ∉ bad from h), same ω (le_of_not_gt h),sub_self,norm_zero]
  rw [←integral_sub (integ _ mf unitF) (integ _ mv unitV), ←integral_indicator_one (μ:=μ) mb]
  exact norm_integral_le_of_norm_le ((integrable_const (μ:=μ) (1:ℝ)).indicator mb) (.of_forall point)

/-- A finite realized cardinality has a vanishing upper-tail probability,
with no bound on its expectation. -/
theorem countTail (μ : Measure Ω) [IsProbabilityMeasure μ] (k : Ω → ℕ) (mk : Measurable k) :
    Tendsto (fun M : ℕ => μ.real {ω | M < k ω}) atTop (𝓝 0) := by
  let tail (M : ℕ) := {ω | M < k ω}
  have dec : Antitone tail := fun i j hij ω hw => hij.trans_lt hw
  have empty : (⋂ M, tail M) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro ω hx
    exact (lt_irrefl (k ω)) (Set.mem_iInter.mp hx (k ω))
  have lim := tendsto_measure_iInter_atTop (μ:=μ)
    (fun i => (measurableSet_lt (measurable_const (a:=i)) mk).nullMeasurableSet) dec ⟨0, measure_ne_top _ _⟩
  rw [empty,measure_empty] at lim
  exact (ENNReal.continuousAt_toReal (by simp : (0:ENNReal) ≠ ⊤)).tendsto.comp lim


end
end GenericML.RandomSplitCollection
