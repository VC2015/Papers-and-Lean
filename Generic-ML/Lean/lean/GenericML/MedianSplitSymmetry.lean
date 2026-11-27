import GenericML.MedianContraction
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Approximate reflection of matched complementary estimates. A bound on the
largest pair-midpoint error controls the median, the mean, and the risk at
every target. The matching and the center may depend on the observed data. -/
open Finset MeasureTheory Filter
open scoped Topology
namespace GenericML.MedianSplitSymmetry
open GenericML.FiniteSplits GenericML.MedianTests GenericML.MedianContraction
noncomputable section

/-- Increasing any coordinate can only increase a fixed order statistic. -/
theorem orderedMono {k : ℕ} {x y : Fin k → ℝ} (h : ∀ i,x i ≤ y i) (i : Fin k) :
    ordered x i ≤ ordered y i := by
  classical
  let a := ordered y i
  have rank := (Tuple.lt_card_le_iff_apply_le_of_monotone (ordered y) a (Tuple.monotone_sort y) i).2 le_rfl
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone (ordered x) a (Tuple.monotone_sort x) i).1
  apply rank.trans_le
  let σ := (Tuple.sort y).trans (Tuple.sort x).symm
  let map (j : {j // ordered y j ≤ a}) : {j // ordered x j ≤ a} :=
    ⟨σ j.val, by
      simpa [σ,ordered] using (h (Tuple.sort y j.val)).trans j.property⟩
  exact Fintype.card_le_of_injective map (fun j q hj => Subtype.ext (σ.injective (congrArg Subtype.val hj)))

theorem orderedPerturbation {k : ℕ} {x y : Fin k → ℝ} {r : ℝ} (h : ∀ i, |x i-y i| ≤ r) (j : Fin k) :
    |ordered x j-ordered y j| ≤ r := by
  have shift {v w : Fin k → ℝ} (bound : ∀ i,v i ≤ w i+r) : ordered v j ≤ ordered w j+r := by
    have mono : Monotone (fun z : ℝ => z+r) := fun _ _ hz => add_le_add_right hz r
    have eqn := congrFun (order_map w (fun z : ℝ => z+r) mono) j
    exact (orderedMono bound j).trans_eq eqn
  have h1 := shift (v:=x) (w:=y) (fun i => by linarith [(abs_le.mp (h i)).2])
  have h2 := shift (v:=y) (w:=x) (fun i => by linarith [(abs_le.mp (h i)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem medianPerturbation {k : ℕ} (hk : 0<k) {x y : Fin k → ℝ} {r : ℝ}
    (h : ∀ i, |x i-y i| ≤ r) : |median hk x-median hk y| ≤ r := by
  rw [middle_pair,middle_pair]
  have l := abs_le.mp (orderedPerturbation h (loRank hk (1/2) (by norm_num) (by norm_num)))
  have u := abs_le.mp (orderedPerturbation h (hiRank hk (1/2) (by norm_num) (by norm_num)))
  exact abs_le.mpr ⟨by linarith [l.1,u.1], by linarith [l.2,u.2]⟩

theorem medianContinuous {k : ℕ} (hk : 0<k) : Continuous (median hk) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact medianPerturbation hk (fun i => dist_le_pi_dist x y i)

private theorem averagePerturbation {k : ℕ} (hk : 0<k) {x y : Fin k → ℝ} {r : ℝ}
    (h : ∀ i, |x i-y i| ≤ r) : |average x-average y|≤r := by
  have count : (0:ℝ)<k := Nat.cast_pos.mpr hk
  unfold average
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos count]
  apply (div_le_iff₀ count).mpr
  have bound := (abs_sum_le_sum_abs (fun i => x i-y i) univ).trans (sum_le_sum (fun i _ => h i))
  simpa [mul_comm] using bound

/-- Subtract each pair's midpoint error from both estimates in the pair.
The adjusted tuple is exactly complementary and every coordinate moves by
at most r. The midpoint median and the average therefore lie within r of c. -/
theorem approximateComplementary {j : ℕ} (hj : 0<j) (x : Fin (2*j) → ℝ)
    (π : Equiv.Perm (Fin (2*j))) (invol : Function.Involutive π) {c r : ℝ}
    (pairs : ∀ i,|(x i+x (π i))/2-c| ≤ r) :
    |median (by omega) x-c| ≤ r ∧ |average x-c| ≤ r := by
  let y i := x i-((x i+x (π i))/2-c)
  have err (i) : |x i-y i| ≤ r := by simpa [y] using pairs i
  have ref (i) : y i+y (π i)=2*c := by simp only [y,invol i]; ring
  obtain ⟨hm,ha⟩ := complementaryPairs hj y π c ref
  exact ⟨hm ▸ medianPerturbation (by omega) err,ha ▸ averagePerturbation (by omega) err⟩

/-- For any target, approximate common pair midpoints cost at most 2r in
absolute risk conditional on the realized splits. -/
theorem complementaryRisk {j : ℕ} (hj : 0<j) (x : Fin (2*j) → ℝ)
    (π : Equiv.Perm (Fin (2*j))) (invol : Function.Involutive π) {c r : ℝ}
    (pairs : ∀ i,|(x i+x (π i))/2-c| ≤ r) (t : ℝ) :
    |median (by omega) x-t| ≤ average (fun i => |x i-t|) + 2*r := by
  obtain ⟨hm,ha⟩ := approximateComplementary hj x π invol pairs
  have gap := abs_sub_le (median (by omega) x) c (average x)
  rw [abs_sub_comm c] at gap
  linarith [sharpAdditive (by omega) x (median (by omega) x) t]

/-- An exactly matched linear part plus uniformly bounded errors suffices
for the pair-midpoint hypothesis. This includes complementary sample averages. -/
theorem pairedRemainders {k : ℕ} (x lin : Fin k → ℝ) (π : Equiv.Perm (Fin k)) {c r : ℝ}
    (pair : ∀ i,lin i+lin (π i)=2*c) (error : ∀ i,|x i-lin i|≤r) (i) :
    |(x i+x (π i))/2-c|≤r := by
  have a := abs_le.mp (error i)
  have b := abs_le.mp (error (π i))
  exact abs_le.mpr ⟨by linarith [pair i,a.1,b.1],by linarith [pair i,a.2,b.2]⟩

/-- An asymptotically linear estimate on each evaluation half has the full
sample linear estimate as a common pair midpoint, up to its largest remainder.
The influence function and target are common to all halves. -/
theorem balancedExpansion {k m : ℕ} (hm : 0<m) (A : Fin k → Finset (Fin (2*m)))
    (π : Equiv.Perm (Fin k)) (complement : ∀ i,A (π i) = (A i)ᶜ)
    (card : ∀ i,(A i).card=m) (ψ : Fin (2*m) → ℝ) (x : Fin k → ℝ) (θ r : ℝ)
    (remainder : ∀ i,|x i-(θ+(∑ a ∈ A i,ψ a)/((A i).card:ℝ))| ≤ r) (i) :
    |(x i+x (π i))/2-(θ+(∑ a,ψ a)/((2*m:ℕ):ℝ))| ≤ r := by
  let lin j := θ+(∑ a ∈ A j,ψ a)/(m:ℝ)
  apply pairedRemainders x lin π _ (fun j => by simpa only [lin,card] using remainder j) i
  intro j
  have partition : (∑ a ∈ A j,ψ a)+(∑ a ∈ A (π j),ψ a)=∑ a,ψ a := by
    rw [complement]; exact (A j).sum_add_sum_compl ψ
  dsimp [lin]
  push_cast
  have mpos : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [mpos]
  nlinarith [partition]

/-- Integrating the conditional risk bound requires only coordinatewise
integrable losses and an integrable error bound. The observed estimates and
target may be dependent. -/
theorem expectedComplementaryRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {j : ℕ} (hj : 0<j) (x : Ω → Fin (2*j) → ℝ) (π : Ω → Equiv.Perm (Fin (2*j)))
    (invol : ∀ ω,Function.Involutive (π ω)) (c r t : Ω → ℝ)
    (pairs : ∀ᵐ ω ∂μ,∀ i,|(x ω i+x ω (π ω i))/2-c ω| ≤ r ω)
    (mx : Measurable x) (mt : Measurable t) (il : ∀ i,Integrable (fun ω => |x ω i-t ω|) μ)
    (ir : Integrable r μ) :
    (∫ ω,|median (by omega) (x ω)-t ω| ∂μ) ≤ (∫ ω,average (fun i => |x ω i-t ω|) ∂μ) + 2*∫ ω,r ω ∂μ := by
  let avg := fun ω => average (fun i => |x ω i-t ω|)
  let loss := fun ω => |median (by omega) (x ω)-t ω|
  have iA : Integrable avg μ := (integrable_finset_sum univ (fun i _ => il i)).div_const _
  have iB : Integrable (fun ω => avg ω+2*r ω) μ := iA.add (ir.const_mul 2)
  have bound : ∀ᵐ ω ∂μ, loss ω ≤ avg ω+2*r ω :=
    pairs.mono (fun ω h => complementaryRisk hj (x ω) (π ω) (invol ω) h (t ω))
  have meas : Measurable loss := continuous_abs.measurable.comp (((medianContinuous (by omega)).measurable.comp mx).sub mt)
  have iL : Integrable loss μ := iB.mono' meas.aestronglyMeasurable
    (bound.mono fun ω hw => by simpa only [Real.norm_eq_abs,loss,abs_abs] using hw)
  have h := integral_mono_ae iL iB bound
  rwa [integral_add iA (ir.const_mul 2),integral_const_mul] at h

/-- If the expected midpoint error vanishes on the chosen asymptotic scale,
the positive excess of median risk over single-split risk vanishes on that
scale too. In particular the scale may be the square root of the sample size. -/
theorem scaledRiskExcess {R single err scale : ℕ → ℝ}
    (bound : ∀ᶠ n in atTop,R n ≤ single n+2*err n)
    (hs : ∀ᶠ n in atTop,0≤scale n) (he : ∀ᶠ n in atTop,0≤err n)
    (small : Tendsto (fun n => scale n*err n) atTop (𝓝 0)) :
    Tendsto (fun n => scale n*max 0 (R n-single n)) atTop (𝓝 0) := by
  apply squeeze_zero' (hs.mono fun n h => mul_nonneg h (le_max_left _ _))
    (g := fun n => 2*(scale n*err n))
  · filter_upwards [bound,hs,he] with n b s e
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) s
  · simpa using small.const_mul 2

/-- A vanishing relative midpoint error yields a first-order risk ratio of
at most one whenever the single-split risk is eventually positive. -/
theorem asymptoticRelativeRisk {R single err : ℕ → ℝ}
    (bound : ∀ᶠ n in atTop,R n ≤ single n+2*err n)
    (pos : ∀ᶠ n in atTop,0<single n) (small : Tendsto (fun n => err n/single n) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,R n / single n ≤ 1+ε := by
  intro ε hε
  have limit := small.eventually_lt_const (show 0<ε/2 by linarith)
  filter_upwards [bound,pos,limit] with n bn hn lim
  apply (div_le_iff₀ hn).mpr
  have ratio := (div_lt_iff₀ hn).mp lim
  nlinarith

/-- The integrated relative bound for a growing collection of splits on
possibly different sample spaces. Positivity concerns the expected loss of
one split; the numerator measures the expected complementary midpoint error. -/
theorem relativeIntegratedRisk {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) {j : ℕ → ℕ} (hj : ∀ n,0<j n)
    (x : ∀ n,Ω n → Fin (2*j n) → ℝ) (π : ∀ n,Ω n → Equiv.Perm (Fin (2*j n)))
    (invol : ∀ n ω,Function.Involutive (π n ω)) (c r t : ∀ n,Ω n → ℝ)
    (pairs : ∀ n,∀ᵐ ω ∂μ n,∀ i,|(x n ω i+x n ω (π n ω i))/2-c n ω|≤r n ω)
    (mx : ∀ n,Measurable (x n)) (mt : ∀ n,Measurable (t n))
    (il : ∀ n i,Integrable (fun ω => |x n ω i-t n ω|) (μ n)) (ir : ∀ n,Integrable (r n) (μ n))
    (pos : ∀ᶠ n in atTop,0 < ∫ ω,average (fun i => |x n ω i-t n ω|) ∂μ n)
    (small : Tendsto (fun n => (∫ ω,r n ω ∂μ n)/(∫ ω,average (fun i => |x n ω i-t n ω|) ∂μ n)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,
      (∫ ω,|median (by have := hj n; omega) (x n ω)-t n ω| ∂μ n) /
        (∫ ω,average (fun i => |x n ω i-t n ω|) ∂μ n) ≤ 1+ε :=
  asymptoticRelativeRisk (.of_forall fun n =>
    expectedComplementaryRisk (μ n) (hj n) (x n) (π n) (invol n) (c n) (r n) (t n)
      (pairs n) (mx n) (mt n) (il n) (ir n)) pos small

end
end GenericML.MedianSplitSymmetry
