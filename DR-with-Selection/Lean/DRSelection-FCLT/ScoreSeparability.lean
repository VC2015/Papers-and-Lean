import ScoreMetric
import SignSymmetrization
import Mathlib.Topology.Instances.Rat

/-! To detect a strict empirical score fluctuation it suffices to inspect
rational parameters and thresholds. The threshold approaches from the right
because a selected observation at the threshold belongs to the lower cell.
This choice also preserves atoms of the population law after centering.
-/

open MeasureTheory Filter Set
open scoped Topology
open DRSelection.FCLT.Brackets DRSelection.Empirical

noncomputable section

namespace DRSelection.FCLT.Chaining

abbrev UnitRat := Set.Icc (0:ℚ) 1
abbrev ScoreGrid (d : ℕ) := (Fin d → UnitRat) × UnitRat

private theorem realRat_mem (q : UnitRat) : (q.val : ℝ) ∈ Icc 0 1 :=
  ⟨by exact_mod_cast q.property.1,by exact_mod_cast q.property.2⟩

noncomputable def gridScoreIndex {d : ℕ} (q : ScoreGrid d) : ScoreIndex d :=
  (⟨fun j => ((q.1 j).val : ℝ),fun j => realRat_mem (q.1 j)⟩,(q.2.val : ℝ))

/-- Rounding from above leaves the right endpoint in every approximation. -/
private theorem right_rational {y : ℝ} (hy : y ∈ Icc 0 1) {e : ℝ} (he : 0 < e) :
    ∃ q : UnitRat, y ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ y+e := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · exact ⟨⟨1,by norm_num⟩,by norm_num,by norm_num; linarith⟩
  · obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (lt_min hy1 (lt_add_of_pos_right y he))
    have q0 : (0:ℝ) ≤ q := hy.1.trans h₀.le
    have q1 : (q:ℝ) ≤ 1 := h₁.le.trans (min_le_left _ _)
    exact ⟨⟨q,by exact_mod_cast q0,by exact_mod_cast q1⟩,h₀.le,h₁.le.trans (min_le_right _ _)⟩

private noncomputable def mesh (n : ℕ) : ℝ := (1/32:ℝ)^n
private theorem mesh_pos (n : ℕ) : 0 < mesh n := pow_pos (by norm_num) n
private theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

noncomputable def rationalApprox {d : ℕ} (t : ScoreIndex d) (ht : t.2 ∈ Icc 0 1) (n : ℕ) : ScoreGrid d :=
  (fun j => (right_rational (t.1.property j) (mesh_pos n)).choose,
    (right_rational ht (mesh_pos n)).choose)

private theorem approx_cut {d : ℕ} (t : ScoreIndex d) (ht : t.2 ∈ Icc 0 1) (n : ℕ) :
    t.2 ≤ (gridScoreIndex (rationalApprox t ht n)).2 ∧
      (gridScoreIndex (rationalApprox t ht n)).2 ≤ t.2+mesh n :=
  (right_rational ht (mesh_pos n)).choose_spec

private theorem approx_coord {d : ℕ} (t : ScoreIndex d) (ht : t.2 ∈ Icc 0 1)
    (n : ℕ) (j : Fin d) :
    t.1.val j ≤ (gridScoreIndex (rationalApprox t ht n)).1.val j ∧
      (gridScoreIndex (rationalApprox t ht n)).1.val j ≤ t.1.val j+mesh n :=
  (right_rational (t.1.property j) (mesh_pos n)).choose_spec

theorem rationalApprox_upper_endpoint {d : ℕ} (t : ScoreIndex d) (ht : t.2 ∈ Icc 0 1)
    (hy : t.2 = 1) (n : ℕ) : (gridScoreIndex (rationalApprox t ht n)).2 = 1 := by
  have upper := (realRat_mem (rationalApprox t ht n).2).2
  exact le_antisymm upper (by simpa only [hy] using (approx_cut t ht n).1)

theorem nearby_rationalApprox {d : ℕ} {t s : ScoreIndex d} {h r : ℝ} (near : nearby h t s)
    (slack : h < r) :
    ∀ᶠ n in atTop, nearby r (gridScoreIndex (rationalApprox t near.1 n))
      (gridScoreIndex (rationalApprox s near.2.1 n)) := by
  have bound := mesh_zero.eventually_lt_const (sub_pos.mpr slack)
  filter_upwards [bound] with n hn
  refine ⟨realRat_mem _,realRat_mem _,?_,fun j => ?_⟩
  · have ha := approx_cut t near.1 n
    have hb := approx_cut s near.2.1 n
    have hc := abs_le.mp near.2.2.1
    exact abs_le.mpr ⟨by linarith [ha.1,hb.2,hc.1],by linarith [ha.2,hb.1,hc.2]⟩
  · have ha := approx_coord t near.1 n j
    have hb := approx_coord s near.2.1 n j
    have hc := abs_le.mp (near.2.2.2 j)
    exact abs_le.mpr ⟨by linarith [ha.1,hb.2,hc.1],by linarith [ha.2,hb.1,hc.2]⟩

variable {W : Type*} {d : ℕ}
variable (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)

noncomputable def scoreAt (t : ScoreIndex d) (z : W) : ℝ := marked (a t.1.val) (b t.1.val) D Y t.2 z

noncomputable def scoreDifference (t s : ScoreIndex d) (z : W) : ℝ := scoreAt a b D Y t z - scoreAt a b D Y s z

/-- The parameter modulus used in the empirical score metric and bracket bounds. -/
noncomputable def ScoreLipschitz (L : ℝ) : Prop :=
  ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
    ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
      |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e

/-- The score converges at each observation, including any atom at the
limiting threshold. This step needs no continuity assumption on the outcome law. -/
theorem scoreAt_rationalApprox {L : ℝ} (lip : ScoreLipschitz a b L)
    (t : ScoreIndex d) (ht : t.2 ∈ Icc 0 1) (z : W) :
    Tendsto (fun n => scoreAt a b D Y (gridScoreIndex (rationalApprox t ht n)) z) atTop
      (𝓝 (scoreAt a b D Y t z)) := by
  classical
  let q n := gridScoreIndex (rationalApprox t ht n)
  have coord (n i) : |(q n).1.val i-t.1.val i| ≤ mesh n := by
    have hh := approx_coord t ht n i
    rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
    linarith [hh.2]
  have marks n := lip (q n).1.val t.1.val (q n).1.property t.1.property _ (mesh_pos n).le (coord n) z
  have zero : Tendsto (fun n => L*mesh n) atTop (𝓝 0) := by simpa using mesh_zero.const_mul L
  have ca : Tendsto (fun n => a (q n).1.val z) atTop (𝓝 (a t.1.val z)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (marks n).1) zero)
  have cb : Tendsto (fun n => b (q n).1.val z) atTop (𝓝 (b t.1.val z)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (marks n).2) zero)
  change Tendsto (fun n => a (q n).1.val z + if z ∈ D ∧ Y z ≤ (q n).2 then b (q n).1.val z else 0) atTop
    (𝓝 (a t.1.val z + if z ∈ D ∧ Y z ≤ t.2 then b t.1.val z else 0))
  by_cases h : z ∈ D ∧ Y z ≤ t.2
  · have hq n : z ∈ D ∧ Y z ≤ (q n).2 := ⟨h.1,h.2.trans (approx_cut t ht n).1⟩
    simpa only [if_pos h,if_pos (hq _)] using ca.add cb
  · rw [if_neg h,add_zero]
    apply ca.congr'
    by_cases hd : z ∈ D
    · have hy : t.2 < Y z := lt_of_not_ge fun h' => h ⟨hd,h'⟩
      filter_upwards [mesh_zero.eventually_lt_const (sub_pos.mpr hy)] with n hn
      have hq : ¬ (z ∈ D ∧ Y z ≤ (q n).2) := fun h' => by
        have hc := (approx_cut t ht n).2
        change (q n).2 ≤ t.2+mesh n at hc
        linarith [h'.2]
      simp [hq]
    · exact .of_forall (fun _ => by simp [hd])

/-- A difference is bounded even if the smooth score has a common
unbounded component across the box. It cancels in the parameter difference. -/
theorem scoreDifference_bound {B L : ℝ} (hB : 0 ≤ B) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (t s : ScoreIndex d) (w : W) : |scoreDifference a b D Y t s w| ≤ L+2*B := by
  classical
  have box i : |t.1.val i-s.1.val i| ≤ 1 := by
    have h₁ := t.1.property i
    have h₂ := s.1.property i
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  have coeff := (lip _ _ t.1.property s.1.property 1 zero_le_one box w).1
  rw [mul_one] at coeff
  let jump (u : ScoreIndex d) := if w ∈ D ∧ Y w ≤ u.2 then b u.1.val w else 0
  have hj (u : ScoreIndex d) : |jump u| ≤ B := by
    dsimp only [jump]
    split_ifs with h
    · exact bound _ u.1.property w h.1
    · simpa using hB
  change |(a t.1.val w + jump t) - (a s.1.val w + jump s)| ≤ _
  have hc := abs_le.mp coeff
  have ht := abs_le.mp (hj t)
  have hs := abs_le.mp (hj s)
  exact abs_le.mpr ⟨by linarith [ht.1,hs.2,hc.1],by linarith [ht.2,hs.1,hc.2]⟩

variable [MeasurableSpace W]

theorem measurable_scoreDifference (hD : MeasurableSet D) (hY : Measurable Y)
    (meas : ∀ x, Measurable (a x) ∧ Measurable (b x)) (t s : ScoreIndex d) :
    Measurable (scoreDifference a b D Y t s) := by
  classical
  have one (u : ScoreIndex d) : Measurable (scoreAt a b D Y u) :=
    (meas _).1.add (Measurable.ite (hD.inter (measurableSet_le hY measurable_const))
      (meas _).2 measurable_const)
  exact (one t).sub (one s)

/-- Both empirical signed sums and their population centers converge under
the same approximation. The multipliers, sample and scale are arbitrary. -/
theorem centered_pairs_rationalApprox (P : Measure W) [IsFiniteMeasure P]
    {L B : ℝ} (hB : 0 ≤ B) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hD : MeasurableSet D) (hY : Measurable Y) (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    {n : ℕ} (c center : ℝ) (weights : Fin n → ℝ) (x : Fin n → W)
    (t s : ScoreIndex d) (ht : t.2 ∈ Icc 0 1) (hs : s.2 ∈ Icc 0 1) :
    let T := fun (u v : ScoreIndex d) => signedSum c weights (scoreDifference a b D Y u v) x -
      center * (∫ z, scoreDifference a b D Y u v z ∂P)
    Tendsto (fun m => T (gridScoreIndex (rationalApprox t ht m)) (gridScoreIndex (rationalApprox s hs m)))
      atTop (𝓝 (T t s)) := by
  let p m := gridScoreIndex (rationalApprox t ht m)
  let q m := gridScoreIndex (rationalApprox s hs m)
  have each z : Tendsto (fun m => scoreDifference a b D Y (p m) (q m) z) atTop
      (𝓝 (scoreDifference a b D Y t s z)) :=
    (scoreAt_rationalApprox a b D Y lip t ht z).sub (scoreAt_rationalApprox a b D Y lip s hs z)
  have integrals : Tendsto (fun m => ∫ z, scoreDifference a b D Y (p m) (q m) z ∂P) atTop
      (𝓝 (∫ z, scoreDifference a b D Y t s z ∂P)) :=
    tendsto_integral_filter_of_norm_le_const
      (.of_forall fun m => (measurable_scoreDifference a b D Y hD hY meas _ _).aestronglyMeasurable)
      ⟨L+2*B,.of_forall fun m => ae_of_all P (scoreDifference_bound a b D Y hB lip bound _ _)⟩
      (ae_of_all P each)
  exact ((tendsto_finset_sum _ (fun i _ => (each (x i)).const_mul (weights i))).const_mul c).sub
    (integrals.const_mul center)

abbrev LocalGridPairs (d : ℕ) (r : ℝ) :=
  {p : ScoreGrid d × ScoreGrid d // nearby r (gridScoreIndex p.1) (gridScoreIndex p.2)}

/-- A fluctuation reaching ε at any pair with radius h is detected by a
rational pair at any larger radius r and any smaller tolerance ε'. -/
theorem localized_score_subset (P : Measure W) [IsFiniteMeasure P]
    {L B : ℝ} (hB : 0 ≤ B) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hD : MeasurableSet D) (hY : Measurable Y) (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    {n : ℕ} (c center : ℝ) (weights : Fin n → ℝ) {h r ε ε' : ℝ} (hr : h < r) (hε : ε' < ε) :
    let T := fun (u v : ScoreIndex d) (x : Fin n → W) =>
      signedSum c weights (scoreDifference a b D Y u v) x - center * (∫ z, scoreDifference a b D Y u v z ∂P)
    {x | ∃ t s, nearby h t s ∧ ε ≤ |T t s x|} ⊆
      {x | ∃ p : LocalGridPairs d r, ε' < |T (gridScoreIndex p.val.1) (gridScoreIndex p.val.2) x|} := by
  intro T x hx
  obtain ⟨t,s,hn,hbig⟩ := hx
  have limit := centered_pairs_rationalApprox a b D Y P hB lip bound hD hY meas c center weights x t s hn.1 hn.2.1
  have exceeds := limit.abs.eventually_const_lt (hε.trans_le hbig)
  obtain ⟨m,hnear,hh⟩ := ((nearby_rationalApprox hn hr).and exceeds).exists
  exact ⟨⟨(rationalApprox t hn.1 m,rationalApprox s hn.2.1 m),hnear⟩,hh⟩

/-- Inside an open parameter neighborhood the exact strict exceedance event is
countably determined. The intermediate radius keeps both rounded indices
inside the original neighborhood. -/
theorem open_score_exceeds_iff (P : Measure W) [IsFiniteMeasure P]
    {L B : ℝ} (hB : 0 ≤ B) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hD : MeasurableSet D) (hY : Measurable Y) (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    {n : ℕ} (c center : ℝ) (weights : Fin n → ℝ) (x : Fin n → W) (r ε : ℝ) :
    let T := fun (u v : ScoreIndex d) => signedSum c weights (scoreDifference a b D Y u v) x -
      center * (∫ z, scoreDifference a b D Y u v z ∂P)
    (∃ t s h, h < r ∧ nearby h t s ∧ ε < |T t s|) ↔
      ∃ p q : ScoreGrid d, (∃ h < r, nearby h (gridScoreIndex p) (gridScoreIndex q)) ∧
        ε < |T (gridScoreIndex p) (gridScoreIndex q)| := by
  intro T
  constructor
  · rintro ⟨t, s, h, hr, hn, hbig⟩
    obtain ⟨k, hk₁, hk₂⟩ := exists_between hr
    have limit := centered_pairs_rationalApprox a b D Y P hB lip bound hD hY meas c center weights x t s hn.1 hn.2.1
    have exceeds := limit.abs.eventually_const_lt hbig
    obtain ⟨m, hnear, hh⟩ := ((nearby_rationalApprox hn hk₁).and exceeds).exists
    exact ⟨_, _, ⟨k, hk₂, hnear⟩, hh⟩
  · rintro ⟨p, q, ⟨k, hkr, hn⟩, hbig⟩
    exact ⟨_, _, k, hkr, hn, hbig⟩

/-- Consequently the strict localized oscillation event is measurable
for the product σ-algebra on a finite sample. -/
theorem measurableSet_open_score_exceeds (P : Measure W) [IsFiniteMeasure P]
    {L B : ℝ} (hB : 0 ≤ B) (lip : ScoreLipschitz a b L)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (hD : MeasurableSet D) (hY : Measurable Y) (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    {n : ℕ} (c center : ℝ) (weights : Fin n → ℝ) (r ε : ℝ) :
    let T := fun (u v : ScoreIndex d) (x : Fin n → W) =>
      signedSum c weights (scoreDifference a b D Y u v) x - center * (∫ z, scoreDifference a b D Y u v z ∂P)
    MeasurableSet {x | ∃ t s h, h < r ∧ nearby h t s ∧ ε < |T t s x|} := by
  intro T
  let E (p q : ScoreGrid d) := {x : Fin n → W |
    (∃ h < r, nearby h (gridScoreIndex p) (gridScoreIndex q)) ∧
      ε < |T (gridScoreIndex p) (gridScoreIndex q) x|}
  have sets : {x | ∃ t s h, h < r ∧ nearby h t s ∧ ε < |T t s x|} = ⋃ p, ⋃ q, E p q := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    exact open_score_exceeds_iff a b D Y P hB lip bound hD hY meas c center weights x r ε
  rw [sets]
  refine MeasurableSet.iUnion (fun p => MeasurableSet.iUnion (fun q => ?_))
  by_cases hpq : ∃ h < r, nearby h (gridScoreIndex p) (gridScoreIndex q)
  · simp only [E, hpq, true_and]
    apply measurableSet_lt measurable_const
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
      ((measurable_scoreDifference a b D Y hD hY meas _ _).comp (measurable_pi_apply i)))
  · simp [E, hpq]

end DRSelection.FCLT.Chaining
