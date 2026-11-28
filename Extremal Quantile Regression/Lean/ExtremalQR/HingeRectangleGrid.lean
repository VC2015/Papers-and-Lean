import ExtremalQR.RegressionStepIntegrals
import ExtremalQR.Extreme

/-! Approximation on a response chart interval by the marked rectangles
tested in the sampling clause of Theorem 4.1. The design law may have atoms. -/
open Set MeasureTheory Metric
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem mark_partition {D : Type*} [PseudoMetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (c : Fin k → D) (B : Fin k → Set D),
      (∀ j, MeasurableSet (B j)) ∧ Pairwise (Function.onFun Disjoint B) ∧
      (∀ x, ∃ j, x ∈ B j) ∧ ∀ j x, x ∈ B j → dist x (c j) < r := by
  classical
  obtain ⟨t,cover⟩ := CompactSpace.elim_nhds_subcover (fun x : D => ball x r) (fun x => ball_mem_nhds x hr)
  let e := Fintype.equivFin (↑t : Type _)
  let c := fun i => (e.symm i).val
  let A := fun i => ball (c i) r
  refine ⟨_,c,disjointed A,?_,disjoint_disjointed A,?_,fun j _ hx => disjointed_le A j hx⟩
  · intro i
    rw [disjointed_apply,Finset.sup_eq_iSup]
    exact measurableSet_ball.diff (MeasurableSet.biUnion (Finset.Iio i).countable_toSet (fun j _ => measurableSet_ball))
  · intro x
    apply mem_iUnion.mp
    rw [iUnion_disjointed]
    have h : x ∈ ⋃ z ∈ t, ball z r := by rw [cover]; trivial
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨e ⟨z,hz⟩,by simpa [A,c] using h⟩

/-- A continuous vector test on a closed chart interval has a uniform
approximation on its half-open interior by disjoint marked rectangles.
The step function vanishes on the complement of that half-open interval. -/
theorem chart_rectangle_approx {D V : Type*} [PseudoMetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup V]
    (h : ℝ → ℝ) (mh : StrictMono h) (ch : Continuous h) {l u : ℝ} (lu : l < u)
    (g : ℝ × D → V) (cg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ (n k : ℕ) (b : Fin n × Fin k → MarkedBand D) (v : Fin n × Fin k → V),
      Pairwise (fun i j => Disjoint ((b i).region h) ((b j).region h)) ∧
      (∀ j, (b j).hi ≤ u) ∧ ∀ z, ‖((Ioc (h l) (h u) ×ˢ univ : Set (ℝ × D)).indicator g z) - bandStep b h v z‖ ≤
        (Ioc (h l) (h u)).indicator (fun _ => ε) z.1 := by
  classical
  let W := Icc l u ×ˢ (univ : Set D)
  let G := fun z : ℝ × D => g (h z.1,z.2)
  have cG : Continuous G := cg.comp ((ch.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨r,hr,close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set D))).uniformContinuousOn_of_continuous cG.continuousOn) ε he
  obtain ⟨k,c,B,mB,dis,cover,diam⟩ := mark_partition (D := D) hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-l)/r)
  let N := n+1
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  let d := (u-l)/(N:ℝ)
  have dp : 0 < d := div_pos (sub_pos.mpr lu) hN
  have dr : d < r := by
    apply (div_lt_iff₀ hN).mpr
    have h' : (u-l)/r < (N:ℝ) := hn.trans (by simp [N])
    linarith [(div_lt_iff₀ hr).mp h']
  let a := fun i : ℕ => l+(i:ℝ)*d
  have a0 : a 0 = l := by simp [a]
  have aN : a N = u := by dsimp [a,d]; field_simp
  have inc : StrictMono a := fun i j hij => add_lt_add_left (mul_lt_mul_of_pos_right (by exact_mod_cast hij) dp) _
  let b := fun p : Fin N × Fin k => (⟨a (p.1.val+1),some (a p.1),by
    intro t ht; cases ht; exact inc.monotone (Nat.le_succ _),B p.2,mB p.2⟩ : MarkedBand D)
  have mem (p : Fin N × Fin k) (z : ℝ × D) : z ∈ (b p).region h ↔
      z.1 ∈ Ioc (h (a p.1)) (h (a (p.1.val+1))) ∧ z.2 ∈ B p.2 := by
    change ((_ ∧ _) ∧ ¬ (_ ∧ _)) ↔ ((_ ∧ _) ∧ _)
    constructor
    · rintro ⟨⟨hu,hB⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun hl => hn ⟨hl,hB⟩),hu⟩,hB⟩
    · rintro ⟨⟨hl,hu⟩,hB⟩
      exact ⟨⟨hu,hB⟩,fun hn => (not_le_of_gt hl) hn.1⟩
  have sep : Pairwise (fun i j => Disjoint ((b i).region h) ((b j).region h)) := by
    intro p q ne
    apply Set.disjoint_left.mpr
    intro z hp hq
    obtain ⟨hp,bp⟩ := (mem p z).mp hp
    obtain ⟨hq,bq⟩ := (mem q z).mp hq
    by_cases e : p.2 = q.2
    · have neq : p.1 ≠ q.1 := fun eq => ne (Prod.ext eq e)
      rcases lt_or_gt_of_ne neq with lt | gt
      · exact (not_lt_of_ge (hp.2.trans (mh.monotone (inc.monotone (Nat.succ_le_of_lt lt))))) hq.1
      · exact (not_lt_of_ge (hq.2.trans (mh.monotone (inc.monotone (Nat.succ_le_of_lt gt))))) hp.1
    · exact Set.disjoint_left.mp (dis e) bp bq
  let v := fun p : Fin N × Fin k => G (a (p.1.val+1),c p.2)
  refine ⟨N,k,b,v,sep,fun j => aN ▸ inc.monotone j.1.isLt,?_⟩
  intro z
  by_cases hit : z.1 ∈ Ioc (h l) (h u)
  · have ht : z.1 ∈ Ioc ((h ∘ a) 0) ((h ∘ a) N) := by simpa [a0,aN] using hit
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N (h ∘ a) ht)
    have iN := Finset.mem_range.mp hi
    obtain ⟨j,hj⟩ := cover z.2
    let p : Fin N × Fin k := (⟨i,iN⟩,j)
    have hp := (mem p z).mpr ⟨hi',hj⟩
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (inc.monotone (Nat.le_succ i)) ch.continuousOn
      (show z.1 ∈ Icc (h (a i)) (h (a (i+1))) from ⟨hi'.1.le,hi'.2⟩)
    have L : l ≤ a i := a0 ▸ inc.monotone (Nat.zero_le i)
    have U : a (i+1) ≤ u := aN ▸ inc.monotone iN
    have near : dist s (a (i+1)) < r := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
      have eq : a (i+1) = a i+d := by simp [a,add_mul]; ring
      linarith [hs.1]
    have err := close (s,z.2) ⟨⟨L.trans hs.1,hs.2.trans U⟩,trivial⟩
      (a (i+1),c j) ⟨⟨L.trans (inc.monotone (Nat.le_succ _)),U⟩,trivial⟩
      (show dist (s,z.2) (a (i+1),c j) < r from max_lt near (diam j _ hj))
    have hz : z ∈ Ioc (h l) (h u) ×ˢ (univ : Set D) := ⟨hit,trivial⟩
    rw [indicator_of_mem hz,indicator_of_mem hit,bandStep,Finset.sum_eq_single p,indicator_of_mem hp]
    · simpa only [G,v,p,hs',Prod.mk.eta,dist_eq_norm] using err.le
    · intro q _ neq
      exact indicator_of_not_mem (fun hq => Set.disjoint_left.mp (sep neq) hq hp) _
    · simp
  · have none (p : Fin N × Fin k) : z ∉ (b p).region h := by
      intro hz
      have ht := ((mem p z).mp hz).1
      exact hit ⟨lt_of_le_of_lt (mh.monotone (a0 ▸ inc.monotone (Nat.zero_le p.1.val))) ht.1,
        ht.2.trans (mh.monotone (aN ▸ inc.monotone p.1.isLt))⟩
    have hz : z ∉ Ioc (h l) (h u) ×ˢ (univ : Set D) := fun h => hit h.1
    simp [hz,hit,bandStep,none]
end
end ExtremalQR.PointProcess
