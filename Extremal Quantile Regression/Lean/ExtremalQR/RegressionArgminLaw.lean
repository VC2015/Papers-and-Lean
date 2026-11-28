import ExtremalQR.CriterionTransfer
import ExtremalQR.DenseArgmin
import Mathlib.Topology.Metrizable.Urysohn

/-! The convexity lemma used after (9.33), in joint form. Finite-dimensional
evaluations may converge to infinity. A finite simplex or cube of interior
tests supplies the bounded ball on each limit path. -/
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal
namespace ExtremalQR.Extreme

theorem joint_argmin_of_dense_laws {Ω Ω' E ι : Type*} {l : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω')
    (q : ℕ → Ω → Fin l → E → ℝ) (part : Ω' → Fin l → ι → E → ℝ)
    (Q : Ω' → Fin l → E → EReal) (x : ℕ → Ω → Fin l → E) (c : Ω' → Fin l → E)
    (mx : ∀ n, AEMeasurable (x n) P) (mc : AEMeasurable c R)
    (design : ℕ → Fin l × E)
    (dense : ∀ i, Dense {z | ∃ j, design j = (i,z)})
    (sample : ∀ n, ∀ᵐ w ∂P.toMeasure, ∀ i, ConvexOn ℝ univ (q n w i) ∧
      ∀ z, q n w i (x n w i) ≤ q n w i z)
    (limit : ∀ᵐ w ∂ R.toMeasure, ∀ i,
      (∀ z, Q w i z = ⨆ j, (part w i j z : EReal)) ∧
      (∀ j, Continuous (part w i j)) ∧ (∀ j, ConvexOn ℝ univ (part w i j)) ∧
      (∃ b : ℝ, Q w i (c w i) = b) ∧ (∀ z, z ≠ c w i → Q w i (c w i) < Q w i z) ∧
      ∃ (J : Finset ℕ) (a : E) (r M : ℝ), 0 < r ∧
        ball a r ⊆ convexHull ℝ ((fun j => (design j).2) '' (J : Set ℕ)) ∧
        ∀ j ∈ J, (design j).1 = i ∧ Q w i (design j).2 < M)
    (finiteLaw : ∀ m (U : Set (Fin m → EReal)), IsOpen U →
      (R : Measure Ω') {w | (fun j : Fin m => Q w (design j).1 (design j).2) ∈ U} ≤
      liminf (fun n => (P : Measure Ω) {w | (fun j : Fin m =>
        (q n w (design j).1 (design j).2 : EReal)) ∈ U}) atTop) :
    Tendsto (fun n => P.map (mx n)) atTop (𝓝 (R.map mc)) := by
  classical
  letI := metrizableSpaceMetric EReal
  apply selection_law_of_finite_tests P R (fun n w j => (q n w (design j).1 (design j).2 : EReal))
    (fun w j => Q w (design j).1 (design j).2) x c mx mc _ sample finiteLaw
  filter_upwards [limit] with w hw
  intro n u hn good vals
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨repr,cont,conv,⟨b,hb⟩,uniq,J,a,r,M,hr,hull,test⟩ := hw i
  let pts := (fun j => (design j).2) '' (J : Set ℕ)
  have extend (f : E → ℝ) (cf : ConvexOn ℝ univ f) (vertex : ∀ j ∈ J, f (design j).2 ≤ M) :
      ∀ z ∈ ball a r, f z ≤ M := by
    have incl : pts ⊆ {z | z ∈ (univ : Set E) ∧ f z ≤ M} := by
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨mem_univ _,vertex j hj⟩
    exact fun z hz => (convexHull_min incl (cf.convex_le M) (hull hz)).2
  have bound (z) (hz : z ∈ ball a r) : Q w i z ≤ M := by
    rw [repr]
    apply iSup_le
    intro k
    apply EReal.coe_le_coe_iff.mpr
    apply extend _ (conv k) _ z hz
    intro j hj
    apply EReal.coe_le_coe_iff.mp
    exact (le_iSup (fun k => (part w i k (design j).2 : EReal)) k).trans
      ((repr _).ge.trans (test j hj).2.le)
  have upper : ∀ᶠ k in atTop, ∀ z ∈ ball a r, q (n k) (u k) i z ≤ M := by
    have h : ∀ᶠ k in atTop, ∀ j ∈ J, q (n k) (u k) i (design j).2 ≤ M := by
      rw [Filter.eventually_all_finset]
      intro j hj
      have hv := vals j
      rw [(test j hj).1] at hv
      exact (hv.eventually_lt_const (test j hj).2).mono fun _ hk => (EReal.coe_lt_coe_iff.mp hk).le
    exact h.mono fun k hk => extend _ (good k i).1 hk
  apply dense_convex_argmin _ _ _ repr cont conv (fun k => (good k i).1) _ (dense i) _ a r M hr
    bound upper _ b hb uniq _ (fun k => (good k i).2)
  rintro z ⟨j,hj⟩
  simpa only [hj] using vals j

end ExtremalQR.Extreme
