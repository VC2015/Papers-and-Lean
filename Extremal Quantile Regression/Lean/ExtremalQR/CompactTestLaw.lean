import ExtremalQR.ResnickCounts
import ExtremalQR.IntegralStep
import ExtremalQR.WindowIntegrals
open Filter Set MeasureTheory TopologicalSpace Topology
open scoped CompactlySupported BoundedContinuousFunction
namespace ExtremalQR.PointProcess
noncomputable section
variable {E : Type*} [TopologicalSpace E]

/-- A single basis window contains any fixed compact support if the
basis is closed under unions of two sets. -/
theorem compact_basis_window [Nonempty E] (B : Set (Set E)) (base : IsTopologicalBasis B)
    (union : ∀ A ∈ B, ∀ D ∈ B, A ∪ D ∈ B) (K : Set E) (hc : IsCompact K) :
    ∃ W ∈ B, K ⊆ W := by
  classical
  choose U hu using fun x : E => base.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  obtain ⟨s,cover⟩ := hc.elim_finite_subcover U (fun i => base.isOpen (hu i).1)
    (fun x _ => mem_iUnion.mpr ⟨x,(hu x).2.1⟩)
  let A := U (Classical.choice (inferInstance : Nonempty E))
  have cl (s : Finset E) : (A ∪ ⋃ i ∈ s, U i) ∈ B := by
    induction s using Finset.induction_on with
    | empty => simpa using (hu (Classical.choice (inferInstance : Nonempty E))).1
    | @insert a t _ ih =>
      rw [Finset.set_biUnion_insert,Set.union_left_comm]
      exact union _ (hu a).1 _ ih
  exact ⟨_,cl s,cover.trans subset_union_right⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space E]

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E] in
private theorem stepCount_ofFn {V : Type*} [AddCommMonoid V] (v : List (Set E × V)) (N : Set E → ℕ) :
    stepCount v N = (List.ofFn (fun i : Fin v.length => N (v.get i).1 • (v.get i).2)).sum := by
  unfold stepCount
  conv_lhs => rw [← List.ofFn_get v,List.map_ofFn]
  rfl

/-- Joint vague test integrals follow from joint laws of basis counts.
The approximation costs at most its mesh times the actual window count.
Only the first moments of that count need to converge. -/
theorem compact_test_law [Nonempty E] {Ω Ω' J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype J]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → VaguePointMeasure E) (Y : Ω' → VaguePointMeasure E) (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (compact : ∀ A ∈ B, IsCompact (closure A))
    (union : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B)
    (mx : ∀ n A, A ∈ B → Measurable (fun w => (X n w).count A)) (my : ∀ A ∈ B, Measurable (fun w => (Y w).count A))
    (ix : ∀ A ∈ B, ∀ᶠ n in atTop, Integrable (fun w => ((X n w).count A : ℝ)) P)
    (iy : ∀ A ∈ B, Integrable (fun w => ((Y w).count A : ℝ)) Q)
    (mean : ∀ A ∈ B, Tendsto (fun n => ∫ w, ((X n w).count A : ℝ) ∂P) atTop (𝓝 (∫ w, ((Y w).count A : ℝ) ∂Q)))
    (counts : ∀ (k : ℕ) (O : Fin k → Set E), (∀ j, O j ∈ B) → ∀ (f : (Fin k → ℕ) → ℝ) M, (∀ a, |f a| ≤ M) →
      Tendsto (fun n => ∫ w, f (fun j => (X n w).count (O j)) ∂P) atTop (𝓝 (∫ w, f (fun j => (Y w).count (O j)) ∂Q)))
    (t : J → E →C_c ℝ) (F : (J → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, F (fun j => (X n w).eval (t j)) ∂P) atTop (𝓝 (∫ w, F (fun j => (Y w).eval (t j)) ∂Q)) := by
  classical
  let g := fun (x : E) j => t j x
  let K := ⋃ j, tsupport (t j)
  have ck : IsCompact K := isCompact_iUnion fun j => (t j).hasCompactSupport
  obtain ⟨W,hw,ins⟩ := compact_basis_window B base union K ck
  have supp j : Function.support (t j) ⊆ K := (subset_tsupport _).trans (subset_iUnion (fun i => tsupport (t i)) j)
  have sg : Function.support g ⊆ K := by
    intro x hx
    by_contra no
    exact hx (funext fun j => not_ne_iff.mp fun hj => no (supp j hj))
  have cg : Continuous g := continuous_pi fun j => (t j).continuous
  obtain ⟨H,bnd⟩ := ck.exists_bound_of_continuousOn cg.continuousOn
  have point (x) : ‖g x‖ ≤ W.indicator (fun _ => max H 0) x := by
    by_cases hit : x ∈ K
    · simpa [indicator_of_mem (ins hit)] using (bnd _ hit).trans (le_max_left H 0)
    · have zero : g x = 0 := not_ne_iff.mp fun h => hit (sg h)
      by_cases w : x ∈ W <;> simp [zero,w]
  let val := fun (μ : VaguePointMeasure E) j => μ.eval (t j)
  have mval : Measurable val := measurable_pi_lambda _ fun j =>
    ((continuous_apply (t j)).comp VaguePointMeasure.continuous_eval).measurable
  have mw := (base.isOpen hw).measurableSet
  have vb (μ : VaguePointMeasure E) : ‖val μ‖ ≤ max H 0*(μ.count W:ℝ) := by
    simpa [val,basisStep,stepCount] using integral_vector_step_bound μ t W (compact W hw) mw (fun j => (supp j).trans ins)
      [] (by simp) (max H 0) (by simpa [g,basisStep] using point)
  let c := 1 + (∫ w, ((Y w).count W:ℝ) ∂Q)
  have cpos : 0 ≤ c := add_nonneg zero_le_one (integral_nonneg fun _ => Nat.cast_nonneg _)
  have less : (∫ w, ((Y w).count W:ℝ) ∂Q) < c := by dsimp [c]; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let tol := ε/(4*(1+c))
  have pt : 0 < tol := div_pos he (by positivity)
  have budget : tol+tol*c = ε/4 := by dsimp [tol]; field_simp; ring
  obtain ⟨η,hη,est⟩ := compact_test_estimate F (le_max_right H 0) pt
  obtain ⟨v,sets,acc⟩ := approximate_by_basis B base union W (base.isOpen hw) g cg K ck ins sg η hη
  let T := fun (z : Fin v.length → ℕ) => (List.ofFn fun i => z i • (v.get i).2).sum
  let o := fun i : Fin v.length => (v.get i).1
  have mem i : o i ∈ B := (sets _ (List.get_mem _ _)).1
  let z := fun (μ : VaguePointMeasure E) => T (fun i => μ.count (o i))
  have zv (μ : VaguePointMeasure E) : stepCount v μ.count = z μ := stepCount_ofFn v _
  have midway := counts v.length o mem (fun a => F (T a)) ‖F‖ (fun a => F.norm_coe_le_norm _)
  have err (μ : VaguePointMeasure E) : |F (val μ)-F (z μ)| ≤ tol+tol*(μ.count W:ℝ) := by
    apply est _ _ _ (Nat.cast_nonneg _) (vb μ)
    rw [← zv]
    exact integral_vector_step_bound μ t W (compact _ hw) mw (fun j => (supp j).trans ins) v
      (fun u hu => ⟨(base.isOpen (sets u hu).1).measurableSet,(sets u hu).2⟩) η acc
  have mzy : Measurable (fun w => z (Y w)) :=
    (measurable_of_countable T).comp (measurable_pi_lambda _ (fun i => my _ (mem i)))
  have mzx n : Measurable (fun w => z (X n w)) :=
    (measurable_of_countable T).comp (measurable_pi_lambda _ (fun i => mx n _ (mem i)))
  have re := integral_test_error Q F (mval.comp mY) mzy (iy _ hw) tol (fun w => err (Y w))
  have right := re.trans ((add_le_add_left (mul_le_mul_of_nonneg_left less.le pt.le) _).trans_eq budget)
  filter_upwards [(mean W hw).eventually_lt_const less,Metric.tendsto_nhds.mp midway (ε/3) (by positivity),ix _ hw] with n hn near hin
  have le := integral_test_error P F (mval.comp (mX n)) (mzx n) hin tol (fun w => err (X n w))
  have left := le.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hn.le pt.le) _).trans_eq budget)
  have tri := dist_triangle4 (∫ w, F (val (X n w)) ∂P) (∫ w, F (z (X n w)) ∂P)
    (∫ w, F (z (Y w)) ∂Q) (∫ w, F (val (Y w)) ∂Q)
  rw [dist_comm (∫ w, F (z (Y w)) ∂Q)] at tri
  change dist (∫ w, F (val (X n w)) ∂P) (∫ w, F (val (Y w)) ∂Q) < ε
  change dist (∫ w, F (z (X n w)) ∂P) (∫ w, F (z (Y w)) ∂Q) < ε/3 at near
  simp only [Real.dist_eq,Function.comp_apply] at tri near left right ⊢
  linarith only [tri,near,left,right,he]
end
end ExtremalQR.PointProcess
