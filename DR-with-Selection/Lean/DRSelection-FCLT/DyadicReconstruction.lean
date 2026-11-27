import GaussianDyadic

/-! The left endpoint of the level-m grid cell containing t provides a
staircase approximation. At refinement the endpoint moves by at most 31
fine edges. Summation of these successive changes gives uniform
convergence, and a pair of nearby points crosses at most one coarse edge. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

noncomputable section
namespace DRSelection.GaussianDyadic

abbrev Interval := Set.Icc (0:ℝ) 1

noncomputable def index (m : ℕ) (t : Interval) := ⌊(32:ℝ)^m * t.val⌋₊

noncomputable def staircase (z : ℝ → ℝ) (m : ℕ) (t : Interval) := z (grid m (index m t))

private theorem index_bounds (m : ℕ) (t : Interval) :
    (index m t : ℝ) ≤ (32:ℝ)^m*t.val ∧ (32:ℝ)^m*t.val < (index m t : ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) t.property.1),Nat.lt_floor_add_one _⟩

theorem index_le (m : ℕ) (t : Interval) : index m t ≤ 32^m := by
  apply Nat.floor_le_of_le
  push_cast
  simpa using mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ (32:ℝ)^m by positivity)

private theorem refine_index (m : ℕ) (t : Interval) :
    32*index m t ≤ index (m+1) t ∧ index (m+1) t ≤ 32*index m t+31 := by
  have a := index_bounds m t
  have b := index_bounds (m+1) t
  rw [pow_succ] at b
  have h₁ : (32:ℝ)*index m t < index (m+1) t + 1 := by linarith [a.1,b.2]
  have h₂ : (index (m+1) t : ℝ) < 32*index m t+32 := by linarith [a.2,b.1]
  have h₁' : 32*index m t < index (m+1) t+1 := by exact_mod_cast h₁
  have h₂' : index (m+1) t < 32*index m t+32 := by exact_mod_cast h₂
  omega

private theorem chain {z : ℕ → ℝ} {N : ℕ} {b : ℝ}
    (adj : ∀ j < N, dist (z j) (z (j+1)) ≤ b) {a e : ℕ} (ha : a ≤ e) (he : e ≤ N) :
    dist (z a) (z e) ≤ (e-a : ℕ)*b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := dist_le_range_sum_of_dist_le (f := fun i => z (a+i)) (d := fun _ => b) r
    (fun {i} hi => by simpa [Nat.add_assoc] using adj (a+i) (by omega))
  simpa using h

private theorem step_bound (z : ℝ → ℝ) (m : ℕ)
    (h : ∀ j : Fin (32^(m+1)), |z (grid (m+1) (j.val+1)) - z (grid (m+1) j)| ≤ (1/2:ℝ)^(m+1))
    (t : Interval) :
    dist (staircase z m t) (staircase z (m+1) t) ≤ 32*(1/2:ℝ)^m := by
  let a := 32*index m t
  let e := index (m+1) t
  have ref := refine_index m t
  have same : grid (m+1) a = grid m (index m t) := by
    dsimp [grid,a]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hb := chain (z := fun j => z (grid (m+1) j)) (N := 32^(m+1))
    (b := (1/2:ℝ)^(m+1)) (fun j hj => by
      rw [Real.dist_eq,abs_sub_comm]
      exact h ⟨j,hj⟩) ref.1 (index_le (m+1) t)
  change dist (z (grid (m+1) a)) (z (grid (m+1) e)) ≤ (e-a : ℕ)*(1/2:ℝ)^(m+1) at hb
  rw [same] at hb
  have ht : ((e-a : ℕ) : ℝ) ≤ 32 := by
    have lt : e-a ≤ 32 := by dsimp [a,e]; omega
    exact_mod_cast lt
  apply hb.trans
  calc
    _ ≤ 32*(1/2:ℝ)^(m+1) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ _ := by rw [pow_succ]; linarith [show 0 ≤ (1/2:ℝ)^m by positivity]

private theorem near_index (m : ℕ) (s t : Interval) (h : dist s t < 1 / (32:ℝ)^m) :
    index m t ≤ index m s+1 := by
  change |(s:ℝ) - (t:ℝ)| < _ at h
  have h₁ : ((t:ℝ) - s)*(32:ℝ)^m < 1 := (lt_div_iff₀ (by positivity)).mp (by
    rw [abs_sub_comm] at h
    exact (le_abs_self _).trans_lt h)
  have h₂ : (index m t : ℝ) < index m s+2 := by
    linarith [(index_bounds m t).1,(index_bounds m s).2]
  have h₃ : index m t < index m s+2 := by exact_mod_cast h₂
  omega

private theorem near_stair (z : ℝ → ℝ) (m : ℕ)
    (adj : ∀ j : Fin (32^m), |z (grid m (j.val+1)) - z (grid m j)| ≤ (1/2:ℝ)^m)
    (s t : Interval) (h : dist s t < 1 / (32:ℝ)^m) :
    dist (staircase z m s) (staircase z m t) ≤ (1/2:ℝ)^m := by
  wlog hs : index m s ≤ index m t generalizing s t
  · rw [dist_comm]
    exact this t s (by rwa [dist_comm]) (le_of_not_ge hs)
  have near := near_index m s t h
  obtain he | he := eq_or_lt_of_le hs
  · simp [staircase,he]
  · have hj : index m t = index m s + 1 := by omega
    have valid := index_le m t
    have hcall := adj ⟨index m s,by omega⟩
    rw [Real.dist_eq,abs_sub_comm]
    simpa [staircase,hj] using hcall

/-- Adjacent-increment control on the nested grids gives a uniformly
continuous reconstruction and a simultaneous geometric bound for all
arguments of the interval. No continuity of z is assumed. -/
theorem reconstruct (z : ℝ → ℝ) (M : ℕ)
    (adj : ∀ m ≥ M, ∀ j : Fin (32^m), |z (grid m (j.val+1)) - z (grid m j)| ≤ (1/2:ℝ)^m) :
    ∃ f : C(Interval, ℝ), ∀ n t, dist (staircase z (M+n) t) (f t) ≤ 64*(1/2:ℝ)^n := by
  have rate n : (1/2:ℝ)^(M+n) ≤ (1/2:ℝ)^n := by
    rw [pow_add]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hstep (t : Interval) (n : ℕ) :
      dist (staircase z (M+n) t) (staircase z (M+(n+1)) t) ≤ 32*(1/2:ℝ)^n :=
    (step_bound z (M+n) (adj _ (by omega)) t).trans (mul_le_mul_of_nonneg_left (rate n) (by norm_num))
  have hf (t : Interval) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) 32 (by norm_num) (hstep t))
  choose f hf using hf
  have err n t : dist (staircase z (M+n) t) (f t) ≤ 64*(1/2:ℝ)^n := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) 32 (by norm_num) (hstep t) (hf t) n
    calc _ ≤ _ := h
         _ = _ := by ring
  refine ⟨⟨f,UniformContinuous.continuous ?_⟩,err⟩
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have hh : Tendsto (fun n : ℕ => 129*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 129
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const hε).exists
  refine ⟨1/(32:ℝ)^(M+n),by positivity,fun {s t} hst => ?_⟩
  have he := dist_triangle (f s) (staircase z (M+n) s) (f t)
  have he' := dist_triangle (staircase z (M+n) s) (staircase z (M+n) t) (f t)
  have hs := err n s
  rw [dist_comm] at hs
  have hn' := near_stair z (M+n) (adj _ (by omega)) s t hst
  linarith [err n t,rate n]

end DRSelection.GaussianDyadic
