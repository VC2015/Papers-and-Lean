import ExtremalQR.CenteredRareScores
open Filter Set MeasureTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

/-- Second factorial moment of the number of hits in a finite block.
Only the distinct-time joint probabilities enter this estimate. -/
private theorem block_collision {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ) (A : ℕ → Set Ω) (ma : ∀ i, MeasurableSet (A i)) (u : ℝ) (hu : 0 ≤ u)
    (pair : ∀ i < b, ∀ j < b, i ≠ j → P.real (A i ∩ A j) ≤ u) :
    let N := fun w => ((Finset.range b).filter fun i => w ∈ A i).card
    Integrable (fun w => (N w:ℝ)*(N w-1:ℝ)) P ∧
      (∫ w, (N w:ℝ)*(N w-1:ℝ) ∂P) ≤ (b:ℝ)^2*u := by
  classical
  intro N
  let I := fun i => (A i).indicator (fun _ => (1:ℝ))
  have count w : (N w:ℝ) = ∑ i ∈ Finset.range b, I i w := by
    simp [N,I,Set.indicator,Finset.sum_boole]
  let V := fun i j => if i=j then fun _ : Ω => (0:ℝ) else (A i ∩ A j).indicator (fun _ => (1:ℝ))
  have iv i j : Integrable (V i j) P := by
    dsimp only [V]; split <;> first | exact integrable_const _ | exact (integrable_const _).indicator ((ma i).inter (ma j))
  have term i j w : I i w * I j w = V i j w + (if i=j then I i w else 0) := by
    by_cases eq : i=j
    · subst j; by_cases h : w ∈ A i <;> simp [I,V,h]
    · by_cases h : w ∈ A i <;> by_cases k : w ∈ A j <;> simp [I,V,h,k,eq]
  have form w : (N w:ℝ)*(N w-1:ℝ) = ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, V i j w := by
    rw [count w,mul_sub,Finset.sum_mul_sum,mul_one]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_mem,Finset.inter_self,add_sub_cancel_right]
  simp_rw [form]
  refine ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iv i j,?_⟩
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iv i j]
  simp_rw [integral_finset_sum _ fun j _ => iv _ j]
  calc
    _ ≤ ∑ _i ∈ Finset.range b, ∑ _j ∈ Finset.range b, u := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum; intro j hj
      by_cases e : i=j
      · simpa [V,e] using hu
      · simpa [V,e,integral_indicator_const _ ((ma i).inter (ma j))] using pair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) e
    _ = _ := by simp; ring

/-- Lindeberg condition for a block of signed rare-event scores. Block lengths
satisfying b³/n → 0 work even when n p increases arbitrarily slowly. -/
theorem rare_block_lindeberg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ 1)
    (hcount : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop atTop)
    (b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n)
    (length : Tendsto (fun n : ℕ => (b n:ℝ)^3/n) atTop (𝓝 0))
    (A : ℕ → ℕ → Set Ω) (ma : ∀ n i, MeasurableSet (A n i)) (C : ℝ) (hc : 0 ≤ C)
    (pair : ∀ᶠ n in atTop, ∀ i < b n, ∀ j < b n, i ≠ j → P.real (A n i ∩ A n j) ≤ C*(p n)^2)
    (Y : ℕ → Ω → ℝ) (K : ℝ) (hk : 0 < K)
    (bound : ∀ᶠ n in atTop, ∀ w, |Y n w| ≤ K*((((Finset.range (b n)).filter fun i => w ∈ A n i).card:ℝ)+(b n:ℝ)*p n))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ => (∫ w, if ε*Real.sqrt (n*p n) < |Y n w| then (Y n w)^2 else 0 ∂P) /
      ((b n:ℝ)*p n)) atTop (𝓝 0) := by
  classical
  let D := (2*K/ε)^2
  have dpos : 0 < D := by dsimp [D]; positivity
  have dlim : Tendsto (fun n : ℕ => D*((b n:ℝ)^3/n)) atTop (𝓝 0) := by simpa using length.const_mul D
  have root : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)*p n)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]; exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hcount
  have large := root.eventually_gt_atTop (2*K/ε)
  let H := 5*K^2*C
  apply squeeze_zero' _ _ (show Tendsto (fun n : ℕ => H*(D*((b n:ℝ)^3/n))) atTop (𝓝 0) by simpa using dlim.const_mul H)
  · filter_upwards [hp] with n h
    apply div_nonneg (integral_nonneg fun w => by split <;> positivity) (mul_nonneg (Nat.cast_nonneg _) h.1.le)
  filter_upwards [hp,hb,dlim.eventually_lt_const zero_lt_one,large,bound,pair,eventually_gt_atTop (0:ℕ)]
    with n pn bn low big envelope pairs nn
  have nn' : 0 < (n:ℝ) := by exact_mod_cast nn
  have bn' : 0 < (b n:ℝ) := by exact_mod_cast bn
  let N := fun w => ((Finset.range (b n)).filter fun i => w ∈ A n i).card
  have cap (w) : (N w:ℝ) ≤ b n := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let s := Real.sqrt ((n:ℝ)*p n)
  have sq : s^2 = (n:ℝ)*p n := Real.sq_sqrt (mul_nonneg nn'.le pn.1.le)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  by_cases dense : 2*K*(b n) ≤ ε*s
  · have zero (w) : ¬ ε*s < |Y n w| := by
      apply not_lt_of_ge
      have a := mul_le_mul_of_nonneg_left pn.2 bn'.le
      nlinarith [envelope w,mul_le_mul_of_nonneg_left (add_le_add (cap w) a) hk.le]
    simp only [show Real.sqrt ((n:ℝ)*p n) = s from rfl,if_neg (zero _),integral_zero,zero_div]
    dsimp [H,D]; positivity
  have scale : (b n:ℝ)*p n ≤ D*((b n:ℝ)^3/n) := by
    have h : s ≤ 2*K*(b n)/ε := (le_div_iff₀ he).mpr (by linarith)
    have hs := (sq_le_sq₀ s0 (by positivity)).mpr h
    rw [sq,div_pow] at hs
    rw [le_div_iff₀ (sq_pos_of_pos he)] at hs
    dsimp [D]; rw [div_pow]
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (sq_pos_of_pos he) nn')]
    nlinarith only [mul_le_mul_of_nonneg_left hs bn'.le]
  have bp := scale.trans low.le
  have big' : 2*K ≤ ε*s := by have h := (div_lt_iff₀ he).mp big; change 2*K < s*ε at h; linarith
  obtain ⟨intg,mom⟩ := block_collision P (b n) (A n) (ma n) (C*(p n)^2) (by positivity) pairs
  let tail := fun w => if ε*s < |Y n w| then (Y n w)^2 else 0
  have point (w) : tail w ≤ (5*K^2)*((N w:ℝ)*(N w-1:ℝ)) := by
    by_cases high : ε*s < |Y n w|
    · have two : (2:ℕ) ≤ N w := by
        apply le_of_not_gt
        intro h
        have nh : N w ≤ (1:ℕ) := Nat.le_of_lt_succ h
        have one : (N w:ℝ) ≤ 1 := by exact_mod_cast nh
        have bd := mul_le_mul_of_nonneg_left (add_le_add one bp) hk.le
        have envelope_w : |Y n w| ≤ K*((N w:ℝ)+(b n:ℝ)*p n) := envelope w
        linarith
      have nr : (2:ℝ) ≤ N w := by exact_mod_cast two
      have h1 : |Y n w| ≤ K*((N w:ℝ)+1) := (envelope w).trans (mul_le_mul_of_nonneg_left (add_le_add_left bp _) hk.le)
      have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
      rw [sq_abs,mul_pow] at h2
      dsimp [tail]; rw [if_pos high]
      nlinarith only [h2,mul_nonneg (sq_nonneg K) (mul_nonneg (sub_nonneg.mpr nr) (by positivity : 0 ≤ 4*(N w:ℝ)+1)),sq_nonneg K]
    · dsimp [tail]; rw [if_neg high]
      cases hn : N w with
      | zero => simp
      | succ k => simp only [Nat.cast_succ,add_sub_cancel_right]; positivity
  have est := integral_mono_of_nonneg (μ := P) (f := tail) (.of_forall fun w => by dsimp [tail]; split <;> positivity)
    (intg.const_mul (5*K^2)) (.of_forall point)
  rw [integral_const_mul] at est
  apply (div_le_iff₀ (mul_pos bn' pn.1)).mpr
  calc
    (∫ w, tail w ∂P) ≤ 5*K^2*((b n:ℝ)^2*(C*p n^2)) := est.trans (mul_le_mul_of_nonneg_left mom (by positivity))
    _ = H*((b n:ℝ)*p n)*((b n:ℝ)*p n) := by dsimp [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by dsimp [H]; positivity)) (mul_nonneg bn'.le pn.1.le)
end
end ExtremalQR.PointProcess
