import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Fin
import DonskerBlockAmplification

/-! An independent ghost copy of each block turns a large difference within
one block into a large full sum for at least half the ways of choosing one
copy per block. Taking a measurable cover of the terminal event gives the
same inequality in outer probability without measurability of the row map. -/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

private noncomputable def flip {q : ℕ} (i : Fin q) : Equiv.Perm (Fin q → Bool) where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j=i <;> simp [h]
  right_inv b := by funext j; by_cases h : j=i <;> simp [h]

/-- Take one member of each pair, using the indicated selector. -/
def chooseCopies {q : ℕ} (b : Fin q → Bool) (x : Fin q → S × S) (j : Fin q) : S :=
  if b j then (x j).2 else (x j).1

theorem pair_max_le_terminal (P : Measure S) [IsProbabilityMeasure P] (q : ℕ)
    (r : S → E) (t : ℝ) :
    (Measure.pi (fun _ : Fin q => P.prod P)).real
      {x | ∃ i, 2*t < ‖r (x i).1-r (x i).2‖} ≤
      2 * (Measure.pi (fun _ : Fin q => P)).real {z | t < ‖∑ i, r (z i)‖} := by
  classical
  let M := Measure.pi (fun _ : Fin q => P.prod P)
  let Q := Measure.pi (fun _ : Fin q => P)
  let A := {z : Fin q → S | t < ‖∑ i, r (z i)‖}
  let H := toMeasurable Q A
  have mH : MeasurableSet H := measurableSet_toMeasurable .. 
  have prob (b : Fin q → Bool) : MeasurePreserving (chooseCopies b) M Q := by
    apply measurePreserving_pi (f:=fun i (v:S×S) => if b i then v.2 else v.1) _ _
    intro i
    by_cases h : b i = true
    · simpa [h] using (show MeasurePreserving (Prod.snd : S × S → S) (P.prod P) P from
         ⟨measurable_snd,by simp⟩)
    · simpa [h] using (show MeasurePreserving (Prod.fst : S × S → S) (P.prod P) P from
         ⟨measurable_fst,by simp⟩)
  let g := fun b (x : Fin q → S × S) => H.indicator (fun _ => (1:ℝ)) (chooseCopies b x)
  have mg b : Measurable (g b) := (measurable_const.indicator mH).comp (prob b).measurable
  have ig b : Integrable (g b) M := (integrable_const (1:ℝ)).mono' (mg b).aestronglyMeasurable
    (ae_of_all _ fun x => by by_cases h : chooseCopies b x ∈ H <;> simp [g,h])
  have mean b : (∫ x, g b x ∂M) = Q.real A := by
    change (∫ x, (H.indicator (fun _ => (1:ℝ))) (chooseCopies b x) ∂M) = _
    rw [← integral_map (prob b).measurable.aemeasurable (measurable_const.indicator mH).aestronglyMeasurable,
      (prob b).map_eq,integral_indicator_const _ mH]
    simp [H,measureReal_def]
  let D := (Fintype.card (Fin q → Bool) : ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (Fintype.card_pos (α:=Fin q → Bool))
  have incl : {x : Fin q → S × S | ∃ i, 2*t < ‖r (x i).1-r (x i).2‖} ⊆
      {x | D ≤ 2*∑ b, g b x} := by
    rintro x ⟨i,hi⟩
    have pair (b : Fin q → Bool) : 1 ≤ g b x + g (flip i b) x := by
      have diff : ‖(∑ j, r (chooseCopies b x j)) - ∑ j, r (chooseCopies (flip i b) x j)‖ =
          ‖r (x i).1-r (x i).2‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · cases h : b i <;> simp [chooseCopies,flip,h,norm_sub_rev]
        · intro j _ hj
          simp [chooseCopies,flip,hj]
        · simp
      have hit : chooseCopies b x ∈ H ∨ chooseCopies (flip i b) x ∈ H := by
        by_contra h
        have h1 : ‖∑ j, r (chooseCopies b x j)‖ ≤ t :=
          le_of_not_gt fun z => h (Or.inl (subset_toMeasurable Q A z))
        have h2 : ‖∑ j, r (chooseCopies (flip i b) x j)‖ ≤ t :=
          le_of_not_gt fun z => h (Or.inr (subset_toMeasurable Q A z))
        have bd := norm_sub_le (∑ j, r (chooseCopies b x j)) (∑ j, r (chooseCopies (flip i b) x j))
        rw [diff] at bd
        linarith
      rcases hit with hit | hit <;>
        by_cases h : chooseCopies b x ∈ H <;> by_cases h' : chooseCopies (flip i b) x ∈ H <;>
          simp_all [g]
    have hh := sum_le_sum (s:=univ) (fun (b : Fin q → Bool) _ => pair b)
    rw [sum_add_distrib, Equiv.sum_comp (flip i) (fun b => g b x)] at hh
    simpa [D,two_mul] using hh
  have sumI : Integrable (fun x => ∑ b, g b x) M := integrable_finset_sum _ (fun b _ => ig b)
  have nonneg : ∀ x, 0 ≤ 2*∑ b, g b x := fun x => mul_nonneg (by norm_num)
    (sum_nonneg fun b _ => by by_cases h : chooseCopies b x ∈ H <;> simp [g,h])
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all M nonneg) (sumI.const_mul 2) D
  rw [integral_const_mul,integral_finset_sum _ (fun b _ => ig b)] at hh
  simp only [mean,Finset.sum_const,card_univ,nsmul_eq_mul] at hh
  change M.real _ ≤ 2 * Q.real A
  apply (measureReal_mono (μ:=M) incl).trans
  exact (le_of_mul_le_mul_left (a:=D) (by simpa [D,mul_left_comm,mul_comm,mul_assoc] using hh) hD)


/-- Outer tail of an ordinary unnormalized iid sum. -/
def sumTail (P : Measure S) (r : S → E) (k : ℕ) (t : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin k => P)).real {z | t < ‖∑ i, r (z i)‖}

private noncomputable def flatten (q k : ℕ) (x : Fin q → Fin k → S) (j : Fin (q*k)) : S :=
  x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

private theorem flatten_preserves (P : Measure S) [IsProbabilityMeasure P] (q k : ℕ) :
    MeasurePreserving (flatten (S:=S) q k)
      (Measure.pi (fun _ : Fin q => Measure.pi (fun _ : Fin k => P)))
      (Measure.pi (fun _ : Fin (q*k) => P)) := by
  classical
  have mF : Measurable (flatten (S:=S) q k) := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨mF, (Measure.pi_eq (fun a ma => ?_)).symm⟩
  rw [Measure.map_apply mF (MeasurableSet.univ_pi ma)]
  have eq : flatten (S:=S) q k ⁻¹' (Set.pi univ a) =
      Set.pi univ (fun i : Fin q => Set.pi univ (fun j : Fin k => a (finProdFinEquiv (i,j)))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,flatten]
    constructor
    · intro h i j
      simpa using h (finProdFinEquiv (i,j))
    · intro h l
      have hl := h (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at hl
      exact hl
  rw [eq,Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun (i : Fin q) (j : Fin k) => P (a (finProdFinEquiv (i,j))))]
  exact finProdFinEquiv.prod_comp (fun i => P (a i))

omit [MeasurableSpace S] in
private theorem flattened_sum {q k : ℕ} (r : S → E) (x : Fin q → Fin k → S) :
    (∑ i, ∑ j, r (x i j)) = ∑ j, r (flatten q k x j) := by
  rw [← Fintype.sum_prod_type' (fun i j => r (x i j))]
  simpa [flatten] using finProdFinEquiv.sum_comp (fun j => r (x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))

/-- Choosing among independent pairs of blocks gives a polynomial-tail
bootstrap for ordinary (possibly nonmeasurable) sums. All events on both
sides are measured in the outer sense. -/
theorem ordinary_block_amplification (P : Measure S) [IsProbabilityMeasure P]
    (r : S → E) (q k : ℕ) (t s : ℝ) :
    1 - (1 - sumTail P r k (2*t+s) * (1-sumTail P r k s))^q ≤
      2 * sumTail P r (q*k) t := by
  classical
  let Q := Measure.pi (fun _ : Fin k => P)
  let R := Measure.pi (fun _ : Fin q => Q)
  let R' := Measure.pi (fun _ : Fin (q*k) => P)
  let B := fun x : Fin k → S => ∑ i, r (x i)
  let A := {x : (Fin k → S) × (Fin k → S) | 2*t < ‖B x.1 - B x.2‖}
  let d := (Q.prod Q).real A
  let C := {x : Fin k → S | 2*t+s < ‖B x‖}
  let G := {y : Fin k → S | s < ‖B y‖}
  have sub : C ×ˢ (toMeasurable Q G)ᶜ ⊆ A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have lo : ‖B y‖ ≤ s := le_of_not_gt fun gu => hy (subset_toMeasurable Q G gu)
    change 2*t+s < ‖B x‖ at hx
    change 2*t < ‖B x - B y‖
    linarith [norm_sub_norm_le (B x) (B y)]
  have cross : sumTail P r k (2*t+s) * (1-sumTail P r k s) ≤ d := by
    have h := measureReal_mono (μ:=Q.prod Q) sub
    rw [measureReal_prod_prod,measureReal_compl (measurableSet_toMeasurable ..),measureReal_univ_eq_one] at h
    simpa [sumTail,Q,B,C,G,d,measureReal_def] using h
  have hd : d ≤ 1 := by simpa [d] using (measureReal_mono (μ:=Q.prod Q) (subset_univ A))
  have pp := pair_max_le_terminal Q q B t
  change (Measure.pi (fun _ : Fin q => Q.prod Q)).real {v | ∃ i, v i ∈ A} ≤ _ at pp
  rw [iid_block_outer_amplification] at pp
  have low : 1-(1-sumTail P r k (2*t+s)*(1-sumTail P r k s))^q ≤ 1-(1-d)^q :=
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_left cross 1) q) 1
  apply low.trans (pp.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  let U := {v : Fin (q*k) → S | t < ‖∑ j, r (v j)‖}
  have ss : {z : Fin q → Fin k → S | t < ‖∑ i, B (z i)‖} = (flatten q k) ⁻¹' U := by
    ext z
    change (t < ‖∑ i, ∑ j, r (z i j)‖) ↔ t < ‖∑ j, r (flatten q k z j)‖
    rw [flattened_sum]
  rw [ss]
  change R.real ((flatten q k) ⁻¹' U) ≤ R'.real U
  calc
    _ ≤ R.real ((flatten q k) ⁻¹' toMeasurable R' U) :=
      measureReal_mono (Set.preimage_mono (subset_toMeasurable _ _))
    _ = _ := by
      have h := (flatten_preserves P q k).measure_preimage (measurableSet_toMeasurable R' U).nullMeasurableSet
      change R ((flatten q k) ⁻¹' toMeasurable R' U) = R' (toMeasurable R' U) at h
      simp only [measureReal_def,h,measure_toMeasurable]

end DRSelection.DonskerMultiplier
