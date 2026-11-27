import DonskerBlockQuantile
import DonskerOscillationMomentBlocks

/-! Joining a short block to a longer independent one gives every block
length a finite quantile without any measurable-envelope assumption. -/
open Set Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.DonskerMultiplier
variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

private theorem append_preserves (P : Measure S) [IsProbabilityMeasure P] (k N : ℕ) :
    MeasurePreserving (fun z : (Fin k → S) × (Fin N → S) => Fin.append z.1 z.2)
      ((Measure.pi (fun _ : Fin k => P)).prod (Measure.pi (fun _ : Fin N => P)))
      (Measure.pi (fun _ : Fin (k+N) => P)) := by
  classical
  let F := fun z : (Fin k → S) × (Fin N → S) => Fin.append z.1 z.2
  have mF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    induction i using Fin.addCases with
    | left i => simpa [F] using (measurable_pi_apply i).comp (measurable_fst (β:=(Fin N → S)))
    | right i => simpa [F] using (measurable_pi_apply i).comp (measurable_snd (α:=(Fin k → S)))
  refine ⟨mF,(Measure.pi_eq fun a ma => ?_).symm⟩
  rw [Measure.map_apply mF (MeasurableSet.univ_pi ma)]
  have eq : F ⁻¹' Set.pi univ a = (Set.pi univ (fun i => a (Fin.castAdd N i))) ×ˢ
      (Set.pi univ (fun i => a (Fin.natAdd k i))) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa [F] using h (i.castAdd N),fun i => by simpa [F] using h (i.natAdd k)⟩
    · rintro ⟨h,g⟩ i
      induction i using Fin.addCases with
      | left i => simpa [F] using h i
      | right i => simpa [F] using g i
  rw [eq,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

/-- A short sum plus its independent padding is the terminal sum.
The inequality uses outer probabilities even for nonmeasurable row norms. -/
theorem sum_tail_padding (P : Measure S) [IsProbabilityMeasure P] (r : S → E) (k N : ℕ) (t u : ℝ) :
    sumTail P r k (t+u) ≤ sumTail P r (k+N) t + sumTail P r N u := by
  let μ := Measure.pi (fun _ : Fin k => P)
  let ν := Measure.pi (fun _ : Fin N => P)
  let ρ := Measure.pi (fun _ : Fin (k+N) => P)
  let A := {z : Fin k → S | t+u < ‖∑ i, r (z i)‖}
  let B := {z : Fin N → S | u < ‖∑ i, r (z i)‖}
  let C := {z : Fin (k+N) → S | t < ‖∑ i, r (z i)‖}
  let F := fun z : (Fin k → S) × (Fin N → S) => Fin.append z.1 z.2
  have inc : A ×ˢ (univ : Set (Fin N → S)) ⊆ (F ⁻¹' C) ∪ (univ ×ˢ B) := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    by_contra bad
    have a : ‖∑ i, r (F (x,y) i)‖ ≤ t := le_of_not_gt fun h => bad (Or.inl h)
    have b : ‖∑ i, r (y i)‖ ≤ u := le_of_not_gt fun h => bad (Or.inr ⟨mem_univ _,h⟩)
    rw [Fin.sum_univ_add] at a
    simp only [F,Fin.append_left,Fin.append_right] at a
    have bd := norm_sub_le ((∑ i, r (x i))+(∑ i, r (y i))) (∑ i, r (y i))
    simp only [add_sub_cancel_right] at bd
    exact (not_lt_of_ge (bd.trans (add_le_add a b))) hx
  have pre : (μ.prod ν).real (F ⁻¹' C) ≤ ρ.real C := by
    apply (measureReal_mono (μ:=μ.prod ν) (Set.preimage_mono (subset_toMeasurable ρ C))).trans
    have h := (append_preserves P k N).measure_preimage (measurableSet_toMeasurable ρ C).nullMeasurableSet
    change (μ.prod ν) (F ⁻¹' toMeasurable ρ C) = ρ (toMeasurable ρ C) at h
    simp only [measureReal_def,h,measure_toMeasurable,le_refl]
  have h := (measureReal_mono (μ:=μ.prod ν) inc).trans
    ((measureReal_union_le _ _).trans (add_le_add_right pre _))
  simpa only [measureReal_prod_prod,measureReal_univ_eq_one,mul_one,one_mul] using h

private theorem sum_tail_antitone (P : Measure S) [IsProbabilityMeasure P] (r : S → E) (k : ℕ) :
    Antitone (sumTail P r k) := by
  intro t u h
  exact measureReal_mono (μ:=Measure.pi (fun _ : Fin k => P)) (fun _ hb => h.trans_lt hb)

private theorem sum_tail_le_one (P : Measure S) [IsProbabilityMeasure P] (r : S → E) (k : ℕ) (t : ℝ) :
    sumTail P r k t ≤ 1 := by
  simpa only [measureReal_univ_eq_one] using (measureReal_mono (μ:=Measure.pi (fun _ : Fin k => P))
    (subset_univ {z : Fin k → S | t < ‖∑ i, r (z i)‖}))

/-- For each positive sample length k, normalized sums admit dyadic tails.
The threshold is 3δ uniformly for k≥N, and a finite threshold suffices for
the finitely many shorter lengths. -/
theorem sum_tail_dyadic_all_lengths (P : Measure S) [IsProbabilityMeasure P] (r : S → E)
    {N : ℕ} {δ : ℝ} (hd : 0 < δ) (long : ∀ h≥N, sumTail P r h (δ*Real.sqrt h) ≤ 1/8) :
    ∀ k : ℕ, 0<k → ∃ T : ℝ, 0<T ∧ (N≤k → T=3*δ) ∧ ∀ j : ℕ,
      (Measure.pi (fun _ : Fin k => P)).real {z | T*(2:ℝ)^j < ‖∑ i, r (z i)‖/Real.sqrt k} ≤ (1/4:ℝ)^j := by
  intro k hk
  have hp : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  let T := sumTail P r
  have am (k q : ℕ) (t s : ℝ) (_ : 0≤t) (_ : 0≤s) := ordinary_block_amplification P r q k t s
  have translate (t : ℝ) (j : ℕ) :
      (Measure.pi (fun _ : Fin k => P)).real {z | t*(2:ℝ)^j < ‖∑ i, r (z i)‖/Real.sqrt k} =
        T k (t*Real.sqrt k*(2:ℝ)^j) := by
    congr 1
    ext z
    change (t*2^j < _ / Real.sqrt k) ↔ (t*Real.sqrt k*2^j < _)
    rw [lt_div_iff₀ hp]
    ring_nf
  by_cases klong : N≤k
  · refine ⟨3*δ,by positivity,fun _ => rfl,fun j => ?_⟩
    rw [translate]
    exact sum_tail_dyadic_long T (sum_tail_antitone P r) (fun _ _ => measureReal_nonneg)
      (sum_tail_le_one P r) am klong hd.le long j
  let J := N+1
  have jpos : 0<J := Nat.succ_pos N
  have Nj : N ≤ J*k := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right J hk)
  let s := δ*Real.sqrt ((k+N:ℕ):ℝ)+δ*Real.sqrt N
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have bound : T k s ≤ 1/2 := (sum_tail_padding P r k N _ _).trans (by
    linarith [long (k+N) (by omega),long N le_rfl])
  let a := (2*(δ*Real.sqrt ((J*k:ℕ):ℝ))+s)/Real.sqrt k
  have ja : 0 < Real.sqrt ((J*k:ℕ):ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos jpos hk))
  refine ⟨a,by dsimp [a]; positivity,fun h => (klong h).elim,fun j => ?_⟩
  rw [translate,show a*Real.sqrt k = 2*(δ*Real.sqrt ((J*k:ℕ):ℝ))+s from div_mul_cancel₀ _ hp.ne']
  exact sum_tail_dyadic_from_quantile T (sum_tail_antitone P r) (fun _ _ => measureReal_nonneg)
    (sum_tail_le_one P r) am jpos Nj hd.le hs bound long j

/-- Ordinary iterated grid tightness supplies integrable-scale dyadic
outer tails for every positive prefix length. All sufficiently long prefixes
have threshold at most a, with a chosen as small as desired. -/
theorem ordinary_quantiles_from_grid_tails (P : Measure S) [IsProbabilityMeasure P] (R : ℕ → S → E)
    (small : ∀ δ η : ℝ, 0<δ → 0<η → ∀ᶠ m in Filter.atTop, ∀ᶠ (n : ℕ) in Filter.atTop,
      sumTail P (R m) n (δ*Real.sqrt n) < η) :
    ∀ a > (0:ℝ), ∀ᶠ m in Filter.atTop, ∃ N : ℕ, ∀ k : ℕ, 0<k →
      ∃ T > (0:ℝ), (N≤k → T≤a) ∧ ∀ j : ℕ,
        sumTail P (R m) k ((T*Real.sqrt k)*(2:ℝ)^j) ≤ (1/4:ℝ)^j := by
  intro a ha
  filter_upwards [small (a/3) (1/8) (by positivity) (by norm_num)] with m hm
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hm
  refine ⟨N, fun k hk => ?_⟩
  have pos : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  obtain ⟨T,hT,hTn,dyadic⟩ := sum_tail_dyadic_all_lengths P (R m) (δ:=a/3) (by positivity)
    (fun h hh => (hN h hh).le) k hk
  refine ⟨T,hT,fun hh => by rw [hTn hh]; linarith, fun j => ?_⟩
  apply le_trans (le_of_eq ?_) (dyadic j)
  unfold sumTail
  congr 1
  ext z
  change (T*Real.sqrt k*2^j < _) ↔ (T*2^j < _ / Real.sqrt k)
  rw [lt_div_iff₀ pos]
  ring_nf

end DRSelection.DonskerMultiplier
