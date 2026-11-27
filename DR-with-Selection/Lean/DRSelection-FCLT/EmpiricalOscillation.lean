import EmpiricalChain
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.Empirical
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The ordinary empirical process is uniformly close throughout every coarse
grid interval to its value at the lower endpoint. The inner grids have cell
mass at most q/32ᵈ. The probability refers to the supremum over all thresholds
in all coarse bins and uses the outer measure of the exceptional set. -/
theorem continuum_grid_probability (g : ThresholdGrid) (Y mark : S → ℝ)
    (hY : Measurable Y) (hm : Measurable mark) {M : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i)=μ) {n : ℕ} (hn : 0<n) {q ε : ℝ} (hq : 0<q) (hε : 0<ε)
    (mass : ∀ d, ∀ j<g.count d, μ.real (Y ⁻¹' g.cell d j) ≤ q/32^d)
    (hscale : 1 ≤ (n:ℝ)*q) :
    P.real {w | ∃ j<g.size, ∃ y ∈ g.cell 0 j,
      65*ε+64*M/Real.sqrt n <
        |threshold μ Y mark Z n w y - threshold μ Y mark Z n w (g.cut 0 j)|} ≤
      21*M^4*q/ε^4 := by
  classical
  obtain ⟨m,hmlo,hmhi⟩ := exists_nat_pow_near hscale (by norm_num : 1<(32:ℝ))
  let A := fun d (j : Fin (g.count d)) => Y ⁻¹' g.cell d j
  have hA (d j) : MeasurableSet (A d j) := hY measurableSet_Ioc
  have disj (d) : Pairwise (fun i j => Disjoint (A d i) (A d j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact (not_lt_of_ge (hzi.2.trans (g.mono d (show (i : ℕ) + 1 ≤ (j : ℕ) from h)))) hzj.1
    · apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact (not_lt_of_ge (hzj.2.trans (g.mono d (show (j : ℕ) + 1 ≤ (i : ℕ) from h)))) hzi.1
  let G := fun d (j : Fin (g.count d)) => cellProcess μ (A d j) mark Z n
  let τ := fun d : ℕ => ε / 2^d
  let E := fun d : ℕ => {w | ∃ j, τ d ≤ |G (d+1) j w|}
  let H := {w | ∃ (j : Fin (g.count m)) (B : Set S), MeasurableSet B ∧ B ⊆ A m j ∧
    ε+2*Real.sqrt n*M*(q/32^m) ≤ |cellProcess μ B mark Z n w|}
  let C := 7*M^4*q/ε^4
  have hC : 0≤C := by dsimp [C]; positivity
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hninv : 1/(n:ℝ) ≤ q/32^m := (div_le_div_iff₀ hnp (by positivity)).mpr (by simpa [mul_comm] using hmlo)
  have qle {d t : ℕ} (h:d≤t) : q/(32:ℝ)^t ≤ q/32^d :=
    div_le_div_of_nonneg_left hq.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have hbnd {d} (hd : d≤m) :
      4/(n:ℝ)+3*(q/32^d) ≤ 7*(q/32^d) := by
    rw [show 4/(n:ℝ) = 4*(1/n) by ring]
    linarith [show 1/(n:ℝ) ≤ q/32^d from hninv.trans (qle hd)]
  have tail (d : ℕ) (hd:d<m) : P.real (E d) ≤ C*(1/2:ℝ)^d := by
    have hτ : 0<τ d := by dsimp [τ]; positivity
    have h := grid_max_probability μ (A (d+1)) (hA _) (disj _) (fun _ => mark) (fun _ => hm)
      hM (fun _ => hb) (show 0≤q/32^d by positivity)
      (fun j => (mass _ _ j.isLt).trans (qle (Nat.le_succ d))) Z hZ indep law hn hτ
    apply h.trans
    calc
      _ ≤ M^4*(7*(q/32^d))/(τ d)^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbnd hd.le) (by positivity)) (by positivity)
      _ = _ := by
        dsimp [C,τ]
        rw [div_pow,div_pow,one_pow,← pow_mul,pow_mul']
        have p : (32:ℝ)^d = (2:ℝ)^d*16^d := by rw [← mul_pow]; norm_num
        rw [p]
        field_simp
        ring
  have term := terminal_grid_probability μ (A m) (hA m) (disj m) mark hm hM hb
    (show 0≤q/32^m by positivity) (fun j => mass _ _ j.isLt) Z hZ indep law hn hε
  have hterm : P.real H ≤ C := by
    apply term.trans
    have hq0 : q/32^m ≤ q := by simpa using qle (d:=0) (Nat.zero_le m)
    dsimp [C]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show 7*M^4*q = M^4*(7*q) by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM 4)
    exact (hbnd (d:=m) le_rfl).trans (by linarith)
  have drift : 2*Real.sqrt n*M*(q/32^m) ≤ 64*M/Real.sqrt n := by
    have hsp := Real.sqrt_pos.mpr hnp
    rw [le_div_iff₀ hsp]
    have id : (2*Real.sqrt n*M*(q/32^m))*Real.sqrt n = (2*M)*((n:ℝ)*q/32^m) := by
      linear_combination (2*M*q/32^m) * Real.sq_sqrt hnp.le
    rw [id]
    have hv : (n:ℝ)*q/32^m < 32 := (div_lt_iff₀ (by positivity)).mpr (by
      simpa [pow_succ,mul_comm] using hmhi)
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hv.le)]
  have im : Integrable mark μ := (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  let exc := {w | ∃ j<g.size, ∃ y ∈ g.cell 0 j,
    65*ε+64*M/Real.sqrt n < |threshold μ Y mark Z n w y-threshold μ Y mark Z n w (g.cut 0 j)|}
  have sub : exc ⊆ (⋃ d ∈ Finset.range m, E d) ∪ H := by
    rintro w ⟨j,hj,y,hy,hbad⟩
    apply Classical.byContradiction
    intro hnot
    have hE (d) (hd : d<m) (j' : Fin (g.count (d+1))) : |G (d+1) j' w| < τ d := by
      exact lt_of_not_ge fun h => hnot (Or.inl (mem_iUnion.mpr ⟨d,
        mem_iUnion.mpr ⟨Finset.mem_range.mpr hd,⟨j',h⟩⟩⟩))
    let F := threshold μ Y mark Z n w
    have step (d) (hd : d<m) (j') (hj' : j'<g.count (d+1)) :
        |F (g.cut (d+1) (j'+1))-F (g.cut (d+1) j')| ≤ τ d := by
      rw [show F = _ from rfl,threshold_difference μ Y mark hY im Z n w (g.mono _ (Nat.le_succ j'))]
      exact (hE d hd ⟨j',hj'⟩).le
    have hend (j') (hj' : j'<g.count m) (z : ℝ) (hz : z ∈ g.cell m j') :
        |F z - F (g.cut m j')| ≤ ε+2*Real.sqrt n*M*(q/32^m) := by
      rw [show F = _ from rfl,threshold_difference μ Y mark hY im Z n w hz.1.le]
      apply le_of_not_ge
      intro h
      apply hnot (Or.inr ⟨⟨j',hj'⟩,Y ⁻¹' Ioc (g.cut m j') z,hY measurableSet_Ioc,?_,h⟩)
      exact preimage_mono (Ioc_subset_Ioc le_rfl hz.2)
    have chain := g.chain F τ (fun d => by dsimp [τ]; positivity) m _ step hend j hj y hy
    have sum : (∑ d ∈ Finset.range m, τ d) ≤ 2*ε := by
      have fact (d : ℕ) : τ d = ε*(1/2:ℝ)^d := by simp [τ,div_pow,div_eq_mul_inv]
      simp_rw [fact]
      rw [← Finset.mul_sum]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hε.le
    change 65*ε+64*M/Real.sqrt n < |F y-F (g.cut 0 j)| at hbad
    linarith
  calc
    P.real exc ≤ P.real (⋃ d ∈ Finset.range m, E d) + P.real H :=
      (measureReal_mono sub).trans (measureReal_union_le _ _)
    _ ≤ (∑ d ∈ Finset.range m, C*(1/2:ℝ)^d) + C := add_le_add
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun d hd => tail d (Finset.mem_range.mp hd))) hterm
    _ ≤ C*2+C := by
      rw [← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hC) _
    _ = _ := by dsimp [C]; ring

end DRSelection.Empirical
