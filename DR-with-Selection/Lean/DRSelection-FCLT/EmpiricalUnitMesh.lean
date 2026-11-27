import EmpiricalOscillation
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.Empirical

/-- Uniform mesh on the unit interval, with 32-way subdivisions inside each
of its m coarse cells. The cut formula is defined for every natural index. -/
noncomputable def unitMesh (m : ℕ) : ThresholdGrid where
  size := m
  cut := fun d j => (j:ℝ)/((m:ℝ)*32^d)
  mono := fun _ _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  refine := fun d j => by
    push_cast
    rw [pow_succ]
    by_cases hm : m=0
    · simp [hm]
    · field_simp; ring

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under the integrated bounded-density condition P(a<Y≤b)≤L(b-a),
arbitrarily fine deterministic grids approximate the marked empirical process
uniformly in outer probability. The supremum includes both endpoints of
every coarse cell. -/
theorem uniform_grid_negligible (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M L : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) (hL : 0<L)
    (strips : ∀ a b : ℝ, 0≤a → a≤b → b≤1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a))
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      P.real {w | ∃ j<m, ∃ y ∈ Icc ((j:ℝ)/m) (((j:ℝ)+1)/m),
        ε < |threshold μ Y mark Z n w y - threshold μ Y mark Z n w (j/m)|} < η := by
  let t := ε/130
  have ht : 0<t := by dsimp [t]; positivity
  have hs : Tendsto (fun m : ℕ => (21*M^4*L/t^4)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [hs.eventually_lt_const hη,eventually_gt_atTop 0] with m hsmall hmp
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hmp
  let q := L/m
  have hq : 0<q := div_pos hL hmr
  have mass (d j : ℕ) (hj : j < (unitMesh m).count d) :
      μ.real (Y ⁻¹' (unitMesh m).cell d j) ≤ q/32^d := by
    let D := (m:ℝ)*32^d
    have hD : 0<D := by dsimp [D]; positivity
    have hcount : (j:ℝ)+1 ≤ D := by
      change j+1 ≤ m*32^d at hj
      dsimp [D]
      exact_mod_cast hj
    have h := strips ((j:ℝ)/D) (((j:ℝ)+1)/D) (by positivity)
      (by gcongr; linarith) ((div_le_one hD).2 hcount)
    change μ.real (Y ⁻¹' Ioc _ _) ≤ _
    convert h using 1
    · simp [unitMesh,D]
    · dsimp [D,q]; field_simp
  have hnlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*q := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/q)] with n hn
    exact (div_le_iff₀ hq).mp hn
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b^2)] with n hn
    exact (Real.sqrt_sq_eq_abs b ▸ (le_abs_self b)).trans (Real.sqrt_le_sqrt hn)
  filter_upwards [hnlarge,eventually_gt_atTop 0,(hsqrt.const_div_atTop (64*M)).eventually_lt_const
    (show 0<ε/2 by positivity)] with n hn hnp hdrift
  have H := continuum_grid_probability μ (unitMesh m) Y mark hY hm hM hb Z hZ indep law hnp hq ht mass hn
  apply lt_of_le_of_lt ((measureReal_mono (μ:=P) ?_).trans H)
  · simpa [q,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hsmall
  · rintro w ⟨j,hj,y,hy,hbad⟩
    have hylo : (j:ℝ)/m<y := lt_of_le_of_ne hy.1 (by rintro rfl; simp at hbad; linarith)
    refine ⟨j,hj,y,?_,?_⟩
    · simpa [unitMesh,ThresholdGrid.cell] using (show y ∈ Ioc ((j:ℝ)/m) (((j:ℝ)+1)/m) from ⟨hylo,hy.2⟩)
    · simp only [unitMesh,pow_zero,mul_one]
      exact (show 65*t+64*M/Real.sqrt n ≤ ε by dsimp [t]; linarith).trans_lt hbad

end DRSelection.Empirical
