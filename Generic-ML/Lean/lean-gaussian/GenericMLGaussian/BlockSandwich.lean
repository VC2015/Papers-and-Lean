import GenericMLGaussian.BlockMatrices
import GenericMLGaussian.GaussianOLSLLN

/-! Concentration of the heterogeneous Gram and fitted block meat. -/
open MeasureTheory ProbabilityTheory Finset Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.BlockSandwich
open GenericML.MatrixStudentization GenericML.GaussianOLSLLN
noncomputable section
variable {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem one_add_pow (x : ℝ) (hx : 0 ≤ x) : x ≤ 1+x^(1+(1/2:ℝ)) := by
  by_cases small : x ≤ 1
  · linarith [Real.rpow_nonneg hx (1+(1/2:ℝ))]
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge small) (by norm_num : (1:ℝ) ≤ 1+1/2)
    rw [Real.rpow_one] at h
    linarith

/-- One scalar weak law suffices for every matrix entry, with a common
sample-size threshold obtained by a finite union bound. -/
private theorem matrixLLN {E : Type*} [MeasurableSpace E] (d : ℕ)
    (F : E → Mat d) (fmeas : ∀ a b, Measurable (fun z => F z a b))
    (env : E → ℝ) (major : ∀ z a b, |F z a b|^(1+(1/2:ℝ)) ≤ env z)
    {C ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ N : ℕ, ∀ g ≥ N, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin g → Ω → E) (_ : ∀ i, Measurable (X i))
      (_ : Pairwise (fun i j => IndepFun (X i) (X j) P))
      (_ : ∀ i, Integrable (fun ω => env (X i ω)) P)
      (_ : (∑ i, ∫ ω, env (X i ω) ∂P)/(g:ℝ) ≤ C),
      P.real {ω | ε ≤ dist (popGram P (fun i ω => F (X i ω))) (empGram (fun i ω => F (X i ω)) ω)} ≤ p := by
  classical
  let I := Fin d × Fin d
  let k : ℝ := Fintype.card I + 1
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N,hN⟩ := uniformWeakLawAverage (C:=C) (η:=1/2) (by norm_num) hε (div_pos hp hk)
  refine ⟨N,?_⟩
  intro g hg Ω _ P _ X mx ind integ bound
  let f (t : I) (i : Fin g) (ω : Ω) := F (X i ω) t.1 t.2
  let bad (t : I) := {ω | ε ≤ |sampleMean (f t) ω - (∑ i, ∫ z, f t i z ∂P)/(g:ℝ)|}
  have one (t : I) : P.real (bad t) ≤ p/k := by
    have m (i : Fin g) : Measurable (f t i) := (fmeas t.1 t.2).comp (mx i)
    have ub (i : Fin g) (ω : Ω) : |f t i ω|^(1+(1/2:ℝ)) ≤ env (X i ω) := major _ _ _
    have im (i : Fin g) : Integrable (fun ω => |f t i ω|^(1+(1/2:ℝ))) P :=
      (integ i).mono' ((((continuous_abs.measurable.comp (m i)).pow_const _)).aestronglyMeasurable) (.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using ub i ω)
    have iX (i : Fin g) : Integrable (f t i) P :=
      ((integrable_const 1).add (im i)).mono' (m i).aestronglyMeasurable
        (.of_forall fun ω => one_add_pow _ (abs_nonneg _))
    have b := hN g hg P (f t) iX (fun i j hij => (ind hij).comp (fmeas _ _) (fmeas _ _)) im
      ((div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun i _ => integral_mono (im i) (integ i) (ub i)) (Nat.cast_nonneg g)).trans bound)
    rw [integral_mean P _ iX] at b
    exact b
  have incl : {ω | ε ≤ dist (popGram P (fun i ω => F (X i ω))) (empGram (fun i ω => F (X i ω)) ω)} ⊆ ⋃ t : I, bad t := by
    intro ω h
    by_contra no
    have small (a b : Fin d) : |sampleMean (f (a,b)) ω - (∑ i, ∫ z, f (a,b) i z ∂P)/(g:ℝ)| < ε :=
      lt_of_not_ge (show ¬ ω ∈ bad (a,b) from fun ht => no (mem_iUnion.mpr ⟨(a,b),ht⟩))
    change ε ≤ dist (popGram P (fun i ω => F (X i ω))) (empGram (fun i ω => F (X i ω)) ω) at h
    apply (not_lt_of_ge h)
    rw [dist_comm, dist_eq_norm]
    exact (Matrix.norm_lt_iff hε).mpr small
  have s := (measureReal_mono (μ:=P) incl).trans ((measureReal_iUnion_fintype_le bad).trans
    (sum_le_sum (s:=univ) fun t _ => one t))
  apply s.trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hle : (Fintype.card I : ℝ) ≤ k := by dsimp [k]; linarith
  calc
    _ ≤ k*(p/k) := mul_le_mul_of_nonneg_right hle (div_nonneg hp.le hk.le)
    _ = p := by field_simp

/-- Gram consistency under a row-average 3/2 moment of the operator norm. -/
theorem gram_concentrate (d : ℕ) {C ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ N : ℕ, ∀ g ≥ N, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : Fin g → Ω → Mat d) (_ : ∀ i, Measurable (K i))
      (_ : Pairwise (fun i j => IndepFun (K i) (K j) P))
      (_ : ∀ i, Integrable (fun ω => opSize (K i ω)^(3/2:ℝ)) P)
      (_ : (∑ i, ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P)/(g:ℝ) ≤ C),
      P.real {ω | ε ≤ dist (popGram P K) (empGram K ω)} ≤ p := by
  apply matrixLLN d id (fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a))
    (fun A => opSize A^(3/2:ℝ)) _ hε hp
  intro A a b
  rw [show (1+(1/2:ℝ))=(3/2:ℝ) by norm_num]
  exact Real.rpow_le_rpow (abs_nonneg _) (entry_le_opSize A a b) (by norm_num)

/-- The raw score second moment concentrates around its noncentral expectation. -/
theorem rawMeat_concentrate (d : ℕ) {C ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ N : ℕ, ∀ g ≥ N, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Fin g → Ω → Vec d) (_ : ∀ i, Measurable (U i))
      (_ : Pairwise (fun i j => IndepFun (U i) (U j) P))
      (_ : ∀ i, Integrable (fun ω => ‖U i ω‖^3) P)
      (_ : (∑ i, ∫ ω, ‖U i ω‖^3 ∂P)/(g:ℝ) ≤ C),
      P.real {ω | ε ≤ dist (popMeat P U) (rawMeat U ω)} ≤ p := by
  apply matrixLLN d outer (fun a b => (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable) (fun x => ‖x‖^3) _ hε hp
  intro x a b
  have ab : |outer x a b| ≤ ‖x‖^2 := by
    rw [outer, abs_mul, sq]
    exact mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _)
  apply (Real.rpow_le_rpow (abs_nonneg _) ab (by norm_num : (0:ℝ)≤1+1/2)).trans_eq
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- The noncentral second moment contains the between-block score drift. -/
theorem popMeat_eq (P : Measure Ω) [IsProbabilityMeasure P] (U : Fin g → Ω → Vec d)
    (hU : ∀ i, MemLp (U i) 2 P) :
    popMeat P U = BlockScore.blockCov P U + BlockScore.drift P U := by
  ext a b
  change ((∑ i, ∫ w, U i w a * U i w b ∂P)/(g:ℝ)) =
    (∑ i, ∫ w, BlockScore.centered P U i w a * BlockScore.centered P U i w b ∂P)/(g:ℝ) +
      (∑ i, BlockScore.meanScore P U i a * BlockScore.meanScore P U i b)/(g:ℝ)
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi (k : Fin d) := (hU i).eval_piLp k
  have ei (k : Fin d) : BlockScore.meanScore P U i k = ∫ w, U i w k ∂P :=
    eval_integral_piLp (fun j => (hi j).integrable (by norm_num)) k
  have cov := covariance_eq_sub (hi a) (hi b)
  rw [covariance] at cov
  simp only [Pi.mul_apply] at cov
  simp only [BlockScore.centered, PiLp.sub_apply, ei]
  linarith only [cov]

/-- A row bound for the operator-norm moment bounds every population Gram entry. -/
theorem popGram_bound {C : ℝ} (hg : 0 < g) (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Fin g → Ω → Mat d)
    (iK : ∀ i, Integrable (fun ω => opSize (K i ω)^(3/2:ℝ)) P)
    (bound : (∑ i, ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P)/(g:ℝ) ≤ C) (a b : Fin d) :
    |popGram P K a b| ≤ 1+C := by
  have row (i : Fin g) : |∫ ω, K i ω a b ∂P| ≤ 1 + ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P := by
    have step (ω : Ω) : ‖K i ω a b‖ ≤ 1 + opSize (K i ω)^(3/2:ℝ) := by
      have h := one_add_pow (opSize (K i ω)) (norm_nonneg _)
      rw [show (1+(1/2:ℝ))=3/2 by norm_num] at h
      exact (entry_le_opSize (K i ω) a b).trans h
    have h := norm_integral_le_of_norm_le ((integrable_const (μ:=P) (1:ℝ)).add (iK i)) (.of_forall step)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) (iK i)] at h
    simpa using h
  simp only [popGram, abs_div,abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => row i)) (Nat.cast_nonneg g)).trans
  rw [sum_add_distrib,add_div]
  simpa [show (g:ℝ) ≠ 0 by exact_mod_cast hg.ne'] using add_le_add_left bound 1

/-- Every regular population Gram belongs to a fixed compact set. -/
theorem popGram_conditioned {C c : ℝ} (hg : 0 < g) (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Fin g → Ω → Mat d)
    (iK : ∀ i, Integrable (fun ω => opSize (K i ω)^(3/2:ℝ)) P)
    (bound : (∑ i, ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P)/(g:ℝ) ≤ C)
    (sym : ∀ i, ∀ᵐ ω ∂P, (K i ω).IsHermitian)
    (floor : ∀ v : Fin d → ℝ, c*(∑ i, (v i)^2) ≤ dotProduct (star v) (popGram P K *ᵥ v)) :
    popGram P K ∈ conditioned d (1+C) c := by
  refine ⟨fun a _ b _ => abs_le.mp (popGram_bound hg P K iK bound a b), Matrix.IsHermitian.ext ?_, floor⟩
  intro a b
  simp only [star_trivial,popGram]
  congr 1
  apply sum_congr rfl
  intro i _
  exact integral_congr_ae ((sym i).mono fun ω h => h.apply a b)

private def energy {d : ℕ} (x : Vec d) (A : Mat d) : ℝ :=
  1+‖x‖^3 + opSize A^(3/2:ℝ)

private theorem energy_pos (x : Vec d) (A : Mat d) : 0 ≤ energy x A := by
  unfold energy opSize
  positivity

private theorem cross_le (x : Vec d) (A : Mat d) : ‖x‖*opSize A ≤ energy x A := by
  have y := Real.young_inequality_of_nonneg (norm_nonneg x) (norm_nonneg (toEuclideanCLM (𝕜:=ℝ) A))
    (show (3:ℝ).HolderConjugate (3/2:ℝ) by rw [Real.holderConjugate_iff]; norm_num)
  change ‖x‖ * opSize A ≤ ‖x‖^(3:ℝ)/3 + opSize A ^ (3/2:ℝ)/(3/2:ℝ) at y
  rw [show ‖x‖^(3:ℝ) = ‖x‖^3 from Real.rpow_natCast _ 3] at y
  unfold energy
  linarith [Real.rpow_nonneg (show 0 ≤ opSize A from norm_nonneg _) (3/2:ℝ),
    show 0 ≤ ‖x‖^3 by positivity]

private theorem op_le_energy (x : Vec d) (A : Mat d) : opSize A ≤ energy x A := by
  have h := one_add_pow (opSize A) (norm_nonneg _)
  rw [show (1+(1/2:ℝ))=3/2 by norm_num] at h
  unfold energy
  linarith [show 0 ≤ ‖x‖^3 by positivity]

private theorem sq_split (z : ℝ) (hz : 0 ≤ z) :
    z^2 = z^(3/2:ℝ) * Real.sqrt z := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num)]
  norm_num

private theorem entryDifference (u v : Vec d) (a b : Fin d) :
    |outer (u-v) a b - outer u a b| ≤ 2*‖u‖*‖v‖+‖v‖^2 := by
  have h (u v : Vec d) (a b : Fin d) : |u a*v b| ≤ ‖u‖*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (coord_le u a) (coord_le v b) (abs_nonneg _) (norm_nonneg _)
  have eq : outer (u-v) a b - outer u a b = -(u a*v b) - v a*u b + v a*v b := by
    simp only [outer,PiLp.sub_apply]; ring
  rw [eq]
  have h1 := (abs_add_le (-(u a*v b)-v a*u b) (v a*v b)).trans
    (add_le_add (abs_sub _ _) (le_refl _))
  rw [abs_neg] at h1
  linarith only [h1,h u v a b,h v u a b,h v v a b]

omit [MeasurableSpace Ω] in
/-- A pathwise fitted-meat estimate from the empirical moment envelope.
Only the Gram and score moments in the manuscript enter this envelope. -/
private theorem fittedMeat_bound (hg : 0 < g)
    (K : Fin g → Ω → Mat d) (U : Fin g → Ω → Vec d) (Δ : Ω → Vec d) (ω : Ω)
    {B L : ℝ} (hB : 0 ≤ B) (_hL : 0 ≤ L)
    (moment : (∑ i, energy (U i ω) (K i ω))/(g:ℝ) ≤ B)
    (hd : Real.sqrt g * ‖Δ ω‖ ≤ L) :
    dist (rawMeat U ω) (fittedMeat K U Δ ω) ≤ B*(2*L+Real.sqrt B*L^2)/Real.sqrt g := by
  classical
  let e (i : Fin g) := energy (U i ω) (K i ω)
  have hn : 0 < (g:ℝ) := by exact_mod_cast hg
  have hs := Real.sqrt_pos.mpr hn
  have sumE : ∑ i, e i ≤ (g:ℝ)*B := by simpa [e,mul_comm] using (div_le_iff₀ hn).mp moment
  let F := 2*‖Δ ω‖ + Real.sqrt ((g:ℝ)*B)*‖Δ ω‖^2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have each (i : Fin g) (a b : Fin d) :
      |outer (U i ω - toEuclideanCLM (𝕜:=ℝ) (K i ω) (Δ ω)) a b - outer (U i ω) a b| ≤ e i * F := by
    let k := opSize (K i ω)
    have hk : 0 ≤ k := norm_nonneg _
    have ei : e i ≤ (g:ℝ)*B := (single_le_sum (f:=e) (fun j _ => energy_pos _ _) (mem_univ i)).trans sumE
    have kB : k ≤ (g:ℝ)*B := (op_le_energy _ _).trans ei
    have kp : k^(3/2:ℝ) ≤ e i := by
      dsimp [e,energy,k]
      linarith [show 0 ≤ ‖U i ω‖^3 by positivity]
    have ks : k^2 ≤ e i * Real.sqrt ((g:ℝ)*B) := by
      rw [sq_split k hk]
      exact mul_le_mul kp (Real.sqrt_le_sqrt kB) (Real.sqrt_nonneg _) (energy_pos _ _)
    let v := toEuclideanCLM (𝕜:=ℝ) (K i ω) (Δ ω)
    have hv : ‖v‖ ≤ k*‖Δ ω‖ := (toEuclideanCLM (𝕜:=ℝ) (K i ω)).le_opNorm _
    apply (entryDifference _ _ a b).trans
    have c1 := mul_le_mul_of_nonneg_left hv (norm_nonneg (U i ω))
    have c2 := mul_le_mul_of_nonneg_right (cross_le (U i ω) (K i ω)) (norm_nonneg (Δ ω))
    have c3 := mul_self_le_mul_self (norm_nonneg _) hv
    have c4 := mul_le_mul_of_nonneg_right ks (sq_nonneg ‖Δ ω‖)
    change ‖U i ω‖ * k * ‖Δ ω‖ ≤ e i * ‖Δ ω‖ at c2
    change 2*‖U i ω‖*‖v‖+‖v‖^2 ≤ e i*(2*‖Δ ω‖+Real.sqrt ((g:ℝ)*B)*‖Δ ω‖^2)
    nlinarith only [c1,c2,c3,c4]
  have all : dist (rawMeat U ω) (fittedMeat K U Δ ω) ≤ B*F := by
    rw [dist_comm, dist_eq_norm]
    apply (Matrix.norm_le_iff (mul_nonneg hB hF)).mpr
    intro a b
    change |((∑ i, outer (U i ω - toEuclideanCLM (𝕜:=ℝ) (K i ω) (Δ ω)) a b)/(g:ℝ))-
      (∑ i, outer (U i ω) a b)/(g:ℝ)| ≤ B*F
    rw [←sub_div, ←sum_sub_distrib, abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun i _ => each i a b)).trans
    rw [←sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right sumE hF]
  apply all.trans
  have scale := (mul_self_le_mul_self (mul_nonneg hs.le (norm_nonneg (Δ ω))) hd)
  rw [le_div_iff₀ hs]
  dsimp [F]
  rw [Real.sqrt_mul hn.le]
  have linear := mul_le_mul_of_nonneg_left hd hB
  have quadratic := mul_le_mul_of_nonneg_left scale (mul_nonneg hB (Real.sqrt_nonneg B))
  nlinarith only [linear,quadratic]

/-- For a root-g tight coefficient error, replacing the population scores
by the fitted scores changes their empirical meat by oₚ(1). The probability
of exceeding the selected root-g threshold appears explicitly on the right. -/
theorem fittedMeat_concentrate (d : ℕ) {C ε p L : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hL : 0 ≤ L) :
    ∃ N : ℕ, ∀ g ≥ N, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : Fin g → Ω → Mat d) (U : Fin g → Ω → Vec d) (Δ : Ω → Vec d)
      (_ : ∀ i, Integrable (fun ω => opSize (K i ω)^(3/2:ℝ)) P)
      (_ : (∑ i, ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P)/(g:ℝ) ≤ C)
      (_ : ∀ i, Integrable (fun ω => ‖U i ω‖^3) P)
      (_ : (∑ i, ∫ ω, ‖U i ω‖^3 ∂P)/(g:ℝ) ≤ C),
      P.real {ω | ε ≤ dist (rawMeat U ω) (fittedMeat K U Δ ω)} ≤
        p + P.real {ω | L < Real.sqrt g * ‖Δ ω‖} := by
  let B : ℝ := (1+2*|C|)/p
  have hB : 0 < B := div_pos (by positivity) hp
  have lim : Tendsto (fun n : ℕ => B*(2*L+Real.sqrt B * L^2)/Real.sqrt (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_lt_const hε))
  refine ⟨N,?_⟩
  intro g hg Ω _ P _ K U Δ iK bK iU bU
  obtain ⟨hg',small⟩ := hN g hg
  let H (i : Fin g) (ω : Ω) := energy (U i ω) (K i ω)
  have hi (i : Fin g) : Integrable (H i) P := ((integrable_const _).add (iU i)).add (iK i)
  have hmean := integrable_mean P H hi
  have hb : ∫ ω,sampleMean H ω ∂P ≤ 1+2*|C| := by
    rw [integral_mean P H hi]
    have eq (i : Fin g) : (∫ ω, H i ω ∂P) = 1 + (∫ ω, ‖U i ω‖^3 ∂P) +
        ∫ ω, opSize (K i ω)^(3/2:ℝ) ∂P := by
      dsimp [H,energy]
      have ic : Integrable (fun ω => 1+‖U i ω‖^3) P := (integrable_const 1).add (iU i)
      rw [integral_add ic (iK i),integral_add (integrable_const 1) (iU i)]
      simp
    simp_rw [eq]
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,add_div,
      div_self (show (g:ℝ) ≠ 0 by exact_mod_cast hg'.ne')]
    linarith [le_abs_self C]
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=sampleMean H)
    (.of_forall fun ω => div_nonneg (sum_nonneg fun i _ => energy_pos _ _) (Nat.cast_nonneg _)) hmean B
  have tail : P.real {ω | B ≤ sampleMean H ω} ≤ p := by
    apply le_of_mul_le_mul_left (a:=B) _ hB
    calc
      _ ≤ _ := mark.trans hb
      _ = B*p := (div_mul_cancel₀ _ hp.ne').symm
  have incl : {ω | ε ≤ dist (rawMeat U ω) (fittedMeat K U Δ ω)} ⊆
      {ω | B ≤ sampleMean H ω} ∪ {ω | L < Real.sqrt g * ‖Δ ω‖} := by
    intro ω h
    by_contra bad
    have ok : sampleMean H ω < B := lt_of_not_ge (fun hm => bad (Or.inl hm))
    have fit : Real.sqrt g * ‖Δ ω‖ ≤ L := le_of_not_gt (fun hm => bad (Or.inr hm))
    exact (not_lt_of_ge (show ε ≤ _ from h))
      ((fittedMeat_bound hg' K U Δ ω hB.le hL ok.le fit).trans_lt small)
  exact ((measureReal_mono (μ:=P) incl).trans (measureReal_union_le _ _)).trans (add_le_add tail le_rfl)

end
end GenericML.BlockSandwich
