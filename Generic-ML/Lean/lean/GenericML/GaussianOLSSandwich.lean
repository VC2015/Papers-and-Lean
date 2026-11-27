import GenericML.GaussianOLSLLN
import GenericML.MatrixStudentization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fixed-dimensional joint sample moments of a conditional OLS design. They
determine the Gram matrix, the cross moment with the outcome, and the residual
sandwich meat. All coordinates of the degree-four moment vector obey a common
weak law under the conditional 4+δ envelope. -/
open MeasureTheory ProbabilityTheory Finset Set Filter Matrix
open GenericML.GaussianOLSLLN
open scoped Topology
namespace GenericML.GaussianOLSMoments
noncomputable section

abbrev Obs (d : ℕ) := ℝ × (Fin d → ℝ)
abbrev Atom (d : ℕ) := Option (Option (Fin d))
abbrev Feature (d : ℕ) := Fin 4 → Atom d
abbrev Moments (d : ℕ) := Feature d → ℝ
variable {d : ℕ}

def factor : Atom d → Obs d → ℝ
  | none, _ => 1
  | some none, w => w.1
  | some (some i), w => w.2 i

def monomial (f : Feature d) (w : Obs d) : ℝ := ∏ j, factor (f j) w
def weight (δ : ℝ) (w : Obs d) : ℝ := |w.1|^(4+δ)+‖w.2‖^(4+δ)
def empirical (n : ℕ) {Ω : Type*} (W : Fin n → Ω → Obs d) (ω : Ω) : Moments d :=
  fun f => sampleMean (fun i z => monomial f (W i z)) ω
def population (P : Measure (Obs d)) : Moments d := fun f => ∫ w,monomial f w ∂P

private theorem cont_factor (j : Atom d) : Continuous (factor j) := by
  rcases j with _|(_|i)
  · exact continuous_const
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

theorem cont_monomial (f : Feature d) : Continuous (monomial f) := by
  unfold monomial
  exact continuous_finset_prod _ fun j _ => cont_factor (f j)

private def envelope (w : Obs d) := max 1 (max |w.1| ‖w.2‖)

private theorem abs_factor_le (j : Atom d) (w : Obs d) : |factor j w| ≤ envelope w := by
  rcases j with _|(_|i)
  · simp [factor,envelope]
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (norm_le_pi_norm w.2 i).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem envelope_bound (w : Obs d) (q : ℝ) :
    envelope w ^ q ≤ 1+ |w.1|^q + ‖w.2‖^q := by
  have a := Real.rpow_nonneg (abs_nonneg w.1) q
  have b := Real.rpow_nonneg (norm_nonneg w.2) q
  unfold envelope
  rcases le_total 1 (max |w.1| ‖w.2‖) with h|h
  · rw [max_eq_right h]
    rcases le_total |w.1| ‖w.2‖ with g|g <;> simp [max_eq_right, max_eq_left,g] <;> linarith
  · rw [max_eq_left h,Real.one_rpow]; linarith

private theorem abs_monomial_le (f : Feature d) (w : Obs d) : |monomial f w| ≤ envelope w ^ 4 := by
  unfold monomial
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod (s:=univ) (fun j _ => abs_nonneg (factor (f j) w))
    (fun j _ => abs_factor_le (f j) w)

theorem moment_bound (f : Feature d) (w : Obs d) {δ : ℝ} (hδ : 0<δ) :
    |monomial f w| ^ (1+δ/4) ≤ 1 + weight δ w := by
  have he : 0 ≤ envelope w := (zero_le_one.trans (le_max_left _ _))
  have h := Real.rpow_le_rpow (abs_nonneg _) (abs_monomial_le f w) (by linarith : (0:ℝ) ≤ 1+δ/4)
  have mul : (4:ℝ)*(1+δ/4) = 4+δ := by ring
  rw [← Real.rpow_natCast (envelope w) 4, ← Real.rpow_mul he, Nat.cast_ofNat, mul] at h
  exact h.trans (by simpa [weight,add_assoc] using envelope_bound w (4+δ))

private theorem abs_bound (f : Feature d) (w : Obs d) {δ : ℝ} (hδ : 0<δ) :
    |monomial f w| ≤ 1 + weight δ w := by
  by_cases h : 1≤|monomial f w|
  · exact (Real.self_le_rpow_of_one_le h (by linarith : (1:ℝ) ≤ 1+δ/4)).trans (moment_bound f w hδ)
  · apply (le_of_not_ge h).trans
    dsimp [weight]
    linarith [Real.rpow_nonneg (abs_nonneg w.1) (4+δ),Real.rpow_nonneg (norm_nonneg w.2) (4+δ)]

theorem integrable_monomial (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) (f : Feature d) : Integrable (monomial f) P := by
  exact ((integrable_const (1:ℝ)).add iw).mono' (cont_monomial f).aestronglyMeasurable
    (ae_of_all _ (fun w => abs_bound f w hδ))

private theorem moment_integral (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ C : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) (hw : (∫ w,weight δ w ∂P) ≤ C) (f : Feature d) :
    Integrable (fun w => |monomial f w|^(1+δ/4)) P ∧
    (∫ w, |monomial f w|^(1+δ/4) ∂P) ≤ 1+C := by
  have ic : Integrable (fun w => 1+weight δ w) P := (integrable_const _).add iw
  have mf : Measurable (fun w => |monomial f w| ^ (1+δ/4)) := (cont_monomial f).abs.measurable.pow_const _
  have ii := ic.mono' mf.aestronglyMeasurable (ae_of_all _ (fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact moment_bound f w hδ))
  refine ⟨ii,?_⟩
  have h := integral_mono ii ic (fun w => moment_bound f w hδ)
  rw [integral_add (integrable_const _) iw] at h
  simpa using h.trans (add_le_add_left hw _)

/-- The same integer N works for every fixed conditional law P with moment
bound C and every iid row with law P, including rows on a different space. -/
theorem rawMoments_concentrate (d : ℕ) {δ C ε p : ℝ} (hδ : 0<δ) (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w,weight δ w ∂P) ≤ C),
      μ.real {ω | ε < ‖empirical n W ω - population P‖} ≤ p := by
  classical
  let k := Fintype.card (Feature d)
  have hk : (0:ℝ)<k := by exact_mod_cast Fintype.card_pos
  obtain ⟨N,hN⟩ := uniformWeakLaw (C:=1+C) (η:=δ/4) (by linarith) hε (div_pos hp hk)
  refine ⟨max 1 N,?_⟩
  intro n hn P _ Ω _ μ _ W ident ind iw hw
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let E := fun (f : Feature d) => {ω | ε ≤ |empirical n W ω f - population P f|}
  have one (f : Feature d) : μ.real (E f) ≤ p / k := by
    let X := fun i z => monomial f (W i z)
    have hi (i : Fin n) := (ident i).comp (cont_monomial f).measurable
    have hi' (i : Fin n) := (hi i).comp (u:=fun t : ℝ => |t|^(1+δ/4)) (continuous_abs.measurable.pow_const _)
    have integr (i : Fin n) : Integrable (X i) μ := (hi i).integrable_iff.2 (integrable_monomial P hδ iw f)
    obtain ⟨hI, hbound⟩ := moment_integral P hδ iw hw f
    have U := hN n (by omega) μ X integr (fun i j hij =>
        (ind hij).comp (cont_monomial f).measurable (cont_monomial f).measurable)
      (fun i => (hi' i).integrable_iff.2 hI) (fun i => (hi' i).integral_eq.trans_le hbound)
    have same (i : Fin n) : (∫ w,X i w ∂μ) = population P f := (hi i).integral_eq
    rw [integral_mean μ X integr] at U
    simpa [E,empirical,X,same,hn'.ne', mul_div_cancel_left₀] using U
  have sub : {ω | ε < ‖empirical n W ω - population P‖} ⊆ ⋃ f,E f := by
    intro ω h
    by_contra! no
    have small (i : Feature d) : ‖(empirical n W ω - population P) i‖ ≤ ε := by
      have hn : ω ∉ E i := fun mem => no (mem_iUnion.mpr ⟨i,mem⟩)
      exact (lt_of_not_ge hn).le
    exact (not_lt_of_ge ((pi_norm_le_iff_of_nonneg hε.le).2 small)) h
  have U := (measureReal_mono (μ:=μ) sub).trans (measureReal_iUnion_fintype_le E)
  have b := U.trans (sum_le_sum (fun i _ => one i))
  simp only [sum_const, card_univ, nsmul_eq_mul] at b
  change _ ≤ (k:ℝ)*(p/k) at b
  exact b.trans_eq (by field_simp [hk.ne'])

private abbrev xx (i : Fin d) : Atom d := some (some i)
private abbrev yy : Atom d := some none

def vector (w : Obs d) : Moments d := fun f => monomial f w
def gram (m : Moments d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => m ![xx i,xx j,none,none]
def cross (m : Moments d) : Fin d → ℝ := fun i => m ![xx i,yy,none,none]

private def coordinate (a b c e : Atom d) : Moments d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj ![a,b,c,e]

private def meatEntry (b : Fin d → ℝ) (i j : Fin d) : Moments d →L[ℝ] ℝ :=
  coordinate (xx i) (xx j) yy yy -
  (2:ℝ) • (∑ k, b k • coordinate (xx i) (xx j) yy (xx k)) +
  ∑ k, ∑ l, (b k*b l) • coordinate (xx i) (xx j) (xx k) (xx l)

def meat (m : Moments d) (b : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => meatEntry b i j m

theorem continuous_gram : Continuous (@gram d) := by
  exact continuous_pi fun i => continuous_pi fun j => continuous_apply _
theorem continuous_cross : Continuous (@cross d) := continuous_pi fun _ => continuous_apply _

private theorem meat_formula (m : Moments d) (b : Fin d → ℝ) (i j : Fin d) :
    meat m b i j = m ![xx i,xx j,yy,yy] -
      2*(∑ k, b k*m ![xx i,xx j,yy,xx k]) +
      ∑ k, ∑ l,b k*b l*m ![xx i,xx j,xx k,xx l] := by
  simp [meat,meatEntry,coordinate,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem continuous_meat : Continuous (fun p : Moments d × (Fin d→ℝ) => meat p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp_rw [meat_formula]
  fun_prop

theorem gram_vector (w : Obs d) (i j : Fin d) : gram (vector w) i j = w.2 i*w.2 j := by
  simp [gram,vector,monomial,Fin.prod_univ_four,factor]
theorem cross_vector (w : Obs d) (i : Fin d) : cross (vector w) i = w.2 i*w.1 := by
  simp [cross,vector,monomial,Fin.prod_univ_four,factor]

/-- The degree-four polynomial in the joint moments evaluates exactly to the
squared fitted residual times the two regressor coordinates. -/
theorem meat_vector (w : Obs d) (b : Fin d → ℝ) (i j : Fin d) :
    meat (vector w) b i j = (w.1-dotProduct w.2 b)^2*w.2 i*w.2 j := by
  simp only [meat_formula,vector,monomial,Fin.prod_univ_four,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_succ,factor,xx,yy]
  simp [Matrix.cons_val, factor,xx,yy]
  unfold dotProduct
  rw [sub_sq]
  simp only [pow_two, add_mul,sub_mul, Finset.sum_mul,Finset.mul_sum]
  ring_nf
  simp only [mul_comm, mul_left_comm, mul_assoc]

private theorem int_vector (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) : Integrable (@vector d) P := by
  have c : Continuous (@vector d) := continuous_pi fun f => cont_monomial f
  apply ((integrable_const (1:ℝ)).add iw).mono' c.aestronglyMeasurable
  apply ae_of_all
  intro w
  have hle : 0 ≤ 1+weight δ w := by unfold weight; positivity
  apply (pi_norm_le_iff_of_nonneg hle).2
  intro f; exact abs_bound f w hδ

theorem population_vector (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) : population P = ∫ w, vector w ∂P := by
  funext i
  exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Feature d => ℝ) i).integral_comp_comm (int_vector P hδ iw)

theorem population_meat (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) (b : Fin d→ℝ) (i j : Fin d) :
    meat (population P) b i j = ∫ w, (w.1-dotProduct w.2 b)^2*w.2 i*w.2 j ∂P := by
  rw [population_vector P hδ iw]
  change meatEntry b i j _ = _
  rw [← (meatEntry b i j).integral_comp_comm (int_vector P hδ iw)]
  exact integral_congr_ae (ae_of_all _ (fun w => meat_vector w b i j))

theorem empirical_vector {Ω : Type*} (n : ℕ) (W : Fin n → Ω → Obs d) (ω : Ω) :
    empirical n W ω = (n:ℝ)⁻¹ • ∑ i, vector (W i ω) := by
  funext f
  simp [empirical,sampleMean,vector,Pi.smul_apply,Finset.sum_apply,div_eq_inv_mul]

theorem empirical_meat {Ω : Type*} (n : ℕ) (W : Fin n → Ω → Obs d) (ω : Ω)
    (b : Fin d→ℝ) (i j : Fin d) :
    meat (empirical n W ω) b i j =
    (∑ k, ((W k ω).1-dotProduct (W k ω).2 b)^2*(W k ω).2 i*(W k ω).2 j)/n := by
  rw [empirical_vector]
  change meatEntry b i j _ = _
  rw [map_smul,map_sum]
  simp only [smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact sum_congr rfl (fun k _ => meat_vector (W k ω) b i j)

theorem empirical_meat_psd {n : ℕ} {Ω : Type*} (W : Fin n → Ω → Obs d) (ω : Ω)
    (b : Fin d → ℝ) : (meat (empirical n W ω) b).PosSemidef := by
  let D : Matrix (Fin n) (Fin d) ℝ := fun r i =>
    (((W r ω).1-dotProduct (W r ω).2 b)*(W r ω).2 i) / Real.sqrt n
  suffices h : meat (empirical n W ω) b = D.conjTranspose * D by
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self D
  ext i j
  rw [empirical_meat, Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.conjTranspose_apply]
  change _ / (n:ℝ) = ( _ / Real.sqrt n) * (_ / Real.sqrt n)
  rw [div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- The population raw moment vector lies in a fixed compact coordinate box. -/
theorem population_norm_le (P : Measure (Obs d)) [IsProbabilityMeasure P]
    {δ C : ℝ} (hδ : 0<δ) (iw : Integrable (weight δ) P) (hw : (∫ w,weight δ w ∂P) ≤ C) :
    ‖population P‖ ≤ 1+C := by
  have nc : 0 ≤ C := (integral_nonneg (μ:=P) (fun w => by
    dsimp [weight]; positivity : ∀ w : Obs d, 0≤weight δ w)).trans hw
  apply (pi_norm_le_iff_of_nonneg (by linarith)).2
  intro f
  apply abs_integral_le_integral_abs.trans
  have b := integral_mono (integrable_monomial P hδ iw f).abs ((integrable_const (1:ℝ)).add iw)
    (fun w => abs_bound f w hδ)
  simp only [Pi.add_apply] at b
  rw [integral_add (integrable_const _) iw] at b
  simpa using b.trans (add_le_add_left hw _)

def fit (m : Moments d) := (gram m)⁻¹ *ᵥ (cross m)
def estimatedPair (m : Moments d) := (gram m, meat m (fit m))

theorem empirical_formula_gram {n : ℕ} {Ω : Type*} (W : Fin n → Ω → Obs d) (ω : Ω)
    (i j : Fin d) : gram (empirical n W ω) i j =
      (∑ k, (W k ω).2 i * (W k ω).2 j)/n := by
  unfold gram empirical sampleMean
  simp [monomial,Fin.prod_univ_four,factor]
theorem population_formula_gram (P : Measure (Obs d)) (i j : Fin d) :
    gram (population P) i j = ∫ w,w.2 i*w.2 j ∂P := by
  simp [gram,population,monomial,Fin.prod_univ_four,factor]
theorem empirical_formula_cross {n : ℕ} {Ω : Type*} (W : Fin n → Ω → Obs d) (ω : Ω)
    (i : Fin d) : cross (empirical n W ω) i = (∑ k, (W k ω).2 i * (W k ω).1)/n := by
  simp [cross,empirical,sampleMean,monomial,Fin.prod_univ_four,factor]
theorem population_formula_cross (P : Measure (Obs d)) (i : Fin d) :
    cross (population P) i = ∫ w,w.2 i*w.1 ∂P := by
  simp [cross,population,monomial,Fin.prod_univ_four,factor]

theorem continuousAt_fit (m : Moments d) (inv : (gram m).det ≠ 0) :
    ContinuousAt fit m := by
  have cg : ContinuousAt (gram (d:=d)) m := continuous_gram.continuousAt
  have ci : ContinuousAt (fun t : Moments d => (gram t)⁻¹) m :=
    (MatrixStudentization.matrixInverse_continuousAt (gram m) inv).comp cg
  have cc : ContinuousAt (cross (d:=d)) m := continuous_cross.continuousAt
  have cp : ContinuousAt (fun t : Moments d => ((gram t)⁻¹,cross t)) m := ci.prodMk cc
  have cm : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => q.1 *ᵥ q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact cm.continuousAt.comp cp

private theorem continuousAt_fitPair {E F G H : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H] (m : E)
    (q : E → F) (b : E → G) (j : E × G → H) (hq : ContinuousAt q m)
    (hb : ContinuousAt b m) (hj : ContinuousAt j (m,b m)) :
    ContinuousAt (fun t => (q t, j (t,b t))) m :=
  hq.prodMk (ContinuousAt.comp (f:=fun t => (t,b t)) (x:=m) hj (continuousAt_id.prodMk hb))

theorem continuousAt_estimatedPair (m : Moments d) (inv : (gram m).det ≠ 0) :
    ContinuousAt estimatedPair m :=
  continuousAt_fitPair m gram fit (fun p => meat p.1 p.2) continuous_gram.continuousAt
    (continuousAt_fit m inv) continuous_meat.continuousAt

attribute [local instance] Matrix.seminormedAddCommGroup

/-- On any uniformly nonsingular population Gram class, raw moment consistency
implies consistency of the Gram and the residual meat computed at estimated OLS
coefficients. The bound is uniform over the conditional input probability laws. -/
theorem estimatedPair_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w,weight δ w ∂P) ≤ C)
      (_ : gram (population P) ∈ MatrixStudentization.conditioned d (1+C) c),
      μ.real {ω | ε ≤ dist (estimatedPair (population P)) (estimatedPair (empirical n W ω))} ≤ p := by
  let K : Set (Moments d) := Metric.closedBall 0 (1+C) ∩
    gram ⁻¹' MatrixStudentization.conditioned d (1+C) c
  have comp : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((MatrixStudentization.compact_conditioned (d:=d) (1+C) c).isClosed.preimage continuous_gram)
  have cont (m : Moments d) (hm : m∈K) : ContinuousWithinAt estimatedPair univ m :=
    (continuousAt_estimatedPair m (MatrixStudentization.posDef_of_conditioned hc hm.2).det_pos.ne').continuousWithinAt
  obtain ⟨r,hr,continuity⟩ := MatrixStudentization.uniformNearWithin estimatedPair K univ comp
    (subset_univ _) cont hε
  obtain ⟨N,hN⟩ := rawMoments_concentrate d (C:=C) hδ (half_pos hr) hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ
  have mem : population P ∈ K :=
    ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using population_norm_le P hδ iw hw,hQ⟩
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw)
  intro ω bad
  by_contra! no
  have dist' : dist (population P) (empirical n W ω) < r := by
    rw [dist_comm,dist_eq_norm]
    change ¬ r/2 < ‖empirical n W ω - population P‖ at no
    linarith
  exact (not_lt_of_ge bad) (continuity _ mem _ (mem_univ _) dist')

/-- Lower eigenvalue condition in quadratic-form language. -/
def lowerForm (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin d→ℝ, c*(∑ i, (v i)^2) ≤ dotProduct (star v) (A *ᵥ v)

theorem populationGram_class (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ C c : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) (hw : (∫ w,weight δ w ∂P) ≤ C)
    (hQ : lowerForm (gram (population P)) c) :
    gram (population P) ∈ MatrixStudentization.conditioned d (1+C) c := by
  refine ⟨?_,Matrix.IsHermitian.ext ?_,hQ⟩
  · intro i _ j _
    exact abs_le.mp ((norm_le_pi_norm (population P) ![xx i,xx j,none,none]).trans (population_norm_le P hδ iw hw))
  · intro i j
    simp only [star_trivial,population_formula_gram]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))

private def classBox (d : ℕ) (C c : ℝ) : Set (Moments d) :=
  Metric.closedBall 0 (1+C) ∩ gram ⁻¹' MatrixStudentization.conditioned d (1+C) c

private theorem compactBox (d : ℕ) (C c : ℝ) : IsCompact (classBox d C c) :=
  (isCompact_closedBall _ _).inter_right
    ((MatrixStudentization.compact_conditioned (d:=d) (1+C) c).isClosed.preimage continuous_gram)

/-- A uniform degree-four moment envelope and a Gram eigenvalue floor bound
the coordinates of the population meat, although the population slope varies. -/
theorem uniformConditioned (d : ℕ) (δ C c : ℝ) (hδ : 0<δ) (hc : 0<c) :
    ∃ B : ℝ, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      estimatedPair (population P) ∈ (MatrixStudentization.conditioned d B c) ×ˢ
        (MatrixStudentization.conditioned d B c) := by
  have cont : ContinuousOn (fun m : Moments d => (estimatedPair m).2) (classBox d C c) :=
    fun m hm => (continuous_snd.continuousAt.comp (continuousAt_estimatedPair m
      (MatrixStudentization.posDef_of_conditioned hc hm.2).det_pos.ne')).continuousWithinAt
  obtain ⟨D,hD⟩ := (compactBox d C c).exists_bound_of_continuousOn cont
  refine ⟨max (1+C) D,?_⟩
  intro P _ iw hw hQ hJ
  let m := population P
  have Qmem := populationGram_class P hδ iw hw hQ
  have mem : m ∈ classBox d C c :=
    ⟨by simpa [m,Metric.mem_closedBall] using population_norm_le P hδ iw hw,Qmem⟩
  refine ⟨⟨?_,Qmem.2⟩,⟨?_,Matrix.IsHermitian.ext ?_,hJ⟩⟩
  · intro i _ j _
    exact abs_le.mp ((abs_le.mpr (Qmem.1 i trivial j trivial)).trans (le_max_left _ _))
  · intro i _ j _
    exact abs_le.mp ((Matrix.norm_entry_le_entrywise_sup_norm ((estimatedPair m).2)).trans
      ((hD m mem).trans (le_max_right _ _)))
  · intro i j
    simp only [estimatedPair,star_trivial,population_meat P hδ iw]
    exact integral_congr_ae (ae_of_all _ (fun _ => by ring))

/-- Conditional, uniform consistency of the relative residual-based OLS sandwich,
starting with iid rows, the original moment envelope and the eigenvalue floors. -/
theorem relativeSandwich_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      μ.real {ω | ε ≤ dist (1 : Matrix (Fin d) (Fin d) ℝ)
        (MatrixStudentization.sandwich (estimatedPair (empirical n W ω)) *
           (MatrixStudentization.sandwich (estimatedPair (population P)))⁻¹)} ≤ p := by
  obtain ⟨B,hB⟩ := uniformConditioned d δ C c hδ hc
  obtain ⟨r,hr,hrel⟩ := MatrixStudentization.uniformRelativeSandwich d B c hc hε
  obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ hJ
  have mem := hB P iw hw hQ hJ
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw (populationGram_class P hδ iw hw hQ))
  intro ω bad
  by_contra no
  exact (not_lt_of_ge bad) (hrel _ mem (estimatedPair (empirical n W ω)) (lt_of_not_ge no))

/-- On the same class, the fitted standardizing matrix and sandwich themselves
converge jointly. This supplies the multiplier in the studentized score identity. -/
theorem multiplier_concentrate (d : ℕ) {δ C c ε p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w, weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c) (_ : lowerForm (estimatedPair (population P)).2 c),
      let pair := fun u : MatrixStudentization.Mat d × MatrixStudentization.Mat d =>
        (MatrixStudentization.sandwich u, MatrixStudentization.multiplier u)
      μ.real {ω | ε ≤ dist (pair (estimatedPair (population P))) (pair (estimatedPair (empirical n W ω)))} ≤ p := by
  obtain ⟨B,hB⟩ := uniformConditioned d δ C c hδ hc
  obtain ⟨r,hr,hrel⟩ := MatrixStudentization.uniformSandwichMultiplier d B c hc hε
  obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw hQ hJ
  have mem := hB P iw hw hQ hJ
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw (populationGram_class P hδ iw hw hQ))
  intro ω bad
  by_contra no
  exact (not_lt_of_ge bad) (hrel _ mem (estimatedPair (empirical n W ω)) (empirical_meat_psd W ω _) (lt_of_not_ge no))

end
end GenericML.GaussianOLSMoments
