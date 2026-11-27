import GaussianLikelihood
import GaussianRepresentation
import FullIdentification
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! In a single instrument cell, an interior observed mass admits exactly
one interior correlation for each outcome index strictly between its
Fréchet bounds. Plackett's derivative makes this graph smooth. At the
two degenerate observed masses the open-correlation fiber is instead a
straight interval at the corresponding infinite outcome index. -/
open Set Filter ProbabilityTheory
open scoped Topology ContDiff
open DRSelection.Gaussian DRSelection.Gaussian.Plackett DRSelection.Classification
noncomputable section
namespace DRSelection.Relaxed

private noncomputable def fisherInverse (r : ℝ) := Real.log ((1+r)/(1-r))/2

private theorem tanh_fisherInverse {r : ℝ} (hr : |r| < 1) :
    Real.tanh (fisherInverse r) = r := by
  have h := abs_lt.mp hr
  have den : 0 < 1-r := by linarith [h.2]
  have num : 0 < 1+r := by linarith [h.1]
  let x := fisherInverse r
  have square : Real.exp x * Real.exp x = (1+r)/(1-r) := by
    rw [← Real.exp_add,show x+x = Real.log ((1+r)/(1-r)) by dsimp [x,fisherInverse]; ring,
      Real.exp_log (div_pos num den)]
  have ep := Real.exp_pos x
  change Real.tanh x = r
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,Real.exp_neg]
  apply (div_eq_iff (by positivity : (Real.exp x + (Real.exp x)⁻¹)/2 ≠ 0)).2
  field_simp [ep.ne']
  field_simp [den.ne'] at square
  nlinarith only [square]

/-- Smoothness in the original correlation coordinate on the open Gaussian strip. -/
theorem smooth_finite_cell (c : ℝ) (m r : ℝ) (hr : |r| < 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => curve x.1 c x.2) (m,r) := by
  have h := abs_lt.mp hr
  have den : 0 < 1-r := by linarith [h.2]
  have num : 0 < 1+r := by linarith [h.1]
  have coord : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => fisherInverse x.2) (m,r) := by
    apply ContDiffAt.div_const
    apply ContDiffAt.log
    · exact (contDiffAt_const.add contDiffAt_snd).div (contDiffAt_const.sub contDiffAt_snd) den.ne'
    · exact (div_pos num den).ne'
  have H := DRSelection.Model.smooth_upperCell.contDiffAt.comp (m,r)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk coord) :
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (x.1,c,fisherInverse x.2)) (m,r))
  apply H.congr_of_eventuallyEq
  filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hr]
    with p hp
  change curve p.1 c p.2 = curve p.1 c (Real.tanh (fisherInverse p.2))
  rw [tanh_fisherInverse hp]

private theorem smooth_level_graph {F : ℝ × ℝ → ℝ} {m r b : ℝ}
    (h : ContDiffAt ℝ ∞ F (m,r)) (d : HasDerivAt (fun t => F (m,t)) b r) (hb : b ≠ 0) :
    ∃ g : ℝ → ℝ, g m = r ∧ ContDiffAt ℝ ∞ g m ∧
      ∀ᶠ x in 𝓝 m, F (x,g x) = F (m,r) := by
  let B := fderiv ℝ F (m,r)
  have hd : HasFDerivAt F B (m,r) := (h.differentiableAt (by simp)).hasFDerivAt
  have bb : B (0,1) = b := by
    have eq := (hd.comp r (hasFDerivAt_prodMk_right m r)).unique d.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun eq 1
  have rep (x y : ℝ) : B (x,y) = x * B (1,0) + y * b := by
    have e : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [e, map_add,map_smul,map_smul,bb]; rfl
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod B
  have inj : Function.Injective L := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change x = x' at hx
    change B (x,y) = B (x',y') at hy
    subst x'
    rw [rep x y,rep x y'] at hy
    exact Prod.ext rfl (mul_right_cancel₀ hb (add_left_cancel hy))
  have sur : Function.Surjective L := by
    rintro ⟨u,v⟩
    refine ⟨(u, (v-u*B (1,0))/b), Prod.ext rfl ?_⟩
    change B (_,_) = v
    rw [rep,div_mul_cancel₀ _ hb]; ring
  let T := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  let H := fun x : ℝ × ℝ => (x.1,F x)
  have dH : HasFDerivAt H (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (m,r) := by
    rw [show (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L from ContinuousLinearEquiv.coe_ofBijective ..]
    exact hasFDerivAt_fst.prodMk hd
  have sm : ContDiffAt ℝ ∞ H (m,r) := contDiffAt_fst.prodMk h
  let G := sm.localInverse dH (by simp)
  let v := F (m,r)
  have at₀ : G (m,v) = (m,r) := sm.localInverse_apply_image dH (by simp)
  have smG : ContDiffAt ℝ ∞ G (m,v) := sm.to_localInverse dH (by simp)
  have right : ∀ᶠ u in 𝓝 (m,v), H (G u) = u :=
    (sm.hasStrictFDerivAt' dH (by simp)).eventually_right_inverse
  refine ⟨fun x => (G (x,v)).2, congrArg Prod.snd at₀, contDiffAt_snd.comp m
    (smG.comp m (contDiffAt_id.prodMk contDiffAt_const)), ?_⟩
  have tend : Tendsto (fun x : ℝ => (x,v)) (𝓝 m) (𝓝 (m,v)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [tend.eventually right] with x hx
  have xeq : (G (x,v)).1 = x := congrArg Prod.fst hx
  have result : F ((G (x,v)).1,(G (x,v)).2) = v := congrArg Prod.snd hx
  rwa [xeq] at result


/-- These are exactly the finite outcome scores at which the two Fréchet
inequalities are strict when the observed cell mass lies between zero and
the selection probability. -/
noncomputable def scoreDomain (c q : ℝ) : Set ℝ := {m | q < Phi m ∧ Phi m < 1 - Phi c + q}

theorem scoreDomain_interval (c q : ℝ) (hq : q ∈ Ioo (0:ℝ) (Phi c)) :
    scoreDomain c q = Ioo (score q) (score (1-Phi c+q)) := by
  obtain ⟨pc0,pc1⟩ := phi_strict_bounds c
  have lo : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1,hq.2.trans pc1⟩
  have hi : 1-Phi c+q ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  ext m
  change (q < Phi m ∧ Phi m < 1-Phi c+q) ↔ score q < m ∧ m < score (1-Phi c+q)
  rw [← phi_strictMono.lt_iff_lt (a:=score q) (b:=m), ← phi_strictMono.lt_iff_lt (a:=m)
    (b:=score (1-Phi c+q)),phi_score lo,phi_score hi]

private theorem interior_solution {m c q : ℝ} (hq : q ∈ Ioo (0:ℝ) (Phi c)) :
    (∃! r, r ∈ Ioo (-1:ℝ) 1 ∧ curve m c r = q) ↔ m ∈ scoreDomain c q := by
  let hM := curve_strictMonoOn m c
  have left : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have right : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  constructor
  · rintro ⟨r,⟨hr,eq⟩,_⟩
    have rr : r ∈ Icc (-1:ℝ) 1 := ⟨hr.1.le,hr.2.le⟩
    have low := hM left rr hr.1
    have high := hM rr right hr.2
    rw [curve_neg_one,eq] at low
    rw [curve_one,eq] at high
    exact ⟨(lt_min_iff.mp high).1,by linarith [(max_lt_iff.mp low).2]⟩
  · rintro ⟨l,u⟩
    have low : max 0 (Phi m + Phi c - 1) < q := max_lt hq.1 (by linarith)
    have high : q < min (Phi m) (Phi c) := lt_min l hq.2
    obtain ⟨r,⟨hr,eq⟩,uniq⟩ := existsUnique_correlation m c q low.le high.le
    have a : r ≠ -1 := by intro e; rw [e,curve_neg_one] at eq; exact low.ne eq
    have b : r ≠ 1 := by intro e; rw [e,curve_one] at eq; exact high.ne' eq
    exact ⟨r,⟨⟨lt_of_le_of_ne hr.1 a.symm,lt_of_le_of_ne hr.2 b⟩,eq⟩,
      fun s hs => uniq s ⟨⟨hs.1.1.le,hs.1.2.le⟩,hs.2⟩⟩

/-- With an interior observed mass, the full nonsingular fiber is the graph
of one smooth function on the open interval of admissible finite outcome
scores. The first-coordinate projection is the inverse of its graph chart. -/
theorem interior_fiber_graph (c q : ℝ) (hq : q ∈ Ioo (0:ℝ) (Phi c)) :
    IsOpen (scoreDomain c q) ∧ (scoreDomain c q).Nonempty ∧
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (scoreDomain c q) ∧
      ∀ m r, (r ∈ Ioo (-1:ℝ) 1 ∧ curve m c r = q) ↔
        (m ∈ scoreDomain c q ∧ r = g m) := by
  classical
  have op : IsOpen (scoreDomain c q) :=
    (isOpen_lt continuous_const phi_continuous).inter (isOpen_lt phi_continuous continuous_const)
  have pc := phi_strict_bounds c
  let u := q+(1-Phi c)/2
  have hu : u ∈ Ioo (0:ℝ) 1 := by
    dsimp [u]; exact ⟨by linarith [hq.1,pc.2],by linarith [hq.2,pc.2]⟩
  obtain ⟨m₀,hm₀,-⟩ := normal_score_exists hu
  have m₀in : m₀ ∈ scoreDomain c q := by
    change q < Phi m₀ ∧ Phi m₀ < 1-Phi c+q
    rw [hm₀]; dsimp [u]; constructor <;> linarith [pc.2]
  let g (m : ℝ) := if h : m ∈ scoreDomain c q then
    Classical.choose ((interior_solution hq).mpr h).exists else 0
  have spec (m : ℝ) (hm : m ∈ scoreDomain c q) :
      g m ∈ Ioo (-1:ℝ) 1 ∧ curve m c (g m) = q := by
    simp only [g,dif_pos hm]; exact Classical.choose_spec ((interior_solution hq).mpr hm).exists
  have unique (m r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1 ∧ curve m c r = q) :
      m ∈ scoreDomain c q ∧ r = g m := by
    have uniq : ∀ s, s ∈ Ioo (-1:ℝ) 1 ∧ curve m c s = q → s = r := by
      intro s hs
      exact (curve_strictMonoOn m c).injOn ⟨hs.1.1.le,hs.1.2.le⟩ ⟨hr.1.1.le,hr.1.2.le⟩
        (hs.2.trans hr.2.symm)
    have hm := (interior_solution hq).mp ⟨r,hr,uniq⟩
    exact ⟨hm,(uniq _ (spec _ hm)).symm⟩
  refine ⟨op,⟨m₀,m₀in⟩,g,?_,fun m r => ⟨unique m r,fun ⟨hm,e⟩ => e ▸ spec m hm⟩⟩
  intro m hm
  obtain ⟨hin,he⟩ := spec m hm
  have hr := abs_lt.mpr hin
  have pos : 0 < jointPdf m c (g m) := div_pos (mul_pos
    (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero)) (scale_pos hr)
  obtain ⟨branch,at_m,smooth,eq⟩ := smooth_level_graph
    (smooth_finite_cell c m (g m) hr) (curve_hasDerivAt m c _ hr) pos.ne'
  have near : ∀ᶠ x in 𝓝 m, branch x ∈ Ioo (-1:ℝ) 1 :=
    smooth.continuousAt.eventually (isOpen_Ioo.mem_nhds (at_m ▸ hin))
  apply ContDiffAt.contDiffWithinAt
  apply smooth.congr_of_eventuallyEq
  filter_upwards [near,eq] with x hx ex
  exact (unique x _ ⟨hx,ex.trans he⟩).2.symm

/-- The open-correlation part of each saturated cell lives at a single
infinite outcome score. Its free coordinate ranges over the full open
correlation interval. -/
theorem saturated_open_fibers (s : Score) (c r : ℝ) (hr : |r| < 1) :
    (moment s c r = 0 ↔ s = .bottom) ∧ (moment s c r = Phi c ↔ s = .top) := by
  have h := phi_strict_bounds c
  cases s with
  | bottom => simp [Classification.moment,h.1.ne',h.1.ne]
  | top => simp [Classification.moment,h.1.ne',h.1.ne]
  | finite m =>
    have hh := strict_cells (m:=m) (c:=c) (d:=c+1) hr (by linarith)
    simp [Classification.moment,hh.1.ne',hh.2.1.ne]

/-- At independence the mixed outcome/correlation derivative can be
negative, although the first correlation derivative is strictly positive. -/
theorem mixed_partial_at_independence (m c : ℝ) :
    HasDerivAt (fun t => deriv (curve t c) 0) (pdf c * (-m*pdf m)) m := by
  have slope (t : ℝ) : deriv (curve t c) 0 = pdf c * pdf t := by
    rw [(curve_hasDerivAt t c 0 (by norm_num)).deriv]
    simp [jointPdf,scale,idx]
  simpa only [slope] using (hasDerivAt_pdf m).const_mul (pdf c)

end DRSelection.Relaxed
