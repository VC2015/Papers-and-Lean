import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous coordinate derivatives determine the Fréchet derivative on
the three-index domain. The proof telescopes three one-dimensional mean
value expansions and controls their remainders in the product norm. -/
open Set Filter Asymptotics
open scoped Topology ContDiff
noncomputable section
namespace DRSelection.Model

abbrev Index := ℝ × ℝ × ℝ

noncomputable def row (a b c : ℝ) : Index →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
  b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
  c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem segment_change {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (a b : ℝ) :
    ∃ t, |t-a| ≤ |b-a| ∧ f b - f a = g t * (b-a) := by
  have cont := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ordered {s t : ℝ} (h : s < t) : ∃ c ∈ Ioo s t, f t-f s = g c*(t-s) := by
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f g h cont.continuousOn (fun x _ => hd x)
    exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr h.ne')).1 e).symm⟩
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c,⟨l,u⟩,e⟩ := ordered h
    exact ⟨c,by rw [abs_of_nonneg (sub_nonneg.mpr l.le),abs_of_nonneg (sub_nonneg.mpr h.le)]; linarith,e⟩
  · subst b; exact ⟨a,by simp,by simp⟩
  · obtain ⟨c,⟨l,u⟩,e⟩ := ordered h
    exact ⟨c,by rw [abs_of_nonpos (sub_nonpos.mpr u.le),abs_of_nonpos (sub_nonpos.mpr h.le)]; linarith,by linarith⟩

theorem hasFDerivAt_three {F a b c : Index → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (da : ∀ m n s, HasDerivAt (fun t => F (t,n,s)) (a (m,n,s)) m)
    (db : ∀ m n s, HasDerivAt (fun t => F (m,t,s)) (b (m,n,s)) n)
    (dc : ∀ m n s, HasDerivAt (fun t => F (m,n,t)) (c (m,n,s)) s)
    (x : Index) : HasFDerivAt F (row (a x) (b x) (c x)) x := by
  apply HasFDerivAtFilter.of_isLittleO
  apply isLittleO_iff.2
  intro ε hε
  have small : 0 < ε/3 := by linarith
  obtain ⟨r₁,p₁,h₁⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x := x)) _ small
  obtain ⟨r₂,p₂,h₂⟩ := Metric.continuousAt_iff.mp (hb.continuousAt (x := x)) _ small
  obtain ⟨r₃,p₃,h₃⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) _ small
  have rad := lt_min p₁ (lt_min p₂ p₃)
  filter_upwards [Metric.ball_mem_nhds x rad] with y hy
  change dist y x < min r₁ (min r₂ r₃) at hy
  have e₁ : |y.1-x.1| ≤ dist y x := le_max_left _ _
  have e₂ : |y.2.1-x.2.1| ≤ dist y x := (le_max_left _ _).trans (le_max_right _ _)
  have e₃ : |y.2.2-x.2.2| ≤ dist y x := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m,mclose,ma⟩ := segment_change (fun t => da t x.2.1 x.2.2) x.1 y.1
  obtain ⟨n,nclose,nb⟩ := segment_change (fun t => db y.1 t x.2.2) x.2.1 y.2.1
  obtain ⟨s,sclose,sc⟩ := segment_change (fun t => dc y.1 y.2.1 t) x.2.2 y.2.2
  have A : |a (m,x.2.1,x.2.2)-a x| ≤ ε/3 := (@h₁ (m,x.2.1,x.2.2) (by
    change max |m-x.1| (max |x.2.1-x.2.1| |x.2.2-x.2.2|) < r₁
    simp only [sub_self,abs_zero,max_self]
    exact max_lt ((mclose.trans e₁).trans_lt ((lt_min_iff.mp hy).1)) p₁)).le
  have B : |b (y.1,n,x.2.2)-b x| ≤ ε/3 := (@h₂ (y.1,n,x.2.2) (by
    change max |y.1-x.1| (max |n-x.2.1| |x.2.2-x.2.2|) < r₂
    simp only [sub_self,abs_zero]
    have z := (lt_min_iff.mp (lt_min_iff.mp hy).2).1
    exact max_lt (e₁.trans_lt z) (max_lt ((nclose.trans e₂).trans_lt z) p₂))).le
  have C : |c (y.1,y.2.1,s)-c x| ≤ ε/3 := (@h₃ (y.1,y.2.1,s) (by
    change max |y.1-x.1| (max |y.2.1-x.2.1| |s-x.2.2|) < r₃
    have z := (lt_min_iff.mp (lt_min_iff.mp hy).2).2
    exact max_lt (e₁.trans_lt z) (max_lt (e₂.trans_lt z) ((sclose.trans e₃).trans_lt z)))).le
  let U := (a (m,x.2.1,x.2.2)-a x)*(y.1-x.1)
  let V := (b (y.1,n,x.2.2)-b x)*(y.2.1-x.2.1)
  let H := (c (y.1,y.2.1,s)-c x)*(y.2.2-x.2.2)
  have bU : |U| ≤ (ε/3)*dist y x := by rw [abs_mul]; exact mul_le_mul A e₁ (abs_nonneg _) small.le
  have bV : |V| ≤ (ε/3)*dist y x := by rw [abs_mul]; exact mul_le_mul B e₂ (abs_nonneg _) small.le
  have bH : |H| ≤ (ε/3)*dist y x := by rw [abs_mul]; exact mul_le_mul C e₃ (abs_nonneg _) small.le
  change ‖F y-F x - row (a x) (b x) (c x) (y-x)‖ ≤ ε*‖y-x‖
  rw [Real.norm_eq_abs,←dist_eq_norm]
  have eq : F y-F x - row (a x) (b x) (c x) (y-x) = U+V+H := by
    change F y-F x - (a x*(y.1-x.1)+b x*(y.2.1-x.2.1)+c x*(y.2.2-x.2.2)) = _
    dsimp only [U,V,H]
    change F (y.1,x.2.1,x.2.2)-F x = _ at ma
    change F (y.1,y.2.1,x.2.2)-F (y.1,x.2.1,x.2.2) = _ at nb
    change F y-F (y.1,y.2.1,x.2.2) = _ at sc
    linarith only [ma,nb,sc]
  rw [eq]
  linarith only [abs_add_le (U+V) H,abs_add_le U V,bU,bV,bH]

theorem contDiff_three {F a b c : Index → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (da : ∀ m n s, HasDerivAt (fun t => F (t,n,s)) (a (m,n,s)) m)
    (db : ∀ m n s, HasDerivAt (fun t => F (m,t,s)) (b (m,n,s)) n)
    (dc : ∀ m n s, HasDerivAt (fun t => F (m,n,t)) (c (m,n,s)) s) : ContDiff ℝ ∞ F := by
  have H := hasFDerivAt_three ha.continuous hb.continuous hc.continuous da db dc
  apply contDiff_infty_iff_fderiv.2
  refine ⟨fun x => (H x).differentiableAt,?_⟩
  rw [show fderiv ℝ F = fun x => row (a x) (b x) (c x) from funext fun x => (H x).fderiv]
  exact ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)

end DRSelection.Model
