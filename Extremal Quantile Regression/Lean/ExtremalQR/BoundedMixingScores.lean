import ExtremalQR.IntermediateLagCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Covariance control for bounded functions of past and future observations.
Integrating the mixing estimate over level sets preserves the rare-event
bound even when the design weights vary within a threshold cell. -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private theorem layer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f h : Ω → ℝ) (mf : Measurable f) (mh : Measurable h) (unit : ∀ w, f w ∈ Icc 0 1)
    (B : ℝ) (bd : ∀ w, |h w| ≤ B) :
    (∫ w, f w*h w ∂P) = ∫ t in Ioc (0:ℝ) 1, ∫ w in {w | t ≤ f w}, h w ∂P := by
  let k := fun w (t : ℝ) => if t ≤ f w then h w else 0
  have val (w) : (∫ t in Ioc (0:ℝ) 1, k w t) = f w*h w := by
    change (∫ t in Ioc (0:ℝ) 1, (Iic (f w)).indicator (fun _ => h w) t) = _
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have e : Iic (f w) ∩ Ioc 0 1 = Ioc 0 (f w) := by
      ext t; constructor
      · rintro ⟨a,b,c⟩; exact ⟨b,a⟩
      · rintro ⟨a,b⟩; exact ⟨b,a,b.trans (unit w).2⟩
    rw [e,setIntegral_const,Real.volume_real_Ioc_of_le (unit w).1,sub_zero,smul_eq_mul]
  have m : Measurable (Function.uncurry k) :=
    Measurable.ite (measurableSet_le measurable_snd (mf.comp measurable_fst))
      (mh.comp measurable_fst) measurable_const
  have swap : (∫ w, ∫ t in Ioc (0:ℝ) 1, k w t ∂volume ∂P) =
      ∫ t in Ioc (0:ℝ) 1, ∫ w, k w t ∂P := by
    apply integral_integral_swap
    apply (integrable_const B).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change |if z.2 ≤ f z.1 then h z.1 else 0| ≤ B
      split <;> simp_all [le_trans (abs_nonneg (h z.1)) (bd z.1)]
  simp_rw [← val]
  rw [swap]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  exact integral_indicator (measurableSet_le measurable_const mf)

private theorem integrate_unit_bound (f : ℝ → ℝ) (a : ℝ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, |f t| ≤ a) :
    |∫ t in Ioc (0:ℝ) 1, f t| ≤ a := by
  have bd := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioc (0:ℝ) 1) (C := a) (f := f) (by simp) (fun x hx => h x hx)
  simpa [Real.volume_real_Ioc_of_le zero_le_one] using bd

/-- Positive-level rectangles alone control the covariance of arbitrary
measurable weights valued in [0,1]. -/
theorem covariance_of_level_sets {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → ℝ) (mf : Measurable f) (mg : Measurable g)
    (uf : ∀ w, f w ∈ Icc 0 1) (ug : ∀ w, g w ∈ Icc 0 1)
    (a : ℝ) (mix : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1,
      |P.real ({w | t ≤ f w} ∩ {w | u ≤ g w}) -
        P.real {w | t ≤ f w} * P.real {w | u ≤ g w}| ≤ a) :
    |(∫ w, f w*g w ∂P) - (∫ w, f w ∂P)*(∫ w, g w ∂P)| ≤ a := by
  let v := ∫ w, g w ∂P
  have ib (q : Ω → ℝ) (mq : Measurable q) (uq : ∀ w, q w ∈ Icc 0 1) : Integrable q P :=
    (integrable_const (1:ℝ)).mono' mq.aestronglyMeasurable
      (.of_forall fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (uq w).1] using (uq w).2)
  have fg : Integrable (fun w => f w*g w) P :=
    ib _ (mf.mul mg) fun w => ⟨mul_nonneg (uf w).1 (ug w).1,
      mul_le_one₀ (uf w).2 (ug w).1 (ug w).2⟩
  have form : (∫ w, f w*(g w-v) ∂P) = (∫ w, f w*g w ∂P)-(∫ w, f w ∂P)*v := by
    simp_rw [mul_sub]
    rw [integral_sub fg ((ib f mf uf).mul_const _),integral_mul_const]
  change |_ - _*v| ≤ a
  rw [← form,layer P f _ mf (mg.sub_const v) uf (1+|v|) (fun w =>
    (abs_sub _ _).trans (add_le_add_right (by rw [abs_of_nonneg (ug w).1]; exact (ug w).2) _))]
  apply integrate_unit_bound
  intro t ht
  let A := {w | t ≤ f w}
  have ma : MeasurableSet A := measurableSet_le measurable_const mf
  let hit := A.indicator (fun _ => (1:ℝ))
  have uh w : hit w ∈ Icc 0 1 := by by_cases mem : w ∈ A <;> simp [hit,mem]
  let m := P.real A
  have Ehit : (∫ w, hit w ∂P) = m := by simp [hit,m,integral_indicator_const _ ma]
  have conv : (∫ w in A, g w-v ∂P) = ∫ w, g w*(hit w-m) ∂P := by
    rw [integral_sub (ib g mg ug).integrableOn (integrable_const _),setIntegral_const]
    simp_rw [mul_sub]
    have prod (w) : g w*hit w = A.indicator g w := by
      by_cases mem : w ∈ A <;> simp [hit,mem]
    simp_rw [prod]
    rw [integral_sub ((ib g mg ug).indicator ma) ((ib g mg ug).mul_const _),
      integral_indicator ma,integral_mul_const]
    simp [v,m,smul_eq_mul,mul_comm]
  rw [conv,layer P g _ mg ((measurable_const.indicator ma).sub_const m) ug (1+|m|) (fun w =>
    (abs_sub _ _).trans (add_le_add_right (by rw [abs_of_nonneg (uh w).1]; exact (uh w).2) _))]
  apply integrate_unit_bound
  intro u hu
  let D := {w | u ≤ g w}
  have md : MeasurableSet D := measurableSet_le measurable_const mg
  change |∫ w in D, hit w-m ∂P| ≤ a
  rw [integral_sub ((integrable_const (1:ℝ)).indicator ma).integrableOn (integrable_const _),
    setIntegral_const]
  change |(∫ w in D, A.indicator (fun _ => (1:ℝ)) w ∂P) - _| ≤ a
  rw [integral_indicator ma,Measure.restrict_restrict ma,setIntegral_const]
  simpa [A,D,m,smul_eq_mul,mul_comm] using mix t ht u hu
end
end ExtremalQR.PointProcess
