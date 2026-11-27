import GenericML.LearningTrial
/-! Population-risk decomposition for the two transformed trial regressions. -/
open MeasureTheory GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section
variable {Z X B S : Type*} [MeasurableSpace Z] [MeasurableSpace X]
variable {μ : Measure X} {ν : Measure Z} {K : ℝ}
variable (T : Trial X Z μ ν K) (Db : Dictionary Z B K) (Ds : Dictionary Z S K)
private def BM (f : Z → ℝ) := Measurable f ∧ ∃ C, ∀ z, |f z|≤C
private theorem bmconst (c : ℝ) : BM (fun _ : Z => c) := ⟨measurable_const,|c|,fun _ => le_rfl⟩
private theorem bmadd {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM (fun z => f z+g z) := by
  obtain ⟨A,hA⟩:=hf.2; obtain ⟨B,hB⟩:=hg.2
  exact ⟨hf.1.add hg.1,A+B,fun z => (abs_add_le _ _).trans (add_le_add (hA z) (hB z))⟩
private theorem bmsub {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM (fun z => f z-g z) := by
  have hn : BM (fun z => -(g z)) := ⟨hg.1.neg,by simpa only [abs_neg] using hg.2⟩
  simpa only [sub_eq_add_neg] using bmadd hf hn
private theorem bmmul {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM (fun z => f z*g z) := by
  obtain ⟨A,hA⟩:=hf.2; obtain ⟨B,hB⟩:=hg.2
  refine ⟨hf.1.mul hg.1,A*B,?_⟩
  intro z
  rw [abs_mul]
  exact mul_le_mul (hA z) (hB z) (abs_nonneg _) ((abs_nonneg _).trans (hA z))
private theorem bmsq {f : Z → ℝ} (hf : BM f) : BM (fun z => f z^2) := by
  simpa only [sq] using bmmul hf hf
private theorem bmint {f : Z → ℝ} (hf : BM f) (ν : Measure Z) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C,h⟩ := hf.2
  exact (integrable_const C).mono' hf.1.aestronglyMeasurable (.of_forall h)

private theorem armRisk (m : Method) (f : B×S) :
    (regression T Db Ds m).risk μ f =
      ∫ z, armLoss m (T.p z) (T.m0 z) (T.m1 z) (T.v0 z) (T.v1 z) (Db.val z f.1) (Ds.val z f.2) ∂ν := by
  let P := fun d z => phi m (T.p z) d (Db.val z f.1) (Ds.val z f.2)
  let A := fun d z => scale m (T.p z) d
  let c0 := fun d z => P d z ^ 2
  let c1 := fun d z => -2*P d z*A d z
  let c2 := fun d z => A d z ^ 2
  have mP (d : Bool) : Measurable (P d) := ((scaleMeas m _ _ T.mp measurable_const).mul (Db.meas f.1)).add
    ((signalMeas m _ _ T.mp measurable_const).mul (Ds.meas f.2))
  have mA (d : Bool) : Measurable (A d) := scaleMeas m _ _ T.mp measurable_const
  have hm (d : Bool) : Measurable (c0 d) ∧ Measurable (c1 d) ∧ Measurable (c2 d) :=
    ⟨(mP d).pow_const _,(measurable_const.mul (mP d)).mul (mA d),(mA d).pow_const _⟩
  have bP (d z) : |P d z|≤2*K^2 := phiBound T Db Ds m z d f
  have bA (d z) : |A d z|≤K := (factorBounds T m z d).1
  have h0 := zero_le_one.trans T.hK
  have hb : ∃ L, ∀ d z, |c0 d z|≤L ∧ |c1 d z|≤L ∧ |c2 d z|≤L := by
    refine ⟨max (max ((2*K^2)^2) (2*(2*K^2)*K)) (K^2),?_⟩
    intro d z
    have p0 : |c0 d z| ≤ (2*K^2)^2 := by simpa only [c0,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (bP d z) 2
    have p1 : |c1 d z| ≤ 2*(2*K^2)*K := by
      simp only [c1,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (bP d z) (by norm_num)) (bA d z) (abs_nonneg _) (by positivity)
    have p2 : |c2 d z| ≤ K^2 := by simpa only [c2,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (bA d z) 2
    exact ⟨p0.trans ((le_max_left _ _).trans (le_max_left _ _)),p1.trans ((le_max_right _ _).trans (le_max_left _ _)),p2.trans (le_max_right _ _)⟩
  have h := T.moments c0 c1 c2 hm hb
  calc
    _ = ∫ x,c0 (T.arm x) (T.z x)+c1 (T.arm x) (T.z x)*T.y x+c2 (T.arm x) (T.z x)*(T.y x)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      change (P (T.arm x) (T.z x)-A (T.arm x) (T.z x)*T.y x)^2=_
      simp only [c0,c1,c2]
      ring
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall (fun z => quadIdentity m _ _ _ _ _ _ _ (T.overlap z).1 (T.overlap z).2)

def effectRisk (s : S) := ∫ z,(T.m1 z-T.m0 z-Ds.val z s)^2 ∂ν

def baseRisk (m : Method) (b : B) :=
  ∫ z,(optimalBaseline m (T.p z) (T.m0 z) (T.m1 z)-Db.val z b)^2/(T.p z*(1-T.p z)) ∂ν

def noiseRisk (m : Method) := ∫ z,irreducible m (T.p z) (T.v0 z) (T.v1 z) ∂ν

/-- Exact population decomposition of the observed transformed risk. -/
theorem decomposition [IsFiniteMeasure ν] (m : Method) (f : B×S) :
    (regression T Db Ds m).risk μ f = effectRisk T Ds f.2 + baseRisk T Db m f.1 + noiseRisk T m := by
  have wpos (z) : 0≤w (T.p z) := by
    unfold w
    exact one_div_nonneg.mpr (mul_nonneg (T.overlap z).1.le (sub_nonneg.mpr (T.overlap z).2.le))
  have hp : BM T.p := ⟨T.mp,1,fun z => by rw [abs_of_nonneg (T.overlap z).1.le]; exact (T.overlap z).2.le⟩
  have hq := bmsub (bmconst (Z:=Z) 1) hp
  have b0 : BM T.m0 := ⟨T.mm0,K,T.bm0⟩
  have b1 : BM T.m1 := ⟨T.mm1,K,T.bm1⟩
  have v0 : BM T.v0 := ⟨T.mv0,K^2,T.bv0⟩
  have v1 : BM T.v1 := ⟨T.mv1,K^2,T.bv1⟩
  have W : BM (fun z => w (T.p z)) := ⟨wm _ T.mp,K,fun z => by rw [abs_of_nonneg (wpos z)]; exact T.bw z⟩
  have B0 : BM (fun z => optimalBaseline m (T.p z) (T.m0 z) (T.m1 z)) := by
    cases m
    · exact bmadd b0 (bmmul hp (bmsub b1 b0))
    · exact bmadd b0 (bmmul hq (bmsub b1 b0))
  have ib := bmmul (bmsq (bmsub B0 ⟨Db.meas f.1,K,fun z => Db.bound z f.1⟩)) W
  have ie := bmsq (bmsub (bmsub b1 b0) ⟨Ds.meas f.2,K,fun z => Ds.bound z f.2⟩)
  have iN : BM (fun z => irreducible m (T.p z) (T.v0 z) (T.v1 z)) := by
    cases m with
    | wr => simpa only [irreducible,w,one_div,div_eq_mul_inv,one_mul] using bmmul (bmadd (bmmul hp v1) (bmmul hq v0)) W
    | ht =>
      have en (z) : irreducible .ht (T.p z) (T.v0 z) (T.v1 z) =
          ((1-T.p z)*T.v1 z+T.p z*T.v0 z)*w (T.p z) := by
        have h := T.overlap z
        simp only [irreducible,w]
        field_simp [h.1.ne',(sub_pos.mpr h.2).ne']; ring
      simp only [en]
      exact bmmul (bmadd (bmmul hq v1) (bmmul hp v0)) W
  rw [armRisk]
  apply oracleDecomposition ν m _ _ _ _ _ _ _ (.of_forall T.overlap) (bmint ie ν) _ (bmint iN ν)
  simpa only [w,one_div,div_eq_mul_inv,one_mul] using bmint ib ν

/-- Squared-loss regression for projecting the true CATE onto the effect class. -/
def effectReg : Regression Z S where
  pred := Ds.val
  y z := T.m1 z-T.m0 z
  M := 2*K
  measPred := Ds.meas
  measY := T.mm1.sub T.mm0
  boundPred z s := (Ds.bound z s).trans (by linarith [T.hK])
  boundY z := by have h := abs_sub (T.m1 z) (T.m0 z); linarith [T.bm0 z,T.bm1 z]
  segment := Ds.segment

private theorem effectRegRisk (s : S) : (effectReg T Ds).risk ν s = effectRisk T Ds s := by
  apply integral_congr_ae
  exact .of_forall (fun z => by
    change (Ds.val z s - (T.m1 z-T.m0 z))^2 = (T.m1 z-T.m0 z-Ds.val z s)^2
    ring)

/-- For every fitted pair, its total excess dominates CATE excess and the
squared distance to the oracle score. The anchor minimizes total risk over
the product dictionary. No oracle relation is assumed. -/
theorem transfer [IsFiniteMeasure ν] (m : Method) (star f : B×S)
    (best : ∀ g,(regression T Db Ds m).risk μ star ≤ (regression T Db Ds m).risk μ g) :
    (∫ z,(Ds.val z f.2-Ds.val z star.2)^2 ∂ν) ≤ effectRisk T Ds f.2-effectRisk T Ds star.2 ∧
    effectRisk T Ds f.2-effectRisk T Ds star.2 ≤ (regression T Db Ds m).gap μ star f := by
  have eb (s : S) : effectRisk T Ds star.2 ≤ effectRisk T Ds s := by
    have h := best (star.1,s)
    rw [decomposition T Db Ds, decomposition T Db Ds] at h
    dsimp at h; linarith
  have bb := best (f.1,star.2)
  rw [decomposition T Db Ds,decomposition T Db Ds] at bb
  constructor
  · have p := (effectReg T Ds).projection ν star.2 f.2 (fun g => by simpa only [effectRegRisk] using eb g)
    simpa only [Regression.q_apply,Regression.gap,effectRegRisk] using p
  · rw [Regression.gap,decomposition T Db Ds,decomposition T Db Ds]
    dsimp at bb
    linarith

end
end GenericML.Learning.Causal
