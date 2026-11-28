import ExtremalQR.ResponsePointChart
import Mathlib.Topology.Instances.EReal.Lemmas
open Filter Set MeasureTheory Topology
open scoped Topology NNReal ENNReal
namespace ExtremalQR.PointProcess
noncomputable section

/-- Response domain with its lower endpoint included and upper endpoint
excluded. The coordinate s=h(u) exhausts [0,∞). -/
structure PaperPointAxis (shape : ℝ → ℝ) extends ResponsePointChart shape where
  lo : EReal
  hi : EReal
  proper : lo < hi
  interior_at : ∀ v, (shape v : EReal) ∈ Ioo lo hi
  onto_interior : ∀ y ∈ Ioo lo hi, ∃ v, (shape v : EReal) = y

namespace PaperPointAxis
variable {shape : ℝ → ℝ}
def decode (C : PaperPointAxis shape) (s : ℝ≥0) : Ico C.lo C.hi :=
  if h : s = 0 then ⟨C.lo,le_rfl,C.proper⟩ else
    ⟨shape (Real.log s),(C.interior_at _).1.le,(C.interior_at _).2⟩

theorem decode_mono (C : PaperPointAxis shape) (mono : StrictMono shape) : StrictMono C.decode := by
  intro a b hab
  have bp := (zero_le a).trans_lt hab
  by_cases ha : a = 0
  · simpa [decode,ha,bp.ne'] using (C.interior_at (Real.log b)).1
  · have ap := lt_of_le_of_ne (zero_le a) (Ne.symm ha)
    exact (show (C.decode a).val < (C.decode b).val by
      simpa [decode,ha,bp.ne'] using mono (Real.log_lt_log (by exact_mod_cast ap) (by exact_mod_cast hab)))

theorem decode_onto (C : PaperPointAxis shape) : Function.Surjective C.decode := by
  intro y
  rcases eq_or_lt_of_le y.2.1 with eq|lt
  · exact ⟨0,Subtype.ext (by simpa [decode] using eq)⟩
  obtain ⟨v,hv⟩ := C.onto_interior y.1 ⟨lt,y.2.2⟩
  have hp : (Real.exp v).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (Real.exp_pos _))
  exact ⟨(Real.exp v).toNNReal,Subtype.ext (by simpa [decode,hp,Real.coe_toNNReal _ (Real.exp_pos _).le] using hv)⟩

def homeomorph (C : PaperPointAxis shape) (mono : StrictMono shape) : ℝ≥0 ≃ₜ Ico C.lo C.hi :=
  (StrictMono.orderIsoOfSurjective C.decode (C.decode_mono mono) C.decode_onto).toHomeomorph

theorem homeomorph_positive (C : PaperPointAxis shape) (mono : StrictMono shape) (t : ℝ) (pos : 0 < t) :
    ((C.homeomorph mono t.toNNReal).val : EReal) = shape (Real.log t) := by
  change (C.decode t.toNNReal).val = _
  simp [decode,(Real.toNNReal_pos.mpr pos).ne',Real.coe_toNNReal _ pos.le]

theorem homeomorph_zero (C : PaperPointAxis shape) (mono : StrictMono shape) :
    ((C.homeomorph mono 0).val : EReal) = C.lo := by
  change (C.decode 0).val = _
  simp [decode]
end PaperPointAxis

def gumbelPointAxis : PaperPointAxis id where
  toResponsePointChart := gumbelPointChart
  lo := ⊥
  hi := ⊤
  proper := bot_lt_top
  interior_at s := ⟨EReal.bot_lt_coe _,EReal.coe_lt_top _⟩
  onto_interior y hy := ⟨y.toReal,EReal.coe_toReal hy.2.ne hy.1.ne'⟩

def weibullPointAxis (ξ : ℝ) (neg : ξ < 0) : PaperPointAxis (fun s => Real.exp (-ξ*s)) where
  toResponsePointChart := weibullPointChart ξ neg
  lo := 0
  hi := ⊤
  proper := EReal.coe_lt_top 0
  interior_at s := ⟨by exact_mod_cast Real.exp_pos (-ξ*s),EReal.coe_lt_top _⟩
  onto_interior y hy := by
    have fin := EReal.coe_toReal hy.2.ne (ne_bot_of_gt hy.1)
    have pos : 0 < y.toReal := by exact_mod_cast (show (0:EReal) < (y.toReal:EReal) from fin.symm ▸ hy.1)
    refine ⟨Real.log y.toReal/(-ξ),?_⟩
    rw [show -ξ*(Real.log y.toReal / (-ξ)) = Real.log y.toReal by field_simp [neg.ne],Real.exp_log pos,fin]

def frechetPointAxis (ξ : ℝ) (pos : 0 < ξ) : PaperPointAxis (fun s => -Real.exp (-ξ*s)) where
  toResponsePointChart := frechetPointChart ξ pos
  lo := ⊥
  hi := 0
  proper := EReal.bot_lt_coe 0
  interior_at s := ⟨EReal.bot_lt_coe _,by exact_mod_cast neg_lt_zero.mpr (Real.exp_pos (-ξ*s))⟩
  onto_interior y hy := by
    have fin := EReal.coe_toReal (ne_top_of_lt hy.2) hy.1.ne'
    have neg : y.toReal < 0 := by exact_mod_cast (show (y.toReal:EReal) < 0 from fin.symm ▸ hy.2)
    refine ⟨Real.log (-y.toReal)/(-ξ),?_⟩
    rw [show -ξ*(Real.log (-y.toReal) / (-ξ)) = Real.log (-y.toReal) by field_simp [pos.ne'],Real.exp_log (neg_pos.mpr neg),neg_neg,fin]

end
end ExtremalQR.PointProcess
