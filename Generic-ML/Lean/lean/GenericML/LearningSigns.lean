import GenericML.Learning
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

namespace GenericML.Learning
open MeasureTheory Finset Set
noncomputable section

/-- A finite product of equiprobable binary signs, evaluated recursively. -/
def signIntegral : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => (signIntegral n (fun e => f (Fin.cons true e)) +
               signIntegral n (fun e => f (Fin.cons false e)))/2

def signValue (v : Bool) : ℝ := if v then 1 else -1
def flip {n} (e : Fin n → Bool) : Fin n → Bool := fun i => !(e i)

theorem signIntegral_add {n} (f g : (Fin n→Bool)→ℝ) :
    signIntegral n (fun e => f e + g e) = signIntegral n f + signIntegral n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signIntegral, ih (fun e => f (Fin.cons true e)) (fun e => g (Fin.cons true e)),
      ih (fun e => f (Fin.cons false e)) (fun e => g (Fin.cons false e))]
    ring

theorem signIntegral_mono {n} (f g : (Fin n→Bool)→ℝ) (h : ∀ e,f e≤g e) :
    signIntegral n f ≤ signIntegral n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [signIntegral]
    linarith [ih _ _ (fun e => h (Fin.cons true e)), ih _ _ (fun e => h (Fin.cons false e))]

theorem signIntegral_const (n : ℕ) (v:ℝ) : signIntegral n (fun _=>v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [signIntegral, ih]; ring

theorem signIntegral_flip {n} (f : (Fin n→Bool)→ℝ) :
    signIntegral n (fun e=>f (flip e)) = signIntegral n f := by
  have fc {j} (b:Bool) (e:Fin j→Bool) : flip (Fin.cons b e) = Fin.cons (!b) (flip e) := by
    funext i; refine Fin.cases ?_ (fun k=>?_) i <;> simp [flip]
  induction n with
  | zero => change f _ = f _; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [signIntegral, fc, Bool.not_true, Bool.not_false]
    rw [ih (fun e=>f (Fin.cons false e)), ih (fun e=>f (Fin.cons true e))]
    ring

variable {F : Type*}

def total {n} (v : Fin n→Family F) : Family F :=
  ⟨fun f => ∑ i, v i f, by
    choose C h using fun i=> (v i).bounded
    exact ⟨∑ i,C i, fun f=> (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun i _=>h i f))⟩⟩
@[simp] theorem total_apply {n} (v:Fin n→Family F) (f:F) : total v f = ∑ i, v i f := rfl

def signedSup {n} (offset:Family F) (v:Fin n→Family F) (e:Fin n→Bool) : ℝ :=
  (offset+total (fun i=>signValue (e i) • v i)).sup

theorem signIntegral_eq_average {n} (offset:Family F) (v:Fin n→Family F) :
    signIntegral n (signedSup offset v) = signAverage offset (List.ofFn v) := by
  have cons {j} (b:Bool) (off:Family F) (w:Fin (j+1)→Family F) (e:Fin j→Bool) :
      signedSup off w (Fin.cons b e) =
      signedSup (off+signValue b • w 0) (fun i=>w i.succ) e := by
    unfold signedSup; congr 1; ext f
    simp only [Family.add_apply, total_apply, Family.smul_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]; ring
  induction n generalizing offset with
  | zero =>
    simp only [signIntegral, List.ofFn_zero, signAverage, signedSup]
    congr 1; ext; simp
  | succ n ih =>
    simp only [signIntegral, cons, ih, List.ofFn_succ, signAverage]
    have a : offset+signValue true • v 0 = offset+v 0 := by ext; simp [signValue]
    have b : offset+signValue false • v 0 = offset-v 0 := by ext; simp [signValue,sub_eq_add_neg]
    rw [a,b]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem signIntegrable (μ:Measure Ω) {n} (f : (Fin n→Bool)→Ω→ℝ)
    (h:∀ e, Integrable (f e) μ) : Integrable (fun d=>signIntegral n (fun e=>f e d)) μ := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ((ih _ (fun e=>h (Fin.cons true e))).add
      (ih _ (fun e=>h (Fin.cons false e)))).div_const 2

theorem signFubini (μ:Measure Ω) {n} (f : (Fin n→Bool)→Ω→ℝ)
    (h:∀ e, Integrable (f e) μ) :
    (∫ d, signIntegral n (fun e=>f e d) ∂μ) = signIntegral n (fun e=>∫ d,f e d ∂μ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signIntegral, integral_div, integral_add
      (signIntegrable μ _ (fun e=>h (Fin.cons true e))) (signIntegrable μ _ (fun e=>h (Fin.cons false e)))]
    rw [ih (fun e=>f (Fin.cons true e)) (fun e=>h _),
      ih (fun e=>f (Fin.cons false e)) (fun e=>h _)]

end
end GenericML.Learning
