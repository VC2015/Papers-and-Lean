import GenericMLGaussian.BlockModel
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Uniformity over regular conditional row laws. The neighborhood
restrictions are a lower threshold for the sample size and, for feasible
studentization, an upper threshold for the mean-score drift. -/
open Filter Set MeasureTheory
namespace GenericML.BlockPaper
noncomputable section
universe u

def regularRows (d : ℕ) (c C : ℝ) (feasible : Bool) : Filter (Row.{u} d c C) where
  sets := {S | ∃ N : ℕ, ∃ η > (0:ℝ), ∀ r : Row d c C, N ≤ r.g →
    (feasible = true → r.driftSize < η) → r ∈ S}
  univ_sets := ⟨0, 1, zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨N,η,hη,hS⟩ incl
    exact ⟨N,η,hη,fun r hn hr => incl (hS r hn hr)⟩
  inter_sets := by
    rintro S T ⟨N,s,hs,hS⟩ ⟨M,t,ht,hT⟩
    refine ⟨max N M,min s t,lt_min hs ht,fun r hn hD => ?_⟩
    exact ⟨hS r ((le_max_left _ _).trans hn) (fun b => (hD b).trans_le (min_le_left _ _)),
      hT r ((le_max_right _ _).trans hn) (fun b => (hD b).trans_le (min_le_right _ _))⟩

theorem largeCount {d : ℕ} {c C : ℝ} (b : Bool) (N : ℕ) :
    ∀ᶠ r in regularRows.{u} d c C b, N ≤ r.g :=
  ⟨N,1,zero_lt_one,fun _ hn _ => hn⟩

theorem smallDrift {d : ℕ} {c C η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in regularRows.{u} d c C true, r.driftSize < η :=
  ⟨0,η,hη,fun _ _ hr => hr rfl⟩

theorem modulus {d : ℕ} {c C : ℝ} {b : Bool} {F : Row.{u} d c C → Prop}
    (h : ∀ᶠ r in regularRows d c C b, F r) :
    ∃ N : ℕ, ∃ η > (0:ℝ), ∀ r : Row d c C, N ≤ r.g →
      (b = true → r.driftSize < η) → F r := h

end
end GenericML.BlockPaper
