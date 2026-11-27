import SampleJacobianFCLT
import MatrixPathMap

open MeasureTheory Filter ProbabilityTheory
open DRSelection.JointScore DRSelection.IntervalPaths DRSelection.GaussianDyadic
open DRSelection.OuterWeak DRSelection.StochasticZ
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {a b : ℕ}

noncomputable def firstBlock : (Fin (a+b) → A) →L[ℝ] (Fin a → A) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd b i)

noncomputable def secondBlock : (Fin (a+b) → A) →L[ℝ] (Fin b → A) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd a j)

noncomputable def stackBlocks (f : A →L[ℝ] (Fin a → Path)) (g : A →L[ℝ] (Fin b → Path)) :
    A →L[ℝ] (Fin (a+b) → Path) :=
  ContinuousLinearMap.pi (Fin.addCases (fun i => (ContinuousLinearMap.proj i).comp f)
    (fun j => (ContinuousLinearMap.proj j).comp g))

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two population equations use a common first-stage increment. -/
noncomputable def scoreJacobian (H₁ : U →L[ℝ] (Fin a → Path)) (J₂₁ : U →L[ℝ] (Fin b → Path))
    (H₂ : V →L[ℝ] (Fin b → Path)) : (U × V) →L[ℝ] (Fin (a+b) → Path) :=
  stackBlocks (H₁.comp (ContinuousLinearMap.fst ℝ U V))
    (J₂₁.comp (ContinuousLinearMap.fst ℝ U V) + H₂.comp (ContinuousLinearMap.snd ℝ U V))

/-- Solving the first equation and substituting it into the second gives
the inverse on stacked scores, including the off-diagonal Jacobian. -/
noncomputable def scoreInverse (K₁ : (Fin a → Path) →L[ℝ] U) (J₂₁ : U →L[ℝ] (Fin b → Path))
    (K₂ : (Fin b → Path) →L[ℝ] V) : (Fin (a+b) → Path) →L[ℝ] (U × V) :=
  (K₁.comp firstBlock).prod (K₂.comp (secondBlock - J₂₁.comp (K₁.comp firstBlock)))

@[simp] theorem first_stack (f : A →L[ℝ] (Fin a → Path)) (g : A →L[ℝ] (Fin b → Path)) (x : A) :
    firstBlock (stackBlocks f g x) = f x := by
  funext i
  simp [firstBlock,stackBlocks]

@[simp] theorem second_stack (f : A →L[ℝ] (Fin a → Path)) (g : A →L[ℝ] (Fin b → Path)) (x : A) :
    secondBlock (stackBlocks f g x) = g x := by
  funext j
  simp [secondBlock,stackBlocks]

theorem scoreInverse_left (H₁ : U →L[ℝ] (Fin a → Path)) (J₂₁ : U →L[ℝ] (Fin b → Path))
    (H₂ : V →L[ℝ] (Fin b → Path)) (K₁ : (Fin a → Path) →L[ℝ] U)
    (K₂ : (Fin b → Path) →L[ℝ] V) (h₁ : Function.LeftInverse K₁ H₁)
    (h₂ : Function.LeftInverse K₂ H₂) :
    Function.LeftInverse (scoreInverse K₁ J₂₁ K₂) (scoreJacobian H₁ J₂₁ H₂) := by
  rintro ⟨x,y⟩
  simp [scoreInverse,scoreJacobian,h₁ x,h₂ y]

theorem negative_scoreInverse (K₁ : (Fin a → Path) →L[ℝ] U) (J₂₁ : U →L[ℝ] (Fin b → Path))
    (K₂ : (Fin b → Path) →L[ℝ] V) (s : Fin (a+b) → Path) :
    -scoreInverse K₁ J₂₁ K₂ s =
      (-(K₁ (firstBlock s)), -(K₂ (secondBlock s - J₂₁ (K₁ (firstBlock s))))) := rfl

end DRSelection.TwoStep
