import ProperLocalUnivalence
import RectangularNeighborhood
import SmoothClipping
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Abel

open Set Filter Topology Function
namespace DRSelection.Univalence
open DRSelection.Clipping

variable {n : Type*} [Fintype n] [DecidableEq n]
private noncomputable abbrev V (n : Type*) := n → ℝ

private noncomputable def diagMap (v : V n) : V n →L[ℝ] V n :=
  ContinuousLinearMap.pi (fun i => v i • ContinuousLinearMap.proj (R:=ℝ) i)

omit [Fintype n] [DecidableEq n] in
private theorem diag_apply (v x : V n) (i : n) : diagMap v x i = v i * x i := rfl

private theorem jacobian_extension (A : V n →L[ℝ] V n) (v : V n) :
    LinearMap.toMatrix' (A.comp (diagMap v) + ContinuousLinearMap.id ℝ (V n) - diagMap v).toLinearMap =
      ColumnMix (LinearMap.toMatrix' A.toLinearMap) v := by
  ext i j
  let u : V n := fun k => if k=j then 1 else 0
  have eq : diagMap v u = v j • u := by
    funext k
    by_cases h : k=j <;> simp [diag_apply,u,h]
  simp only [ColumnMix,LinearMap.toMatrix'_apply]
  change A (diagMap v u) i + u i - diagMap v u i = A u i * v j + if i=j then 1-v j else 0
  rw [eq,map_smul]
  by_cases h : i=j <;> simp [u,h] <;> ring

/-- The rectangular Gale–Nikaidô theorem. Strict positivity of all principal
minors makes the smoothly extended map locally invertible everywhere. Its
compact displacement and one exterior translation region give global injectivity. -/
theorem rectangular_univalence (F : (n → ℝ) → (n → ℝ)) (l u : n → ℝ) (ordered : l ≤ u)
    (smooth : ∀ x ∈ Icc l u, ContDiffAt ℝ 1 F x) (pm : ∀ x ∈ Icc l u, PositivePrincipal F x) :
    InjOn F (Icc l u) := by
  obtain ⟨e,he,region⟩ := rectangular_neighborhood F l u ordered smooth pm
  let C : V n → V n := fun x i => clip (l i) (u i) e (x i)
  let v : V n → V n := fun x i => slope (l i) (u i) e (x i)
  let K := Icc (fun i => l i-e) (fun i => u i+e)
  have good (z : V n) (hz : z ∈ K) := region z (fun i => ⟨hz.1 i,hz.2 i⟩)
  have cK (x : V n) : C x ∈ K :=
    ⟨fun i => (clip_mem (ordered i) he (x i)).1,fun i => (clip_mem (ordered i) he (x i)).2⟩
  have cfix (x : V n) (hx : x ∈ Icc l u) : C x = x :=
    funext fun i => clip_identity ⟨hx.1 i,hx.2 i⟩ he
  have cder (x : V n) : HasStrictFDerivAt C (diagMap (v x)) x := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    exact (clip_strict (l i) (u i) e (x i)).comp_hasStrictFDerivAt (𝕜:=ℝ) (f:=fun t : V n => t i) x (hasStrictFDerivAt_apply (𝕜:=ℝ) i x)
  let E : V n → V n := fun x => F (C x) + x - C x
  have invert (x : V n) : ∃ T : V n ≃L[ℝ] V n, HasStrictFDerivAt E (T : _ →L[ℝ] _) x := by
    let A := fderiv ℝ F (C x)
    let J := A.comp (diagMap (v x)) + ContinuousLinearMap.id ℝ (V n) - diagMap (v x)
    obtain ⟨d,p⟩ := good (C x) (cK x)
    have dx : HasStrictFDerivAt E J x :=
      (((d.hasStrictFDerivAt (by norm_num)).comp x (cder x)).add (hasStrictFDerivAt_id x)).sub (cder x)
    have hJ : LinearMap.det J.toLinearMap ≠ 0 := by
      rw [← LinearMap.det_toMatrix',jacobian_extension]
      exact ne_of_gt (pos_det_columnMix _ p _ (fun i => (slope_mem (ordered i) he (x i)).1)
        (fun i => (slope_mem (ordered i) he (x i)).2))
    exact ⟨(J.toLinearMap.equivOfDetNeZero hJ).toContinuousLinearEquiv,dx⟩
  let W := (fun z => F z-z) '' K
  have wcompact : IsCompact W := isCompact_Icc.image_of_continuousOn (fun z hz =>
    (((good z hz).1.continuousAt.sub continuousAt_id).continuousWithinAt))
  have disp (x : V n) : E x - x ∈ W :=
    ⟨C x,cK x,by dsimp [E]; abel⟩
  obtain ⟨B,hB⟩ := wcompact.isBounded.exists_norm_le
  let b : V n := fun i => u i+e
  let c : V n := fun i => u i+e/2
  have tail (x : V n) (hx : ∀ i, b i ≤ x i) : E x = x + (F c - c) := by
    have ctr : C x = c := funext fun i => clip_right (ordered i) he (hx i)
    dsimp only [E]
    rw [ctr]
    abel
  have inj := injective_of_compact_translation E invert W wcompact disp B b (F c-c) (fun x i =>
    (le_abs_self _).trans ((norm_le_pi_norm (E x-x) i).trans (hB _ (disp x)))) tail
  intro x hx y hy eq
  apply inj
  simp [E,cfix _ hx,cfix _ hy,eq]

end DRSelection.Univalence
