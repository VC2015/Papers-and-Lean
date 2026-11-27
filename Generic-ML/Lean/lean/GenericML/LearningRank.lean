import GenericML.LearningSigns
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset MeasureTheory
open scoped InnerProductSpace
namespace GenericML.Learning
noncomputable section

/-- Second moment of the projection of the sign vector onto any fixed row. -/
theorem signSquare {n} (v:Fin n→ℝ) (a:ℝ) :
    signIntegral n (fun e=>(a+∑ i,signValue (e i)*v i)^2) = a^2+∑ i,v i^2 := by
  induction n generalizing a with
  | zero => simp [signIntegral]
  | succ n ih =>
    have expand (e:Fin n→Bool) (b:Bool) : a + ∑ i,signValue ((Fin.cons b e : Fin (n+1)→Bool) i)*v i =
        (a+signValue b*v 0)+(∑ i,signValue (e i)*v i.succ) := by
      simp [Fin.sum_univ_succ,add_assoc]
    simp only [signIntegral,expand,ih]
    simp [signValue,Fin.sum_univ_succ]
    ring

private theorem signSum {ι:Type*} (s:Finset ι) {n} (g:ι→(Fin n→Bool)→ℝ) :
    signIntegral n (fun e=>∑ i ∈ s,g i e) = ∑ i ∈ s,signIntegral n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signIntegral_const]
  | insert j s hj ih => simp only [sum_insert hj]; rw [signIntegral_add,ih]

private theorem signScale {n} (c:ℝ) (g:(Fin n→Bool)→ℝ) :
    signIntegral n (fun e=>c*g e) = c*signIntegral n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [signIntegral,ih (fun e=>g (Fin.cons true e)),ih (fun e=>g (Fin.cons false e))]; ring

/-- Coordinate form of the sign inner product on Euclidean space. -/
private theorem innerDots {n} (x y: EuclideanSpace ℝ (Fin n)) :
    ⟪x,y⟫_ℝ = ∑ i,x i*y i := by
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]

/-- The expected signed supremum over any class in a common r-dimensional
subspace is at most r/(4c), without normalization by the sample size. -/
theorem rankBound {n:ℕ} {F:Type*} [Nonempty F] (V:Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h:F→V) (c:ℝ) (hc:0<c) :
    signIntegral n (fun e=> ⨆ f, (∑ i, (signValue (e i)*(h f).val i-c*((h f).val i)^2))) ≤
      (Module.finrank ℝ V:ℝ)/(4*c) := by
  classical
  let r := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let η := fun (j:Fin r) (e:Fin n→Bool) => ∑ i,signValue (e i)*(b j).val i
  have basisSq (j:Fin r) : ∑ i,(b j).val i^2 = 1 := by
    have t := innerDots (b j).val (b j).val
    rw [real_inner_self_eq_norm_sq] at t
    have hN : ‖(b j).val‖=1 := b.norm_eq_one j
    simpa [hN, sq] using t.symm
  have parse (f:F) : (∑ i,((h f).val i)^2) = ∑ j,(b.repr (h f) j)^2 := by
    have t := innerDots (h f).val (h f).val
    have u := innerDots (b.repr (h f)) (b.repr (h f))
    rw [real_inner_self_eq_norm_sq] at t u
    have hn : ‖b.repr (h f)‖=‖(h f).val‖ := b.repr.norm_map (h f)
    simpa only [sq,hn] using t.symm.trans (by simpa only [hn] using u)
  have written (f:F) (i:Fin n) : (h f).val i = ∑ j,b.repr (h f) j*(b j).val i := by
    let l := (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap.comp V.subtype
    have eq := congrArg l (b.sum_repr (h f))
    simp only [map_sum,map_smul,smul_eq_mul] at eq
    exact eq.symm
  have product (f:F) (e:Fin n→Bool) : (∑ i,signValue (e i)*(h f).val i) =
      ∑ j,(b.repr (h f) j)*η j e := by
    simp_rw [written,Finset.mul_sum,η,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; funext j; apply sum_congr rfl; intro i _; ring
  have each (e:Fin n→Bool) :
      (⨆ f, (∑ i,(signValue (e i)*(h f).val i-c*((h f).val i)^2))) ≤
      (4*c)⁻¹*(∑ j, (η j e)^2) := by
    apply ciSup_le; intro f
    rw [sum_sub_distrib,← mul_sum,product,parse,mul_sum,←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (show 0<4*c by positivity)).2 <| by
      nlinarith [sq_nonneg (2*c*b.repr (h f) j-η j e)]
  have hle := signIntegral_mono _ _ each
  rw [signScale,signSum] at hle
  have sqη (j:Fin r) : signIntegral n (fun e=>η j e^2) = 1 := by
    simpa only [η,zero_add,zero_pow (by decide : 2≠0),basisSq] using signSquare (fun i=>(b j).val i) 0
  simp only [sqη,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle
  simpa [r,div_eq_mul_inv,mul_comm] using hle

end
end GenericML.Learning
