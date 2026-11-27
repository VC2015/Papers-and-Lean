import GenericML.LearningBound
import GenericML.LearningRank

open MeasureTheory Finset Set
namespace GenericML.Learning
noncomputable section

/-- A representation in a dictionary with finitely many columns gives the
stated rank bound on every realized design. -/
theorem columnSubspace {X F J:Type*} [Fintype J] {n:ℕ} (cols:J→X→ℝ)
    (coeff:F→J→ℝ) (h:X→F→ℝ) (repr:∀ x f,h x f=∑ j,coeff f j*cols j x)
    (s:Sample n X) : ∃ V:Submodule ℝ (EuclideanSpace ℝ (Fin n)),
    Module.finrank ℝ V ≤ Fintype.card J ∧
    ∀ f, (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i=>h (s i) f) ∈ V := by
  classical
  let col := fun j:J=>(WithLp.equiv 2 (Fin n → ℝ)).symm (fun i=>cols j (s i))
  let V := Submodule.span ℝ (range col)
  refine ⟨V,finrank_range_le_card col,?_⟩
  intro f
  have e : (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i=>h (s i) f) =
      ∑ j, coeff f j • col j := by
    ext i
    have eq := map_sum (EuclideanSpace.proj (𝕜:=ℝ) i) (fun j=>coeff f j • col j) univ
    change h (s i) f = (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j, coeff f j • col j)
    rw [eq]
    simpa only [map_smul,smul_eq_mul] using repr (s i) f
  rw [e]
  exact V.sum_mem (fun j _=>V.smul_mem _ (Submodule.subset_span (mem_range_self j)))

/-- Trace/rank complexity bound, conditional on each realized design: only
the dimension of the span of the evaluation vectors enters. -/
theorem offsetRankBound {X F:Type*} [MeasurableSpace X] [Nonempty F] (μ:Measure X)
    [IsProbabilityMeasure μ] {n d:ℕ} (hn:0<n) (h:X→F→ℝ) (c:ℝ) (hc:0<c)
    (span:∀ s:Sample n X, ∃ V:Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ V ≤ d ∧ ∀ f,((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i=>h (s i) f)) ∈ V)
    (integrable:Integrable (fun s:Sample n X=>signIntegral n (fun e=>⨆ f,
      (∑ i,(signValue (e i)*h (s i) f-c*(h (s i) f)^2))/(n:ℝ))) (iid n μ)) :
    offsetComplexity μ n h c ≤ (d:ℝ)/(4*c*n) := by
  classical
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have point (s:Sample n X) :
      signIntegral n (fun e=>⨆ f, (∑ i,(signValue (e i)*h (s i) f-c*(h (s i) f)^2))/(n:ℝ)) ≤
        (d:ℝ)/(4*c*n) := by
    obtain ⟨V,rank,mem⟩ := span s
    let v : F→V := fun f=>⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (fun i=>h (s i) f),mem f⟩
    let term := fun (e:Fin n→Bool) (f:F)=>∑ i,(signValue (e i)*h (s i) f-c*(h (s i) f)^2)
    have cap (e:Fin n→Bool) : BddAbove (range (term e)) := by
      refine ⟨∑ _ : Fin n, 1/(4*c),?_⟩
      rintro _ ⟨f,rfl⟩
      apply sum_le_sum; intro i _
      apply (le_div_iff₀ (show 0<4*c by positivity)).2
      have sq := sq_nonneg (2*c*h (s i) f-signValue (e i))
      cases he:e i <;> simp [he,signValue] at sq ⊢ <;> nlinarith
    have comp (e:Fin n→Bool) : (⨆ f, term e f/(n:ℝ)) ≤ (n:ℝ)⁻¹*(⨆ f,term e f) := by
      apply ciSup_le; intro f
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (cap e) f) (inv_nonneg.mpr hn'.le)
    have bound := signIntegral_mono _ _ comp
    have scale {k} (m:ℝ) (g:(Fin k→Bool)→ℝ) :
        signIntegral k (fun e=>m*g e)=m*signIntegral k g := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [signIntegral,ih (fun e=>g (Fin.cons true e)),ih (fun e=>g (Fin.cons false e))]; ring
    rw [scale] at bound
    have ub := rankBound V v c hc
    change signIntegral n (fun e=>⨆ f,term e f) ≤ _ at ub
    have dr : (Module.finrank ℝ V:ℝ)≤d := by exact_mod_cast rank
    apply bound.trans
    calc
      _ ≤ (n:ℝ)⁻¹*((d:ℝ)/(4*c)) := mul_le_mul_of_nonneg_left
        (ub.trans (div_le_div_of_nonneg_right dr (by positivity))) (by positivity)
      _ = _ := by ring
  unfold offsetComplexity
  simpa using integral_mono integrable (integrable_const ((d:ℝ)/(4*c*n))) point

end
end GenericML.Learning
