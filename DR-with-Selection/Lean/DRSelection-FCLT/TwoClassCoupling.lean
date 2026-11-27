import CountableJointRows

/-! Two Gaussian marginal limits need not be independent. To couple them,
sample all grid scores from a single countable Gaussian process with the
population cross-covariances. Each marginal path is recovered from its
own countable coordinate code. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.CountableGaussian DRSelection.JointScore
noncomputable section
namespace DRSelection.TwoClass

private theorem lift_code {U E I : Type*} [MeasurableSpace U] [MeasurableSpace E]
    (Q : Measure U) [IsProbabilityMeasure Q] (ν : Measure E) [IsProbabilityMeasure ν]
    (y : U → I → ℝ) (my : Measurable y) (code : E → I → ℝ) (hc : MeasurableEmbedding code)
    (eq : Q.map y = ν.map code) :
    ∃ F : U → E, Measurable F ∧ Q.map F = ν ∧ ∀ᵐ w ∂Q, code (F w) = y w := by
  obtain ⟨decode,mdec,back⟩ := hc.exists_measurable_extend (g:=id) measurable_id (fun _ => ν.nonempty_of_neZero)
  let F := decode ∘ y
  have full : ∀ᵐ v ∂(Q.map y), v ∈ range code := eq ▸ ae_map_mem_range code hc.measurableSet_range ν
  have restore : ∀ᵐ w ∂Q, code (F w) = y w := by
    filter_upwards [(ae_map_iff my.aemeasurable hc.measurableSet_range).mp full] with w hw
    obtain ⟨a,ha⟩ := hw
    have hback := congrFun back a
    change decode (code a)=a at hback
    change code (decode (y w))=y w
    rw [←ha,hback]
  refine ⟨F,mdec.comp my,?_,restore⟩
  calc Q.map F = (Q.map y).map decode := (Measure.map_map mdec my).symm
       _ = _ := congrArg (Measure.map decode) eq
       _ = _ := by rw [Measure.map_map mdec hc.measurable,back,Measure.map_id]

/-- Given the separate marginal limits on path spaces that can be recovered
measurably from countably many evaluations, construct a common law with
exactly those marginals and all mixed grid covariances. No joint Gaussian
target or cross-class independence is assumed. -/
theorem coupled_marginal_targets {I J EA EB S : Type*} [Countable I] [Countable J]
    [MeasurableSpace EA] [MeasurableSpace EB] [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (G : I ⊕ J → S → ℝ)
    (mg : ∀ i, Measurable (G i)) (h2 : ∀ i, MemLp (G i) 2 P)
    (νA : Measure EA) [IsProbabilityMeasure νA] (νB : Measure EB) [IsProbabilityMeasure νB]
    (codeA : EA → I → ℝ) (hcA : MeasurableEmbedding codeA) (codeB : EB → J → ℝ) (hcB : MeasurableEmbedding codeB)
    (lawA : ∀ (k : ℕ) (t : Fin k → I), νA.map (fun w j => codeA w (t j)) =
      (jointGridLaw P (fun j => G (.inl (t j))) (fun _ => mg _) (fun _ => h2 _) : Measure _))
    (lawB : ∀ (k : ℕ) (t : Fin k → J), νB.map (fun w j => codeB w (t j)) =
      (jointGridLaw P (fun j => G (.inr (t j))) (fun _ => mg _) (fun _ => h2 _) : Measure _)) :
    ∃ ν : Measure (EA × EB), IsProbabilityMeasure ν ∧ ν.map Prod.fst = νA ∧ ν.map Prod.snd = νB ∧
      ∀ (k : ℕ) (t : Fin k → I ⊕ J),
        ν.map (fun z j => (t j).elim (codeA z.1) (codeB z.2)) =
          (jointGridLaw P (fun j => G (t j)) (fun _ => mg _) (fun _ => h2 _) : Measure _) := by
  obtain ⟨Z,mZ,allLaws⟩ := countable_gaussian_rows P G mg h2
  let ZA := fun w i => Z w (.inl i)
  let ZB := fun w j => Z w (.inr j)
  have hA : Measurable ZA := measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp mZ
  have hB : Measurable ZB := measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp mZ
  letI : IsProbabilityMeasure (draws.map ZA) := isProbabilityMeasure_map hA.aemeasurable
  letI : IsProbabilityMeasure (νA.map codeA) := isProbabilityMeasure_map hcA.measurable.aemeasurable
  letI : IsProbabilityMeasure (draws.map ZB) := isProbabilityMeasure_map hB.aemeasurable
  letI : IsProbabilityMeasure (νB.map codeB) := isProbabilityMeasure_map hcB.measurable.aemeasurable
  have code_lawA : draws.map ZA = νA.map codeA := by
    apply array_law_ext
    intro k t
    have mt : Measurable (fun (v : I → ℝ) j => v (t j)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    rw [Measure.map_map mt hA,Measure.map_map mt hcA.measurable]
    exact (allLaws k (Sum.inl ∘ t)).trans (lawA k t).symm
  have code_lawB : draws.map ZB = νB.map codeB := by
    apply array_law_ext
    intro k t
    have mt : Measurable (fun (v : J → ℝ) j => v (t j)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    rw [Measure.map_map mt hB,Measure.map_map mt hcB.measurable]
    exact (allLaws k (Sum.inr ∘ t)).trans (lawB k t).symm
  obtain ⟨F,hF,lawF,recF⟩ := lift_code draws νA ZA hA codeA hcA code_lawA
  obtain ⟨H,hH,lawH,recH⟩ := lift_code draws νB ZB hB codeB hcB code_lawB
  let pair := fun w => (F w,H w)
  have mPair : Measurable pair := hF.prodMk hH
  refine ⟨draws.map pair,isProbabilityMeasure_map mPair.aemeasurable,(Measure.map_map measurable_fst mPair).trans lawF,
    (Measure.map_map measurable_snd mPair).trans lawH,?_⟩
  intro k t
  have meas : Measurable (fun (z : EA × EB) j => (t j).elim (codeA z.1) (codeB z.2)) := by
    apply measurable_pi_lambda
    intro j
    cases t j with
    | inl i => exact ((measurable_pi_apply i).comp hcA.measurable).comp measurable_fst
    | inr i => exact ((measurable_pi_apply i).comp hcB.measurable).comp measurable_snd
  rw [Measure.map_map meas mPair]
  apply (Measure.map_congr ?_).trans (allLaws k t)
  filter_upwards [recF,recH] with w fw hw
  funext j
  change (t j).elim (codeA (F w)) (codeB (H w)) = _
  rw [fw,hw]
  cases t j <;> rfl

end DRSelection.TwoClass
