import DonskerMultiplierJoint
import DonskerUnion

/-! The in-probability conditional multiplier central limit theorem for a
Donsker class and empirically centered independent standard Gaussian
multipliers. The index class may be infinite and nonseparable, and the
supremum norms need not be measurable. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.TwoClass
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {I O S : Type*} [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)]
    [BorelSpace (I →ᵇ ℝ)] [MeasurableSpace O] [MeasurableSpace S]

/-- The ordinary centered empirical process on the canonical iid sample. -/
def empiricalDonskerSum (G : S → (I →ᵇ ℝ)) (center : I →ᵇ ℝ) (n : ℕ) (z : Fin n → S) :
    I →ᵇ ℝ := (Real.sqrt n)⁻¹ • ∑ i, (G (z i)-center)

/-- An exact conditional multiplier CLT for standard Gaussian weights.
The sole process-limit assumption is the ordinary canonical Donsker
property. The limit in the conclusion is precisely the input marginal
law, in bounded-Lipschitz distance conditionally in outer probability. -/
theorem gaussian_multiplier_clt_of_donsker (μ : Measure O) (P : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : S → (I →ᵇ ℝ)) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    (center : I →ᵇ ℝ) (value : ∀ t, center t = ∫ s, G s t ∂P) (ν : ProbabilityMeasure (I →ᵇ ℝ))
    (tight : IsTightMeasureSet {(ν : Measure (I →ᵇ ℝ))})
    (ordinary : ∀ φ : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun z => φ (empiricalDonskerSum G center n z))) atTop (𝓝 (∫ u, φ u ∂(ν : Measure _))))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mW : ∀ n i, Measurable (w n i)) (iw : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
      (fun v => (Real.sqrt n)⁻¹ • ∑ i : Fin n, (w n i v-weightMean (fun j => w n j v)) • G (W i.val o)) ν) := by
  let unfoldIndex : C(I ⊕ I,I) := ⟨Sum.elim id id,continuous_of_discreteTopology⟩
  let dup (f : I →ᵇ ℝ) : PairPath I I := f.compContinuous unfoldIndex
  let G' := fun s => dup (G s)
  let c := dup center
  let J := canonicalSum G' c
  have mG' t : Measurable (fun s => G' s t) := mg (unfoldIndex t)
  have h2' t : MemLp (fun s => G' s t) 2 P := h2 (unfoldIndex t)
  have c' t : c t = ∫ s, G' s t ∂P := value (unfoldIndex t)
  have identity (n : ℕ) (z : Fin n → S) (t : I ⊕ I) : J n z t = empiricalDonskerSum G center n z (unfoldIndex t) := by
    simp only [J,canonicalSum,empiricalDonskerSum,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.sub_apply]
    rfl
  have left (n : ℕ) (z : Fin n → S) : blockPath Sum.inl (J n z) = empiricalDonskerSum G center n z := by
    ext i; exact identity _ _ (.inl i)
  have right (n : ℕ) (z : Fin n → S) : blockPath Sum.inr (J n z) = empiricalDonskerSum G center n z := by
    ext i; exact identity _ _ (.inr i)
  have hjL (h : (I →ᵇ ℝ) →ᵇ ℝ) := ordinary h
  have joint := donsker_union_multiplier μ P W mw iid law G' mG' h2' c c' ν ν tight tight
    (fun h => by simpa only [←left] using hjL h)
    (fun h => by simpa only [←right] using hjL h)
  obtain ⟨γ,_,_,hj,mult⟩ := joint
  let L := restrictBlock (A:=I) (B:=I) Sum.inl
  have orig := canonical_weak_pullback μ P (ν:Measure _) W mw iid law
    (empiricalDonskerSum G center) id ordinary
  obtain ⟨marginal,bootstrap⟩ := union_linear_image μ Q
    (fun n o => J n (fun i => W i.val o)) (fun n o => sharedSum (fun i : Fin n => G' (W i.val o)) (w n)) γ L
      (fun h => (hj h).1) (mult Q w mW iw hN)
  have eqOrd (n : ℕ) (z : Fin n → S) : L (J n z) = empiricalDonskerSum G center n z := left n z
  have mapLaw : (γ:Measure _).map L = (ν:Measure (I →ᵇ ℝ)) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro h
    apply tendsto_nhds_unique _ (orig h)
    simpa only [eqOrd] using marginal h
  have eval (n : ℕ) (o : O) (v : V n) : L (sharedSum (fun i : Fin n => G' (W i.val o)) (w n) v) =
      (Real.sqrt n)⁻¹ • ∑ i : Fin n, (w n i v-weightMean (fun j => w n j v)) • G (W i.val o) := by
    rw [sharedSum_population_center _ 0, map_smul, map_sum]
    simp only [sub_zero,map_smul]
    rfl
  simpa only [eval,mapLaw] using bootstrap

end DRSelection.DonskerMultiplier
