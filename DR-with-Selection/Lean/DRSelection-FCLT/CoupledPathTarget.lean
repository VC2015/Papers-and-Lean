import TwoClassCoupling
import TwoClassOrdinary
import MarginalHJGrid

/-! A separable support for each marginal permits reconstruction from its
finite grids. Encoding these supports measurably lets us turn the coupling
of countable Gaussian arrays into a tight joint law in the supremum norm. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.JointScore DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

/-- Paths in a marginal support are determined by the values on their grids.
The grids may be built using any index semimetric. -/
structure GridSupport (A E : Type*) [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace E] where
  size : ℕ → ℕ
  point : ∀ m, Fin (size m) → A
  anchor : ∀ m, A → Fin (size m)
  view : E → (A →ᵇ ℝ)
  continuous_view : Continuous view
  injective_view : Function.Injective view
  approx : ∀ e, Tendsto (fun m => extendGrid (anchor m) (readGrid (point m) (view e))) atTop (𝓝 (view e))

namespace GridSupport
variable {A E : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace E]
abbrev Label (s : GridSupport A E) := Σ m, Fin (s.size m)
noncomputable def index (s : GridSupport A E) (q : s.Label) := s.point q.1 q.2
noncomputable def code (s : GridSupport A E) (e : E) (q : s.Label) := s.view e (s.index q)

theorem code_continuous (s : GridSupport A E) : Continuous s.code :=
  continuous_pi fun q => (BoundedContinuousFunction.continuous_eval_const (x:=s.index q)).comp s.continuous_view

theorem code_injective (s : GridSupport A E) : Function.Injective s.code := by
  intro x y h
  apply s.injective_view
  have eq (m : ℕ) : readGrid (s.point m) (s.view x) = readGrid (s.point m) (s.view y) :=
    funext fun j => congrFun h ⟨m,j⟩
  have hx := s.approx x
  simp only [eq] at hx
  exact tendsto_nhds_unique hx (s.approx y)
end GridSupport

variable {A B : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]

noncomputable def fuse (f : A →ᵇ ℝ) (g : B →ᵇ ℝ) : PairPath A B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Sum.elim f g) (max ‖f‖ ‖g‖) (fun z => by
    cases z with
    | inl x => exact (f.norm_coe_le_norm x).trans (le_max_left _ _)
    | inr y => exact (g.norm_coe_le_norm y).trans (le_max_right _ _))

theorem fuse_continuous : Continuous (fun z : (A →ᵇ ℝ) × (B →ᵇ ℝ) => fuse z.1 z.2) := by
  apply (LipschitzWith.mk_one ?_).continuous
  intro x y
  apply (BoundedContinuousFunction.dist_le dist_nonneg).2
  intro t
  cases t with
  | inl q => exact (BoundedContinuousFunction.dist_coe_le_dist q).trans (le_max_left _ _)
  | inr q => exact (BoundedContinuousFunction.dist_coe_le_dist q).trans (le_max_right _ _)

variable {EA EB S : Type*} [MetricSpace EA] [CompleteSpace EA] [SecondCountableTopology EA]
    [MeasurableSpace EA] [BorelSpace EA] [MetricSpace EB] [CompleteSpace EB] [SecondCountableTopology EB]
    [MeasurableSpace EB] [BorelSpace EB] [MeasurableSpace S]

private theorem row_law_congr {k : ℕ} (P : Measure S) [IsProbabilityMeasure P] {f g : Fin k → S → ℝ}
    (fm : ∀ j, Measurable (f j)) (f2 : ∀ j, MemLp (f j) 2 P)
    (gm : ∀ j, Measurable (g j)) (g2 : ∀ j, MemLp (g j) 2 P) (e : f=g) :
    (jointGridLaw P f fm f2 : Measure _) = (jointGridLaw P g gm g2 : Measure (Fin k → ℝ)) := by subst g; rfl

theorem coupled_path_target (a : GridSupport A EA) (b : GridSupport B EB)
    (P : Measure S) [IsProbabilityMeasure P] (G : A ⊕ B → S → ℝ)
    (mg : ∀ t, Measurable (G t)) (h2 : ∀ t, MemLp (G t) 2 P)
    (νA : Measure EA) [IsProbabilityMeasure νA] (νB : Measure EB) [IsProbabilityMeasure νB]
    (lawA : ∀ (k : ℕ) (i : Fin k → a.Label), νA.map (fun w j => a.code w (i j)) =
      (jointGridLaw P (fun j => G (.inl (a.index (i j)))) (fun _ => mg _) (fun _ => h2 _) : Measure _))
    (lawB : ∀ (k : ℕ) (i : Fin k → b.Label), νB.map (fun w j => b.code w (i j)) =
      (jointGridLaw P (fun j => G (.inr (b.index (i j)))) (fun _ => mg _) (fun _ => h2 _) : Measure _)) :
    ∃ ν : ProbabilityMeasure (PairPath A B), IsTightMeasureSet {(ν : Measure (PairPath A B))} ∧
      (∀ m, (ν : Measure (PairPath A B)).map (readGrid (joinPoint (a.point m) (b.point m))) =
        (jointGridLaw P (fun j => G (joinPoint (a.point m) (b.point m) j)) (fun _ => mg _) (fun _ => h2 _) : Measure _)) ∧
      (∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inl (a.point m) (a.anchor m) z δ) ∧
      (∀ᵐ z ∂(ν : Measure (PairPath A B)), ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ¬blockError Sum.inr (b.point m) (b.anchor m) z δ) := by
  let G' : a.Label ⊕ b.Label → S → ℝ := fun t => G (t.map a.index b.index)
  have mG' (i) : Measurable (G' i) := mg _
  have hG' (i) : MemLp (G' i) 2 P := h2 _
  obtain ⟨L₀,hprob,hA,hB,hgrid⟩ := coupled_marginal_targets P G' mG' hG' νA νB
    a.code (a.code_continuous.measurableEmbedding a.code_injective)
    b.code (b.code_continuous.measurableEmbedding b.code_injective) lawA lawB
  let pair := fun z : EA × EB => fuse (a.view z.1) (b.view z.2)
  have cp : Continuous pair := fuse_continuous.comp ((a.continuous_view.comp continuous_fst).prodMk
    (b.continuous_view.comp continuous_snd))
  have ip : Function.Injective pair := by
    intro x y he
    apply Prod.ext
    · apply a.injective_view
      ext t
      exact congrArg (fun z : PairPath A B => z (.inl t)) he
    · apply b.injective_view
      ext t
      exact congrArg (fun z : PairPath A B => z (.inr t)) he
  let ν : ProbabilityMeasure (PairPath A B) := ⟨L₀.map pair,isProbabilityMeasure_map cp.measurable.aemeasurable⟩
  refine ⟨ν,?_,?_,?_,?_⟩
  · have hh : IsTightMeasureSet {L₀} := isTightMeasureSet_singleton
    simpa only [Set.image_singleton] using hh.map cp
  · intro m
    let labels := joinPoint (fun i : Fin (a.size m) => (⟨m,i⟩ : a.Label)) (fun i : Fin (b.size m) => (⟨m,i⟩ : b.Label))
    let points := joinPoint (a.point m) (b.point m)
    have eq : (fun z j => (labels j).elim (a.code z.1) (b.code z.2)) = readGrid points ∘ pair := by
      funext z j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [labels,joinPoint,points,readGrid,pair,fuse,GridSupport.code,GridSupport.index]
    have ids : (fun j => G' (labels j)) = fun j => G (points j) := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [labels,joinPoint,points,G',GridSupport.index]
    have joint := hgrid _ labels
    rw [eq] at joint
    exact (Measure.map_map (readGrid_lipschitz points).continuous.measurable cp.measurable).trans
      (joint.trans (row_law_congr P _ _ _ _ ids))
  · filter_upwards [ae_map_mem_range pair (cp.measurableEmbedding ip).measurableSet_range L₀] with z hz
    obtain ⟨e,rfl⟩ := hz
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (a.approx e.1) δ hδ] with m hm
    rintro ⟨x,hx⟩
    change δ < |a.view e.1 x - a.view e.1 (a.point m (a.anchor m x))| at hx
    have h := BoundedContinuousFunction.dist_coe_le_dist (f:=a.view e.1)
      (g:=extendGrid (a.anchor m) (readGrid (a.point m) (a.view e.1))) x
    rw [dist_comm (a.view e.1)] at h
    exact not_lt_of_ge (h.trans hm.le) hx
  · filter_upwards [ae_map_mem_range pair (cp.measurableEmbedding ip).measurableSet_range L₀] with z hz
    obtain ⟨e,rfl⟩ := hz
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (b.approx e.2) δ hδ] with m hm
    rintro ⟨x,hx⟩
    change δ < |b.view e.2 x - b.view e.2 (b.point m (b.anchor m x))| at hx
    have h := BoundedContinuousFunction.dist_coe_le_dist (f:=b.view e.2)
      (g:=extendGrid (b.anchor m) (readGrid (b.point m) (b.view e.2))) x
    rw [dist_comm (b.view e.2)] at h
    exact not_lt_of_ge (h.trans hm.le) hx

end DRSelection.TwoClass
