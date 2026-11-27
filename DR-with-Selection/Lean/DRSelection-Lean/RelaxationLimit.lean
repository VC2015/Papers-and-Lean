import RelaxedSelectionRegion

/-! The smallest correlation band is exact sorting exclusion. Its solutions
are unique precisely in the point-identified cases, conditional on
compatibility with exact exclusion. -/
open Set
open DRSelection.Gaussian DRSelection.Observed DRSelection.Classification
noncomputable section
namespace DRSelection.Relaxed

private noncomputable def equalRegion (p q : Bool → ℝ) :=
  equationRegion p q ∩ {x : Parameter | x.2 false = x.2 true}

private noncomputable def shared (x : Score × ℝ) : Parameter := (x.1,fun _ => x.2)

private theorem shared_injective : Function.Injective shared := by
  intro x y h
  exact Prod.ext (congrArg (fun a : Parameter => a.1) h) (congrArg (fun a : Parameter => a.2 false) h)

private theorem shared_mem (p q : Bool → ℝ) (x : Score × ℝ) :
    shared x ∈ equalRegion p q ↔ x.2 ∈ Icc (-1:ℝ) 1 ∧
      moment x.1 (normalScore (p false)) x.2 = q false ∧
      moment x.1 (normalScore (p true)) x.2 = q true := by
  constructor
  · rintro ⟨h,_⟩
    exact ⟨(h false).1,(h false).2,(h true).2⟩
  · rintro ⟨hr,e₀,e₁⟩
    exact ⟨fun z => by cases z <;> first | exact ⟨hr,e₀⟩ | exact ⟨hr,e₁⟩,rfl⟩

private theorem shared_of_mem {p q : Bool → ℝ} {x : Parameter} (hx : x ∈ equalRegion p q) :
    shared (x.1,x.2 false) = x := by
  refine Prod.ext rfl (funext (fun i => ?_))
  cases i
  · rfl
  · exact hx.2

theorem limit_singleton_iff (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1)
    (relevant : p false < p true)
    (compatible : ∃ x : Parameter, x ∈ equationRegion p q ∧ x.2 false = x.2 true) :
    (∃! x : Parameter, x ∈ ⋂ b : {b : ℝ // 0 < b ∧ b ≤ 2},
      equationRegion p q ∩ {t | band b.1 t.2}) ↔
      ¬(q false = p false ∧ q true = p true) ∧ ¬(q false = 0 ∧ q true = 0) := by
  rw [intersect_relaxations]
  change (∃! x : Parameter, x ∈ equalRegion p q) ↔ _
  obtain ⟨x,hx,he⟩ := compatible
  have ex : x ∈ equalRegion p q := ⟨hx,he⟩
  let s := x.1
  let r := x.2 false
  have e := (shared_mem p q (s,r)).mp ((shared_of_mem ex).symm ▸ ex)
  have cd : normalScore (p false) < normalScore (p true) := by
    apply phi_strictMono.lt_iff_lt.mp
    rwa [normalScore_spec (hp false),normalScore_spec (hp true)]
  have ident := identified_iff s e.1 cd
  have e₀ : moment s (normalScore (p false)) r = q false := e.2.1
  have e₁ : moment s (normalScore (p true)) r = q true := e.2.2
  rw [e₀,e₁,normalScore_spec (hp false),normalScore_spec (hp true)] at ident
  rw [←ident]
  constructor
  · rintro ⟨a,ha,unique⟩
    let v : Score × ℝ := (a.1,a.2 false)
    have av : shared v = a := shared_of_mem ha
    refine ⟨v,(shared_mem p q v).mp (av.symm ▸ ha),?_⟩
    intro z hz
    exact shared_injective ((unique (shared z) ((shared_mem p q z).mpr hz)).trans av.symm)
  · rintro ⟨a,ha,unique⟩
    refine ⟨shared a,(shared_mem p q a).mpr ha,?_⟩
    intro y hy
    let v : Score × ℝ := (y.1,y.2 false)
    have vy : shared v = y := shared_of_mem hy
    exact vy.symm.trans (congrArg shared (unique v ((shared_mem p q v).mp (vy.symm ▸ hy))))

end DRSelection.Relaxed
