import OMAStatements.S_mo_507582_c2
import Mathlib

namespace P5MO507582

open TopologicalSpace OMA.S_mo_507582_c2

/-- The sheaf of all continuous functions. -/
noncomputable def contSheaf : FunctionSheaf ℝ where
  sections _ := ⊤
  restrict_mem _ _ _ := Subring.mem_top _
  mem_of_locally _ := Subring.mem_top _
  stalk_local := by
    intro U x f _
    have key : ∀ h : C(U, ℝ), h x ≠ 0 → UnitNear (fun _ => ⊤) x h := by
      intro h hx
      let V : Opens ℝ := ⟨Subtype.val '' (h ⁻¹' {0}ᶜ),
        U.isOpen.isOpenMap_subtype_val _ (isOpen_compl_singleton.preimage h.continuous)⟩
      have i : V ≤ U := by
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      have hne : ∀ y : V, h ⟨y.1, i y.2⟩ ≠ 0 := by
        intro y
        obtain ⟨z, hz, hzy⟩ := y.2
        have : z = ⟨y.1, i y.2⟩ := Subtype.ext hzy
        rw [← this]
        exact hz
      let g : C(V, ℝ) := ⟨fun y => (h ⟨y.1, i y.2⟩)⁻¹,
        Continuous.inv₀ ((h.comp (ContinuousMap.inclusion i)).continuous) hne⟩
      refine ⟨V, i, ⟨x, hx, rfl⟩, g, Subring.mem_top _, ?_⟩
      ext y
      show h ⟨y.1, i y.2⟩ * (h ⟨y.1, i y.2⟩)⁻¹ = 1
      exact mul_inv_cancel₀ (hne y)
    by_cases hx : f x = 0
    · right
      apply key
      simp [hx]
    · left
      exact key f hx

/-- The subring of locally constant functions. -/
def lcSub (U : Opens ℝ) : Subring C(U, ℝ) where
  carrier := { f | IsLocallyConstant f }
  mul_mem' ha hb := IsLocallyConstant.mul ha hb
  one_mem' := IsLocallyConstant.const 1
  add_mem' ha hb := IsLocallyConstant.comp₂ ha hb (· + ·)
  zero_mem' := IsLocallyConstant.const 0
  neg_mem' ha := IsLocallyConstant.comp ha (fun t => -t)

theorem mem_lcSub {U : Opens ℝ} {f : C(U, ℝ)} : f ∈ lcSub U ↔ IsLocallyConstant f := Iff.rfl

/-- The sheaf of locally constant functions. -/
noncomputable def lcSheaf : FunctionSheaf ℝ where
  sections := lcSub
  restrict_mem i f hf := by
    rw [mem_lcSub] at *
    exact hf.comp_continuous (ContinuousMap.inclusion i).continuous
  mem_of_locally := by
    intro U f hf
    rw [mem_lcSub, IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, i, hxV, hV⟩ := hf x
    rw [mem_lcSub] at hV
    have hopen : IsOpen {y : U | (y : ℝ) ∈ V} := V.isOpen.preimage continuous_subtype_val
    have hev := (IsLocallyConstant.iff_eventually_eq _).1 hV ⟨x.1, hxV⟩
    rw [eventually_nhds_iff] at hev ⊢
    obtain ⟨W, hW, hWo, hxW⟩ := hev
    refine ⟨{y : U | ∃ hy : (y : ℝ) ∈ V, (⟨y.1, hy⟩ : V) ∈ W}, ?_, ?_, ⟨hxV, hxW⟩⟩
    · rintro y ⟨hy, hyW⟩
      have := hW _ hyW
      exact this
    · have hc : Continuous (fun y : {y : U | (y : ℝ) ∈ V} => (⟨y.1.1, y.2⟩ : V)) := by fun_prop
      have ho := hopen.isOpenMap_subtype_val _ (hWo.preimage hc)
      convert ho using 1
      ext y
      constructor
      · rintro ⟨hy, hyW⟩
        exact ⟨⟨y, hy⟩, hyW, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
  stalk_local := by
    intro U x f hf
    have key : ∀ h : C(U, ℝ), IsLocallyConstant h → h x ≠ 0 → UnitNear lcSub x h := by
      intro h hh hx
      let V : Opens ℝ := ⟨Subtype.val '' {y | h y = h x},
        U.isOpen.isOpenMap_subtype_val _ (hh.isOpen_fiber _)⟩
      have i : V ≤ U := by
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      have hval : ∀ y : V, h ⟨y.1, i y.2⟩ = h x := by
        intro y
        obtain ⟨z, hz, hzy⟩ := y.2
        have : z = ⟨y.1, i y.2⟩ := Subtype.ext hzy
        rw [← this]
        exact hz
      refine ⟨V, i, ⟨x, rfl, rfl⟩, ContinuousMap.const V (h x)⁻¹, IsLocallyConstant.const _, ?_⟩
      ext y
      show h ⟨y.1, i y.2⟩ * (h x)⁻¹ = 1
      rw [hval y]
      exact mul_inv_cancel₀ hx
    by_cases hx : f x = 0
    · right
      apply key
      · exact (lcSub U).sub_mem (lcSub U).one_mem hf
      · simp [hx]
    · left
      exact key f hf hx

theorem not_lc : ¬ IsLocallyConstant (fun y : (⊤ : Opens ℝ) => (y : ℝ)) := by
  intro h
  have hp : PreconnectedSpace (⊤ : Opens ℝ) :=
    Subtype.preconnectedSpace (by simpa using isPreconnected_univ)
  have := h.apply_eq_of_preconnectedSpace ⟨0, trivial⟩ ⟨1, trivial⟩
  norm_num at this

end P5MO507582

open P5MO507582 in
theorem OMA.solution : type_of% @OMA.S_mo_507582_c2.main := by
  refine ⟨contSheaf, lcSheaf, ?_, ?_, ?_⟩
  · intro heq
    have hs := congrArg (fun O => O.sections ⊤) heq
    have hmem : (⟨fun y : (⊤ : TopologicalSpace.Opens ℝ) => (y : ℝ), continuous_subtype_val⟩ :
        C((⊤ : TopologicalSpace.Opens ℝ), ℝ)) ∈ contSheaf.sections ⊤ := Subring.mem_top _
    rw [hs] at hmem
    exact not_lc hmem
  · intro U V
    ext e
    simp only [Set.mem_univ, iff_true]
    intro f
    exact ⟨fun _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  · intro U V
    ext e
    simp only [Set.mem_univ, iff_true]
    intro f
    show IsLocallyConstant f ↔ IsLocallyConstant (f.comp ⟨e, e.continuous⟩)
    constructor
    · intro hf
      exact hf.comp_continuous e.continuous
    · intro hf
      have h2 := hf.comp_continuous e.symm.continuous
      convert h2 using 1
      ext y
      simp
