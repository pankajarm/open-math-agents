import OMAStatements.S_mo_409690
import Mathlib
-- Credit: @pankajarm

namespace OMA.X409690

open OMA.S_mo_409690

instance factOneQ : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩

theorem extChar {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : M →+ N)
    (hi : Function.Injective i) (χ : M →+ QModZ) : ∃ φ : N →+ QModZ, φ.comp i = χ :=
  (Module.Baer.of_divisible QModZ).extension_property_addMonoidHom i hi χ

theorem contDisc {P : Type} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    (ψ : P →+ QModZ) (W : Set P) (hW : IsOpen W) (h0 : (0 : P) ∈ W)
    (hk : ∀ v ∈ W, ψ v = 0) : @Continuous P QModZ _ ⊥ ψ := by
  let _ : TopologicalSpace QModZ := ⊥
  have : DiscreteTopology QModZ := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => y - x) ⁻¹' W, ?_, hW.preimage (continuous_sub_right x), ?_⟩
  · intro y hy
    have h1 : ψ (y - x) = 0 := hk _ hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, hx]
  · simp only [Set.mem_preimage, sub_self]
    exact h0

theorem part1 {H P : Type} [AddCommGroup H] [AddCommGroup P] (f : H →+ P)
    (χ : f.ker →+ QModZ) : ∃ φ : H →+ QModZ, φ.comp f.ker.subtype = χ :=
  extChar f.ker.subtype Subtype.val_injective χ

theorem openSub {H P : Type} [AddCommGroup H] [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    (hP : HasCompactOpenProfiniteSubgroup P) (f : H →+ P) (hd : DiscreteTopology (Set.range f)) :
    ∃ V : AddSubgroup P, IsOpen (V : Set P) ∧ ∀ h : H, f h ∈ V → f h = 0 := by
  obtain ⟨U, hUo, hUc, hsep⟩ := hP
  have h0 : IsOpen ({⟨0, ⟨0, map_zero f⟩⟩} : Set (Set.range f)) := isOpen_discrete _
  rw [isOpen_induced_iff] at h0
  obtain ⟨O, hO, hOe⟩ := h0
  have hO0 : (0 : P) ∈ O := by
    have : (⟨0, ⟨0, map_zero f⟩⟩ : Set.range f) ∈ Subtype.val ⁻¹' O := by
      rw [hOe]; rfl
    exact this
  have hOr : ∀ h : H, f h ∈ O → f h = 0 := by
    intro h hh
    have : (⟨f h, ⟨h, rfl⟩⟩ : Set.range f) ∈ Subtype.val ⁻¹' O := hh
    rw [hOe] at this
    exact congrArg Subtype.val this
  have hK : IsCompact ((U : Set P) \ O) := hUc.diff hO
  have : Nonempty (OpenAddSubgroup P) := ⟨⊤⟩
  obtain ⟨W, hW⟩ := hK.elim_directed_cover (fun W : OpenAddSubgroup P => ((W : Set P))ᶜ)
    (fun W => W.isClosed.isOpen_compl)
    (by
      intro x hx
      have hx0 : x ≠ 0 := fun e => hx.2 (e ▸ hO0)
      obtain ⟨V, hVo, hxV⟩ := hsep x hx.1 hx0
      exact Set.mem_iUnion.mpr ⟨⟨V, hVo⟩, hxV⟩)
    (by
      intro W1 W2
      refine ⟨W1 ⊓ W2, ?_, ?_⟩
      · intro x hx hx'
        exact hx hx'.1
      · intro x hx hx'
        exact hx hx'.2)
  refine ⟨U ⊓ (W : AddSubgroup P), hUo.inter W.isOpen, fun h hh => ?_⟩
  apply hOr
  by_contra hn
  exact hW ⟨hh.1, hn⟩ hh.2

theorem part2fwd {H P : Type} [AddCommGroup H] [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    (hP : HasCompactOpenProfiniteSubgroup P) (f : H →+ P) (hd : DiscreteTopology (Set.range f))
    (φ : H →+ QModZ) (hφ : φ.comp f.ker.subtype = 0) :
    ∃ ψ : ContChar P, ψ.toHom.comp f = φ := by
  obtain ⟨V, hVo, hV⟩ := openSub hP f hd
  set i : H →+ P ⧸ V := (QuotientAddGroup.mk' V).comp f with hi
  have hker : i.ker ≤ φ.ker := by
    intro h hh
    have e1 : f h ∈ V := by
      have : (QuotientAddGroup.mk' V) (f h) = 0 := hh
      rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at this
    have e2 : h ∈ f.ker := hV h e1
    have := congrArg (fun q => q ⟨h, e2⟩) hφ
    exact this
  obtain ⟨ψ', hψ'⟩ := extChar (QuotientAddGroup.kerLift i) (QuotientAddGroup.kerLift_injective i)
    (QuotientAddGroup.lift i.ker φ hker)
  refine ⟨⟨ψ'.comp (QuotientAddGroup.mk' V), ?_⟩, ?_⟩
  · apply contDisc _ (V : Set P) hVo V.zero_mem
    intro v hv
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff v).mpr hv, map_zero]
  · ext h
    have := congrArg (fun q => q (QuotientAddGroup.mk h)) hψ'
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.kerLift_mk] at this
    rw [QuotientAddGroup.lift_mk] at this
    simpa [hi] using this

theorem part2 {H P : Type} [AddCommGroup H] [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    (hP : HasCompactOpenProfiniteSubgroup P) (f : H →+ P) (hd : DiscreteTopology (Set.range f))
    (φ : H →+ QModZ) :
    φ.comp f.ker.subtype = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ := by
  refine ⟨part2fwd hP f hd φ, ?_⟩
  rintro ⟨ψ, rfl⟩
  ext ⟨h, hh⟩
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
    AddMonoidHom.zero_apply]
  rw [hh, map_zero]

theorem part4 {P : Type} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    (n : ℕ) (hn : 0 < n) (htor : ∀ p : P, n • p = 0) (ψ : P →+ QModZ) :
    @Continuous P QModZ _ ⊥ ψ ↔ Continuous ψ := by
  constructor
  · intro h
    exact continuous_le_rng bot_le h
  · intro h
    set O : Set QModZ := (fun t : ℚ => (t : QModZ)) '' Set.Ioo (-(1 / (n : ℚ))) (1 / n)
    have hO : IsOpen O := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hO0 : (0 : QModZ) ∈ O := ⟨0, ⟨by simp [hnq], by simp [hnq]⟩, rfl⟩
    have key : ∀ y ∈ O, n • y = 0 → y = 0 := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ hy
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hy
      obtain ⟨m, hm⟩ := hy
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
      have h1 : (n : ℚ) * t < 1 := by
        have := mul_lt_mul_of_pos_left ht2 hnq
        rwa [mul_one_div_cancel hnq.ne'] at this
      have h2 : -1 < (n : ℚ) * t := by
        have := mul_lt_mul_of_pos_left ht1 hnq
        rwa [mul_neg, mul_one_div_cancel hnq.ne'] at this
      rw [← hm] at h1 h2
      have hm0 : m = 0 := by
        have a : m < 1 := by exact_mod_cast h1
        have b : -1 < m := by exact_mod_cast h2
        omega
      rw [hm0] at hm
      simp only [Int.cast_zero] at hm
      have : t = 0 := by
        rcases mul_eq_zero.mp hm.symm with h | h
        · exact absurd h hnq.ne'
        · exact h
      rw [this]
      rfl
    apply contDisc ψ (ψ ⁻¹' O) (hO.preimage h) (by rw [Set.mem_preimage, map_zero]; exact hO0)
    intro v hv
    apply key _ hv
    rw [← map_nsmul, htor, map_zero]

theorem solMain :
    ∀ {H P : Type} [AddCommGroup H] [AddCommGroup P]
      [TopologicalSpace P] [IsTopologicalAddGroup P] [T2Space P],
      HasCompactOpenProfiniteSubgroup P →
      ∀ (f : H →+ P), DiscreteTopology (Set.range f) →
      (∀ χ : f.ker →+ QModZ, ∃ φ : H →+ QModZ, φ.comp f.ker.subtype = χ) ∧
      (∀ φ : H →+ QModZ,
        φ.comp f.ker.subtype = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ) ∧
      (∀ (C : Type) [AddCommGroup C] (g : (H →+ QModZ) →+ C),
        Function.Surjective g →
        (∀ φ : H →+ QModZ, g φ = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ) →
        ∃ e : C ≃+ (f.ker →+ QModZ), ∀ φ : H →+ QModZ, e (g φ) = φ.comp f.ker.subtype) ∧
      (∀ (n : ℕ), 0 < n → (∀ p : P, n • p = 0) →
        ∀ ψ : P →+ QModZ, @Continuous P QModZ _ ⊥ ψ ↔ Continuous ψ) := by
  intro H P _ _ _ _ _ hP f hd
  refine ⟨part1 f, part2 hP f hd, ?_, fun n hn ht ψ => part4 n hn ht ψ⟩
  intro C _ g hg hgk
  let res : (H →+ QModZ) →+ (f.ker →+ QModZ) :=
    AddMonoidHom.mk' (fun φ => φ.comp f.ker.subtype) (fun a b => by ext; simp)
  have hres : Function.Surjective res := fun χ => part1 f χ
  have hk : g.ker = res.ker := by
    ext φ
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hgk, ← part2 hP f hd]
    rfl
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective res hres)), fun φ => ?_⟩
  have e1 : (QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm (g φ) =
      (QuotientAddGroup.mk φ : (H →+ QModZ) ⧸ g.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [AddEquiv.trans_apply, e1]
  rfl

end OMA.X409690

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := OMA.X409690.solMain
