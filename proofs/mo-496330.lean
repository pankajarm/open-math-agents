import OMAStatements.S_mo_496330
import Mathlib

namespace OMA_H_S

theorem key (R : Type*) [CommRing R] (f : R)
    (M : Type*) [AddCommGroup M] [Module (Localization.Away f) M] [Module R M]
    [IsScalarTower R (Localization.Away f) M] (N : Submodule R M)
    (h : Submodule.span (Localization.Away f) (N : Set M) = ⊤) :
    ∃ φ : LocalizedModule (Submonoid.powers f) N ≃ₗ[Localization.Away f] M,
      ∀ (n : N) (s : Submonoid.powers f), s.1 • φ (LocalizedModule.mk n s) = n.1 := by
  have hu : ∀ s : Submonoid.powers f, IsUnit (algebraMap R (Module.End R M) s) := by
    intro s
    rw [Module.End.isUnit_iff]
    have hs := IsLocalization.map_units (Localization.Away f) s
    have : ⇑(algebraMap R (Module.End R M) s) = fun m => (hs.unit : Localization.Away f) • m := by
      funext m
      simp [Module.algebraMap_end_apply, algebraMap_smul]
    rw [this]
    exact MulAction.bijective hs.unit
  have hs : ∀ m : M, ∃ s : Submonoid.powers f, s.1 • m ∈ N := by
    intro m
    have hm : m ∈ Submodule.span (Localization.Away f) (N : Set M) := by rw [h]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | zero => exact ⟨1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a * b, ?_⟩
      have e : (a * b).1 • (x + y) = b.1 • (a.1 • x) + a.1 • (b.1 • y) := by
        rw [Submonoid.coe_mul, smul_add, smul_smul, smul_smul, mul_comm b.1]
      rw [e]
      exact N.add_mem (N.smul_mem _ ha) (N.smul_mem _ hb)
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨⟨r, b⟩, hc⟩ := IsLocalization.surj (Submonoid.powers f) c
      refine ⟨a * b, ?_⟩
      have e : (a * b).1 • (c • x) = r • (a.1 • x) := by
        rw [← algebraMap_smul (Localization.Away f) (a * b).1,
          ← algebraMap_smul (Localization.Away f) r, ← algebraMap_smul (Localization.Away f) a.1,
          smul_smul, smul_smul]
        congr 1
        rw [Submonoid.coe_mul, map_mul, ← hc]
        ring
      rw [e]
      exact N.smul_mem _ ha
  have : IsLocalizedModule (Submonoid.powers f) N.subtype := by
    refine ⟨hu, ?_, ?_⟩
    · intro m
      obtain ⟨s, h1⟩ := hs m
      exact ⟨⟨⟨_, h1⟩, s⟩, rfl⟩
    · intro a b hab
      exact ⟨1, by rw [Subtype.val_injective hab]⟩
  let e := IsLocalizedModule.iso (Submonoid.powers f) N.subtype
  refine ⟨e.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f), ?_⟩
  intro n s
  change s.1 • e (LocalizedModule.mk n s) = n.1
  rw [← map_smul]
  have : s.1 • LocalizedModule.mk n s = LocalizedModule.mk n (1 : Submonoid.powers f) := by
    rw [LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_cancel s n
  rw [this]
  simp [e]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_496330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ f M _ _ _ _ _
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (Localization.Away f) M).FG)
    have h : Submodule.span (Localization.Away f) (Submodule.span R (s : Set M) : Set M) = ⊤ := by
      rw [eq_top_iff, ← hs]
      exact Submodule.span_mono Submodule.subset_span
    have hfg : (Submodule.span R (s : Set M)).FG := Submodule.fg_span s.finite_toSet
    refine ⟨?_, ?_, _, hfg, h, OMA_H_S.key R f M _ h⟩
    · intro a b
      refine ⟨⟨a.1 ⊔ b.1, a.2.sup b.2⟩, ?_, ?_⟩
      · exact Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)
      · exact Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_right)
    · rw [eq_top_iff, ← h]
      exact le_iSup (fun N : {N : Submodule R M // N.FG} =>
        Submodule.span (Localization.Away f) (N.1 : Set M)) ⟨_, hfg⟩
  · intro R _ f M _ _ _ _ _ G _ _ ρ σ h1 hmul hf hsm
    classical
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (Localization.Away f) M).FG)
    let T : Set M := Set.range (fun p : G × (s : Set M) => σ p.1 p.2.1)
    have hT : T.Finite := Set.finite_range _
    have h : Submodule.span (Localization.Away f) (Submodule.span R T : Set M) = ⊤ := by
      rw [eq_top_iff, ← hs]
      apply Submodule.span_mono
      intro x hx
      exact Submodule.subset_span ⟨(1, ⟨x, hx⟩), h1 x⟩
    refine ⟨_, Submodule.fg_span hT, ?_, OMA_H_S.key R f M _ h⟩
    intro g m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨k, y⟩, rfl⟩ := hx
      exact Submodule.subset_span ⟨(g * k, y), hmul _ _ _⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [hsm]; exact Submodule.smul_mem _ _ hx
  · intro R _ f E _ _ F hF
    classical
    obtain ⟨t, ht⟩ := hF
    have : ∀ x : LocalizedModule (Submonoid.powers f) E, ∃ p : E × Submonoid.powers f,
        LocalizedModule.mk p.1 p.2 = x := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h m s => exact ⟨(m, s), rfl⟩
    choose p hp using this
    refine ⟨Submodule.span R (t.image (fun x => (p x).1) : Set E), Submodule.fg_span (Finset.finite_toSet _), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      induction he using Submodule.span_induction with
      | mem y hy =>
        rw [Finset.coe_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have e1 : LocalizedModule.mkLinearMap (Submonoid.powers f) E (p x).1 = (p x).2.1 • x := by
          conv_rhs => arg 2; rw [← hp x]
          rw [LocalizedModule.smul'_mk]
          exact (LocalizedModule.mk_cancel _ _).symm
        rw [e1, ← algebraMap_smul (Localization.Away f) (p x).2.1 x]
        exact F.smul_mem _ (ht ▸ Submodule.subset_span hx)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact F.add_mem ha hb
      | smul c a _ ha =>
        rw [map_smul, ← algebraMap_smul (Localization.Away f) c]
        exact F.smul_mem _ ha
    · conv_lhs => rw [← ht]
      rw [Submodule.span_le]
      intro x hx
      have e2 : x = Localization.mk (1 : R) (p x).2 •
          LocalizedModule.mkLinearMap (Submonoid.powers f) E (p x).1 := by
        conv_lhs => rw [← hp x]
        rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [SetLike.mem_coe, e2]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.subset_span ?_, rfl⟩)
      exact Finset.mem_image_of_mem _ hx
