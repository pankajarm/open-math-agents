import OMAStatements.S_mo_323014_c2
import Mathlib

open OMA.S_mo_323014_c2

namespace KBSwan

variable {G : Type} [Group G]

/-- Left translation on `a` copies of `G`. -/
abbrev transl (G : Type) [Group G] (a : ℕ) : MulAction G (Fin a × G) where
  smul g x := (x.1, g * x.2)
  one_smul x := Prod.ext rfl (one_mul _)
  mul_smul g h x := Prod.ext rfl (mul_assoc _ _ _)

lemma transl_stab (a : ℕ) (x : Fin a × G) :
    letI := transl G a
    MulAction.stabilizer G x = ⊥ := by
  letI := transl G a
  rw [eq_bot_iff]
  intro g hg
  have h : (x.1, g * x.2) = x := hg
  exact Subgroup.mem_bot.mpr (mul_eq_right.mp (congrArg Prod.snd h))

/-- A finite free `G`-set is a disjoint union of copies of `G`. -/
lemma free_coords (E : Type) [Finite E] [MulAction G E]
    (h : ∀ e : E, MulAction.stabilizer G e = ⊥) :
    ∃ (a : ℕ) (σ : (Fin a × G) ≃ E), ∀ i g x, σ (i, g * x) = g • σ (i, x) := by
  let Q := MulAction.orbitRel.Quotient G E
  haveI : Finite Q := Quotient.finite _
  obtain ⟨a, ⟨k⟩⟩ := Finite.exists_equiv_fin Q
  let f : Fin a × G → E := fun p => p.2 • (k.symm p.1).out
  have hq : ∀ p : Fin a × G, (Quotient.mk (MulAction.orbitRel G E) (f p) : Q) = k.symm p.1 := by
    intro p
    conv_rhs => rw [← Quotient.out_eq (k.symm p.1)]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨p.2, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, g⟩ ⟨j, x⟩ hij
      have h1 : i = j := k.symm.injective (by rw [← hq (i, g), ← hq (j, x), hij])
      subst h1
      have h2 : g • (k.symm i).out = x • (k.symm i).out := hij
      have h3 : x⁻¹ * g ∈ MulAction.stabilizer G (k.symm i).out := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, h2, inv_smul_smul]
      rw [h, Subgroup.mem_bot, inv_mul_eq_one] at h3
      rw [h3]
    · intro e
      let q : Q := Quotient.mk (MulAction.orbitRel G E) e
      have h1 : (MulAction.orbitRel G E) e q.out := Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h1
      exact ⟨(k q, g), by simpa [f] using hg⟩
  exact ⟨a, Equiv.ofBijective f hf, fun i g x => mul_smul g x _⟩

lemma to_sets {M : Type} [Finite G] [AddCommGroup M] (ρ : G →* (M ≃ₗ[ℤ] M)) (h : StablyFree ρ) :
    ∃ (E F : Type) (_ : Finite E) (_ : Finite F) (_ : MulAction G E) (_ : MulAction G F),
      (∀ e : E, MulAction.stabilizer G e = ⊥) ∧ (∀ f : F, MulAction.stabilizer G f = ⊥) ∧
      Presents ρ E F := by
  obtain ⟨a, b, L, hL⟩ := h
  exact ⟨Fin a × G, Fin b × G, inferInstance, inferInstance, transl G a, transl G b,
    transl_stab a, transl_stab b, L, hL⟩

lemma of_sets {M : Type} [AddCommGroup M] (ρ : G →* (M ≃ₗ[ℤ] M)) (E F : Type) [Finite E]
    [Finite F] [MulAction G E] [MulAction G F] (hE : ∀ e : E, MulAction.stabilizer G e = ⊥)
    (hF : ∀ f : F, MulAction.stabilizer G f = ⊥) (h : Presents ρ E F) : StablyFree ρ := by
  obtain ⟨a, σ, hσ⟩ := free_coords E hE
  obtain ⟨b, τ, hτ⟩ := free_coords F hF
  obtain ⟨L, hL⟩ := h
  refine ⟨a, b, ((LinearEquiv.refl ℤ M).prodCongr (LinearEquiv.funCongrLeft ℤ ℤ σ.symm)).trans
    (L.trans (LinearEquiv.funCongrLeft ℤ ℤ τ)), fun g v w => ?_⟩
  have hs : ∀ e, σ.symm (g⁻¹ • e) = ((σ.symm e).1, g⁻¹ * (σ.symm e).2) := by
    intro e
    rw [Equiv.symm_apply_eq, hσ]
    congr 1
    exact (σ.apply_symm_apply e).symm
  have e1 : (fun e => w ((σ.symm e).1, g⁻¹ * (σ.symm e).2)) = act g (fun e => w (σ.symm e)) := by
    funext e
    exact congrArg w (hs e).symm
  funext x
  change L (ρ g v, fun e => w ((σ.symm e).1, g⁻¹ * (σ.symm e).2)) (τ x) =
    L (v, fun e => w (σ.symm e)) (τ (x.1, g⁻¹ * x.2))
  rw [e1, hL, hτ]
  rfl

end KBSwan
open KBSwan

theorem OMA.solution : type_of% @OMA.S_mo_323014_c2.main := by
  constructor
  · intro G M _ _ _ ρ
    refine ⟨to_sets ρ, ?_⟩
    rintro ⟨E, F, _, _, _, _, hE, hF, h⟩
    exact of_sets ρ E F hE hF h
  · intro n M _ ρ hn h
    obtain ⟨E, F, i1, i2, i3, i4, hE, hF, hP⟩ := to_sets ρ h
    have hA : (⊥ : Subgroup (Equiv.Perm (Fin n))) ≠ alternatingGroup (Fin n) := by
      intro he
      have hc : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ *
          Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by simp),
          Equiv.Perm.sign_swap (by simp)]
        rfl
      rw [← he, Subgroup.mem_bot] at hc
      have := congrArg (fun q : Equiv.Perm (Fin n) => q ⟨2, by omega⟩) hc
      simp [Equiv.swap_apply_def] at this
    refine ⟨E, F, i1, i2, i3, i4, fun e => ?_, fun f => ?_, hP⟩
    · rw [hE]; exact ⟨hA, fun p _ => IsPGroup.of_bot⟩
    · rw [hF]; exact ⟨hA, fun p _ => IsPGroup.of_bot⟩
