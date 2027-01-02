import OMAStatements.S_mo_77507_c2
import Mathlib

namespace OMA.S_mo_77507_c2




theorem tmul_inj {n : ℕ} : Function.Injective (tmul : FreeMod n → FreeMod n) := by
  rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩) h <;> simp_all [tmul]

def toGL {n : ℕ} (p : Equiv.Perm (Fin n)) : GLt n :=
  ⟨⟨permMod p, permMod p⁻¹, by rintro (_ | ⟨i, k⟩) <;> simp [permMod],
    by rintro (_ | ⟨i, k⟩) <;> simp [permMod]⟩, rfl, by rintro (_ | ⟨i, k⟩) <;> rfl⟩

theorem toGL_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x) :
    (toGL p : Equiv.Perm (FreeMod n)) x = permMod p x := rfl

theorem iter {n : ℕ} (g : GLt n) (i : Fin n) (k : ℕ) :
    (g : Equiv.Perm (FreeMod n)) (some (i, k)) = tmul^[k] (g.1 (some (i, 0))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← g.2.2]; rfl

/-- basis vectors go to basis vectors -/
theorem basis {n : ℕ} (g : GLt n) (i : Fin n) : ∃ j, g.1 (some (i, 0)) = some (j, 0) := by
  rcases h : g.1 (some (i, 0)) with _ | ⟨j, k⟩
  · rw [← g.2.1] at h
    simpa using g.1.injective h
  · rcases k with _ | k
    · exact ⟨j, rfl⟩
    · exfalso
      have h2 : g.1 (some (i, 0)) = tmul (some (j, k)) := h
      obtain ⟨y, hy⟩ := g.1.surjective (some (j, k))
      rw [← hy, ← g.2.2] at h2
      have := g.1.injective h2
      rcases y with _ | ⟨a, b⟩ <;> simp [tmul] at this

noncomputable def toPerm {n : ℕ} (g : GLt n) : Fin n → Fin n := fun i => (basis g i).choose

theorem toPerm_spec {n : ℕ} (g : GLt n) (i : Fin n) : g.1 (some (i, 0)) = some (toPerm g i, 0) :=
  (basis g i).choose_spec

theorem tmul_iter {n : ℕ} (i : Fin n) (k l : ℕ) : tmul^[k] (some (i, l)) = some (i, l + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem toGL_bij {n : ℕ} : Function.Bijective (toGL : Equiv.Perm (Fin n) → GLt n) := by
  constructor
  · intro p q h
    ext i
    have := congrArg (fun g : GLt n => g.1 (some (i, 0))) h
    simp only [toGL_apply, permMod, Option.some.injEq, Prod.mk.injEq] at this
    rw [this.1]
  · intro g
    have hinj : Function.Injective (toPerm g) := by
      intro i j h
      have : g.1 (some (i, 0)) = g.1 (some (j, 0)) := by rw [toPerm_spec, toPerm_spec, h]
      simpa using g.1.injective this
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_⟩
    ext1; ext1 x
    rw [toGL_apply]
    rcases x with _ | ⟨i, k⟩
    · exact g.2.1.symm
    · rw [iter, toPerm_spec, tmul_iter]; simp [permMod]

noncomputable def eGL (n : ℕ) : Equiv.Perm (Fin n) ≃* GLt n :=
  MulEquiv.ofBijective (MonoidHom.mk' toGL (by
    intro p q; ext1; ext1 x
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, toGL_apply, toGL_apply, toGL_apply]
    rcases x with _ | ⟨i, k⟩ <;> rfl)) toGL_bij

noncomputable def len (n : ℕ) : Braid n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro r (⟨i, j, h⟩ | ⟨i, j, h⟩) <;> simp)

theorem gen_pow {n : ℕ} (i : Fin (n - 1)) (m : ℕ) (hm : 0 < m) : gen i ^ m ≠ 1 := by
  intro h
  have := congrArg (len n) h
  rw [map_pow, map_one] at this
  have h2 : len n (gen i) = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
  rw [h2, ← ofAdd_nsmul, ← ofAdd_zero] at this
  have := Multiplicative.ofAdd.injective this
  simp at this; omega

def sw {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩

noncomputable def toS (n : ℕ) : Braid n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := sw) (by
    rintro r (⟨i, j, h⟩ | ⟨i, j, h⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      apply (Equiv.Perm.Disjoint.commute _).eq
      rw [Equiv.Perm.disjoint_iff_disjoint_support, sw, sw, Equiv.Perm.support_swap, Equiv.Perm.support_swap]
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
      have e : (⟨j, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ := by ext; exact h.symm
      have hab : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
      have hbc : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨j + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hac : (⟨i, by omega⟩ : Fin n) ≠ ⟨j + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp only [sw]
      have h1 := Equiv.swap_mul_swap_mul_swap hab hac
      have h2 := Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm
      rw [Equiv.swap_comm (⟨i + 1, _⟩ : Fin n) ⟨i, _⟩, Equiv.swap_comm (⟨j + 1, _⟩ : Fin n) ⟨i + 1, _⟩] at h2
      rw [e, h1, h2, Equiv.swap_comm])

theorem toS_surj (n : ℕ) : Function.Surjective (toS n) := by
  rcases n with _ | n
  · intro p; exact ⟨1, Subsingleton.elim _ _⟩
  · rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro p _
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    refine Submonoid.closure_le (S := (toS (n+1)).range.toSubmonoid).2 ?_ hp
    rintro _ ⟨i, rfl⟩
    exact ⟨gen i, PresentedGroup.toGroup.of _⟩

theorem sol : type_of% @OMA.S_mo_77507_c2.main := by
  intro n
  refine ⟨⟨eGL n, fun p x => rfl⟩, ⟨(eGL n).toMonoidHom.comp (toS n),
    (eGL n).surjective.comp (toS_surj n), fun i x => ?_⟩, fun i m hm => gen_pow i m hm, ?_, ?_⟩
  · have : toS n (gen i) = sw i := PresentedGroup.toGroup.of _
    change (toGL (toS n (gen i))).1 x = _
    rw [this]; rfl
  · rintro ⟨e⟩
    by_contra hn
    have : Finite (GLt n) := Finite.of_equiv _ (eGL n).toEquiv
    have : Finite (Braid n) := Finite.of_equiv _ e.symm.toEquiv
    obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (gen (n := n) ⟨0, by omega⟩))
    exact gen_pow _ m hm h
  · intro hn
    have : IsEmpty (Fin (n - 1)) := by
      have : n - 1 = 0 := by omega
      rw [this]; infer_instance
    have : Subsingleton (Fin n) := by
      rw [Fin.subsingleton_iff_le_one]; exact hn
    have h1 : Subsingleton (GLt n) := (eGL n).symm.toEquiv.subsingleton
    have h2 : Subsingleton (Braid n) := by
      refine (PresentedGroup.mk_surjective _).subsingleton
    exact ⟨{ toFun := 1, invFun := 1, left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
end OMA.S_mo_77507_c2

theorem OMA.solution : type_of% @OMA.S_mo_77507_c2.main := OMA.S_mo_77507_c2.sol
