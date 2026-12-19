import OMAStatements.S_mo_500770
import Mathlib

namespace OMA.W3011.mo500770

open OMA.S_mo_500770

def Q0 : Arrows 2 := fun i j => if i.val = 0 ∧ j.val = 1 then 2 else 0

theorem Q0_into_zero (k : Fin 2) : Q0 k 0 = 0 := by
  fin_cases k <;> decide

theorem Q0_11 : Q0 1 1 = 0 := by decide

theorem Q0_01 : Q0 0 1 = 2 := by decide

theorem len_zero : ∀ {j : Fin 2} (p : @Quiver.Path (Fin 2) (toQuiver Q0) 0 j),
    j = 0 → @Quiver.Path.length (Fin 2) (toQuiver Q0) 0 j p = 0 := by
  let _ := toQuiver Q0
  intro j p
  induction p with
  | nil => intro _; rfl
  | cons q a ih =>
    intro hj
    subst hj
    exfalso
    have h1 : 0 < Q0 _ 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.isLt a)
    rw [Q0_into_zero] at h1
    exact Nat.lt_irrefl _ h1

theorem path00 (p : @Quiver.Path (Fin 2) (toQuiver Q0) 0 0) :
    p = @Quiver.Path.nil (Fin 2) (toQuiver Q0) 0 := by
  let _ := toQuiver Q0
  exact Quiver.Path.eq_nil_of_length_zero p (len_zero p rfl)

theorem path01_surj (p : @Quiver.Path (Fin 2) (toQuiver Q0) 0 1) :
    ∃ a : Fin (Q0 0 1), p = @Quiver.Path.cons (Fin 2) (toQuiver Q0) 0 0 1
      (@Quiver.Path.nil (Fin 2) (toQuiver Q0) 0) a := by
  let _ := toQuiver Q0
  have hne : p.length ≠ 0 := by
    intro h
    have := Quiver.Path.eq_of_length_zero p h
    exact absurd this (by decide)
  obtain ⟨c, p', e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp hne
  fin_cases c
  · refine ⟨e, ?_⟩
    rw [path00 p']
  · exfalso
    have h1 : 0 < Q0 _ 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.isLt e)
    have h2 : Q0 1 1 = 0 := Q0_11
    simp only [Fin.mk_one] at h1
    omega

theorem path01_inj (a b : Fin (Q0 0 1))
    (h : @Quiver.Path.cons (Fin 2) (toQuiver Q0) 0 0 1
      (@Quiver.Path.nil (Fin 2) (toQuiver Q0) 0) a =
      @Quiver.Path.cons (Fin 2) (toQuiver Q0) 0 0 1
      (@Quiver.Path.nil (Fin 2) (toQuiver Q0) 0) b) : a = b := by
  let _ := toQuiver Q0
  exact eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)

noncomputable def pathEquiv : Fin (Q0 0 1) ≃ @Quiver.Path (Fin 2) (toQuiver Q0) 0 1 :=
  Equiv.ofBijective (fun a => @Quiver.Path.cons (Fin 2) (toQuiver Q0) 0 0 1
      (@Quiver.Path.nil (Fin 2) (toQuiver Q0) 0) a)
    ⟨fun a b h => path01_inj a b h, fun p => by
      obtain ⟨a, ha⟩ := path01_surj p
      exact ⟨a, ha.symm⟩⟩

theorem dimP1 : dim (projective ℂ Q0 0) 1 = 2 := by
  let : Fintype (@Quiver.Path (Fin 2) (toQuiver Q0) 0 1) := Fintype.ofEquiv _ pathEquiv
  show Module.finrank ℂ (@Quiver.Path (Fin 2) (toQuiver Q0) 0 1 →₀ ℂ) = 2
  rw [Module.finrank_finsupp_self, Fintype.card_congr pathEquiv.symm, Fintype.card_fin, Q0_01]

theorem acyclic : Acyclic Q0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Q0]

theorem affine : IsAffineRoot Q0 (fun _ => 1) := by
  refine ⟨fun _ => Nat.one_pos, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · have h01 : Relation.EqvGen (fun i j : Fin 2 => 0 < Q0 i j + Q0 j i) 0 1 :=
      Relation.EqvGen.rel _ _ (by decide)
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.EqvGen.refl _
    · exact h01
    · exact Relation.EqvGen.symm _ _ h01
    · exact Relation.EqvGen.refl _

end OMA.W3011.mo500770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500770.main) := by
  intro h
  have h' := h ℂ 2 OMA.W3011.mo500770.Q0 (fun _ => 1) 0
    OMA.W3011.mo500770.acyclic OMA.W3011.mo500770.affine rfl
  obtain ⟨I, ⟨-, -, -, hdim⟩, -⟩ := h'
  have h1 := hdim 1
  simp only [OMA.W3011.mo500770.dimP1] at h1
  omega
