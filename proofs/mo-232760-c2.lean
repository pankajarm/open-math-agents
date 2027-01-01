import OMAStatements.S_mo_232760_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_232760_c2

private theorem named {A B : Type} [Fintype A] [Fintype B] (R : A → B → Prop) :
    table R := by
  classical
  refine ⟨Finset.univ.filter (fun p : A × B => R p.1 p.2),?_⟩
  intro a b
  constructor
  · intro h
    exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl,rfl⟩
  · rintro ⟨p,hp,rfl,rfl⟩
    exact (Finset.mem_filter.mp hp).2

theorem OMA.solution : type_of% @OMA.S_mo_232760_c2.main := by
  classical
  intro n hn ho
  constructor
  · intro m E hE
    let S : Setoid (Tuples n m) := ⟨E,hE⟩
    let f := fun a => (Quotient.mk S a).out
    refine ⟨f,named _,?_⟩
    intro a b
    constructor
    · intro h
      have hq : Quotient.mk S a = Quotient.mk S b := Quotient.sound h
      exact congrArg Quotient.out hq
    · intro h
      have hq := congrArg (Quotient.mk S) h
      dsimp only [f] at hq
      rw [Quotient.out_eq,Quotient.out_eq] at hq
      exact Quotient.exact hq
  · intro u
    obtain ⟨v,hv⟩ : ∃ v : Fin n, v ≠ u := by
      by_cases h : u.val = 0
      · exact ⟨⟨1,by omega⟩,fun he => by have := congrArg Fin.val he; simp [h] at this⟩
      · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he.symm)⟩
    have onto : ∀ S : Set (Fin n), ∃ y : Tuples n n, ∀ x, family u x y ↔ x ∈ S := by
      intro S
      refine ⟨fun x => if x ∈ S then u else v,?_⟩
      intro x
      by_cases h : x ∈ S <;> simp [family,h,hv]
    refine ⟨named _,onto,?_⟩
    rintro ⟨m,θ,hθ⟩
    let c : Tuples n m → Set (Fin n) := fun z => {x | θ x z}
    have codes (S : Set (Fin n)) : ∃! z, c z = S := by
      obtain ⟨y,hy⟩ := onto S
      obtain ⟨z,hz,uniq⟩ := hθ y
      refine ⟨z,Set.ext fun x => (hz x).symm.trans (hy x),?_⟩
      intro z' eq
      apply uniq
      intro x
      rw [hy,← eq]
      rfl
    have bij : Function.Bijective c :=
      ⟨fun a b h => (codes (c b)).unique h rfl, fun S => (codes S).exists⟩
    have card := Fintype.card_of_bijective bij
    simp only [Tuples,Fintype.card_fun,Fintype.card_set,Fintype.card_fin] at card
    have odd (k : ℕ) : n^k % 2 = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,Nat.mul_mod,ih,ho]
    have ne := odd m
    rw [card, show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
      Nat.mul_mod] at ne
    simp at ne
