import OMAStatements.S_mo_285750_c2
import Mathlib.Data.Fintype.BigOperators

open Equiv Equiv.Perm Finset OMA.S_mo_285750_c2

namespace PairSigns

variable {I : Type} [DecidableEq I] [Fintype I]

private lemma separate (A : I → Bool) (x y : I) (h : x ≠ y)
    (ha : Indicates A (swap x y)) : A x ≠ A y := by
  intro e
  have fixed : ∀ i, A (swap x y i) = A i := by
    intro i
    by_cases ix : i = x
    · simpa [ix] using e.symm
    by_cases iy : i = y
    · simpa [iy] using e
    rw [swap_apply_of_ne_of_ne ix iy]
  unfold Indicates at ha
  rw [sign_swap h] at ha
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  apply hn
  simpa [fixed] using ha

private lemma boolSign (s : Perm Bool) :
    sign s = if s false = true then -1 else 1 := by
  have hn : s false ≠ s true := s.injective.ne (by decide)
  cases hf : s false <;> cases ht : s true <;> simp [hf, ht] at hn
  · have e : s = 1 := Equiv.ext (by intro b; cases b <;> simp [hf,ht])
    simp [e]
  · have e : s = swap false true := Equiv.ext (by intro b; cases b <;> simp [hf,ht])
    rw [e, sign_swap (by decide)]
    simp

private lemma canonical (π : Perm I) (k : I → Perm Bool) :
    Indicates Prod.snd ((prodCongrRight k).trans (prodCongrLeft (fun _ : Bool => π))) := by
  unfold Indicates
  rw [sign_trans, sign_prodCongrLeft, sign_prodCongrRight, Fintype.prod_bool,
    Int.units_mul_self, one_mul]
  simp_rw [boolSign]
  rw [← prod_filter, prod_const]
  congr 1
  refine card_bij (fun i _ => (i,false)) ?_ ?_ ?_
  · intro i hi
    simpa [prodCongrRight_apply,prodCongrLeft_apply] using hi
  · intro i _ j _ h
    exact congrArg Prod.fst h
  · rintro ⟨i,b⟩ h
    obtain ⟨hb,hk⟩ := (mem_filter.mp h).2
    change b = false at hb
    subst b
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

private lemma relabel (A : I × Bool → Bool) (h : ∀ i, A (i,false) ≠ A (i,true))
    (σ : Perm (I × Bool)) (π : Perm I) (hp : ∀ i b, (σ (i,b)).1 = π i) :
    Indicates A σ := by
  let color (i : I) : Perm Bool := Equiv.ofBijective (fun b => A (i,b))
    (Function.Injective.bijective_of_finite (by
      intro b c hbc
      cases b <;> cases c
      · rfl
      · exact (h i hbc).elim
      · exact (h i hbc.symm).elim
      · rfl))
  let act (i : I) : Perm Bool := Equiv.ofBijective (fun b => (σ (i,b)).2)
    (Function.Injective.bijective_of_finite (by
      intro b c hbc
      have d : σ (i,b) = σ (i,c) := Prod.ext ((hp i b).trans (hp i c).symm) hbc
      exact congrArg Prod.snd (σ.injective d)))
  let k (i : I) := (color i).symm.trans ((act i).trans (color (π i)))
  let E := prodCongrRight color
  let τ := (prodCongrRight k).trans (prodCongrLeft (fun _ : Bool => π))
  have map : ∀ z, E (σ z) = τ (E z) := by
    rintro ⟨i,b⟩
    change ((σ (i,b)).1, color (σ (i,b)).1 (act i b)) =
      (π i, color (π i) (act i ((color i).symm (color i b))))
    rw [hp, symm_apply_apply]
  unfold Indicates
  rw [sign_eq_sign_of_equiv σ τ E map]
  refine (canonical π k).trans ?_
  congr 1
  symm
  apply card_equiv E
  intro z
  rw [mem_filter, mem_filter, ← map]
  simp only [mem_univ, true_and]
  exact Iff.rfl

end PairSigns

open PairSigns

theorem OMA.solution : type_of% @OMA.S_mo_285750_c2.main := by
  constructor
  · intro I _ _ A
    constructor
    · intro h i
      refine separate A (i,false) (i,true) (by simp) (h _ ⟨1,?_⟩)
      intro j b
      by_cases hij : j = i
      · subst j
        cases b <;> simp
      · rw [swap_apply_of_ne_of_ne (by simp [hij]) (by simp [hij])]
        rfl
    · rintro h σ ⟨π,hp⟩
      exact relabel A h σ π hp
  · rintro X _ _ h ⟨A,hA⟩
    have hi : Function.Injective A := by
      intro x y e
      by_contra ne
      exact separate A x y ne (hA _) e
    have hc := Fintype.card_le_of_injective A hi
    rw [Fintype.card_bool] at hc
    omega
