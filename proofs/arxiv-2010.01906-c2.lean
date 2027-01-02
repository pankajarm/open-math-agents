import OMAStatements.S_arxiv_2010_01906_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic

open OMA.S_arxiv_2010_01906_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906_c2.main := by
  intro K k q hq
  have ne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have van (x : Bar K) : localTerm q (D q x) = 0 := by
    funext d
    simp [localTerm,D]
  constructor
  · rintro f ⟨N,hN⟩
    refine ⟨⟨N,?_⟩,?_,?_⟩
    · intro d n h
      cases n with
      | zero =>
        have hf := hN d (by omega)
        apply Prod.ext <;> simp [liftFun,hf]
      | succ n => rfl
    · funext d n
      apply Prod.ext <;> simp [D,liftFun]
    · funext d
      simp [localTerm,liftFun,mul_div_cancel₀ _ ne]
  · rintro x ⟨N,hN⟩
    have bh : bounded (homotopy q x) := by
      refine ⟨N+1,?_⟩
      intro d n h
      cases n with
      | zero => rfl
      | succ n =>
        have hx := hN d n (by omega)
        apply Prod.ext <;> simp [homotopy,hx]
    have contract : D q (homotopy q x) + homotopy q (D q x) +
        liftFun q (localTerm q x) = x := by
      funext d n
      cases n <;> apply Prod.ext <;>
        simp [D,homotopy,liftFun,localTerm,mul_div_cancel₀ _ ne,mul_div_cancel_left₀ _ ne]
    refine ⟨⟨N,?_⟩,bh,⟨N,?_⟩,?_,van x,contract,?_⟩
    · intro d n h
      have hx := hN d (n+1) (by omega)
      apply Prod.ext <;> simp [D,hx]
    · intro d h
      have hx := hN d 0 (by omega)
      simp [localTerm,hx]
    · funext d n
      apply Prod.ext <;> simp [D]
    · intro hd
      constructor
      · intro ht
        have h0 : homotopy q (0 : Bar K) = 0 := by
          funext d n
          cases n <;> apply Prod.ext <;> simp [homotopy]
        have l0 : liftFun q (0 : ℤ → K) = 0 := by
          funext d n
          cases n <;> apply Prod.ext <;> simp [liftFun]
        rw [hd,ht,h0,l0,add_zero,add_zero] at contract
        exact ⟨homotopy q x,bh,contract⟩
      · rintro ⟨y,_,rfl⟩
        exact van y
