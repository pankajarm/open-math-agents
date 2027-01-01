import OMAStatements.S_mo_495152_c2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Complex.Basic

open OMA.S_mo_495152_c2

open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_495152_c2.main := by
  classical
  let a : Index := ∅
  let b : Index := Set.univ
  have hab : a ≠ b := by
    intro h
    have ht : (⟨1, fun _ _ => 0⟩ : Σ n : ℕ, Fin n → Fin n → ℂ) ∈ b := Set.mem_univ _
    rw [← h] at ht
    exact ht
  let s : Index → G := fun x => swap none (some x)
  refine ⟨s a * (s b)⁻¹, ?_, ?_⟩
  · intro he
    have eq := mul_inv_eq_one.mp he
    have ht := congrArg (fun f : G => f none) eq
    exact hab (by simpa [s] using ht)
  intro n M _ enc hin ρ
  have collision : ∃ x y, ρ (s x) = ρ (s y) ∧ x ≠ y := by
    by_contra! h
    apply Function.cantor_injective (fun x : Index => ⟨n, enc (ρ (s x))⟩)
    intro x y e
    apply h x y
    apply hin
    simpa using e
  obtain ⟨x,y,hxy,ne⟩ := collision
  have move (p : G) (hp : p none = none) (i j : Option Index)
      (h : ρ (swap none i) = ρ (swap none j)) :
      ρ (swap none (p i)) = ρ (swap none (p j)) := by
    have hm (u : Option Index) : swap none (p u) = p * swap none u * p⁻¹ := by
      simpa only [hp] using swap_apply_apply p none u
    rw [hm, hm, map_mul, map_mul, map_mul, map_mul, h]
  let p : G := swap (some x) (some a)
  have hp : p none = none := swap_apply_of_ne_of_ne (by simp) (by simp)
  have px : p (some x) = some a := swap_apply_left _ _
  have ha : some a ≠ p (some y) := by
    rw [← px]
    exact fun h => ne (Option.some.inj (p.injective h))
  have h₁ := move p hp _ _ hxy
  rw [px] at h₁
  let q : G := swap (p (some y)) (some b)
  have hq : q none = none := by
    apply swap_apply_of_ne_of_ne
    · exact fun h => (by simpa using p.injective (hp.trans h) : False)
    · simp
  have qa : q (some a) = some a := swap_apply_of_ne_of_ne ha (by simpa)
  have qb : q (p (some y)) = some b := swap_apply_left _ _
  have h₂ := move q hq _ _ h₁
  rw [qa,qb] at h₂
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact h₂
