import OMAStatements.S_oeis_a018890_c2
import Mathlib.Init

open OMA.S_oeis_a018890_c2

private def extendBits (b : Nat) : Nat → Nat
  | 0 => b
  | m+1 => extendBits b m ||| (b <<< ((m+1)^3))

private def reached : Nat → Nat
  | 0 => 1
  | k+1 => extendBits (reached k) 20

private theorem stepSpec (b m n : Nat) :
    (extendBits b m).testBit n = true ↔ b.testBit n = true ∨
      ∃ x : Nat, 0 < x ∧ x ≤ m ∧ x^3 ≤ n ∧ b.testBit (n-x^3) = true := by
  induction m with
  | zero =>
    rw [extendBits]
    constructor
    · exact Or.inl
    · rintro (h|⟨x,hx,hu,_⟩)
      · exact h
      · omega
  | succ m ih =>
    rw [extendBits,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ((h|⟨x,hx,hu,hs⟩)|⟨hl,hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,hx,by omega,hs⟩
      · exact Or.inr ⟨m+1,by omega,by omega,hl,hb⟩
    · rintro (h|⟨x,hx,hu,hl,hb⟩)
      · exact Or.inl (Or.inl h)
      by_cases ht : x = m+1
      · subst x
        exact Or.inr ⟨hl,hb⟩
      · exact Or.inl (Or.inr ⟨x,hx,by omega,hl,hb⟩)

private theorem sound (k n : Nat) (h : (reached k).testBit n = true) :
    ∃ L : List Nat, L.length ≤ k ∧ (∀ x ∈ L, 0 < x ∧ x ≤ 20) ∧ cubes L = n := by
  induction k generalizing n with
  | zero =>
    have hn := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst n
    exact ⟨[],by simp [cubes]⟩
  | succ k ih =>
    rw [reached,stepSpec] at h
    rcases h with h|⟨x,hx,hu,hl,hb⟩
    · obtain ⟨L,hL,hw⟩ := ih n h
      exact ⟨L,by omega,hw⟩
    · obtain ⟨L,hL,hw,he⟩ := ih _ hb
      refine ⟨x::L,by simp [hL],?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨hx,hu⟩
        · exact hw y hy
      · rw [cubes,he,Nat.add_sub_of_le hl]

private theorem completeSmall (k : Nat) (L : List Nat) (hl : L.length ≤ k)
    (hp : ∀ x ∈ L, 0 < x) (hu : cubes L ≤ 8042) :
    (reached k).testBit (cubes L) = true := by
  induction k generalizing L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    rfl
  | succ k ih =>
    rw [reached,stepSpec]
    cases L with
    | nil => exact Or.inl (ih [] (by simp) hp hu)
    | cons x L =>
      rw [cubes] at hu ⊢
      rw [List.length_cons] at hl
      have hx : x ≤ 20 := by
        by_cases h : 21 ≤ x
        · have := Nat.pow_le_pow_left h 3
          omega
        · omega
      refine Or.inr ⟨x,hp x (by simp),hx,by omega,?_⟩
      rw [Nat.add_sub_cancel_left]
      exact ih L (by omega) (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by omega)

private theorem bits :
    (reached 6).testBit 8042 = false ∧
      ((reached 6 >>> 8043) &&& (2^7972-1)) = 2^7972-1 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a018890_c2.main := by
  refine ⟨⟨[1,1,6,10,10,12,16],by decide,by simp,rfl⟩,?_,?_⟩
  · rintro ⟨L,hL,hp,he⟩
    have h := completeSmall 6 L hL hp (by omega)
    rw [he,bits.1] at h
    contradiction
  · intro n hl hu
    apply sound
    have h := congrArg (fun b : Nat => b.testBit (n-8043)) bits.2
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le (by omega : 8043 ≤ n), decide_eq_true (by omega : n-8043 < 7972)] at h
    simpa using h
