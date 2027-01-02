import OMAStatements.S_arxiv_2111_01770_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

open OMA.S_arxiv_2111_01770_c2

private theorem halfRow (n k : ℕ) :
    (2*n+1).choose (2*k) % 2 = n.choose k % 2 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2*n.succ+1 = 2*n+1+1+1 by omega,
        show 2*k.succ = 2*k+1+1 by omega,
        Nat.choose_succ_succ' (2*n+1+1),
        Nat.choose_succ_succ' (2*n+1) (2*k),
        Nat.choose_succ_succ' (2*n+1) (2*k+1), Nat.choose_succ_succ' n k]
      have h := ih (k+1)
      rw [show 2*(k+1) = 2*k+1+1 by omega] at h
      have h' := ih k
      omega

private theorem hit (d : ℕ) (hd : d % 2 = 1) :
    (∃ k : ℕ, d+1 = 2^k) ∨ (∃ u i : ℕ, u % 2 = 1 ∧
      0 < i ∧ i % 2 = 0 ∧ u+i = d ∧ u.choose i % 2 = 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let n := d/2
    have he : d = 2*n+1 := by dsimp [n]; omega
    by_cases hn : n % 2 = 1
    · rcases ih n (by omega) hn with ⟨k,hk⟩ | ⟨u,i,_,hi,_,hu,hc⟩
      · left
        refine ⟨k+1, ?_⟩
        rw [pow_succ, ← hk]
        omega
      · right
        exact ⟨2*u+1, 2*i, by omega, by omega, by omega, by omega,
          (halfRow u i).trans hc⟩
    by_cases hz : n = 0
    · exact .inl ⟨1, by show d+1 = 2; omega⟩
    refine .inr ⟨2*(n-1)+1, 2, by omega, by omega, by omega, by omega, ?_⟩
    have h := halfRow (n-1) 1
    rw [Nat.choose_one_right] at h
    exact h.trans (by omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770_c2.main := by
  intro N inst J g sq hg hs d hd x
  have dich : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases dich (J d x) with h | h
  · exact ⟨x, h, .inl rfl⟩
  rcases hit d hd with hm | ⟨u,i,hu,hi,hp,he,hc⟩
  · exact ⟨x - g d, by rw [map_sub, h, hg d hd, sub_self],
      .inr (.inl ⟨hm, sub_sub_cancel x _⟩)⟩
  subst d
  refine ⟨x - sq u i (g u), ?_, .inr (.inr ⟨u,i,hu,hi,rfl,?_⟩)⟩
  · rw [map_sub, h, hs u i hu hp, hc, Nat.cast_one, sub_self]
  · exact heq_of_eq (sub_sub_cancel x _)
