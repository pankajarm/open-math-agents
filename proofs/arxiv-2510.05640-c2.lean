import OMAStatements.S_arxiv_2510_05640_c2
import Mathlib.Init

open OMA.S_arxiv_2510_05640_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640_c2.main := by
  intro r mono onto
  have other : ∀ x y : Fin 3, x ≠ y → ∃ k : Fin 3, k ≠ x ∧ k ≠ y := by decide
  have alt : ∀ x : Fin 3, ∃ y : Fin 3, y ≠ x := by decide
  have bot (b : Bool) : ∃ i, r (0,i) = (false,b) := by
    obtain ⟨⟨k,i⟩,hi⟩ := onto (false,b)
    by_cases h : k = 0
    · exact ⟨i,by rwa [← h]⟩
    obtain ⟨j,hj⟩ := alt i
    have t := mono (0,j) (k,i) (by
      change 0 + 2 ≤ k.val ∨ (0 + 1 = k.val ∧ j ≠ i)
      omega)
    rw [hi] at t
    exact ⟨j,t.resolve_right (by simp)⟩
  have top (b : Bool) : ∃ i, r (2,i) = (true,b) := by
    obtain ⟨⟨k,i⟩,hi⟩ := onto (true,b)
    by_cases h : k = 2
    · exact ⟨i,by rwa [← h]⟩
    obtain ⟨j,hj⟩ := alt i
    have t := mono (k,i) (2,j) (by
      change k.val + 2 ≤ 2 ∨ (k.val + 1 = 2 ∧ i ≠ j)
      omega)
    rw [hi] at t
    exact ⟨j,(t.resolve_right (by simp)).symm⟩
  have twice : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  have pair : ∃ i j : Fin 3, i ≠ j ∧ (r (1,i)).1 = (r (1,j)).1 := by
    rcases twice (r (1,0)).1 (r (1,1)).1 (r (1,2)).1 with h|h|h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩
  obtain ⟨i,j,ne,eq⟩ := pair
  obtain ⟨k,ki,kj⟩ := other i j ne
  cases h : (r (1,i)).1 with
  | false =>
    have u (a c : Fin 3) (n : a ≠ c) (l : (r (1,c)).1 = false) :
        r (0,a) = r (1,c) :=
      (mono (0,a) (1,c) (.inr ⟨rfl,n⟩)).resolve_right (by simp [l])
    have same := (u k i ki h).symm.trans (u k j kj (eq.symm.trans h))
    have all (a) : r (0,a) = r (1,i) := by
      by_cases n : a ≠ i
      · exact u a i n h
      · exact (u a j (by omega) (eq.symm.trans h)).trans same.symm
    obtain ⟨a,ha⟩ := bot false
    obtain ⟨b,hb⟩ := bot true
    have bad := (all a).trans (all b).symm
    simp [ha,hb] at bad
  | true =>
    have u (a c : Fin 3) (n : a ≠ c) (l : (r (1,c)).1 = true) :
        r (2,a) = r (1,c) :=
      ((mono (1,c) (2,a) (.inr ⟨rfl,n.symm⟩)).resolve_right (by simp [l])).symm
    have same := (u k i ki h).symm.trans (u k j kj (eq.symm.trans h))
    have all (a) : r (2,a) = r (1,i) := by
      by_cases n : a ≠ i
      · exact u a i n h
      · exact (u a j (by omega) (eq.symm.trans h)).trans same.symm
    obtain ⟨a,ha⟩ := top false
    obtain ⟨b,hb⟩ := top true
    have bad := (all a).trans (all b).symm
    simp [ha,hb] at bad
