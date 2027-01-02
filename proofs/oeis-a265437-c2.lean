import OMAStatements.S_oeis_a265437_c2
import Mathlib

namespace A265437C2Proof

open OMA.S_oeis_a265437_c2

lemma realize (M' : Multiset ℕ) (h : ∀ x ∈ M', 1 ≤ x ∧ x ≤ 9) :
    ds (Nat.ofDigits 10 M'.toList) = M'.sum ∧ dp (Nat.ofDigits 10 M'.toList) = M'.prod := by
  have hd : Nat.digits 10 (Nat.ofDigits 10 M'.toList) = M'.toList := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      have := h l (Multiset.mem_toList.mp hl)
      omega
    · intro hne
      have := h _ (Multiset.mem_toList.mp (List.getLast_mem hne))
      omega
  unfold ds dp
  rw [hd]
  exact ⟨Multiset.sum_toList M', Multiset.prod_toList M'⟩

theorem structure_of_max (n : ℕ) (M : Multiset ℕ) (hn : 2 ≤ n) (hMs : M.sum = n)
    (hlt : ∀ x ∈ M, x < 10)
    (hbound : ∀ M' : Multiset ℕ, (∀ x ∈ M', 1 ≤ x ∧ x ≤ 9) → M'.sum = n → M'.prod ≤ M.prod) :
    (∀ d ∈ M, d = 2 ∨ d = 3 ∨ d = 4) ∧ M.count 2 ≤ 2 ∧ M.count 4 ≤ 1 ∧
      (M.count 2 = 0 ∨ M.count 4 = 0) := by
  have hpos : 1 ≤ M.prod := by
    have := hbound (Multiset.replicate n 1)
      (by intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega) (by simp)
    simpa using this
  have h0 : ∀ x ∈ M, 1 ≤ x := by
    intro x hx
    by_contra h
    have hx0 : x = 0 := by omega
    subst hx0
    have := Multiset.prod_eq_zero hx
    omega
  have hrep : ∀ B R : Multiset ℕ, B ≤ M → R.sum = B.sum → B.prod < R.prod →
      (∀ x ∈ R, 1 ≤ x ∧ x ≤ 9) → False := by
    intro B R hB hRs hRp hR
    have hsplit : M - B + B = M := tsub_add_cancel_of_le hB
    have hrest : ∀ x ∈ M - B, 1 ≤ x ∧ x ≤ 9 := fun x hx => by
      have hx' := Multiset.mem_of_le (Multiset.sub_le_self M B) hx
      exact ⟨h0 x hx', by have := hlt x hx'; omega⟩
    have hrp : 0 < (M - B).prod := by
      rcases Nat.eq_zero_or_pos (M - B).prod with hz | hz
      · have h0m : (0 : ℕ) ∈ M - B := Multiset.prod_eq_zero_iff.mp hz
        have := (hrest 0 h0m).1
        omega
      · exact hz
    have key := hbound (M - B + R)
      (by
        intro x hx
        rcases Multiset.mem_add.mp hx with h | h
        · exact hrest x h
        · exact hR x h)
      (by rw [Multiset.sum_add, hRs, ← Multiset.sum_add, hsplit, hMs])
    rw [Multiset.prod_add] at key
    have e : M.prod = (M - B).prod * B.prod := by rw [← Multiset.prod_add, hsplit]
    rw [e] at key
    have := Nat.mul_lt_mul_of_pos_left hRp hrp
    exact absurd key (not_le.mpr this)
  have h5 : ∀ x ∈ M, x ≤ 4 := by
    intro x hx
    by_contra h
    have hx9 := hlt x hx
    have hB : ({x} : Multiset ℕ) ≤ M := Multiset.singleton_le.mpr hx
    interval_cases x
    · exact hrep {5} {2, 3} hB (by simp) (by simp) (by simp)
    · exact hrep {6} {3, 3} hB (by simp) (by simp) (by simp)
    · exact hrep {7} {3, 4} hB (by simp) (by simp) (by simp)
    · exact hrep {8} {2, 3, 3} hB (by simp) (by simp) (by simp)
    · exact hrep {9} {3, 3, 3} hB (by simp) (by simp) (by simp)
  have h1 : ∀ x ∈ M, x ≠ 1 := by
    intro x hx hx1
    subst hx1
    have hne : M.erase 1 ≠ 0 := by
      intro hz
      have := Multiset.sum_erase hx
      rw [hz] at this
      simp at this
      omega
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
    have heM := Multiset.mem_of_mem_erase he
    have he4 := h5 e heM
    have hB : ({1, e} : Multiset ℕ) ≤ M :=
      calc ({1, e} : Multiset ℕ) = 1 ::ₘ {e} := rfl
        _ ≤ 1 ::ₘ M.erase 1 := Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr he)
        _ = M := Multiset.cons_erase hx
    exact hrep {1, e} {e + 1} hB (by simp; omega) (by simp) (by simp; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    have := h0 d hd
    have := h5 d hd
    have := h1 d hd
    omega
  · by_contra h
    have hB : Multiset.replicate 3 2 ≤ M := Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hrep _ {3, 3} hB (by simp) (by simp) (by simp)
  · by_contra h
    have hB : Multiset.replicate 2 4 ≤ M := Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hrep _ {2, 3, 3} hB (by simp) (by simp) (by simp)
  · by_contra h
    push_neg at h
    have h2 : (2 : ℕ) ∈ M := Multiset.count_pos.mp (Nat.pos_of_ne_zero h.1)
    have h4 : (4 : ℕ) ∈ M := Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2)
    have h4' : (4 : ℕ) ∈ M.erase 2 := (Multiset.mem_erase_of_ne (by norm_num)).mpr h4
    have hB : ({2, 4} : Multiset ℕ) ≤ M :=
      calc ({2, 4} : Multiset ℕ) = 2 ::ₘ {4} := rfl
        _ ≤ 2 ::ₘ M.erase 2 := Multiset.cons_le_cons 2 (Multiset.singleton_le.mpr h4')
        _ = M := Multiset.cons_erase h2
    exact hrep _ {3, 3} hB (by simp) (by simp) (by simp)

end A265437C2Proof

open A265437C2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a265437_c2.main := by
  intro n m hn hmax
  obtain ⟨hs, hmx⟩ := hmax
  have hMs : (Nat.digits 10 m : Multiset ℕ).sum = n := by rw [Multiset.sum_coe]; exact hs
  have hlt : ∀ x ∈ (Nat.digits 10 m : Multiset ℕ), x < 10 :=
    fun x hx => Nat.digits_lt_base (by norm_num) (Multiset.mem_coe.mp hx)
  have hbound : ∀ M' : Multiset ℕ, (∀ x ∈ M', 1 ≤ x ∧ x ≤ 9) → M'.sum = n →
      M'.prod ≤ (Nat.digits 10 m : Multiset ℕ).prod := by
    intro M' h1 h2
    obtain ⟨e1, e2⟩ := realize M' h1
    rw [Multiset.prod_coe, ← e2]
    exact hmx _ (e1.trans h2)
  obtain ⟨hA, hB, hC, hD⟩ := structure_of_max n _ hn hMs hlt hbound
  simp only [Multiset.coe_count] at hB hC hD
  exact ⟨fun d hd => hA d (Multiset.mem_coe.mpr hd), hB, hC, hD⟩
