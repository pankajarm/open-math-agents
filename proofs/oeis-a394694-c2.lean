import OMAStatements.S_oeis_a394694_c2
import Mathlib

/-! Proof of oeis-a394694-c2. Part (i) is the proof on upstream main by @leoderuelle (PR #417720),
copied with renamed namespaces. Part (ii) reuses its correspondence between the positions counted
by a(m+1) and the factor pairs (u, v) of m with v ≤ u + 1, writes A033831(m) as the number of
factor pairs with v + 2 ≤ u, swaps the two coordinates, and counts the complement. -/

namespace A394694C2

open Finset OMA.S_oeis_a394694_c2

theorem part_one : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = ((Nat.divisors (n - 1)).card : ℚ) / 2 + e n := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  have hent : a (m + 1) = (m.divisorsAntidiagonal.filter fun p => p.2 ≤ p.1 + 1).card := by
    refine card_nbij' (fun p => (p.1 - 1, p.2)) (fun p => (p.1 + 1, p.2)) ?_ ?_ ?_ fun ⟨_, _⟩ _ => by simp
    · rintro ⟨i, j⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc] at h
      rcases h with ⟨⟨⟨hi, _⟩, ⟨hj, _⟩⟩, hji, ht⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp [T] at ht
      simpa [Nat.mem_divisorsAntidiagonal, hm.ne', Nat.mul_succ] using (⟨by omega, hji⟩ : i * j + i = m ∧ j + 1 ≤ i + 1)
    · rintro ⟨u, v⟩ h
      rcases mem_filter.1 h with ⟨hp, hvu⟩
      have he : u * v = m := (Nat.mem_divisorsAntidiagonal.1 hp).1
      have hu := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp))
      have hv := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp))
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨Nat.succ_pos u, Nat.succ_le_succ hu⟩,
        mem_Icc.2 ⟨Nat.succ_pos v, hv.trans (Nat.le_succ m)⟩⟩, hvu, ?_⟩
      simp only [T, Nat.add_sub_cancel, Nat.succ_sub_one]; rw [Nat.mul_succ] at he; omega
    · rintro ⟨i, j⟩ h
      have hi := (mem_Icc.1 (mem_product.1 (mem_filter.1 h).1).1).1
      exact Prod.ext (by dsimp; omega) rfl
  have hsp : ∀ s : Finset (ℕ × ℕ),
      (s.filter fun p => p.2 ≤ p.1 + 1).card =
        (s.filter fun p => p.2 < p.1).card + (s.filter fun p => p.2 = p.1).card + (s.filter fun p => p.2 = p.1 + 1).card ∧
      s.card = (s.filter fun p => p.2 < p.1).card + (s.filter fun p => p.2 = p.1).card + (s.filter fun p => p.1 < p.2).card := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      simp only [filter_insert, card_insert_of_notMem hp]
      split_ifs <;> simp_all [card_insert_of_notMem, notMem_mono (filter_subset _ _)] <;> omega
  have huf : ∀ d, (m.divisorsAntidiagonal.filter fun p => p.2 = p.1 + d).card = if ∃ k, m = k * (k + d) then 1 else 0 := fun d => by
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hset : (m.divisorsAntidiagonal.filter fun p => p.2 = p.1 + d) = {(k, k + d)} := by
        ext ⟨u, v⟩
        simp only [mem_filter, Nat.mem_divisorsAntidiagonal, hm.ne', and_true, mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hu, hvu⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⟨by rw [h1, h2, ← hk], hm.ne'⟩, by rw [h1, h2]⟩⟩
        subst hvu
        have := (strictMono_nat_of_lt_succ (f := fun j : ℕ => j * (j + d)) fun j => by nlinarith).injective (hu.1.trans hk)
        simp [this]
      simp [hset]
    · exact card_eq_zero.2 <| eq_empty_iff_forall_notMem.2 fun ⟨u, v⟩ hp => by
        obtain ⟨hu, hv⟩ := mem_filter.1 hp
        exact h ⟨u, by simpa [← hv] using (Nat.mem_divisorsAntidiagonal.1 hu).1.symm⟩
  obtain ⟨hc, ht⟩ := hsp m.divisorsAntidiagonal
  have hs : (m.divisorsAntidiagonal.filter fun p => p.2 < p.1).card =
      (m.divisorsAntidiagonal.filter fun p => p.1 < p.2).card :=
    card_nbij' Prod.swap Prod.swap (fun _ hp => by simpa [mul_comm] using hp)
      (fun _ hp => by simpa [mul_comm] using hp) (fun _ _ => rfl) (fun _ _ => rfl)
  have he := huf 0; simp only [Nat.add_zero] at he; have hp := huf 1
  rw [show m.divisorsAntidiagonal.card = m.divisors.card by rw [← Nat.map_div_right_divisors, card_map], ← hs, he] at ht
  rw [hent, hc, he, hp]; unfold e; simp only [Nat.succ_sub_one]
  have hh := congrArg (Nat.cast : ℕ → ℚ) ht; push_cast at hh
  by_cases hsq : ∃ k, m = k * k
  · have hnp : ¬ ∃ k, m = k * (k + 1) := by
      obtain ⟨j, hj⟩ := hsq; rintro ⟨k, hk⟩
      exact Nat.not_exists_sq (m := k) (by nlinarith) (by nlinarith) ⟨j, hj.symm⟩
    rw [if_pos (show IsSquare m from hsq)]
    simp only [if_pos hsq, if_neg hnp, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hh ⊢; linarith
  · rw [if_neg (show ¬IsSquare m from hsq)]; unfold IsPronic
    by_cases hpr : ∃ k, m = k * (k + 1)
    all_goals simp [hsq, hpr] at hh ⊢
    all_goals linarith

/-- The positions counted by `a (m + 1)` are the factor pairs `(u, v)` of `m` with `v ≤ u + 1`
(the first step of the proof of part (i)). -/
theorem a_eq_pairs (m : ℕ) (hm : 0 < m) :
    a (m + 1) = (m.divisorsAntidiagonal.filter fun p => p.2 ≤ p.1 + 1).card := by
  classical
  refine card_nbij' (fun p => (p.1 - 1, p.2)) (fun p => (p.1 + 1, p.2)) ?_ ?_ ?_ fun ⟨_, _⟩ _ => by simp
  · rintro ⟨i, j⟩ h
    simp only [mem_coe, mem_filter, mem_product, mem_Icc] at h
    rcases h with ⟨⟨⟨hi, _⟩, ⟨hj, _⟩⟩, hji, ht⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [T] at ht
    simpa [Nat.mem_divisorsAntidiagonal, hm.ne', Nat.mul_succ] using (⟨by omega, hji⟩ : i * j + i = m ∧ j + 1 ≤ i + 1)
  · rintro ⟨u, v⟩ h
    rcases mem_filter.1 h with ⟨hp, hvu⟩
    have he : u * v = m := (Nat.mem_divisorsAntidiagonal.1 hp).1
    have hu := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp))
    have hv := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp))
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨Nat.succ_pos u, Nat.succ_le_succ hu⟩,
      mem_Icc.2 ⟨Nat.succ_pos v, hv.trans (Nat.le_succ m)⟩⟩, hvu, ?_⟩
    simp only [T, Nat.add_sub_cancel, Nat.succ_sub_one]; rw [Nat.mul_succ] at he; omega
  · rintro ⟨i, j⟩ h
    have hi := (mem_Icc.1 (mem_product.1 (mem_filter.1 h).1).1).1
    exact Prod.ext (by dsimp; omega) rfl

/-- `A033831 m` counts the factor pairs `(u, v)` of `m` with `v + 2 ≤ u`. -/
theorem A033831_eq_pairs (m : ℕ) (hm : 0 < m) :
    A033831 m = (m.divisorsAntidiagonal.filter fun p => p.2 + 2 ≤ p.1).card := by
  classical
  unfold A033831
  refine card_nbij' (fun d => (d, m / d)) (fun p => p.1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdm, -⟩, h3, hle⟩ := hd
    simp only [mem_coe, mem_filter, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.mul_div_cancel' hdm, hm.ne'⟩, by omega⟩
  · rintro ⟨u, v⟩ hp
    simp only [mem_coe, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨huv, -⟩, hle⟩ := hp
    have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at huv; omega)
    have hdiv : m / u = v := by
      rw [← huv, Nat.mul_div_cancel_left _ (by omega : 0 < u)]
    simp only [mem_coe, mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨v, huv.symm⟩, hm.ne'⟩, by omega, by omega⟩
  · intro d _; rfl
  · rintro ⟨u, v⟩ hp
    simp only [mem_coe, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨huv, -⟩, hle⟩ := hp
    have hdiv : m / u = v := by
      rw [← huv, Nat.mul_div_cancel_left _ (by omega : 0 < u)]
    simp [hdiv]

theorem part_two : ∀ n : ℕ, 2 ≤ n →
    a n + A033831 (n - 1) = (Nat.divisors (n - 1)).card := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  simp only [Nat.succ_sub_one]
  rw [a_eq_pairs m hm, A033831_eq_pairs m hm]
  have hswap : (m.divisorsAntidiagonal.filter fun p => p.2 + 2 ≤ p.1).card =
      (m.divisorsAntidiagonal.filter fun p => ¬ (p.2 ≤ p.1 + 1)).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨u, v⟩ hp
      simp only [mem_coe, mem_filter, Nat.mem_divisorsAntidiagonal, Prod.swap_prod_mk] at hp ⊢
      exact ⟨⟨by rw [mul_comm]; exact hp.1.1, hp.1.2⟩, by omega⟩
    · rintro ⟨u, v⟩ hp
      simp only [mem_coe, mem_filter, Nat.mem_divisorsAntidiagonal, Prod.swap_prod_mk] at hp ⊢
      exact ⟨⟨by rw [mul_comm]; exact hp.1.1, hp.1.2⟩, by omega⟩
  rw [hswap, card_filter_add_card_filter_not, ← Nat.map_div_right_divisors, card_map]

end A394694C2

theorem OMA.solution : type_of% @OMA.S_oeis_a394694_c2.main :=
  ⟨A394694C2.part_one, A394694C2.part_two⟩
