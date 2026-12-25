import OMAStatements.S_mo_301338
import Mathlib

namespace OMA_H_O
open OMA.S_mo_301338

theorem step {n : ℕ} (i i' : Fin (n + 2)) (hi : i' ≠ i) (D : Set ({j : Fin (n + 2) // j ≠ i} → List Bool))
    (hD : IsDense D) (b : Bool) (st : ℕ × (Fin (n + 2) → ℕ → Bool)) :
    ∃ (M : ℕ) (x' : Fin (n + 2) → ℕ → Bool), st.1 ≤ M ∧ (∀ j k, k < st.1 → x' j k = st.2 j k) ∧
      (∀ k, st.1 ≤ k → k < M → x' i k = false) ∧ x' i M = true ∧ x' i' M = b ∧
      ∃ t ∈ D, ∀ j, ∀ k, k < (t j).length → k < M ∧ (t j).getD k false = x' j.1 k := by
  obtain ⟨L, x⟩ := st
  obtain ⟨t, ht, hp⟩ := hD (fun j => List.ofFn (fun k : Fin L => x j.1 k))
  have hM : ∀ j, (t j).length ≤ ∑ j, (t j).length := fun j =>
    Finset.single_le_sum (f := fun j => (t j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  generalize (∑ j, (t j).length) = N at hM
  refine ⟨L + N, fun j k => if k < L then x j k else if h : j = i then decide (k = L + N) else
    if k = L + N then b else (t ⟨j, h⟩).getD k false, by simp, ?_, ?_, ?_, ?_, t, ht, ?_⟩
  · intro j k hk
    simp only at hk
    simp [hk]
  · intro k h1 h2
    simp only at h1
    have h3 : ¬ k < L := by omega
    have h4 : k ≠ L + N := by omega
    simp [h3, h4]
  · simp
  · simp [hi]
  · intro j k hk
    have h1 := hM j
    have h2 : k < L + N := by omega
    refine ⟨h2, ?_⟩
    by_cases hL : k < L
    · obtain ⟨r, hr⟩ := hp j
      rw [← hr]
      simp [hL, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    · have h4 : k ≠ L + N := by omega
      simp [hL, h4, j.2]

theorem ne_succ (n p : ℕ) : Fin.ofNat (n + 2) (p + 1) ≠ Fin.ofNat (n + 2) p := by
  intro h
  have h1 : (p + 1) % (n + 2) = p % (n + 2) := congrArg Fin.val h
  have h2 : (p + 1) ≡ p + 0 [MOD (n + 2)] := h1
  have h3 := Nat.ModEq.add_left_cancel' p h2
  have h4 : 1 % (n + 2) = 0 % (n + 2) := h3
  rw [Nat.mod_eq_of_lt (by omega)] at h4
  simp at h4

end OMA_H_O

open OMA.S_mo_301338 in
theorem OMA.solution : type_of% @OMA.S_mo_301338.main := by
  intro n D hD z
  choose M X h1 h2 h3 h4 h5 h6 using fun p => OMA_H_O.step (Fin.ofNat (n + 2) p) (Fin.ofNat (n + 2) (p + 1))
    (OMA_H_O.ne_succ n p) (D (p / (n + 2)) (Fin.ofNat (n + 2) p)) (hD _ _) (z p)
  let S : ℕ → ℕ × (Fin (n + 2) → ℕ → Bool) := fun p =>
    Nat.rec (0, fun _ _ => false) (fun p st => (M p st + 1, X p st)) p
  have S1 : ∀ p, (S (p + 1)).1 = M p (S p) + 1 := fun p => rfl
  have S2 : ∀ p, (S (p + 1)).2 = X p (S p) := fun p => rfl
  have S0 : (S 0).1 = 0 := rfl
  clear_value S
  have hle : ∀ p, (S p).1 < (S (p + 1)).1 := fun p => by
    rw [S1]; exact Nat.lt_succ_of_le (h1 p (S p))
  have hmono : StrictMono (fun p => (S p).1) := strictMono_nat_of_lt_succ hle
  have hag : ∀ p d j k, k < (S p).1 → (S (p + d)).2 j k = (S p).2 j k := by
    intro p d j k hk
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih, ← Nat.add_assoc, S2]
      exact h2 _ _ j k (lt_of_lt_of_le hk (hmono.monotone (Nat.le_add_right p d)))
  let y : Fin (n + 2) → ℕ → Bool := fun j k => (S (k + 1)).2 j k
  have hy : ∀ p j k, k < (S p).1 → y j k = (S p).2 j k := by
    intro p j k hk
    have hk' : k < (S (k + 1)).1 := lt_of_lt_of_le (Nat.lt_succ_self k) (hmono.id_le (k + 1))
    change (S (k + 1)).2 j k = _
    rw [← hag p (k + 1) j k hk, ← hag (k + 1) p j k hk', Nat.add_comm p (k + 1)]
  clear_value y
  have hy' : ∀ p j k, k ≤ M p (S p) → y j k = X p (S p) j k := by
    intro p j k hk
    rw [hy (p + 1) j k (by rw [S1]; omega), S2]
  have hn : ∀ p, nextOne (y (Fin.ofNat (n + 2) p)) (S p).1 = M p (S p) := by
    intro p
    apply IsLeast.csInf_eq
    refine ⟨⟨h1 p _, by rw [hy' p _ _ le_rfl]; exact h4 p _⟩, ?_⟩
    rintro k ⟨hk1, hk2⟩
    by_contra hc
    push_neg at hc
    rw [hy' p _ _ hc.le, h3 p _ k hk1 hc] at hk2
    exact Bool.noConfusion hk2
  have hs : ∀ p, start y p = (S p).1 := by
    intro p
    induction p with
    | zero => rw [S0]; rfl
    | succ p ih => rw [start, ih, hn, S1]
  refine ⟨y, ?_, ?_⟩
  · intro e i
    have key : ∀ p, Meets (fun j : {j : Fin (n + 2) // j ≠ Fin.ofNat (n + 2) p} => y j.1)
        (D (p / (n + 2)) (Fin.ofNat (n + 2) p)) := by
      intro p
      obtain ⟨t, ht, h⟩ := h6 p (S p)
      refine ⟨t, ht, fun j k hk => ?_⟩
      obtain ⟨a, b⟩ := h j k hk
      change _ = y j.1 k
      rw [hy' p _ _ a.le, ← b, List.getD_eq_getElem _ _ hk]
    have k := key (i.1 + (n + 2) * e)
    have he : (i.1 + (n + 2) * e) / (n + 2) = e := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, Nat.zero_add]
    have hi : Fin.ofNat (n + 2) (i.1 + (n + 2) * e) = i := by
      apply Fin.ext
      change (i.1 + (n + 2) * e) % (n + 2) = i.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    rw [he, hi] at k
    exact k
  · funext p
    rw [decode, hs, hn, hy' p _ _ le_rfl]
    exact h5 p _
