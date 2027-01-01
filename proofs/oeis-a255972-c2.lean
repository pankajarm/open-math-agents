import OMAStatements.S_oeis_a255972_c2
import Mathlib

namespace F2A255972

open OMA.S_oeis_a255972_c2

lemma v1 : a251604 1 = 1 := by rw [a251604]
lemma v2 : a251604 2 = 2 := by rw [a251604]
lemma v3 : a251604 3 = 3 := by rw [a251604]

/-- The candidate set of step n + 4. -/
def C (n : ℕ) : Set ℕ := {m : ℕ | 0 < m ∧
      (∀ j : Fin (n + 4), 0 < j.val → a251604 j.val ≠ m) ∧
      ¬ Nat.Coprime m (a251604 (n + 2) + a251604 (n + 3)) ∧
      Nat.Coprime m (a251604 (n + 3))}

lemma step_eq (n : ℕ) : a251604 (n + 4) = sInf (C n) := by
  rw [a251604]
  rfl


lemma C_nonempty (n : ℕ) (hpos : 0 < a251604 (n + 2)) (hpos' : 0 < a251604 (n + 3))
    (hcop : Nat.Coprime (a251604 (n + 2)) (a251604 (n + 3))) : (C n).Nonempty := by
  set x := a251604 (n + 2)
  set y := a251604 (n + 3)
  set p := Nat.minFac (x + y) with hp
  have hp1 : x + y ≠ 1 := by omega
  have hpr : p.Prime := Nat.minFac_prime hp1
  have hpd : p ∣ x + y := Nat.minFac_dvd _
  have hpy : ¬ p ∣ y := by
    intro hy
    have hx : p ∣ x := (Nat.dvd_add_left hy).1 hpd
    have := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hx hy)
    exact hpr.one_lt.ne' this
  have hcp : Nat.Coprime p y := (Nat.Prime.coprime_iff_not_dvd hpr).2 hpy
  set B := (Finset.range (n + 4)).sup a251604 with hB
  refine ⟨p ^ (B + 1), ?_, ?_, ?_, ?_⟩
  · exact pow_pos hpr.pos _
  · intro j _ hj
    have hle : a251604 j.val ≤ B := Finset.le_sup (f := a251604) (Finset.mem_range.2 j.isLt)
    have hlt : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hpr.one_lt
    omega
  · intro hc
    have h1 : p ∣ Nat.gcd (p ^ (B + 1)) (x + y) :=
      Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero B)) hpd
    rw [hc] at h1
    exact hpr.one_lt.ne' (Nat.eq_one_of_dvd_one h1)
  · exact Nat.Coprime.pow_left _ hcp

lemma mem_C (n : ℕ) (hpos : 0 < a251604 (n + 2)) (hpos' : 0 < a251604 (n + 3))
    (hcop : Nat.Coprime (a251604 (n + 2)) (a251604 (n + 3))) : a251604 (n + 4) ∈ C n := by
  rw [step_eq]
  exact Nat.sInf_mem (C_nonempty n hpos hpos' hcop)

/-- Invariant: positive terms up to n + 3, and coprime terms n + 2, n + 3. -/
lemma inv (n : ℕ) : (∀ i, 0 < i → i < n + 4 → 0 < a251604 i) ∧
    Nat.Coprime (a251604 (n + 2)) (a251604 (n + 3)) := by
  induction n with
  | zero =>
    refine ⟨fun i hi hi4 => ?_, ?_⟩
    · interval_cases i
      · rw [v1]; norm_num
      · rw [v2]; norm_num
      · rw [v3]; norm_num
    · rw [v2, v3]; norm_num
  | succ k ih =>
    obtain ⟨hp, hc⟩ := ih
    have hm := mem_C k (hp _ (by omega) (by omega)) (hp _ (by omega) (by omega)) hc
    obtain ⟨hm1, _, _, hm4⟩ := hm
    refine ⟨fun i hi hi4 => ?_, ?_⟩
    · rcases Nat.lt_or_ge i (k + 4) with h | h
      · exact hp i hi h
      · rw [show i = k + 4 by omega]; exact hm1
    · rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega]
      exact hm4.symm

lemma pos (n : ℕ) (hn : 0 < n) : 0 < a251604 n := (inv n).1 n hn (by omega)

lemma cop (n : ℕ) (hn : 0 < n) : Nat.Coprime (a251604 n) (a251604 (n + 1)) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [show n = 1 by omega, v1]
    exact Nat.coprime_one_left _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (inv k).2

lemma memC (n : ℕ) : a251604 (n + 4) ∈ C n :=
  mem_C n (pos _ (by omega)) (pos _ (by omega)) (inv n).2

lemma ne_of_lt' {i j : ℕ} (hi : 0 < i) (hij : i < j) : a251604 i ≠ a251604 j := by
  rcases Nat.lt_or_ge j 4 with h | h
  · interval_cases j <;> interval_cases i <;> simp [v1, v2, v3]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 4 := ⟨j - 4, by omega⟩
    obtain ⟨_, h2, _, _⟩ := memC n
    exact fun e => h2 ⟨i, hij⟩ hi e

lemma inj : Set.InjOn a251604 (Set.Ioi 0) := by
  intro i hi j hj e
  simp only [Set.mem_Ioi] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (ne_of_lt' hi h)
  · exact h
  · exact absurd e.symm (ne_of_lt' hj h)

lemma left_inv (n : ℕ) (hn : 0 < n) : a255972 (a251604 n) = n := by
  unfold a255972
  have hne : ({m : ℕ | 0 < m ∧ a251604 m = a251604 n} : Set ℕ).Nonempty := ⟨n, hn, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨h1, h2⟩ := hmem
  exact inj h1 hn h2

lemma on_range (n : ℕ) (h : n ∈ a251604 '' Set.Ioi 0) :
    0 < a255972 n ∧ a251604 (a255972 n) = n := by
  obtain ⟨m, hm, rfl⟩ := h
  rw [left_inv m hm]
  exact ⟨hm, rfl⟩

end F2A255972

theorem OMA.solution : type_of% @OMA.S_oeis_a255972_c2.main :=
  ⟨F2A255972.pos, F2A255972.cop, F2A255972.inj, F2A255972.left_inv, F2A255972.on_range⟩
