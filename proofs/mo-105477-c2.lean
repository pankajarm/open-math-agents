import OMAStatements.S_mo_105477_c2
import Mathlib

namespace ErdosRankinC2

open OMA.S_mo_105477_c2

lemma fin8 : ∀ (r2 : Fin 2) (r3 : Fin 3) (r5 : Fin 5) (r7 : Fin 7), ∃ k : Fin 11, 1 ≤ k.val ∧
    k.val % 2 ≠ r2.val ∧ k.val % 3 ≠ r3.val ∧ k.val % 5 ≠ r5.val ∧ k.val % 7 ≠ r7.val := by decide

lemma fin12 : ∀ (r2 : Fin 2) (r3 : Fin 3) (r5 : Fin 5) (r7 : Fin 7) (r11 : Fin 11), ∃ k : Fin 15,
    1 ≤ k.val ∧ k.val % 2 ≠ r2.val ∧ k.val % 3 ≠ r3.val ∧ k.val % 5 ≠ r5.val ∧ k.val % 7 ≠ r7.val ∧
    k.val % 11 ≠ r11.val := by decide


lemma primes8 (p : ℕ) (hp : p.Prime) (h : p < 8) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> first | omega | (exfalso; norm_num at hp)

lemma primes12 (p : ℕ) (hp : p.Prime) (h : p < 12) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> first | omega | (exfalso; norm_num at hp)

lemma no8 (a : ℕ → ℕ) : ¬ Covers 8 10 a := by
  intro h
  obtain ⟨k, hk1, h2, h3, h5, h7⟩ := fin8 ⟨a 2 % 2, Nat.mod_lt _ (by norm_num)⟩
    ⟨a 3 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨a 5 % 5, Nat.mod_lt _ (by norm_num)⟩
    ⟨a 7 % 7, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨p, hp, hpz, hm⟩ := h k.val hk1 (by omega)
  unfold Nat.ModEq at hm
  rcases primes8 p hp hpz with rfl | rfl | rfl | rfl <;> simp_all

lemma no12 (a : ℕ → ℕ) : ¬ Covers 12 14 a := by
  intro h
  obtain ⟨k, hk1, h2, h3, h5, h7, h11⟩ := fin12 ⟨a 2 % 2, Nat.mod_lt _ (by norm_num)⟩
    ⟨a 3 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨a 5 % 5, Nat.mod_lt _ (by norm_num)⟩
    ⟨a 7 % 7, Nat.mod_lt _ (by norm_num)⟩ ⟨a 11 % 11, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨p, hp, hpz, hm⟩ := h k.val hk1 (by omega)
  unfold Nat.ModEq at hm
  rcases primes12 p hp hpz with rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Residues covering `[1, 9]` with `2, 3, 5, 7`. -/
def a8 (p : ℕ) : ℕ := if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else 4

/-- Residues covering `[1, 13]` with `2, 3, 5, 7, 11`. -/
def a12 (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p = 3 then 1 else if p = 5 then 2 else if p = 7 then 1 else 6

lemma yes8 : Covers 8 9 a8 := by
  intro k h1 h2
  interval_cases k <;>
  first
  | exact ⟨2, by norm_num, by norm_num, by decide⟩
  | exact ⟨3, by norm_num, by norm_num, by decide⟩
  | exact ⟨5, by norm_num, by norm_num, by decide⟩
  | exact ⟨7, by norm_num, by norm_num, by decide⟩

lemma yes12 : Covers 12 13 a12 := by
  intro k h1 h2
  interval_cases k <;>
  first
  | exact ⟨2, by norm_num, by norm_num, by decide⟩
  | exact ⟨3, by norm_num, by norm_num, by decide⟩
  | exact ⟨5, by norm_num, by norm_num, by decide⟩
  | exact ⟨7, by norm_num, by norm_num, by decide⟩
  | exact ⟨11, by norm_num, by norm_num, by decide⟩

lemma crt (z y : ℕ) (a : ℕ → ℕ) (h : Covers z y a) :
    y < ∏ p ∈ (Finset.range z).filter Nat.Prime, p := by
  set t := (Finset.range z).filter Nat.Prime
  have hs : ∀ i ∈ t, (id i) ≠ 0 := fun i hi => (Finset.mem_filter.1 hi).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2).2 hij
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => a p + 1) id t hs pp
  set P := ∏ p ∈ t, p with hP
  have hPpos : 0 < P := Finset.prod_pos fun i hi => (Finset.mem_filter.1 hi).2.pos
  -- k' := an element of [1, P] congruent to k modulo P
  set k' := k % P + (if k % P = 0 then P else 0) with hk'
  have hk'1 : 1 ≤ k' := by
    by_cases h0 : k % P = 0 <;> simp [hk', h0] <;> omega
  have hk'P : k' ≤ P := by
    have := Nat.mod_lt k hPpos
    by_cases h0 : k % P = 0 <;> simp [hk', h0] <;> omega
  by_contra hy
  push Not at hy
  obtain ⟨p, hp, hpz, hm⟩ := h k' hk'1 (le_trans hk'P hy)
  have hpt : p ∈ t := Finset.mem_filter.2 ⟨Finset.mem_range.2 hpz, hp⟩
  have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpt
  have h1 : k' ≡ k [MOD p] := by
    have : k' ≡ k % P [MOD p] := by
      by_cases h0 : k % P = 0
      · simp only [hk', h0, if_true, zero_add]
        exact Nat.modEq_zero_iff_dvd.2 hpP
      · simp only [hk', h0, if_false, add_zero]; rfl
    exact this.trans ((Nat.mod_modEq k P).of_dvd hpP)
  have h2 := (h1.trans (hk p hpt)).symm.trans hm
  -- a p + 1 ≡ a p mod p: impossible
  have h3 : a p + 1 ≡ a p + 0 [MOD p] := h2
  have h4 := Nat.ModEq.add_left_cancel' _ h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h4))

end ErdosRankinC2

theorem OMA.solution : type_of% @OMA.S_mo_105477_c2.main :=
  ⟨ErdosRankinC2.crt, ⟨_, ErdosRankinC2.yes8⟩, ErdosRankinC2.no8, ⟨_, ErdosRankinC2.yes12⟩,
    ErdosRankinC2.no12⟩
