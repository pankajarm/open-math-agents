import OMAStatements.S_mo_223849_c2
import Mathlib

namespace P223849c
open OMA.S_mo_223849_c2

lemma mono {a b c : ℕ} (ha : 0 < a) : StrictMono fun n : ℕ => a * n ^ 2 + b * n + c := by
  intro m n h
  have h1 : a * m ^ 2 < a * n ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by norm_num)) ha
  have h2 : b * m ≤ b * n := Nat.mul_le_mul_left b h.le
  simp only; omega

lemma card_ge {a b c X : ℕ} (ha : 0 < a) : Nat.sqrt (X / (a + b + c)) ≤ (cut (vals a b c) X).card := by
  classical
  set N := Nat.sqrt (X / (a + b + c))
  have hsub : (Finset.Icc 1 N).image (fun n : ℕ => a * n ^ 2 + b * n + c) ⊆ cut (vals a b c) X := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_Icc] at hn
    simp only [cut, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, n, rfl⟩
    · have : 1 ≤ a * n ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha.ne' (pow_ne_zero 2 (by omega)))
      omega
    · have h1 : n ^ 2 ≤ X / (a + b + c) := (Nat.pow_le_pow_left hn.2 2).trans (Nat.sqrt_le' _)
      have h2 : (a + b + c) * n ^ 2 ≤ X := by
        have := Nat.mul_le_mul_left (a + b + c) h1
        exact this.trans (Nat.mul_div_le X (a + b + c))
      have h3 : n ≤ n ^ 2 := by nlinarith
      nlinarith
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ (mono ha).injective, Nat.card_Icc, Nat.add_sub_cancel] at this

lemma am_le {a m X : ℕ} (h : a * m ^ 2 ≤ X) : (a * m : ℝ) ≤ Real.sqrt (a * X) := by
  refine Real.le_sqrt_of_sq_le ?_
  have : (a * m) ^ 2 ≤ a * X := by
    calc (a * m) ^ 2 = a * (a * m ^ 2) := by ring
      _ ≤ a * X := Nat.mul_le_mul_left a h
  exact_mod_cast this

lemma prime_le {a b c X p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ disc (vals a b c) X) :
    (p : ℝ) ≤ 2 * Real.sqrt (a * X) + b := by
  classical
  unfold disc at hd
  obtain ⟨⟨u, v⟩, huv, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.1 huv
  simp only [cut, Finset.mem_filter, Finset.mem_Icc] at hu hv
  obtain ⟨⟨-, huX⟩, m, rfl⟩ := hu
  obtain ⟨⟨-, hvX⟩, n, rfl⟩ := hv
  simp only at hdiv hne
  have hmn : m ≠ n := fun h => hne (by rw [h])
  have hf : ((a * m ^ 2 + b * m + c : ℕ) : ℤ) - ((a * n ^ 2 + b * n + c : ℕ) : ℤ) =
      ((m : ℤ) - n) * ((a * (m + n) + b : ℕ) : ℤ) := by push_cast; ring
  rw [hf, Int.natAbs_mul, Int.natAbs_natCast] at hdiv
  have hm := am_le (a := a) (m := m) (X := X) (by omega)
  have hn := am_le (a := a) (m := n) (X := X) (by omega)
  have hsum : p ≤ a * (m + n) + b := by
    rcases hp.dvd_mul.mp hdiv with h | h
    · have h0 : 0 < ((m : ℤ) - n).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hmn))
      have h1 := Nat.le_of_dvd h0 h
      have h2 : ((m : ℤ) - n).natAbs ≤ m + n := by omega
      have h3 : m + n ≤ a * (m + n) := Nat.le_mul_of_pos_left _ ha
      omega
    · have h0 : 0 < m + n := by omega
      exact Nat.le_of_dvd (by have := Nat.mul_pos ha h0; omega) h
  have : (p : ℝ) ≤ a * m + a * n + b := by exact_mod_cast (by rw [← mul_add]; exact hsum)
  linarith

end P223849c

open P223849c OMA.S_mo_223849_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_223849_c2.main := by
  intro a b c ha
  set s := a + b + c with hs
  refine ⟨4 * s + b ^ 2 + 1, fun X hX => ⟨?_, ?_⟩⟩
  · have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    set N := Nat.sqrt (X / s)
    have h1 : X / s < (N + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h2 : X < (N + 1) ^ 2 * s := (Nat.div_lt_iff_lt_mul (by omega)).1 h1
    have h3 : 4 ≤ X / s := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    have h4 : 2 ≤ N := Nat.le_sqrt'.2 h3
    have h5 : (X : ℝ) < ((N : ℝ) + 1) ^ 2 * s := by exact_mod_cast h2
    have h6 : Real.sqrt X < ((N : ℝ) + 1) * Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_lt_sqrt hX0.le h5
    have h7 : (2 : ℝ) ≤ N := by exact_mod_cast h4
    have hc := card_ge (a := a) (b := b) (c := c) (X := X) ha
    have hc' : (N : ℝ) ≤ (cut (vals a b c) X).card := by exact_mod_cast hc
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    have hcast : ((a : ℝ) + b + c) = s := by simp [hs]
    rw [hcast, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro p hp hd
    have h1 := prime_le ha hp hd
    have hcast : ((a : ℝ) + b + c) = s := by simp [hs]
    rw [hcast]
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have h2 : Real.sqrt (a * X) ≤ Real.sqrt s * Real.sqrt X := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast (show a ≤ s by omega)) hX0.le)
    have h3 : (b : ℝ) ≤ Real.sqrt s * Real.sqrt X := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      have : b ^ 2 ≤ s * X := by nlinarith
      exact_mod_cast this
    have h4 : 0 < Real.sqrt s * Real.sqrt X :=
      mul_pos (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < s by omega))) (Real.sqrt_pos.2 hX0)
    nlinarith
