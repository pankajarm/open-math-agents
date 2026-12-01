import OMAStatements.S_mo_478578
import Mathlib

namespace OMA.W211b
open Finset OMA.S_mo_478578

theorem fl_step (d B : ℤ) (hd : 0 < d) :
    (B + 1) / d - B / d = if d ∣ B + 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    have h1 : (B + 1) / d = q :=
      ((Int.ediv_emod_unique hd).2 ⟨by linarith, le_refl 0, hd⟩).1
    have h2 : B / d = q - 1 :=
      ((Int.ediv_emod_unique hd).2
        ⟨(show (d - 1) + d * (q - 1) = B by linarith [mul_sub d q 1]), by omega, by omega⟩).1
    omega
  · have h0 := Int.emod_add_mul_ediv B d
    have hr0 := Int.emod_nonneg B hd.ne'
    have hr1 := Int.emod_lt_of_pos B hd
    have hne : B % d + 1 ≠ d := by
      intro he; apply h; exact ⟨B / d + 1, by rw [mul_add]; linarith⟩
    have : (B + 1) / d = B / d :=
      ((Int.ediv_emod_unique hd).2
        ⟨(show B % d + 1 + d * (B / d) = B + 1 by linarith), by omega, by omega⟩).1
    omega

theorem floor_diff (d A : ℤ) (hd : 0 < d) (L : ℕ) :
    A / d - (A - L) / d = ∑ t ∈ range L, (if d ∣ A - t then (1 : ℤ) else 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := fl_step d (A - ((L : ℤ) + 1)) hd
    have e : A - ((L : ℤ) + 1) + 1 = A - L := by ring
    rw [e] at h
    push_cast
    linarith

theorem per_i (p : ℕ) (r off : ℤ) (fN : ℕ) (hf : fN ≤ 1) (i : ℕ) (hp : 0 < p) :
    (2 * r * (i : ℤ) + (r * (2 - (fN : ℤ)) + off - 1)) / (2 * (p : ℤ)) -
      (2 * (r - 1) * (i : ℤ) + ((r - 1) * (2 - (fN : ℤ)) + off)) / (2 * (p : ℤ)) =
    ∑ j ∈ Ico 1 (2 * i + 2 - fN),
      (if (2 * (p : ℤ)) ∣ r * ((2 * i + 2 - fN : ℕ) : ℤ) + off - (j : ℤ) then (1 : ℤ) else 0) := by
  have hk : (((2 * i + 2 - fN : ℕ) : ℤ)) = 2 * i + 2 - fN := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hL : (((2 * i + 1 - fN : ℕ) : ℤ)) = 2 * i + 1 - fN := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hA : 2 * r * (i : ℤ) + (r * (2 - (fN : ℤ)) + off - 1) =
      r * ((2 * i + 2 - fN : ℕ) : ℤ) + off - 1 := by rw [hk]; ring
  have hB : 2 * (r - 1) * (i : ℤ) + ((r - 1) * (2 - (fN : ℤ)) + off) =
      (r * ((2 * i + 2 - fN : ℕ) : ℤ) + off - 1) - ((2 * i + 1 - fN : ℕ) : ℤ) := by
    rw [hk, hL]; ring
  rw [hA, hB, floor_diff _ _ (by positivity), Finset.sum_Ico_eq_sum_range]
  have : 2 * i + 2 - fN - 1 = 2 * i + 1 - fN := by omega
  rw [this]
  apply Finset.sum_congr rfl
  intro t _
  have : r * ((2 * i + 2 - fN : ℕ) : ℤ) + off - 1 - (t : ℤ) =
      r * ((2 * i + 2 - fN : ℕ) : ℤ) + off - ((1 + t : ℕ) : ℤ) := by push_cast; ring
  rw [this]

theorem range_to_Ico (G : ℕ → ℤ) (fN : ℕ) (hf : fN ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, G (2 * i + 2 - fN) =
      ∑ k ∈ Ico 1 (2 * m + 1), (if k % 2 = fN then G k else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ F : ℕ → ℤ, ∑ k ∈ Ico 1 (2 * (m + 1) + 1), F k =
        ∑ k ∈ Ico 1 (2 * m + 1), F k + F (2 * m + 1) + F (2 * m + 1 + 1) := by
      intro F
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1 + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1)]
    rw [Finset.sum_range_succ, ih, e]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [h1, h2]
    interval_cases fN
    · rw [if_neg (by omega), if_pos rfl, show 2 * m + 2 - 0 = 2 * m + 1 + 1 by omega]; ring
    · rw [if_pos rfl, if_neg (by omega), show 2 * m + 2 - 1 = 2 * m + 1 by omega]; ring

theorem crt (p : ℕ) (hp : Odd p) (r : ℤ) (eN fN : ℕ) (k j : ℕ) (hk : k % 2 = fN) (he : eN ≤ 1) :
    (2 * (p : ℤ)) ∣ r * (k : ℤ) + (p : ℤ) * ((eN : ℤ) - r * (fN : ℤ)) - (j : ℤ) ↔
      (p : ℤ) ∣ (j : ℤ) - r * k ∧ j % 2 = eN := by
  obtain ⟨q, rfl⟩ := hp
  have hk2 : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + fN := by omega
  set u : ℤ := ((k / 2 : ℕ) : ℤ)
  have hX : r * (k : ℤ) + ((2 * q + 1 : ℕ) : ℤ) * ((eN : ℤ) - r * (fN : ℤ)) - (j : ℤ) =
      2 * (r * u + q * ((eN : ℤ) - r * fN)) + ((eN : ℤ) - j) := by
    rw [hk2]; push_cast; ring
  have hX2 : r * (k : ℤ) + ((2 * q + 1 : ℕ) : ℤ) * ((eN : ℤ) - r * (fN : ℤ)) - (j : ℤ) =
      -((j : ℤ) - r * k) + ((2 * q + 1 : ℕ) : ℤ) * ((eN : ℤ) - r * (fN : ℤ)) := by ring
  have hcop : IsCoprime (2 : ℤ) ((2 * q + 1 : ℕ) : ℤ) := ⟨-q, 1, by push_cast; ring⟩
  constructor
  · intro h
    have h2 : (2 : ℤ) ∣ _ := dvd_trans (dvd_mul_right 2 _) h
    have hp' : ((2 * q + 1 : ℕ) : ℤ) ∣ _ := dvd_trans (dvd_mul_left _ 2) h
    rw [hX] at h2
    rw [hX2] at hp'
    have h3 := (dvd_add_right (dvd_mul_right (2 : ℤ) _)).1 h2
    have h4 := (dvd_add_left (dvd_mul_right _ _)).1 hp'
    refine ⟨(dvd_neg).1 h4, ?_⟩
    omega
  · rintro ⟨h1, h2⟩
    apply hcop.mul_dvd
    · rw [hX]
      apply dvd_add (dvd_mul_right _ _)
      omega
    · rw [hX2]
      exact dvd_add ((dvd_neg).2 h1) (dvd_mul_right _ _)

end OMA.W211b

namespace OMA.W211b
open Finset OMA.S_mo_478578

def cnt (p : ℕ) (r : ℤ) (eN fN : ℕ) : ℤ :=
  ∑ k ∈ Ico 1 p, if k % 2 = fN then
    ∑ j ∈ Ico 1 k, (if (p : ℤ) ∣ (j : ℤ) - r * (k : ℤ) ∧ j % 2 = eN then (1 : ℤ) else 0) else 0

theorem pc_eq (p : ℕ) (hp : Odd p) (r : ℤ) (eN fN : ℕ) (he : eN ≤ 1) (hf : fN ≤ 1) :
    parityCount p r eN fN = cnt p r eN fN := by
  have hpos : 0 < p := hp.pos
  unfold parityCount floorSum
  simp only
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun i _ => per_i p r ((p : ℤ) * ((eN : ℤ) - r * fN)) fN hf i hpos)]
  rw [range_to_Ico (fun k => ∑ j ∈ Ico 1 k, (if (2 * (p : ℤ)) ∣ r * (k : ℤ) +
    (p : ℤ) * ((eN : ℤ) - r * fN) - (j : ℤ) then (1 : ℤ) else 0)) fN hf (p / 2)]
  have : 2 * (p / 2) + 1 = p := by obtain ⟨q, rfl⟩ := hp; omega
  rw [this]
  unfold cnt
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hkf
  · apply Finset.sum_congr rfl
    intro j _
    simp only [crt p hp r eN fN k j hkf he]
  · rfl

end OMA.W211b

namespace OMA.W211b
open Finset OMA.S_mo_478578

theorem dvd_iff_z (p : ℕ) (X : ℤ) : (p : ℤ) ∣ X ↔ ((X : ℤ) : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd X p).symm

theorem key_ind (p : ℕ) (hp : p.Prime) (a b c : ℤ) (k j : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    (∑ r ∈ slopes p a b c, (if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) then (1 : ℤ) else 0)) =
      if (p : ℤ) ∣ form a b c j k then 1 else 0 := by
  have := Fact.mk hp
  have hK : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have memS : ∀ r : ℕ, r ∈ slopes p a b c ↔ r < p ∧
      (a : ZMod p) * (r : ZMod p) ^ 2 + (b : ZMod p) * r + c = 0 := by
    intro r
    simp only [slopes, Finset.mem_filter, Finset.mem_range, dvd_iff_z, form]
    push_cast
    simp
  have dz : ∀ r : ℕ, (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) ↔
      (j : ZMod p) = (r : ZMod p) * (k : ZMod p) := by
    intro r
    rw [dvd_iff_z]; push_cast
    exact sub_eq_zero
  have fz : (p : ℤ) ∣ form a b c j k ↔
      (a : ZMod p) * (j : ZMod p) ^ 2 + (b : ZMod p) * j * k + c * (k : ZMod p) ^ 2 = 0 := by
    rw [dvd_iff_z]; simp only [form]; push_cast; rfl
  split_ifs with hf
  · rw [fz] at hf
    set r0 : ℕ := ((j : ZMod p) * (k : ZMod p)⁻¹).val
    have hr0 : (r0 : ZMod p) = (j : ZMod p) * (k : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    have hr0j : (j : ZMod p) = (r0 : ZMod p) * (k : ZMod p) := by
      rw [hr0, mul_assoc, inv_mul_cancel₀ hK, mul_one]
    have hr0S : r0 ∈ slopes p a b c := by
      rw [memS]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [hr0j] at hf
      have : (k : ZMod p) ^ 2 * ((a : ZMod p) * (r0 : ZMod p) ^ 2 + (b : ZMod p) * r0 + c) = 0 := by
        linear_combination hf
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hK
      · exact h
    rw [Finset.sum_eq_single_of_mem r0 hr0S]
    · rw [if_pos ((dz r0).2 hr0j)]
    · intro r hr hne
      rw [if_neg]
      intro h
      apply hne
      rw [dz] at h
      have h2 : (r : ZMod p) = r0 := by
        apply mul_right_cancel₀ hK; rw [← h, hr0j]
      have hr := ((memS r).1 hr).1
      have := (ZMod.natCast_eq_natCast_iff' r r0 p).1 h2
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
  · apply Finset.sum_eq_zero
    intro r hr
    rw [if_neg]
    intro h
    apply hf
    rw [fz]
    rw [dz] at h
    have h2 := ((memS r).1 hr).2
    rw [h]
    linear_combination (k : ZMod p) ^ 2 * h2

end OMA.W211b

namespace OMA.W211b
open Finset OMA.S_mo_478578

def Tot (p : ℕ) (a b c : ℤ) : ℤ :=
  ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, form a b c j k

def E (p : ℕ) (a b c : ℤ) (r : ℕ) : ℤ :=
  ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k,
    (if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) then form a b c j k else 0)

theorem decomp (p : ℕ) (hp : p.Prime) (a b c : ℤ) :
    restrictedSum p a b c = Tot p a b c - ∑ r ∈ slopes p a b c, E p a b c r := by
  unfold restrictedSum Tot E
  rw [Finset.sum_comm (s := slopes p a b c), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  rw [Finset.sum_comm (s := slopes p a b c), ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (∑ r ∈ slopes p a b c,
      (if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) then form a b c j k else 0)) =
      (∑ r ∈ slopes p a b c,
        (if (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) then (1 : ℤ) else 0)) * form a b c j k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [h1, key_ind p hp a b c k j hk.1 hk.2]
  split_ifs <;> simp

end OMA.W211b

namespace OMA.W211b
open Finset OMA.S_mo_478578

theorem cnt_eq (p : ℕ) (r : ℤ) (eN fN : ℕ) :
    cnt p r eN fN = ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k,
      (if k % 2 = fN ∧ ((p : ℤ) ∣ (j : ℤ) - r * (k : ℤ) ∧ j % 2 = eN) then (1 : ℤ) else 0) := by
  unfold cnt
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro j _
    simp [h]
  · symm; apply Finset.sum_eq_zero; intro j _; simp [h]

theorem nat_z2 (j : ℕ) : (j : ZMod 2) = ((j % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod j 2).symm

theorem E_mod2 (p : ℕ) (a b c : ℤ) (r : ℕ) :
    ((E p a b c r : ℤ) : ZMod 2) = (a : ZMod 2) * ((cnt p r 1 0 : ℤ) : ZMod 2) +
      (c : ZMod 2) * ((cnt p r 0 1 : ℤ) : ZMod 2) +
      ((a + b + c : ℤ) : ZMod 2) * ((cnt p r 1 1 : ℤ) : ZMod 2) := by
  rw [cnt_eq, cnt_eq, cnt_eq]
  unfold E
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  have hjz := nat_z2 j
  have hkz := nat_z2 k
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
  by_cases hD : (p : ℤ) ∣ (j : ℤ) - (r : ℤ) * (k : ℤ) <;>
  simp [hj, hk, hD, hjz, hkz, form]

end OMA.W211b

namespace OMA.W211b
open Finset OMA.S_mo_478578

theorem two_z : (2 : ZMod 2) = 0 := rfl

theorem Ico_two (F : ℕ → ZMod 2) (m : ℕ) : ∑ k ∈ Ico 1 (2 * (m + 1) + 1), F k =
    ∑ k ∈ Ico 1 (2 * m + 1), F k + F (2 * m + 1) + F (2 * m + 1 + 1) := by
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
    Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1 + 1),
    Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1)]

theorem c1 (m : ℕ) : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
  rw [nat_z2, show (2 * m + 1) % 2 = 1 by omega]; simp

theorem c0 (m : ℕ) : ((2 * m + 1 + 1 : ℕ) : ZMod 2) = 0 := by
  rw [nat_z2, show (2 * m + 1 + 1) % 2 = 0 by omega]; simp

theorem inner_sum (A C : ZMod 2) (m : ℕ) :
    ∑ j ∈ Ico 1 (2 * m + 1), (A * (j : ZMod 2) + C) = A * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Ico_two, ih, c1, c0]
    push_cast
    linear_combination C * two_z

theorem form_t (a b c : ℤ) (j k : ℕ) :
    ((form a b c j k : ℤ) : ZMod 2) =
      ((a : ZMod 2) + (b : ZMod 2) * (k : ZMod 2)) * (j : ZMod 2) + (c : ZMod 2) * (k : ZMod 2) := by
  simp only [form]
  push_cast
  rw [ZMod.pow_card (j : ZMod 2), ZMod.pow_card (k : ZMod 2)]
  ring

theorem Tot_mod2 (a b c : ℤ) (m : ℕ) :
    ((Tot (2 * m + 1) a b c : ℤ) : ZMod 2) = (a : ZMod 2) * (m : ZMod 2) ^ 2 +
      (b : ZMod 2) * ((m.choose 2 : ℕ) : ZMod 2) := by
  unfold Tot
  push_cast
  simp only [form_t]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Ico_two, ih, inner_sum, Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1), inner_sum,
      c1, c0, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

end OMA.W211b

theorem OMA.solution : type_of% @OMA.S_mo_478578.main := by
  intro p a b c hp hodd
  unfold OMA.S_mo_478578.parityFormula
  split_ifs with hall
  · have h0 : OMA.S_mo_478578.restrictedSum p a b c = 0 := by
      unfold OMA.S_mo_478578.restrictedSum
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro j hj
      exfalso
      rw [Finset.mem_filter] at hj
      apply hj.2
      obtain ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩⟩ := hall
      unfold OMA.S_mo_478578.form
      rw [ha, hb, hc]
      exact ⟨a' * (j : ℤ) ^ 2 + b' * j * k + c' * (k : ℤ) ^ 2, by ring⟩
    rw [h0]
  · have pc : ∀ (r : ℤ) (eN fN : ℕ), eN ≤ 1 → fN ≤ 1 →
        OMA.S_mo_478578.parityCount p r eN fN = OMA.W211b.cnt p r eN fN :=
      fun r eN fN he hf => OMA.W211b.pc_eq p hodd r eN fN he hf
    have pc10 : ∀ r : ℤ, OMA.S_mo_478578.parityCount p r 1 0 = OMA.W211b.cnt p r 1 0 := by
      intro r; simpa using pc r 1 0 (by norm_num) (by norm_num)
    have pc01 : ∀ r : ℤ, OMA.S_mo_478578.parityCount p r 0 1 = OMA.W211b.cnt p r 0 1 := by
      intro r; simpa using pc r 0 1 (by norm_num) (by norm_num)
    have pc11 : ∀ r : ℤ, OMA.S_mo_478578.parityCount p r 1 1 = OMA.W211b.cnt p r 1 1 := by
      intro r; simpa using pc r 1 1 (by norm_num) (by norm_num)
    have hdec := OMA.W211b.decomp p hp a b c
    obtain ⟨m, rfl⟩ := hodd
    have hm2 : (2 * m + 1) / 2 = m := by omega
    simp only [hm2, pc10, pc01, pc11]
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).1
    rw [hdec]
    push_cast
    rw [OMA.W211b.Tot_mod2]
    simp only [OMA.W211b.E_mod2]
    push_cast
    ring
