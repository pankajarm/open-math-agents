import OMAStatements.S_mo_263200
import Mathlib

namespace OMA.W230_263200

open OMA.S_mo_263200

def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

lemma chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma chi_sum_pair : ∑ p : ZMod 2 × ZMod 2, chi (p.1 * p.2) = 2 := by decide

lemma charsum (g : ℕ) : ∑ c : Characteristic g, chi (parity c) = 2 ^ g := by
  have h1 : ∑ c : Characteristic g, chi (parity c)
      = ∑ f : Fin g → ZMod 2 × ZMod 2, ∏ i, chi ((f i).1 * (f i).2) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => ZMod 2) (fun _ => ZMod 2)).sum_comp]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    simp [parity, chi_sum]
  classical
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin g) (p : ZMod 2 × ZMod 2) => chi (p.1 * p.2))]
  simp [chi_sum_pair]

lemma card_even_odd (g : ℕ) :
    (Fintype.card {c : Characteristic g // parity c = 0} : ℤ)
      - Fintype.card {c : Characteristic g // parity c = 1} = 2 ^ g ∧
    Fintype.card {c : Characteristic g // parity c = 0}
      + Fintype.card {c : Characteristic g // parity c = 1} = 4 ^ g := by
  classical
  have hsplit : ∀ c : Characteristic g, chi (parity c) =
      if parity c = 0 then 1 else -1 := fun c => rfl
  have hne : ∀ x : ZMod 2, ¬ x = 0 ↔ x = 1 := by decide
  have hfil : Finset.univ.filter (fun c : Characteristic g => ¬ parity c = 0)
      = Finset.univ.filter (fun c : Characteristic g => parity c = 1) := by
    ext c; simp [hne]
  constructor
  · have := charsum g
    simp only [hsplit] at this
    rw [Finset.sum_ite] at this
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_neg] at this
    rw [hfil] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [nsmul_eq_mul, mul_one, mul_neg] at this
    linarith
  · rw [Fintype.card_subtype, Fintype.card_subtype, ← hfil,
      Finset.card_filter_add_card_filter_not]
    simp [Characteristic, BinaryVector, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow]; norm_num

end OMA.W230_263200

open OMA.S_mo_263200 in
theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  intro g
  obtain ⟨h1, h2⟩ := OMA.W230_263200.card_even_odd g
  have hB : Fintype.card (BinaryVector g) = 2 ^ g := by
    simp [BinaryVector, Fintype.card_fun, ZMod.card]
  have h4 : (4 : ℕ) ^ g = 2 ^ g * 2 ^ g := by rw [← mul_pow]; norm_num
  have hpos : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  constructor
  · refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_finset_len, Fintype.card_option, hB, Nat.choose_two_right]
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ g = t + 1 := ⟨2 ^ g - 1, by omega⟩
    have ht' : (2 : ℤ) ^ g = t + 1 := by exact_mod_cast ht
    rw [ht'] at h1
    rw [ht] at h4 ⊢
    rw [h4] at h2
    have h1' : (Fintype.card {c : Characteristic g // parity c = 0} : ℤ) * 2
        = ((t + 1 + 1) * (t + 1) : ℕ) := by push_cast; nlinarith
    have : Fintype.card {c : Characteristic g // parity c = 0} * 2
        = (t + 1 + 1) * (t + 1) := by exact_mod_cast h1'
    rw [show t + 1 + 1 - 1 = t + 1 by omega, ← this, Nat.mul_div_cancel _ two_pos]
  · refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_finset_len, hB, Nat.choose_two_right]
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ g = t + 1 := ⟨2 ^ g - 1, by omega⟩
    have ht' : (2 : ℤ) ^ g = t + 1 := by exact_mod_cast ht
    rw [ht'] at h1
    rw [ht] at h4 ⊢
    rw [h4] at h2
    have h1' : (Fintype.card {c : Characteristic g // parity c = 1} : ℤ) * 2
        = ((t + 1) * t : ℕ) := by push_cast; nlinarith
    have : Fintype.card {c : Characteristic g // parity c = 1} * 2
        = (t + 1) * t := by exact_mod_cast h1'
    rw [Nat.add_sub_cancel, ← this, Nat.mul_div_cancel _ two_pos]
