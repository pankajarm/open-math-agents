import OMAStatements.S_mo_441587_c2
import Mathlib

namespace P441587
open OMA.S_mo_441587_c2

theorem sg_sq (n : ℕ) : sg n * sg n = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem eps_sq {g : ℕ} (I : Finset (Fin (2 * g))) : eps I * eps I = 1 := by
  unfold eps; rw [← mul_pow]; norm_num

theorem eps_mul {g : ℕ} (I : Finset (Fin (2 * g))) : eps I * eps Iᶜ = (-1) ^ (I.card * Iᶜ.card) := by
  unfold eps
  rw [← pow_add, compl_compl]
  congr 1
  have h1 : ((Iᶜ ×ˢ I).filter (fun p => p.2 < p.1)).card = ((I ×ˢ Iᶜ).filter (fun p => ¬ p.2 < p.1)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, not_lt.2 h.2.le⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨h.1.2, h.1.1⟩, lt_of_le_of_ne (not_lt.1 h.2) ?_⟩
      rintro rfl
      exact (Finset.mem_compl.1 h.1.2) h.1.1
  rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_product]

theorem two_half (n : ℕ) : 2 * (n * (n - 1) / 2) + n = n * n := by
  have h : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rw [Nat.mul_div_cancel' h]
  cases n with
  | zero => rfl
  | succ n => simp; ring

theorem signs (g n m : ℕ) (h : n + m = 2 * g) : sg n * sg m * (-1) ^ (n * m) = (-1) ^ g := by
  unfold sg
  rw [← pow_add, ← pow_add]
  have h1 := two_half n
  have h2 := two_half m
  have h3 : (n + m) * (n + m) = 4 * (g * g) := by rw [h]; ring
  have h4 : n * (n - 1) / 2 + m * (m - 1) / 2 + n * m + g = 2 * (g * g) := by nlinarith
  have h5 : ((-1 : ℚ)) ^ (n * (n - 1) / 2 + m * (m - 1) / 2 + n * m) * (-1) ^ g = 1 := by
    rw [← pow_add, h4, pow_mul]; norm_num
  have h6 : ((-1 : ℚ)) ^ g * (-1) ^ g = 1 := by rw [← mul_pow]; norm_num
  have h7 : ((-1 : ℚ)) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_right_cancel₀ h7 (h5.trans h6.symm)

theorem card_add {g : ℕ} (I : Finset (Fin (2 * g))) : I.card + Iᶜ.card = 2 * g := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

theorem inv {g : ℕ} (u : Coh g) (I : Finset (Fin (2 * g))) : fmBack (fm u) I = (-1) ^ (I.card + g) * u I := by
  have h1 := signs g _ _ (card_add I)
  have h2 := eps_mul I
  simp only [fmBack, fm, compl_compl]
  rw [pow_add, ← h1, ← h2]; ring

theorem planch {g : ℕ} (u v : Coh g) : pairing (fm u) (fm v) = pairing u v := by
  unfold pairing
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset (Fin (2 * g)) → _) compl_involutive)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Function.Involutive.coe_toPerm, fm, compl_compl]
  have h1 := sg_sq Iᶜ.card
  have h2 := eps_sq Iᶜ
  linear_combination (sg I.card * eps I * u I * v Iᶜ) * (eps Iᶜ * eps Iᶜ * h1 + h2)

end P441587

theorem OMA.solution : type_of% @OMA.S_mo_441587_c2.main := by
  intro g
  refine ⟨P441587.planch, P441587.inv, fun u => ?_, ?_⟩
  · ext I
    rw [P441587.inv, P441587.inv, ← mul_assoc, ← mul_pow]; norm_num
  · ext J
    simp only [OMA.S_mo_441587_c2.fm]
    by_cases h : J = ∅
    · subst h
      simp [OMA.S_mo_441587_c2.sg, OMA.S_mo_441587_c2.eps]
    · have h' : Jᶜ ≠ Finset.univ := by simpa using h
      rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h, mul_zero]
