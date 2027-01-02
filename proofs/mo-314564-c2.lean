import OMAStatements.S_mo_314564_c2
import Mathlib

namespace BraidCount
open OMA.S_mo_314564_c2

lemma rel : a * b * a = b * a * b := by
  have h : (PresentedGroup.mk ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))))
      (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simp only [map_mul] at h
  exact h

def chi : B3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp)

lemma chi_a : chi a = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
lemma chi_b : chi b = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _

def c (x : B3) : ℤ := (chi x).toAdd
lemma c_mul (x y : B3) : c (x * y) = c x + c y := by simp [c]
lemma c_one : c 1 = 0 := by simp [c]
lemma c_pow (x : B3) (n : ℕ) : c (x ^ n) = n * c x := by simp [c]
lemma c_zpow (x : B3) (n : ℤ) : c (x ^ n) = n * c x := by simp [c]
lemma c_a : c a = 1 := by simp [c, chi_a]
lemma c_b : c b = 1 := by simp [c, chi_b]
lemma c_d : c δ = 12 := by rw [δ, c_pow, c_mul, c_a, c_b]; norm_num
lemma c_conj {x y : B3} (h : IsConj x y) : c x = c y := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  rw [← hg, c_mul, c_mul]
  have : c g + c g⁻¹ = 0 := by rw [← c_mul, mul_inv_cancel, c_one]
  linarith

lemma count : ∀ t : List B3, (∀ x ∈ t, IsConj a x ∨ IsConj δ x) →
    (t.length : ℤ) ≤ c t.prod ∧ (c t.prod = t.length ↔ ∀ x ∈ t, IsConj a x) ∧
      (c t.prod < 12 → c t.prod = t.length) := by
  intro t
  induction t with
  | nil => intro _; simp [c_one]
  | cons x t ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 : (0 : ℤ) ≤ t.length := by positivity
    rw [List.prod_cons, c_mul, List.length_cons]
    push_cast
    rcases h x List.mem_cons_self with hx | hx
    · have e := (c_conj hx).symm
      rw [c_a] at e
      refine ⟨by linarith, ?_, fun hh => by have := h3 (by linarith); linarith⟩
      rw [List.forall_mem_cons, ← h2, e]
      constructor
      · intro hh; exact ⟨hx, by linarith⟩
      · rintro ⟨_, hh⟩; linarith
    · have e := (c_conj hx).symm
      rw [c_d] at e
      refine ⟨by linarith, ⟨fun hh => by linarith, fun hh => ?_⟩, fun hh => by linarith⟩
      have := c_conj (hh x List.mem_cons_self)
      rw [c_a, e] at this
      norm_num at this

lemma conj_b : IsConj a b := by
  rw [isConj_iff]
  refine ⟨a * b, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, rel, mul_assoc]

lemma cube : (a * b * a) ^ 4 = (a * b) ^ 6 := by
  have h : (a * b * a) * (a * b * a) = (a * b) ^ 3 := by
    calc (a * b * a) * (a * b * a) = (a * b * a) * (b * a * b) := by rw [← rel]
      _ = (a * b) ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc (a * b * a) ^ 4 = ((a * b * a) * (a * b * a)) ^ 2 := by rw [← pow_two, ← pow_mul]
    _ = (a * b) ^ 6 := by rw [h, ← pow_mul]

end BraidCount

open BraidCount OMA.S_mo_314564_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_314564_c2.main := by
  refine ⟨?_, ⟨⟨by simp, ?_⟩, by rw [zpow_one]; rfl⟩, ⟨⟨by simp [mul_assoc], ?_⟩, by rw [zpow_one]; exact cube⟩⟩
  · rintro φ n k hn h t ⟨ht, hf⟩
    obtain ⟨h1, h2, h3⟩ := count t hf
    rw [ht] at h1 h2 h3
    have e : (n : ℤ) * c φ = 12 * k := by
      rw [← c_pow, h, c_zpow, c_d, mul_comm]
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_⟩
    · rw [← e]; exact mul_le_mul_of_nonneg_left h1 hn'.le
    · rw [← h2, ← e]
      constructor
      · intro hh; exact (mul_left_cancel₀ hn'.ne' hh).symm
      · intro hh; rw [hh]
    · intro hk
      have : c φ < 12 := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [← h3 this, e]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (IsConj.refl _)
    · exact Or.inl conj_b
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (IsConj.refl _)
    · exact Or.inl conj_b
    · exact Or.inl (IsConj.refl _)
