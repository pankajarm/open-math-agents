import OMAStatements.S_arxiv_1904_00702_c2
import Mathlib

namespace HajosBin

open Polynomial

lemma mono_mult {F : ℂ[X]} (h : F.support.card ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    F.rootMultiplicity z = 0 := by
  obtain ⟨k, c, rfl⟩ := card_support_le_one_iff_monomial.1 h
  by_cases hc : c = 0
  · simp [hc]
  apply rootMultiplicity_eq_zero
  simp [IsRoot, eval_monomial, hc, hz]

lemma coeff_T (F : ℂ[X]) (m j : ℕ) :
    (X * derivative F - C (m : ℂ) * F).coeff j = ((j : ℂ) - m) * F.coeff j := by
  rcases j with _ | j
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast; ring

lemma dvd_derivative (F : ℂ[X]) (z : ℂ) (s : ℕ) (h : (X - C z) ^ (s + 1) ∣ F) :
    (X - C z) ^ s ∣ derivative F := by
  obtain ⟨g, rfl⟩ := h
  rw [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · exact ⟨C ((s + 1 : ℕ) : ℂ) * g, by ring⟩
  · exact (pow_dvd_pow _ (Nat.le_succ s)).mul_right _

/-- Hajós' lemma. -/
lemma hajos : ∀ n : ℕ, ∀ F : ℂ[X], F ≠ 0 → F.support.card ≤ n + 1 → ∀ z : ℂ, z ≠ 0 →
    F.rootMultiplicity z ≤ n := by
  intro n
  induction n with
  | zero =>
    intro F _ hc z hz
    rw [mono_mult hc hz]
  | succ n ih =>
    intro F hF hc z hz
    set r := F.rootMultiplicity z with hr
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · omega
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    set m := F.natDegree
    set T := X * derivative F - C (m : ℂ) * F with hT
    have hsupp : T.support ⊆ F.support.erase m := by
      intro j hj
      rw [mem_support_iff, hT, coeff_T] at hj
      rw [Finset.mem_erase, mem_support_iff]
      refine ⟨fun h => hj ?_, fun h => hj (by rw [h, mul_zero])⟩
      rw [h, sub_self, zero_mul]
    by_cases hT0 : T = 0
    · -- F is a monomial
      have : F.support.card ≤ 1 := by
        have hsub : F.support ⊆ {m} := by
          intro j hj
          rw [Finset.mem_singleton]
          have h1 := coeff_T F m j
          rw [← hT, hT0, coeff_zero] at h1
          rw [mem_support_iff] at hj
          have h2 : (j : ℂ) - m = 0 := by
            rcases mul_eq_zero.1 h1.symm with h | h
            · exact h
            · exact absurd h hj
          exact_mod_cast sub_eq_zero.1 h2
        exact (Finset.card_le_card hsub).trans (by simp)
      have := mono_mult this hz
      omega
    have hTc : T.support.card ≤ n + 1 := by
      have hm : m ∈ F.support := natDegree_mem_support_of_nonzero hF
      have := Finset.card_le_card hsupp
      rw [Finset.card_erase_of_mem hm] at this
      omega
    have hdvdF : (X - C z) ^ (s + 1) ∣ F := by
      rw [← hs, hr]; exact pow_rootMultiplicity_dvd F z
    have hdvdT : (X - C z) ^ s ∣ T := by
      refine dvd_sub ((dvd_derivative F z s hdvdF).mul_left _) ?_
      exact (((pow_dvd_pow _ (Nat.le_succ s)).trans hdvdF)).mul_left _
    have := (le_rootMultiplicity_iff hT0).2 hdvdT
    have := ih T hT0 hTc z hz
    omega

lemma card_support_sum_le {σ : Type} (S : Finset σ) (f : σ → ℂ[X])
    (h : ∀ s, (f s).support.card ≤ 1) : (∑ s ∈ S, f s).support.card ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    calc (f x + ∑ s ∈ S, f s).support.card
        ≤ ((f x).support ∪ (∑ s ∈ S, f s).support).card := Finset.card_le_card support_add
      _ ≤ (f x).support.card + (∑ s ∈ S, f s).support.card := Finset.card_union_le _ _
      _ ≤ S.card + 1 := by have := h x; omega

end HajosBin

open HajosBin Polynomial OMA.S_arxiv_1904_00702_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702_c2.main := by
  intro G a b _ _ p q hne
  have hcard : (alongBinomial G a b p q).support.card ≤ G.support.card := by
    unfold alongBinomial
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    apply card_support_sum_le
    intro d
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : (algebraMap ℂ ℂ[X]) (G.coeff d) * ((C a * X ^ q) ^ d 0 * (C b * X ^ p) ^ d 1) =
        C (G.coeff d * a ^ d 0 * b ^ d 1) * X ^ (q * d 0 + p * d 1) := by
      rw [pow_add, pow_mul, pow_mul, Polynomial.algebraMap_eq]
      simp only [map_mul, map_pow]
      ring
    rw [this]
    exact card_support_C_mul_X_pow_le_one
  have h := hajos (G.support.card - 1) _ hne (by omega) 1 one_ne_zero
  exact h
