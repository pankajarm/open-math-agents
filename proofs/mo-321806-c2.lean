import OMAStatements.S_mo_321806_c2
import Mathlib

namespace P321806
open OMA.S_mo_321806_c2 PowerSeries

lemma geom_mul {R : Type} [CommRing R] (x : R) (a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), x ^ i =
      (∑ j ∈ Finset.range b, (x ^ a) ^ j) * ∑ i ∈ Finset.range a, x ^ i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul]

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def mu (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p]⟦X⟧ :=
  ∑ j ∈ Finset.range p, ((1 + X) ^ p ^ n) ^ j

lemma nu_succ {r n : ℕ} (h : r ≤ n) : nu p r (n + 1) = mu p n * nu p r n := by
  unfold nu mu
  rw [Nat.succ_sub h, pow_succ, geom_mul, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h]

lemma mu_mem (n : ℕ) : mu p n ∈ Ideal.jacobson (⊥ : Ideal ℤ_[p]⟦X⟧) := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_constantCoeff]
  have : constantCoeff (mu p n) = (p : ℤ_[p]) := by simp [mu]
  rw [this]
  exact PadicInt.prime_p.not_isUnit

lemma nu_geom {r n : ℕ} (h : r ≤ n) :
    nu p r n * ((1 + X) ^ p ^ r - 1) = (1 + X) ^ p ^ n - 1 := by
  unfold nu
  rw [geom_sum_mul, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h]

lemma omega_ne (r : ℕ) : (1 + X : ℤ_[p]⟦X⟧) ^ p ^ r - 1 ≠ 0 := by
  intro h
  have h2 := congrArg (coeff 1) h
  have h3 : ((1 + X : ℤ_[p]⟦X⟧)) ^ p ^ r = (((1 + Polynomial.X : Polynomial ℤ_[p]) ^ p ^ r : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) := by
    simp
  rw [h3, map_sub, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow] at h2
  simp [coeff_one, hp.out.ne_zero] at h2

variable {M : Type} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (Y : Submodule ℤ_[p]⟦X⟧ M)

lemma nuSub_succ {r n : ℕ} (h : r ≤ n) :
    nuSub p Y r (n + 1) = (nuSub p Y r n).map (LinearMap.lsmul ℤ_[p]⟦X⟧ M (mu p n)) := by
  unfold nuSub
  rw [← Submodule.map_comp, nu_succ h]
  congr 1
  ext x
  simp [mul_smul, smul_comm (mu p n)]

lemma nuSub_succ_le {r n : ℕ} (h : r ≤ n) : nuSub p Y r (n + 1) ≤ nuSub p Y r n := by
  rw [nuSub_succ Y h]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.smul_mem _ _ hx

lemma nuSub_anti {r n m : ℕ} (h : r ≤ n) (hm : n ≤ m) : nuSub p Y r m ≤ nuSub p Y r n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (nuSub_succ_le Y (h.trans hm)).trans ih

lemma eq_of_card {A B : Submodule ℤ_[p]⟦X⟧ M} (hAB : A ≤ B) (hf : Finite (M ⧸ B))
    (hc : Nat.card (M ⧸ A) = Nat.card (M ⧸ B)) : A = B := by
  have hA : Finite (M ⧸ A) := by
    apply Nat.finite_of_card_ne_zero
    rw [hc]
    exact Nat.card_pos.ne'
  have hs : Function.Surjective (Submodule.factor hAB) := Submodule.factor_surjective hAB
  have hb := hs.bijective_of_nat_card_le hc.le
  refine le_antisymm hAB fun x hx => ?_
  rw [← Submodule.Quotient.mk_eq_zero]
  apply hb.1
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero B).2 hx

lemma key [Module.Finite ℤ_[p]⟦X⟧ M] (W : Submodule ℤ_[p]⟦X⟧ M) {r n : ℕ} (h : r ≤ n)
    (hf : Finite (M ⧸ (nuSub p Y r n ⊔ W)))
    (hc : Nat.card (M ⧸ (nuSub p Y r (n + 1) ⊔ W)) = Nat.card (M ⧸ (nuSub p Y r n ⊔ W))) :
    ∀ m, n ≤ m → nuSub p Y r m ⊔ W = nuSub p Y r n ⊔ W := by
  have he := eq_of_card (sup_le_sup_right (nuSub_succ_le Y h) W) hf hc
  have hN : nuSub p Y r n ≤ W := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {mu p n})
      (IsNoetherian.noetherian _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact mu_mem n
    · refine le_sup_left.trans (he.symm.le.trans ?_)
      rw [sup_comm]
      refine sup_le_sup_left ?_ W
      rw [nuSub_succ Y h]
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hx
  intro m hm
  rw [sup_eq_right.2 hN, sup_eq_right.2 ((nuSub_anti Y h hm).trans hN)]

end P321806

theorem OMA.solution : type_of% @OMA.S_mo_321806_c2.main := by
  intro p hp M _ _ _ Y r h
  refine ⟨⟨P321806.omega_ne r, fun n hn => P321806.nu_geom hn⟩, fun H => ?_⟩
  have fin : ∀ n, r ≤ n → Finite (M ⧸ OMA.S_mo_321806_c2.nuSub p Y r n) := by
    intro n hn
    apply Nat.finite_of_card_ne_zero
    rw [H n hn]
    exact pow_ne_zero _ hp.out.ne_zero
  have A : ∀ n, r ≤ n → padicValNat p (h (n + 1)) = padicValNat p (h n) →
        ∀ m, n ≤ m → padicValNat p (h m) = padicValNat p (h n) := by
    intro n hn he m hm
    have hk := P321806.key Y ⊥ hn (by rw [sup_bot_eq]; exact fin n hn)
      (by rw [sup_bot_eq, sup_bot_eq, H _ hn, H _ (by omega), he]) m hm
    rw [sup_bot_eq, sup_bot_eq] at hk
    apply Nat.pow_right_injective hp.out.two_le
    change p ^ _ = p ^ _
    rw [← H _ hn, ← H _ (hn.trans hm), hk]
  have mono : ∀ n, r ≤ n → padicValNat p (h n) ≤ padicValNat p (h (n + 1)) := by
    intro n hn
    rw [← Nat.pow_le_pow_iff_right hp.out.one_lt, ← H _ hn, ← H _ (by omega)]
    have := fin (n + 1) (by omega)
    exact Nat.card_le_card_of_surjective _
      (Submodule.factor_surjective (P321806.nuSub_succ_le Y hn))
  refine ⟨A, ?_, ?_⟩
  · intro N hN
    by_contra hcon
    push Not at hcon
    have grow : ∀ j, j ≤ N + 1 → j ≤ padicValNat p (h (r + j)) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := mono (r + j) (by omega)
        have h3 : padicValNat p (h (r + j + 1)) ≠ padicValNat p (h (r + j)) := by
          intro he
          obtain ⟨m, hm, hne⟩ := hcon (r + j) (by omega) (by omega)
          exact hne (A _ (by omega) he m hm)
        have h4 : r + (j + 1) = r + j + 1 := by omega
        rw [h4]; omega
    have := grow (N + 1) le_rfl
    have := hN (r + (N + 1)) (by omega)
    omega
  · intro k n hn hc m hm
    have := fin n hn
    have hf : Finite (M ⧸ (OMA.S_mo_321806_c2.nuSub p Y r n ⊔ OMA.S_mo_321806_c2.powSub p M k)) :=
      Finite.of_surjective _ (Submodule.factor_surjective le_sup_left)
    rw [P321806.key Y _ hn hf hc m hm]
