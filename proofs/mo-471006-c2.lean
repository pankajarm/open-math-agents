import OMAStatements.S_mo_471006_c2
import Mathlib.Tactic

namespace WD471006

open Polynomial

noncomputable def pk : ℕ → ℤ[X]
  | 0 => X - C 2
  | (k+1) => (pk k).comp ((X - C 2) ^ 2)

lemma qmonic : ((X - C (2:ℤ)) ^ 2 : ℤ[X]).Monic := (monic_X_sub_C 2).pow 2

lemma qdeg : ((X - C (2:ℤ)) ^ 2 : ℤ[X]).natDegree = 2 := by
  rw [(monic_X_sub_C (2:ℤ)).natDegree_pow, natDegree_X_sub_C]

lemma pk_monic : ∀ k, (pk k).Monic
  | 0 => monic_X_sub_C 2
  | (k+1) => (pk_monic k).comp qmonic (by rw [qdeg]; norm_num)

lemma pk_deg : ∀ k, (pk k).natDegree = 2 ^ k
  | 0 => by
    show (X - C 2 : ℤ[X]).natDegree = 2 ^ 0
    rw [natDegree_X_sub_C]; rfl
  | (k+1) => by
    show ((pk k).comp ((X - C 2) ^ 2)).natDegree = _
    rw [natDegree_comp, pk_deg k, qdeg, pow_succ]

lemma pk_eval4 : ∀ k, (pk k).eval 4 = 2
  | 0 => by simp [pk]
  | (k+1) => by
    show ((pk k).comp ((X - C 2) ^ 2)).eval 4 = _
    rw [eval_comp]
    have : ((X - C (2:ℤ)) ^ 2 : ℤ[X]).eval 4 = 4 := by simp
    rw [this, pk_eval4 k]

lemma pk_eval0 : ∀ k, ((pk k).eval 0) ^ 2 = 4
  | 0 => by simp [pk]
  | (k+1) => by
    show (((pk k).comp ((X - C 2) ^ 2)).eval 0) ^ 2 = _
    rw [eval_comp]
    have : ((X - C (2:ℤ)) ^ 2 : ℤ[X]).eval 0 = 4 := by simp
    rw [this, pk_eval4 k]; norm_num

lemma pk_mod2 : ∀ k, (pk k).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ k)
  | 0 => by
    have h : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    simp [pk, h]
  | (k+1) => by
    show ((pk k).comp ((X - C 2) ^ 2)).map _ = _
    have h : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    rw [Polynomial.map_comp, pk_mod2 k]
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eq_intCast, Int.cast_ofNat, h, sub_zero, pow_comp, X_comp]
    rw [← pow_mul, pow_succ]
    simp [h, mul_comm]

lemma pk_irred (k : ℕ) : Irreducible (pk k) := by
  have hP : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hd : (pk k).degree = ((2 ^ k : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (pk_monic k).ne_zero, pk_deg]
  apply irreducible_of_eisenstein_criterion hP
  · rw [(pk_monic k).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [hd] at hn
    have hn' : n < 2 ^ k := by exact_mod_cast hn
    have h := congrArg (fun q => q.coeff n) (pk_mod2 k)
    simp only [coeff_map, coeff_X_pow] at h
    rw [if_neg hn'.ne] at h
    rw [Ideal.mem_span_singleton]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using h)
  · rw [hd]; exact_mod_cast pow_pos (by norm_num : 0 < 2) k
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero]
    intro h
    have h0 := pk_eval0 k
    obtain ⟨c, hc⟩ := h
    rw [hc] at h0
    have : (4:ℤ) ∣ 1 := ⟨c ^ 2, by nlinarith⟩
    norm_num at this
  · exact (pk_monic k).isPrimitive

lemma pk_real : ∀ k, ∃ S : Multiset ℝ,
    (pk k).map (Int.castRingHom ℝ) = (S.map fun a => X - C a).prod ∧
    (∀ x ∈ S, 0 < x ∧ x < 4) ∧ S.sum = 2 * (Multiset.card S : ℝ)
  | 0 => ⟨{2}, by simp [pk]; exact (map_ofNat C 2).symm, by simp; norm_num, by simp⟩
  | (k+1) => by
    obtain ⟨S, hS, hpos, hsum⟩ := pk_real k
    refine ⟨S.map (fun r => 2 + Real.sqrt r) + S.map (fun r => 2 - Real.sqrt r), ?_, ?_, ?_⟩
    · show ((pk k).comp ((X - C 2) ^ 2)).map _ = _
      rw [Polynomial.map_comp, hS, multiset_prod_comp, Multiset.map_map, Multiset.map_add,
        Multiset.prod_add, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
      congr 1
      apply Multiset.map_congr rfl
      intro r hr
      have h : r = Real.sqrt r ^ 2 := (Real.sq_sqrt (hpos r hr).1.le).symm
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp, Polynomial.map_pow,
        Polynomial.map_sub, map_X, map_C, map_add, map_sub]
      nth_rewrite 1 [h]
      simp only [map_pow, eq_intCast, Int.cast_ofNat]
      ring
    · intro x hx
      rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hx
      have key : ∀ r ∈ S, 0 < Real.sqrt r ∧ Real.sqrt r < 2 := by
        intro r hr
        obtain ⟨h1, h2⟩ := hpos r hr
        refine ⟨Real.sqrt_pos.2 h1, ?_⟩
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have := key r hr; constructor <;> linarith
      · have := key r hr; constructor <;> linarith
    · rw [Multiset.sum_add, ← Multiset.sum_map_add]
      simp only [add_add_sub_cancel, Multiset.map_const', Multiset.sum_replicate,
        Multiset.card_add, Multiset.card_map, nsmul_eq_mul]
      push_cast; ring

lemma pk_mem (k : ℕ) : pk k ∈ OMA.S_mo_471006_c2.P 4 2 := by
  obtain ⟨S, hS, hpos, hsum⟩ := pk_real k
  have hroots : ((pk k).map (Int.castRingHom ℝ)).roots = S := by
    rw [hS, roots_multiset_prod_X_sub_C]
  have hdeg : (pk k).natDegree = Multiset.card S := by
    rw [← (pk_monic k).natDegree_map (Int.castRingHom ℝ), hS,
      natDegree_multiset_prod_X_sub_C_eq_card]
  refine ⟨pk_monic k, pk_irred k, ?_, ?_, ?_⟩
  · rw [hS]
    apply Splits.multisetProd
    intro f hf
    rw [Multiset.mem_map] at hf
    obtain ⟨a, _, rfl⟩ := hf
    exact Splits.X_sub_C a
  · rw [hroots]; exact hpos
  · rw [hroots, hsum, hdeg]
    have : (Multiset.card S : ℝ) ≠ 0 := by
      rw [← hdeg, pk_deg]; positivity
    field_simp

end WD471006

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471006_c2.main) := by
  intro h
  have hfin := h 4 2 (by norm_num) (by norm_num)
  refine Set.infinite_of_injective_forall_mem (f := WD471006.pk) ?_ WD471006.pk_mem hfin
  intro a b hab
  have := congrArg Polynomial.natDegree hab
  rw [WD471006.pk_deg, WD471006.pk_deg] at this
  exact Nat.pow_right_injective (le_refl 2) this
