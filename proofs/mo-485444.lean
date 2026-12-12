import OMAStatements.S_mo_485444
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.S_mo_485444.Pf
open OMA.S_mo_485444

lemma U_rec {K : Type*} [CommRing K] (n : ℕ) :
    chebyshevU K (n + 2) = X * chebyshevU K (n + 1) - chebyshevU K n := by
  rw [chebyshevU]

lemma U_zero {K : Type*} [CommRing K] : chebyshevU K 0 = 1 := by rw [chebyshevU]

lemma U_one {K : Type*} [CommRing K] : chebyshevU K 1 = X := by rw [chebyshevU]

lemma U_eval_two {K : Type*} [CommRing K] (n : ℕ) :
    (chebyshevU K n).eval 2 = ((n : K) + 1) := by
  have key : ∀ n, (chebyshevU K n).eval 2 = ((n : K) + 1) ∧
      (chebyshevU K (n + 1)).eval 2 = (((n + 1 : ℕ) : K) + 1) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_⟩ <;> simp [U_zero, U_one] <;> norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [U_rec, eval_sub, eval_mul, eval_X, ih.1, ih.2]
      push_cast; ring
  exact (key n).1

lemma U_natDegree {K : Type*} [CommRing K] (n : ℕ) : (chebyshevU K n).natDegree ≤ n := by
  have key : ∀ n, (chebyshevU K n).natDegree ≤ n ∧ (chebyshevU K (n + 1)).natDegree ≤ n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [U_zero], by rw [U_one]; exact natDegree_X_le⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [U_rec]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (ih.1.trans (by omega)))
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := K)
      omega
  exact (key n).1

lemma U_trig {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (n : ℕ) :
    (chebyshevU K n).eval (x + x⁻¹) * (x - x⁻¹) = x ^ (n + 1) - x⁻¹ ^ (n + 1) := by
  have hz : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  set z := x⁻¹
  have key : ∀ n, ((chebyshevU K n).eval (x + z) * (x - z) = x ^ (n + 1) - z ^ (n + 1)) ∧
      ((chebyshevU K (n + 1)).eval (x + z) * (x - z) = x ^ (n + 2) - z ^ (n + 2)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [U_zero, eval_one, one_mul, pow_one, pow_one]
      · simp only [zero_add, U_one, eval_X]
        linear_combination (0 : K) * hz
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [U_rec, eval_sub, eval_mul, eval_X]
      have hA := ih.2
      have hB := ih.1
      linear_combination (x + z) * hA - hB + (x ^ (m + 1) - z ^ (m + 1)) * hz
  exact (key n).1

lemma X_sub_two_dvd {K : Type*} [CommRing K] (r : ℕ) (hr : 1 ≤ r) :
    (X - 2 : K[X]) ∣ chebyshevU K (r - 1) - C (r : K) := by
  have h2 : (X - 2 : K[X]) = X - C 2 := by rw [map_ofNat]
  rw [h2, dvd_iff_isRoot]
  simp only [IsRoot, eval_sub, eval_C, U_eval_two]
  have : ((r - 1 : ℕ) : K) + 1 = r := by
    rw [Nat.cast_sub hr]; push_cast; ring
  rw [this, sub_self]

lemma eval_on_quot {K : Type*} [CommRing K] (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K)
    (q : K[X]) :
    t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) q) =
      q.eval (t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) X)) := by
  conv_lhs => rw [← aeval_X_left_apply q, ← aeval_algHom_apply, ← aeval_algHom_apply]
  rw [coe_aeval_eq_eval]

lemma J2_eq {K : Type*} [CommRing K] (p : ℕ) :
    cyclicIndec K p 2 = Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) X := by
  simp [cyclicIndec, U_one]

lemma t_rel {K : Type*} [CommRing K] (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) :
    (t (cyclicIndec K p 2) - 2) * (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 := by
  have h0 : Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) ((X - 2) * chebyshevU K (p - 1)) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have h1 := congrArg t h0
  rw [eval_on_quot, map_zero] at h1
  rw [J2_eq]
  simpa using h1

lemma exists_t {K : Type*} [CommRing K] (p : ℕ) (lam : K)
    (hlam : (chebyshevU K (p - 1)).eval lam = 0) :
    ∃ t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam := by
  refine ⟨Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (aeval lam) ?_, ?_⟩
  · intro a ha
    rw [cyclicGreenIdeal, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    simp [coe_aeval_eq_eval, hlam]
  · rw [J2_eq]
    simp [Ideal.Quotient.liftₐ_apply]

lemma t_ext {K : Type*} [CommRing K] (p : ℕ) (t₁ t₂ : cyclicGreenRing K p →ₐ[K] K)
    (h : t₁ (cyclicIndec K p 2) = t₂ (cyclicIndec K p 2)) : t₁ = t₂ := by
  ext x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (cyclicGreenIdeal K p) x
  rw [eval_on_quot p t₁, eval_on_quot p t₂, ← J2_eq, h]

lemma t_indec {K : Type*} [CommRing K] (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) (r : ℕ) :
    t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) := by
  rw [cyclicIndec, eval_on_quot, J2_eq]

lemma part1 {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] (t : A →ₐ[K] K) :
      (∀ T τT E : A, t (T + τT - E) = 0 → t E = t T + t τT) ∧
      (∀ (P : Ideal A), (∀ x ∈ P, t x = 0) →
        ∀ (Ω : A → A) (Ωk : A) (d : ℕ),
          (∀ M : A, Ω M - Ωk * M ∈ P) →
          Ωk ^ d - 1 ∈ P →
          t Ωk ^ d = 1 ∧
          (∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M) ∧
          (∀ M : A, t (Ω^[d] M) = t M)) := by
  refine ⟨?_, ?_⟩
  · intro T τT E h
    rw [map_sub, map_add] at h
    linear_combination -h
  · intro P hP Ω Ωk d hΩ hd
    have h1 : t Ωk ^ d = 1 := by
      have := hP _ hd
      rw [map_sub, map_pow, map_one] at this
      linear_combination this
    have h2 : ∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M := by
      intro n
      induction n with
      | zero => intro M; simp
      | succ m ih =>
        intro M
        rw [Function.iterate_succ_apply', pow_succ]
        have := hP _ (hΩ (Ω^[m] M))
        rw [map_sub, map_mul, ih] at this
        linear_combination this
    refine ⟨h1, h2, ?_⟩
    intro M
    rw [h2, h1, one_mul]

lemma part2 {K : Type*} [Field K] [CharZero K] (p : ℕ) (hp : 2 ≤ p) :
      (∀ r : ℕ, 2 ≤ r → r ≤ p - 1 →
        cyclicIndec K p 2 * cyclicIndec K p r =
          cyclicIndec K p (r - 1) + cyclicIndec K p (r + 1)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ p →
        cyclicIndec K p r * cyclicIndec K p p = (r : K) • cyclicIndec K p p) := by
  refine ⟨?_, ?_⟩
  · intro r hr _
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    simp only [cyclicIndec, ← map_mul, ← map_add]
    congr 1
    rw [show m + 2 + 1 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
      show m + 1 - 1 = m by omega, show (2:ℕ) - 1 = 1 from rfl, U_rec, U_one]
    ring
  · intro r hr _
    simp only [cyclicIndec]
    rw [← map_mul, ← map_smul, smul_eq_C_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, cyclicGreenIdeal,
      Ideal.mem_span_singleton, ← sub_mul]
    exact mul_dvd_mul_right (X_sub_two_dvd r hr) _

lemma part3 {K : Type*} [Field K] [CharZero K] (p : ℕ) (hp : 2 ≤ p) :
      (∀ t : cyclicGreenRing K p →ₐ[K] K,
        (∀ r : ℕ, 1 ≤ r →
          t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2))) ∧
        ((t (cyclicIndec K p 2) = 2 ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ p → t (cyclicIndec K p r) = (r : K)) ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) = 0) ∨
         ((chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 ∧
          t (cyclicIndec K p p) = 0 ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) ≠ 0))) ∧
      (∀ lam : K, (chebyshevU K (p - 1)).eval lam = 0 →
        ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam) := by
  refine ⟨?_, ?_⟩
  · intro t
    have h1 : t (cyclicIndec K p 1) = 1 := by
      rw [t_indec]; simp [U_zero]
    refine ⟨fun r _ => t_indec p t r, ?_⟩
    rw [map_sub, map_add, h1]
    by_cases hl : t (cyclicIndec K p 2) = 2
    · left
      refine ⟨hl, ?_, ?_⟩
      · intro r hr _
        rw [t_indec, hl, U_eval_two, Nat.cast_sub hr]
        push_cast; ring
      · rw [hl]; norm_num
    · right
      have hrel := t_rel p t
      have hU : (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 := by
        rcases mul_eq_zero.1 hrel with h | h
        · exact absurd (sub_eq_zero.1 h) hl
        · exact h
      refine ⟨hU, ?_, ?_⟩
      · rw [t_indec, hU]
      · intro h
        apply hl
        linear_combination -h
  · intro lam hlam
    obtain ⟨t, ht⟩ := exists_t p lam hlam
    refine ⟨t, ht, fun t' ht' => t_ext p t' t (by rw [ht, ht'])⟩

lemma roots_card {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (p : ℕ) (hp : 3 ≤ p) :
    ∃ S : Finset K, S.card = p - 1 ∧
        ∀ lam : K, lam ∈ S ↔ (chebyshevU K (p - 1)).eval lam = 0 := by
  classical
  have hne : chebyshevU K (p - 1) ≠ 0 := by
    intro h
    have := U_eval_two (K := K) (p - 1)
    rw [h, eval_zero] at this
    have h2 : (((p - 1 : ℕ) : K) + 1) = ((p - 1 + 1 : ℕ) : K) := by push_cast; ring
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 (by omega : p - 1 + 1 ≠ 0)) this.symm
  refine ⟨(chebyshevU K (p - 1)).roots.toFinset, ?_, ?_⟩
  · apply le_antisymm
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (U_natDegree _))
    · -- primitive root
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic (2 * p) K)
        (ne_of_gt (degree_cyclotomic_pos (2 * p) K (by omega)))
      have hprim : IsPrimitiveRoot ζ (2 * p) :=
        (isRoot_cyclotomic_iff_charZero (by omega)).1 hζ
      have hζ0 : ζ ≠ 0 := hprim.ne_zero (by omega)
      let f : ℕ → K := fun k => ζ ^ k + (ζ ^ k)⁻¹
      have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
      refine (le_of_eq hcard.symm).trans (Finset.card_le_card_of_injOn f ?_ ?_)
      · intro k hk
        rw [Finset.coe_Icc, Set.mem_Icc] at hk
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot]
        have hx0 : ζ ^ k ≠ 0 := pow_ne_zero _ hζ0
        have htr := U_trig (ζ ^ k) hx0 (p - 1)
        have hpe : p - 1 + 1 = p := by omega
        rw [hpe] at htr
        have hsq : (ζ ^ k) ^ p * (ζ ^ k) ^ p = 1 := by
          rw [← pow_mul, ← pow_add, show k * p + k * p = (2 * p) * k by ring, pow_mul,
            hprim.pow_eq_one, one_pow]
        have hinv : (ζ ^ k)⁻¹ ^ p = (ζ ^ k) ^ p := by
          rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left hsq).symm
        rw [hinv, sub_self] at htr
        have hne2 : ζ ^ k - (ζ ^ k)⁻¹ ≠ 0 := by
          intro h
          have h' : ζ ^ k * ζ ^ k = 1 := by
            rw [sub_eq_zero] at h
            calc ζ ^ k * ζ ^ k = ζ ^ k * (ζ ^ k)⁻¹ := by rw [← h]
              _ = 1 := mul_inv_cancel₀ hx0
          rw [← pow_add, hprim.pow_eq_one_iff_dvd] at h'
          obtain ⟨c, hc⟩ := h'
          rcases c with _ | _ | c
          · omega
          · omega
          · have := Nat.mul_le_mul_left (2 * p) (show 2 ≤ c + 1 + 1 by omega)
            omega
        exact (mul_eq_zero.1 htr).resolve_right hne2
      · intro k hk j hj hkj
        simp only [Finset.coe_Icc, Set.mem_Icc] at hk hj
        have ha : ζ ^ k ≠ 0 := pow_ne_zero _ hζ0
        have hb : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
        have e : (ζ ^ k - ζ ^ j) * (ζ ^ k * ζ ^ j - 1) = 0 := by
          have h := hkj
          simp only [f] at h
          field_simp at h
          linear_combination h
        rcases mul_eq_zero.1 e with h | h
        · exact hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h)
        · rw [sub_eq_zero, ← pow_add, hprim.pow_eq_one_iff_dvd] at h
          obtain ⟨c, hc⟩ := h
          rcases c with _ | _ | c
          · omega
          · omega
          · have := Nat.mul_le_mul_left (2 * p) (show 2 ≤ c + 1 + 1 by omega)
            omega
  · intro lam
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]

lemma part4 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (p : ℕ) (hp : 3 ≤ p) :
      (∃ S : Finset K, S.card = p - 1 ∧
        ∀ lam : K, lam ∈ S ↔ (chebyshevU K (p - 1)).eval lam = 0) ∧
      (∃ t₁ t₂ : cyclicGreenRing K p →ₐ[K] K,
        (∀ x ∈ cyclicTrivSubalg K p, t₁ x = t₂ x) ∧
        t₁ (cyclicIndec K p p) = 0 ∧
        t₁ (cyclicIndec K p 2) ≠ t₂ (cyclicIndec K p 2)) := by
  obtain ⟨S, hS, hmem⟩ := roots_card (K := K) p hp
  refine ⟨⟨S, hS, hmem⟩, ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  obtain ⟨t₁, h₁⟩ := exists_t p a ((hmem a).1 ha)
  obtain ⟨t₂, h₂⟩ := exists_t p b ((hmem b).1 hb)
  have z1 : t₁ (cyclicIndec K p p) = 0 := by rw [t_indec, h₁, (hmem a).1 ha]
  have z2 : t₂ (cyclicIndec K p p) = 0 := by rw [t_indec, h₂, (hmem b).1 hb]
  refine ⟨t₁, t₂, ?_, z1, by rw [h₁, h₂]; exact hab⟩
  intro x hx
  have : Set.EqOn t₁ t₂ (Algebra.adjoin K {cyclicIndec K p p}) := by
    rw [AlgHom.eqOn_adjoin_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy, z1, z2]
  exact this hx

theorem sol :
    ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K],
    (∀ {A : Type*} [CommRing A] [Algebra K A] (t : A →ₐ[K] K),
      (∀ T τT E : A, t (T + τT - E) = 0 → t E = t T + t τT) ∧
      (∀ (P : Ideal A), (∀ x ∈ P, t x = 0) →
        ∀ (Ω : A → A) (Ωk : A) (d : ℕ),
          (∀ M : A, Ω M - Ωk * M ∈ P) →
          Ωk ^ d - 1 ∈ P →
          t Ωk ^ d = 1 ∧
          (∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M) ∧
          (∀ M : A, t (Ω^[d] M) = t M))) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ r : ℕ, 2 ≤ r → r ≤ p - 1 →
        cyclicIndec K p 2 * cyclicIndec K p r =
          cyclicIndec K p (r - 1) + cyclicIndec K p (r + 1)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ p →
        cyclicIndec K p r * cyclicIndec K p p = (r : K) • cyclicIndec K p p)) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ t : cyclicGreenRing K p →ₐ[K] K,
        (∀ r : ℕ, 1 ≤ r →
          t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2))) ∧
        ((t (cyclicIndec K p 2) = 2 ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ p → t (cyclicIndec K p r) = (r : K)) ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) = 0) ∨
         ((chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 ∧
          t (cyclicIndec K p p) = 0 ∧
          t (cyclicIndec K p 1 + cyclicIndec K p 1 - cyclicIndec K p 2) ≠ 0))) ∧
      (∀ lam : K, (chebyshevU K (p - 1)).eval lam = 0 →
        ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam)) ∧
    (∀ p : ℕ, 3 ≤ p →
      (∃ S : Finset K, S.card = p - 1 ∧
        ∀ lam : K, lam ∈ S ↔ (chebyshevU K (p - 1)).eval lam = 0) ∧
      (∃ t₁ t₂ : cyclicGreenRing K p →ₐ[K] K,
        (∀ x ∈ cyclicTrivSubalg K p, t₁ x = t₂ x) ∧
        t₁ (cyclicIndec K p p) = 0 ∧
        t₁ (cyclicIndec K p 2) ≠ t₂ (cyclicIndec K p 2))) := by
  intro K _ _ _
  exact ⟨fun t => part1 t, fun p hp => part2 p hp, fun p hp => part3 p hp,
    fun p hp => part4 p hp⟩

end OMA.S_mo_485444.Pf

theorem OMA.solution : type_of% @OMA.S_mo_485444.main := OMA.S_mo_485444.Pf.sol
