import OMAStatements.S_mo_448469_c2
import Mathlib

namespace W448469

open Polynomial OMA.S_mo_448469_c2

lemma monic (b c : ℤ) : (X ^ 2 + C b * X + C c : ℤ[X]).Monic := by
  monicity!

lemma natDeg (b c : ℤ) : (X ^ 2 + C b * X + C c : ℤ[X]).natDegree = 2 := by
  compute_degree!

lemma rel (b c : ℤ) :
    (AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X])) ^ 2 +
      (b : Q b c) * AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X]) + (c : Q b c) = 0 := by
  have := AdjoinRoot.mk_self (f := (X ^ 2 + C b * X + C c : ℤ[X]))
  simpa [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using this

lemma uniq (b c p q : ℤ)
    (h : (p : Q b c) + (q : Q b c) * AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X]) = 0) :
    p = 0 ∧ q = 0 := by
  have h2 : AdjoinRoot.mk (X ^ 2 + C b * X + C c : ℤ[X]) (C p + C q * X) = 0 := by
    simpa [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at h2
  have h3 : (C p + C q * X : ℤ[X]) = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt h2
    rw [natDeg]
    calc (C p + C q * X : ℤ[X]).natDegree ≤ 1 := by compute_degree
      _ < 2 := by norm_num
  have e0 := congrArg (fun P : ℤ[X] => P.coeff 0) h3
  have e1 := congrArg (fun P : ℤ[X] => P.coeff 1) h3
  simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C, coeff_zero] at e0 e1
  simp at e0 e1
  exact ⟨e0, e1⟩

lemma uniq2 (b c p q p' q' : ℤ)
    (h : (p : Q b c) + (q : Q b c) * AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X]) =
      (p' : Q b c) + (q' : Q b c) * AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X])) :
    p = p' ∧ q = q' := by
  have := uniq b c (p - p') (q - q') (by push_cast; linear_combination h)
  omega

lemma repr (b c : ℤ) (z : Q b c) :
    ∃ p q : ℤ, z = (p : Q b c) + (q : Q b c) * AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X]) := by
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    have hr : AdjoinRoot.mk (X ^ 2 + C b * X + C c : ℤ[X]) f =
        AdjoinRoot.mk (X ^ 2 + C b * X + C c : ℤ[X]) (f %ₘ (X ^ 2 + C b * X + C c : ℤ[X])) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨f /ₘ (X ^ 2 + C b * X + C c : ℤ[X]), ?_⟩
      have := modByMonic_add_div f (X ^ 2 + C b * X + C c : ℤ[X])
      linear_combination -this
    have hne : (X ^ 2 + C b * X + C c : ℤ[X]) ≠ 1 := by
      intro h1
      have := natDeg b c
      rw [h1, natDegree_one] at this
      norm_num at this
    have hdeg : (f %ₘ (X ^ 2 + C b * X + C c : ℤ[X])).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f (monic b c) hne
      rw [natDeg] at this
      omega
    refine ⟨(f %ₘ (X ^ 2 + C b * X + C c : ℤ[X])).coeff 0,
      (f %ₘ (X ^ 2 + C b * X + C c : ℤ[X])).coeff 1, ?_⟩
    conv_lhs => rw [hr, eq_X_add_C_of_natDegree_le_one hdeg]
    simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, eq_intCast, map_intCast]
    ring

lemma forward (b c b' c' : ℤ) (φ : Q b c ≃+* Q b' c') : b ^ 2 - 4 * c = b' ^ 2 - 4 * c' := by
  set r := AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X])
  set r' := AdjoinRoot.root (X ^ 2 + C b' * X + C c' : ℤ[X])
  obtain ⟨u, v, hu⟩ := repr b' c' (φ r)
  obtain ⟨p, q, hpq⟩ := repr b c (φ.symm r')
  have hsurj : ((0 : ℤ) : Q b' c') + ((1 : ℤ) : Q b' c') * r' =
      ((p + q * u : ℤ) : Q b' c') + ((q * v : ℤ) : Q b' c') * r' := by
    have : r' = φ (φ.symm r') := (φ.apply_symm_apply r').symm
    rw [hpq, map_add, map_mul, map_intCast, map_intCast, hu] at this
    push_cast
    linear_combination this
  have hqv := (uniq2 b' c' _ _ _ _ hsurj).2
  have V : v ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hqv.symm with h | h <;> rw [h.2] <;> norm_num
  have hrel := congrArg φ (rel b c)
  rw [map_add, map_add, map_mul, map_pow, map_intCast, map_intCast, map_zero, hu] at hrel
  have hrel' := rel b' c'
  have E : ((u ^ 2 - v ^ 2 * c' + b * u + c : ℤ) : Q b' c') +
      ((2 * u * v - v ^ 2 * b' + b * v : ℤ) : Q b' c') * r' = ((0 : ℤ) : Q b' c') +
      ((0 : ℤ) : Q b' c') * r' := by
    push_cast
    linear_combination hrel - (v : Q b' c') ^ 2 * hrel'
  obtain ⟨A, B⟩ := uniq2 b' c' _ _ _ _ E
  have hb' : b' = v * (2 * u + b) := by linear_combination -B - b' * V
  have hc : c = c' - u ^ 2 - b * u := by linear_combination A + c' * V
  rw [hb']
  linear_combination (-4) * hc - (2 * u + b) ^ 2 * V

lemma backward (b c b' c' : ℤ) (h : b ^ 2 - 4 * c = b' ^ 2 - 4 * c') :
    Nonempty (Q b c ≃+* Q b' c') := by
  have hev : Even ((b' - b) * (b' + b)) := ⟨2 * (c' - c), by linear_combination -h⟩
  have hdiff : Even (b' - b) := by
    rcases Int.even_mul.1 hev with h1 | h1
    · exact h1
    · have : b' - b = (b' + b) - 2 * b := by ring
      rw [this]
      exact h1.sub (even_two_mul b)
  obtain ⟨u, hu⟩ := hdiff
  have hb' : b' = b + 2 * u := by linarith
  have h4 : 4 * c' = 4 * (c + u ^ 2 + b * u) := by rw [hb'] at h; linear_combination h
  have hc' : c' = c + u ^ 2 + b * u := by omega
  set r := AdjoinRoot.root (X ^ 2 + C b * X + C c : ℤ[X])
  set r' := AdjoinRoot.root (X ^ 2 + C b' * X + C c' : ℤ[X])
  have hrel := rel b c
  have hrel' := rel b' c'
  let ψ : Q b c →+* Q b' c' := AdjoinRoot.lift (Int.castRingHom _) (r' + (u : Q b' c')) (by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
    simp only [eq_intCast]
    have e1 : ((b' : ℤ) : Q b' c') = (b : Q b' c') + 2 * (u : Q b' c') := by
      have := congrArg (Int.cast : ℤ → Q b' c') hb'
      push_cast at this
      exact this
    have e2 : ((c' : ℤ) : Q b' c') = (c : Q b' c') + (u : Q b' c') ^ 2 + (b : Q b' c') * u := by
      have := congrArg (Int.cast : ℤ → Q b' c') hc'
      push_cast at this
      exact this
    linear_combination hrel' - r' * e1 - e2)
  let χ : Q b' c' →+* Q b c := AdjoinRoot.lift (Int.castRingHom _) (r - (u : Q b c)) (by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
    simp only [eq_intCast]
    rw [hb', hc']
    push_cast
    linear_combination hrel)
  refine ⟨RingEquiv.ofRingHom ψ χ ?_ ?_⟩
  · apply AdjoinRoot.ringHom_ext (RingHom.ext_int _ _)
    simp [ψ, χ, r, r']
  · apply AdjoinRoot.ringHom_ext (RingHom.ext_int _ _)
    simp [ψ, χ, r, r']

lemma disc_mod (d : ℤ) : (∃ b c : ℤ, b ^ 2 - 4 * c = d) ↔ (d % 4 = 0 ∨ d % 4 = 1) := by
  constructor
  · rintro ⟨b, c, rfl⟩
    rcases Int.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e : b ^ 2 - 4 * c = 4 * (k ^ 2 - c) := by rw [hk]; ring
      rw [e]
      generalize k ^ 2 - c = m
      omega
    · have e : b ^ 2 - 4 * c = 4 * (k ^ 2 + k - c) + 1 := by rw [hk]; ring
      rw [e]
      generalize k ^ 2 + k - c = m
      omega
  · rintro (h | h)
    · exact ⟨0, -(d / 4), by omega⟩
    · exact ⟨1, -(d / 4), by norm_num; omega⟩

lemma sq_form {K : Type} [Field K] (a : K) :
    (X - C a) ^ 2 = (X ^ 2 + C (-2 * a) * X + C (a ^ 2) : K[X]) := by
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

lemma local_iff (p : ℕ) [hp : Fact p.Prime] (b c : ℤ) :
    (∃ a : ZMod p, (X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) : (ZMod p)[X]) = (X - C a) ^ 2) ↔
      (p : ℤ) ∣ b ^ 2 - 4 * c := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((b ^ 2 - 4 * c : ℤ) : ZMod p) = (b : ZMod p) ^ 2 - 4 * (c : ZMod p) := by
    push_cast; ring
  rw [hcast]
  constructor
  · rintro ⟨a, ha⟩
    rw [sq_form] at ha
    have e0 := congrArg (fun P : (ZMod p)[X] => P.coeff 0) ha
    have e1 := congrArg (fun P : (ZMod p)[X] => P.coeff 1) ha
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_zero, coeff_X_one, coeff_C] at e0 e1
    simp at e0 e1
    rw [e0, e1]
    ring
  · intro h
    by_cases h2 : (2 : ZMod p) = 0
    · -- characteristic two
      have hb : (b : ZMod p) = 0 := by
        have : (b : ZMod p) ^ 2 = 0 := by
          have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [h4, h2] at h
          linear_combination h
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      have hp2 : p = 2 := by
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
        rw [ZMod.natCast_eq_zero_iff] at this
        have hle := Nat.le_of_dvd (by norm_num) this
        have := hp.out.two_le
        omega
      subst hp2
      refine ⟨(c : ZMod 2), ?_⟩
      rw [sq_form, hb, ZMod.pow_card]
      have : (-2 * (c : ZMod 2)) = 0 := by rw [h2]; ring
      rw [this]
    · refine ⟨-(b : ZMod p) / 2, ?_⟩
      rw [sq_form]
      have e1 : (-2 * (-(b : ZMod p) / 2)) = b := by field_simp
      have e2 : (-(b : ZMod p) / 2) ^ 2 = c := by
        field_simp
        linear_combination h
      rw [e1, e2]

end W448469

theorem OMA.solution : type_of% @OMA.S_mo_448469_c2.main := by
  refine ⟨fun b c b' c' => ⟨fun ⟨φ⟩ => W448469.forward b c b' c' φ, W448469.backward b c b' c'⟩,
    W448469.disc_mod, fun p _ b c => W448469.local_iff p b c⟩
