import OMAStatements.S_joshi_rajan_hodge_witt_primes_conjecture
import Mathlib

namespace OMA_H_JR
open OMA.S_joshi_rajan_hodge_witt_primes_conjecture NumberField

lemma psum (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
      rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
        add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by simp [φ, ← this, Finset.univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units F k

def rep (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | f + 1 => p * rep p f + 1

lemma pow_rep (v : ℕ) : ∀ f : ℕ, (12 * v + 1) ^ f = 12 * v * rep (12 * v + 1) f + 1
  | 0 => by simp [rep]
  | f + 1 => by rw [pow_succ, pow_rep v f, rep]; ring

lemma lucas_rep (p a b : ℕ) (hp : p.Prime) (ha : a < p) (hb : b ≤ a) :
    ∀ f : ℕ, ¬ p ∣ Nat.choose (a * rep p f) (b * rep p f)
  | 0 => by simp [rep, hp.ne_one]
  | f + 1 => by
    intro h
    haveI : Fact p.Prime := ⟨hp⟩
    have hL := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (a * rep p (f + 1))
      (b * rep p (f + 1)) p _
    have e1 : a * rep p (f + 1) = a + p * (a * rep p f) := by simp only [rep]; ring
    have e2 : b * rep p (f + 1) = b + p * (b * rep p f) := by simp only [rep]; ring
    have hp0 : 0 < p := hp.pos
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (lt_of_le_of_lt hb ha), Nat.add_mul_div_left _ _ hp0,
      Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt (lt_of_le_of_lt hb ha),
      zero_add, zero_add] at hL
    rw [e1, e2] at h
    have h2 : p ∣ Nat.choose a b * Nat.choose (a * rep p f) (b * rep p f) :=
      (Nat.modEq_zero_iff_dvd.mp (hL.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · have : p ∣ Nat.factorial a := by
        rw [← Nat.choose_mul_factorial_mul_factorial hb, mul_assoc]
        exact Dvd.dvd.mul_right h3 _
      exact absurd ((Nat.Prime.dvd_factorial hp).mp this) (by omega)
    · exact lucas_rep p a b hp ha hb f h3

def g {F : Type} [Field F] (W : WeierstrassCurve F) (x : F) : F :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

lemma eqn_iff {F : Type} [Field F] (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) (x y : F) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = g W x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [g, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  constructor
  · intro h; linear_combination 4 * h
  · intro h
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    linear_combination h

open scoped Classical in
lemma fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    (hF : ringChar F ≠ 2) (x : F) :
    ((Finset.univ.filter (fun y => W.toAffine.Equation x y)).card : ℤ) =
      quadraticChar F (g W x) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [← quadraticChar_card_sqrts hF, Set.toFinset_setOf]
  congr 1
  apply Finset.card_nbij' (fun y => 2 * y + W.a₁ * x + W.a₃) (fun z => (z - W.a₁ * x - W.a₃) / 2)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    exact (eqn_iff W h2 x y).mp hy
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    rw [eqn_iff W h2]
    convert hz using 2
    field_simp
    ring
  · intro y _
    simp only
    field_simp
    ring
  · intro z _
    simp only
    field_simp
    ring

open scoped Classical in
lemma card_point {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      (Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2)).card + 1 := by
  classical
  have e1 := (WeierstrassCurve.Affine.pointEquivSubtype (W' := W.toAffine)
    (p := fun _ => True) trivial)
  have e0 : Nat.card W.toAffine.Point = Nat.card {P : W.toAffine.Point // True} :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm
  rw [e0, Nat.card_congr e1]
  have e2 : Nat.card (WithZero {xy : F × F // ∃ _ : W.toAffine.Equation xy.1 xy.2, True}) =
      Nat.card (Option {xy : F × F // ∃ _ : W.toAffine.Equation xy.1 xy.2, True}) := rfl
  rw [e2, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  first
  | simp
  | (congr 2; ext xy; simp)
  | (congr 3; ext xy; simp)

open scoped Classical in
lemma card_affine {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F) :
    (Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2)).card =
      ∑ x : F, (Finset.univ.filter (fun y => W.toAffine.Equation x y)).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

open scoped Classical in
lemma trace_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (hF : ringChar F ≠ 2) :
    frobeniusTrace W = - ∑ x : F, quadraticChar F (g W x) := by
  unfold frobeniusTrace
  rw [card_point, card_affine, Nat.card_eq_fintype_card]
  push_cast
  simp only [fiber W hF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  simp

lemma dvd_iff1 (t k : ℕ) (ht : 0 < t) (hk : 0 < k) (hk2 : k ≤ 6 * t) :
    12 * t ∣ 3 * k ↔ k = 4 * t := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  · rintro rfl; exact ⟨1, by ring⟩

lemma dvd_iff2 (t k : ℕ) (ht : 0 < t) (hk2 : k ≤ 6 * t) :
    12 * t ∣ 3 * k + (6 * t - k) ↔ k = 3 * t := by
  have e : 3 * k + (6 * t - k) = 6 * t + 2 * k := by omega
  rw [e]
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  · rintro rfl; exact ⟨1, by ring⟩

lemma sum_cubic (F : Type) [Field F] [Fintype F] [DecidableEq F] (t : ℕ) (ht : 0 < t)
    (hq : Fintype.card F = 12 * t + 1) (β : F) :
    ∑ x : F, (4 * x ^ 3 + β) ^ (6 * t) =
      - ((Nat.choose (6 * t) (4 * t) : F) * 4 ^ (4 * t) * β ^ (6 * t - 4 * t)) := by
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range (6 * t + 1), ∑ x : F, (4 * x ^ 3) ^ k * β ^ (6 * t - k) *
      ((Nat.choose (6 * t) k : ℕ) : F) =
      if k = 4 * t then -((Nat.choose (6 * t) (4 * t) : F) * 4 ^ (4 * t) * β ^ (6 * t - 4 * t))
      else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e : ∀ x : F, (4 * x ^ 3) ^ k * β ^ (6 * t - k) * ((Nat.choose (6 * t) k : ℕ) : F) =
        ((Nat.choose (6 * t) k : F) * 4 ^ k * β ^ (6 * t - k)) * x ^ (3 * k) := by
      intro x; rw [mul_pow, ← pow_mul]; ring
    simp_rw [e, ← Finset.mul_sum]
    by_cases hk0 : k = 0
    · subst hk0
      have : 0 ≠ 4 * t := by omega
      simp [this, FiniteField.cast_card_eq_zero]
    · rw [psum F (3 * k) (by omega), hq, Nat.add_sub_cancel]
      by_cases hk4 : k = 4 * t
      · subst hk4; simp [(dvd_iff1 t (4 * t) ht (by omega) (by omega)).mpr rfl]
      · rw [if_neg ((dvd_iff1 t k ht (by omega) (by omega)).not.mpr hk4), if_neg hk4, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (by omega))]

lemma sum_quart (F : Type) [Field F] [Fintype F] [DecidableEq F] (t : ℕ) (ht : 0 < t)
    (hq : Fintype.card F = 12 * t + 1) (α : F) :
    ∑ x : F, (4 * x ^ 3 + α * x) ^ (6 * t) =
      - ((Nat.choose (6 * t) (3 * t) : F) * 4 ^ (3 * t) * α ^ (6 * t - 3 * t)) := by
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range (6 * t + 1), ∑ x : F, (4 * x ^ 3) ^ k * (α * x) ^ (6 * t - k) *
      ((Nat.choose (6 * t) k : ℕ) : F) =
      if k = 3 * t then -((Nat.choose (6 * t) (3 * t) : F) * 4 ^ (3 * t) * α ^ (6 * t - 3 * t))
      else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e : ∀ x : F, (4 * x ^ 3) ^ k * (α * x) ^ (6 * t - k) *
        ((Nat.choose (6 * t) k : ℕ) : F) =
        ((Nat.choose (6 * t) k : F) * 4 ^ k * α ^ (6 * t - k)) * x ^ (3 * k + (6 * t - k)) := by
      intro x; rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
    simp_rw [e, ← Finset.mul_sum]
    rw [psum F _ (by omega), hq, Nat.add_sub_cancel]
    by_cases hk4 : k = 3 * t
    · subst hk4; simp [(dvd_iff2 t (3 * t) ht (by omega)).mpr rfl]
    · rw [if_neg ((dvd_iff2 t k ht (by omega)).not.mpr hk4), if_neg hk4, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (by omega))]

lemma shift {F : Type} [Field F] (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (x : F) :
    g W (x - W.b₂ / 12) = 4 * x ^ 3 + (- W.c₄ / 12) * x + (- W.c₆ / 216) := by
  have h12 : (12 : F) ≠ 0 := by
    have : (12 : F) = 2 ^ 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  simp only [g, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  field_simp
  ring

/-- Core: a curve with c4 = 0 or c6 = 0 over a finite field of characteristic 1 mod 12 is ordinary. -/
lemma ordinary (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) (hW : W.IsElliptic)
    (hp : ringChar F % 12 = 1) (h : W.c₄ = 0 ∨ W.c₆ = 0) :
    ¬ (ringChar F : ℤ) ∣ frobeniusTrace W := by
  classical
  haveI := Fintype.ofFinite F
  intro hdiv
  obtain ⟨p, hpdef⟩ : ∃ p, p = ringChar F := ⟨_, rfl⟩
  rw [← hpdef] at hdiv hp
  haveI : CharP F p := hpdef ▸ ringChar.charP F
  have hp0 : p ≠ 0 := by omega
  have hprime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
  have hp2 := hprime.two_le
  obtain ⟨n, -, hq⟩ := FiniteField.card F p
  have hF2 : ringChar F ≠ 2 := by omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have h' := (CharP.cast_eq_zero_iff F p 3).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h216 : (216 : F) ≠ 0 := by
    have : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h4' : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  obtain ⟨v, hpv⟩ : ∃ v, p = 12 * v + 1 := ⟨p / 12, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R, R = rep p n := ⟨_, rfl⟩
  have hqR : Fintype.card F = 12 * (v * R) + 1 := by
    rw [hq]
    have := pow_rep v n
    rw [← hpv, ← hR] at this
    rw [this]; ring
  obtain ⟨t, htdef⟩ : ∃ t, t = v * R := ⟨_, rfl⟩
  rw [← htdef] at hqR
  have ht : 0 < t := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [trace_eq W hF2] at hdiv
  have hsum : ∑ x : F, (g W x) ^ (6 * t) = 0 := by
    have h1 : ((-(∑ x : F, quadraticChar F (g W x)) : ℤ) : F) = 0 :=
      (CharP.intCast_eq_zero_iff F p _).mpr hdiv
    push_cast at h1
    simp only [quadraticChar_eq_pow_of_char_ne_two' hF2] at h1
    have : Fintype.card F / 2 = 6 * t := by omega
    rw [this] at h1
    simpa using h1
  rw [← (Equiv.subRight (W.b₂ / 12)).sum_comp] at hsum
  simp only [Equiv.subRight_apply, shift W h2 h3] at hsum
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hrel := W.c_relation
  have hcoef : ∀ a b : ℕ, b ≤ a → a < p → ((Nat.choose (a * R) (b * R) : ℕ) : F) ≠ 0 :=
    fun a b hb ha h => lucas_rep p a b hprime ha hb n (hR ▸ (CharP.cast_eq_zero_iff F p _).mp h)
  rcases h with h4 | h6
  · simp only [h4, neg_zero, zero_div, zero_mul, add_zero] at hsum
    rw [sum_cubic F t ht hqR] at hsum
    have hc6 : W.c₆ ≠ 0 := by
      intro h
      rw [h4, h] at hrel
      apply hΔ
      have : (1728 : F) * W.Δ = 0 := by rw [hrel]; ring
      exact (mul_eq_zero.mp this).resolve_left h1728
    have hβ : -W.c₆ / 216 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc6) h216
    have hC := hcoef (6 * v) (4 * v) (by omega) (by omega)
    have e1 : 6 * v * R = 6 * t := by rw [htdef]; ring
    have e2 : 4 * v * R = 4 * t := by rw [htdef]; ring
    rw [e1, e2] at hC
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ h4')) (pow_ne_zero _ hβ)) hsum
  · simp only [h6, neg_zero, zero_div, add_zero] at hsum
    rw [sum_quart F t ht hqR] at hsum
    have hc4 : W.c₄ ≠ 0 := by
      intro h
      rw [h6, h] at hrel
      apply hΔ
      have : (1728 : F) * W.Δ = 0 := by rw [hrel]; ring
      exact (mul_eq_zero.mp this).resolve_left h1728
    have h12 : (12 : F) ≠ 0 := by
      have : (12 : F) = 2 ^ 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
    have hα : -W.c₄ / 12 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc4) h12
    have hC := hcoef (6 * v) (3 * v) (by omega) (by omega)
    have e1 : 6 * v * R = 6 * t := by rw [htdef]; ring
    have e2 : 3 * v * R = 3 * t := by rw [htdef]; ring
    rw [e1, e2] at hC
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ h4')) (pow_ne_zero _ hα)) hsum

lemma char_eq (R : Type) [CommRing R] (P : Ideal R) [P.IsMaximal] (p : ℕ) (hp : p.Prime)
    (hmem : (p : R) ∈ P) : ringChar (R ⧸ P) = p := by
  have h0 : ((p : R ⧸ P)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hd : ringChar (R ⧸ P) ∣ p := (ringChar.spec _ p).mp h0
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact absurd h (CharP.ringChar_ne_one)
  · exact h

lemma exists_over (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : ℤ)} := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp) |>.isMaximal (by simpa using hp.ne_zero)
  apply Ideal.exists_ideal_over_maximal_of_isIntegral
  intro x hx
  have : x = 0 := by
    rw [RingHom.mem_ker] at hx
    exact_mod_cast (show ((x : 𝓞 K)) = 0 by simpa using hx)
  simp [this]

lemma natCast_mem_iff (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K)) (p : ℕ)
    (hP : P.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : ℤ)}) (m : ℕ) :
    (m : 𝓞 K) ∈ P ↔ p ∣ m := by
  have : (m : 𝓞 K) ∈ P ↔ (m : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.mem_comap]; simp
  rw [this, hP, Ideal.mem_span_singleton]
  exact_mod_cast Iff.rfl

end OMA_H_JR

open OMA_H_JR NumberField in
theorem OMA.solution : type_of% @OMA.S_joshi_rajan_hodge_witt_primes_conjecture.main := by
  intro K _ _ n E hΔ hsub
  set D : 𝓞 K := ∏ i, (E i).Δ with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hΔ i)
  set N := ringChar (𝓞 K ⧸ Ideal.span {D}) with hN
  haveI : Finite (𝓞 K ⧸ Ideal.span {D}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hD0)
  have hN0 : N ≠ 0 := CharP.char_ne_zero_of_finite (𝓞 K ⧸ Ideal.span {D}) N
  have hNmem : (N : 𝓞 K) ∈ Ideal.span {D} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.spec _ N |>.mpr dvd_rfl
  let T : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD 12]} \ {p | p ∣ N}
  have hT : T.Infinite := by
    apply Set.Infinite.diff (Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num))
    exact (Nat.divisors N).finite_toSet.subset (fun p hp => Nat.mem_divisors.mpr ⟨hp, hN0⟩)
  choose Pf hPf using fun p : T => exists_over K p p.2.1.1
  let Q : ℕ → Ideal (𝓞 K) := fun p => if h : p ∈ T then Pf ⟨p, h⟩ else ⊥
  refine Set.infinite_of_injOn_mapsTo (f := Q) ?_ ?_ hT
  · intro a ha b hb hab
    have h1 := (hPf ⟨a, ha⟩).2
    have h2 := (hPf ⟨b, hb⟩).2
    simp only [Q, dif_pos ha, dif_pos hb] at hab
    rw [hab, h2] at h1
    have := (Ideal.span_singleton_eq_span_singleton.mp h1)
    have := Int.associated_iff_natAbs.mp this
    simpa using this.symm
  · intro p hp
    simp only [Q, dif_pos hp]
    obtain ⟨hmax, hcomap⟩ := hPf ⟨p, hp⟩
    set P := Pf ⟨p, hp⟩
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have hpP : (p : 𝓞 K) ∈ P := (natCast_mem_iff K P p hcomap p).mpr dvd_rfl
    have hchar : ringChar (𝓞 K ⧸ P) = p := char_eq _ P p hp.1.1 hpP
    have hDP : D ∉ P := by
      intro h
      have : (N : 𝓞 K) ∈ P := by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hNmem
        rw [← hc]; exact P.mul_mem_left c h
      exact hp.2 ((natCast_mem_iff K P p hcomap N).mp this)
    have hΔP : ∀ i, (E i).Δ ∉ P := by
      intro i h
      exact hDP (by
        rw [hD, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact P.mul_mem_right _ h)
    have hell : ∀ i, ((E i).map (Ideal.Quotient.mk P)).IsElliptic := by
      intro i
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
      exact fun h => hΔP i (Ideal.Quotient.eq_zero_iff_mem.mp h)
    refine ⟨hmax, hell, ?_⟩
    refine Set.Subsingleton.anti hsub ?_
    intro i hi
    simp only [Set.mem_setOf_eq] at hi ⊢
    by_contra hc
    have h4 : ((E i).map (Ideal.Quotient.mk P)).c₄ = 0 ∨ ((E i).map (Ideal.Quotient.mk P)).c₆ = 0 := by
      rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      rcases not_and_or.mp hc with h | h
      · left; rw [not_not.mp h, map_zero]
      · right; rw [not_not.mp h, map_zero]
    exact ordinary _ _ (hell i) (by rw [hchar]; exact hp.1.2) h4 hi
