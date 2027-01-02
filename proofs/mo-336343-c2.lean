import OMAStatements.S_mo_336343_c2
import Mathlib

namespace MO336343
open OMA.S_mo_336343_c2
variable {k : Type} [Field k]

lemma al (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
  change HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) c) = _
  rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl

lemma ev_coeff (a : Polynomial k) (n : ℤ) : HahnSeries.coeff (ev a) n = if 0 ≤ -n then a.coeff (-n).toNat else 0 := by
  unfold ev
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]; split_ifs <;> simp
  | monomial i c =>
    have : Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k)) (Polynomial.monomial i c) = HahnSeries.single (-(i : ℤ)) c := by
      rw [Polynomial.aeval_monomial, al, HahnSeries.single_pow, HahnSeries.C_apply]
      simp
    rw [this, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases h : n = -(i : ℤ)
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1 h2 <;> first | rfl | omega

lemma ev_ne {a : Polynomial k} (ha : a ≠ 0) : ev a ≠ 0 := fun h => by
  have := ev_coeff a (-(a.natDegree : ℤ))
  rw [h] at this
  simp at this
  exact ha (Polynomial.leadingCoeff_eq_zero.1 this.symm)

lemma ev_order {a : Polynomial k} (ha : a ≠ 0) : (ev a).order = -(a.natDegree : ℤ) := by
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [ev_coeff]; simpa using ha
  · by_contra h
    push Not at h
    have h1 := HahnSeries.coeff_order_eq_zero.not.2 (ev_ne ha)
    rw [ev_coeff] at h1
    split_ifs at h1 with h2
    · exact h1 (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · exact h1 rfl

lemma sec {g : ℕ} {F : Polynomial k} {s : LaurentSeries k} (h2 : (2 : k) ≠ 0) (hF : F.natDegree = 2 * g + 2)
    (hs : s ^ 2 = ev F) {m : ℕ} (hm : m ≤ g) (f : Polynomial k × Polynomial k) : f ∈ H0 s m ↔ ∃ c : k, f = (Polynomial.C c, 0) := by
  have F0 : F ≠ 0 := by rintro rfl; simp at hF
  have s0 : s ≠ 0 := by rintro rfl; apply ev_ne F0; rw [← hs]; simp
  have so : s.order = -((g : ℤ) + 1) := by
    have := congrArg HahnSeries.order hs
    rw [ev_order F0, pow_two, HahnSeries.order_mul s0 s0, hF] at this
    push_cast at this; omega
  have e0 : ev (0 : Polynomial k) = 0 := by simp [ev]
  constructor
  · rintro ⟨h1, h3⟩
    obtain ⟨a, b⟩ := f
    simp only at h1 h3
    have hb : b = 0 := by
      by_contra hb
      have n0 : ev b * s ≠ 0 := mul_ne_zero (ev_ne hb) s0
      have o : (ev b * s).order = -(b.natDegree : ℤ) + -((g : ℤ) + 1) := by rw [HahnSeries.order_mul (ev_ne hb) s0, ev_order hb, so]
      have lt : (ev b * s).order < -(m : ℤ) := by rw [o]; omega
      have a1 := h1 _ lt
      have a2 := h3 _ (by simp; omega : (ev b * s).order < -((0 : ℕ) : ℤ))
      rw [HahnSeries.coeff_add] at a1
      rw [HahnSeries.coeff_sub] at a2
      have : (2 : k) * (ev b * s).coeff (ev b * s).order = 0 := by linear_combination a1 - a2
      rcases mul_eq_zero.1 this with h | h
      · exact h2 h
      · exact n0 (HahnSeries.coeff_order_eq_zero.1 h)
    subst hb
    refine ⟨a.coeff 0, Prod.ext ?_ rfl⟩
    apply Polynomial.eq_C_of_natDegree_eq_zero
    by_contra hd
    have hd' : 0 < a.natDegree := Nat.pos_of_ne_zero hd
    have := h3 (-(a.natDegree : ℤ)) (by simpa using hd')
    rw [e0, zero_mul, sub_zero, ev_coeff] at this
    have ha : a ≠ 0 := by rintro rfl; simp at hd
    simp at this
    exact ha this
  · rintro ⟨c, rfl⟩
    have : ∀ n : ℤ, n < 0 → (ev (Polynomial.C c)).coeff n = 0 := fun n hn => by
      rw [ev_coeff, if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
    constructor
    · intro n hn
      rw [e0, zero_mul, add_zero]; exact this n (by omega)
    · intro n hn
      rw [e0, zero_mul, sub_zero]; exact this n (by simpa using hn)

lemma ev_C (c : k) : ev (Polynomial.C c) = HahnSeries.C c := by
  rw [ev, Polynomial.aeval_C, al]

lemma base {g : ℕ} {F : Polynomial k} {s : LaurentSeries k} (h2 : (2 : k) ≠ 0) (hF : F.natDegree = 2 * g + 2)
    (hs : s ^ 2 = ev F) {m : ℕ} (hm : m ≤ g) (r e : ℕ) : baseIdeal s m r e = Ideal.span {MvPolynomial.C (PowerSeries.X ^ m)} := by
  have cf : ∀ (u : PowerSeries k) (c : k), HahnSeries.ofPowerSeries ℤ k u = HahnSeries.single (m : ℤ) (1 : k) * HahnSeries.C c ↔
      u = PowerSeries.X ^ m * PowerSeries.C c := fun u c => by
    rw [← HahnSeries.ofPowerSeries_X_pow, ← HahnSeries.ofPowerSeries_C, ← map_mul]
    exact HahnSeries.ofPowerSeries_injective.eq_iff
  have e0 : ev (0 : Polynomial k) = 0 := by simp [ev]
  apply le_antisymm
  · rw [baseIdeal, Ideal.span_le]
    rintro q ⟨-, hq⟩
    change q ∈ Ideal.span _
    rw [Ideal.mem_span_singleton, MvPolynomial.C_dvd_iff_dvd_coeff]
    intro α
    obtain ⟨f, hf, h⟩ := hq α
    obtain ⟨c, rfl⟩ := (sec h2 hF hs hm f).1 hf
    simp only [e0, zero_mul, add_zero, ev_C] at h
    exact ⟨_, (cf _ _).1 h⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    refine ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun α => ?_⟩
    by_cases h : α = 0
    · subst h
      refine ⟨(Polynomial.C 1, 0), (sec h2 hF hs hm _).2 ⟨1, rfl⟩, ?_⟩
      simp only [e0, zero_mul, add_zero, ev_C]
      rw [cf, MvPolynomial.coeff_C, if_pos rfl]; simp
    · refine ⟨(Polynomial.C 0, 0), (sec h2 hF hs hm _).2 ⟨0, rfl⟩, ?_⟩
      simp only [e0, zero_mul, add_zero, ev_C]
      rw [cf, MvPolynomial.coeff_C, if_neg (Ne.symm h)]; simp

end MO336343

open MO336343 OMA.S_mo_336343_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_336343_c2.main := by
  intro k _ h2 g F s hF _ hs m hm
  refine ⟨sec h2 hF hs hm, base h2 hF hs hm, fun hm2 r e => ?_⟩
  rw [base h2 hF hs hm]
  have pr : Prime (MvPolynomial.C (PowerSeries.X : PowerSeries k) : MvPolynomial (Fin r) (PowerSeries k)) :=
    (MvPolynomial.prime_C_iff _).2 PowerSeries.X_prime
  have rad : (Ideal.span {(MvPolynomial.C (PowerSeries.X ^ m) : MvPolynomial (Fin r) (PowerSeries k))}).radical =
      Ideal.span {MvPolynomial.C PowerSeries.X} := by
    rw [map_pow, ← Ideal.span_singleton_pow, Ideal.radical_pow _ (by omega)]
    exact ((Ideal.span_singleton_prime pr.ne_zero).2 pr).radical
  refine ⟨fun h => ?_, rad⟩
  have := h.radical
  rw [rad] at this
  have h1 : (MvPolynomial.C PowerSeries.X : MvPolynomial (Fin r) (PowerSeries k)) ∈ Ideal.span {(MvPolynomial.C (PowerSeries.X ^ m) : MvPolynomial (Fin r) (PowerSeries k))} := by
    rw [← this]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, map_pow] at h1
  have h3 := (pow_dvd_pow _ hm2).trans h1
  rw [pow_two] at h3
  exact pr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left pr.ne_zero).1 (by simpa using h3)))
