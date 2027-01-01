import OMAStatements.S_oeis_a005810_c2
import Mathlib

open Polynomial Finset

namespace A005810c2
open OMA.S_oeis_a005810_c2

noncomputable def f (p : ℕ) : ℤ[X] := ∏ i ∈ range (p - 1), (X + C ((i : ℤ) + 1))

lemma f_eval (p : ℕ) (x : ℤ) : (f p).eval x = ∏ i ∈ range (p - 1), (x + ((i : ℤ) + 1)) := by
  simp [f, eval_prod]

lemma f_refl (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (f p).eval (-(p : ℤ)) = (f p).eval 0 := by
  rw [f_eval, f_eval, ← Finset.prod_range_reflect]
  have he : Even (p - 1) := hp.even_sub_one (by omega)
  have : ∀ i ∈ range (p - 1), (-(p : ℤ) + (((p - 1 - 1 - i : ℕ) : ℤ) + 1)) = (-1) * (0 + ((i : ℤ) + 1)) := by
    intro i hi
    have := mem_range.1 hi
    have h : ((p - 1 - 1 - i : ℕ) : ℤ) = p - 2 - i := by omega
    rw [h]; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, prod_const, card_range, he.neg_one_pow, one_mul]

lemma coeff2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ) ∣ (f p).coeff 2 := by
  have := Fact.mk hp
  set g : (ZMod p)[X] := (f p).map (Int.castRingHom (ZMod p)) with hg
  have hgp : g = ∏ i ∈ range (p - 1), (X + C ((i : ZMod p) + 1)) := by
    simp [hg, f, Polynomial.map_prod]
  have hmon : g.Monic := by
    rw [hgp]; exact monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have hdeg : g.natDegree = p - 1 := by
    rw [hgp, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  have key : g * X = X ^ p - X := by
    have hm1 : (g * X).Monic := hmon.mul monic_X
    have hd1 : (g * X).natDegree = p := by
      rw [hmon.natDegree_mul monic_X, hdeg, natDegree_X]; omega
    have hd2 : (X ^ p - X : (ZMod p)[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt
    have hm2 : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
    apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ)
    · rw [Finset.card_univ, ZMod.card]
      have h := degree_sub_lt (p := g * X) (q := X ^ p - X)
        (by rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hm2.ne_zero, hd1, hd2]) hm1.ne_zero
        (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
      rwa [degree_eq_natDegree hm1.ne_zero, hd1] at h
    · intro x _
      simp only [eval_mul, eval_X, eval_sub, eval_pow, ZMod.pow_card, sub_self]
      by_cases hx : x = 0
      · simp [hx]
      · rw [hgp, eval_prod, mul_eq_zero]; left
        have hv : (-x).val < p := ZMod.val_lt _
        have hv0 : (-x).val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero]; simpa using hx
        apply Finset.prod_eq_zero (i := (-x).val - 1) (by rw [mem_range]; omega)
        have : ((((-x).val - 1 : ℕ) : ZMod p)) + 1 = -x := by
          have h1 : (((-x).val - 1 : ℕ) : ZMod p) + 1 = (((-x).val - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
          rw [h1, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
        simp [this]
  have h3 : (g * X).coeff 3 = 0 := by
    rw [key, coeff_sub, coeff_X_pow, coeff_X]; simp; omega
  rw [coeff_mul_X, hg, coeff_map] at h3
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h3

lemma expand (q : ℤ[X]) : ∃ g : ℤ[X], ∀ x, q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + x ^ 3 * g.eval x := by
  refine ⟨q.divX.divX.divX, fun x => ?_⟩
  have h1 := congrArg (eval x) (divX_mul_X_add q)
  have h2 := congrArg (eval x) (divX_mul_X_add q.divX)
  have h3 := congrArg (eval x) (divX_mul_X_add q.divX.divX)
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX] at h1 h2 h3
  rw [← h1, ← h2, ← h3]; norm_num; ring

lemma f_mod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℤ) :
    (p : ℤ) ^ 3 ∣ (f p).eval (k * p) - (f p).eval 0 := by
  obtain ⟨g, hg⟩ := expand (f p)
  obtain ⟨c, hc⟩ := coeff2 p hp h5
  have hr := f_refl p hp h5
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hg, hg 0, hc] at hr
  have h1 : (f p).coeff 1 = p ^ 2 * (c - g.eval (-(p : ℤ))) := by
    apply mul_left_cancel₀ hp0
    linear_combination -hr
  rw [hg, hg 0, hc, h1]
  exact ⟨(c - g.eval (-(p : ℤ))) * k + c * k ^ 2 + k ^ 3 * g.eval (k * p), by ring⟩

noncomputable def P (p m : ℕ) : ℤ := ∏ k ∈ range m, (f p).eval ((k : ℤ) * p)

lemma block (p : ℕ) (hp : 1 ≤ p) (m : ℕ) : (((m * p).factorial : ℕ) : ℤ) = p ^ m * (m.factorial : ℤ) * P p m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    have h1 : (m + 1) * p = m * p + p := by ring
    rw [h1, ← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Finset.prod_range_succ]
    rw [Nat.cast_mul, ih, P, P, Finset.prod_range_succ _ m, f_eval, Nat.factorial_succ]
    have : ∏ i ∈ range (q + 1 - 1), ((m : ℤ) * ((q + 1 : ℕ) : ℤ) + ((i : ℤ) + 1)) =
      ((∏ i ∈ range q, (m * (q + 1) + 1 + i) : ℕ) : ℤ) := by
      push_cast
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [this]; push_cast; ring

lemma P_mod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m : ℕ) :
    P p m ≡ ((f p).eval 0) ^ m [ZMOD ((p : ℤ) ^ 3)] := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [P, Finset.prod_range_succ, pow_succ ((f p).eval 0)]
    exact ih.mul ((Int.modEq_iff_dvd.2 (f_mod p hp h5 m)).symm)

lemma f_zero (p : ℕ) : (f p).eval 0 = ((p - 1).factorial : ℤ) := by
  rw [f_eval, ← Finset.prod_range_add_one_eq_factorial]; push_cast; simp

lemma step (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : a (m * p) ≡ a m [MOD p ^ 3] := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (a (m * p) * (m * p).factorial * (3 * m * p).factorial) = (4 * m * p).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 4 * (m * p)) (k := m * p) (by omega)
    rw [show 4 * (m * p) - m * p = 3 * m * p by rw [mul_assoc]; omega] at this
    rw [a, this, mul_assoc]
  have h2 : (a m * m.factorial * (3 * m).factorial) = (4 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 4 * m) (k := m) (by omega)
    rw [show 4 * m - m = 3 * m by omega] at this
    rw [a, this]
  have h1' := congrArg (Nat.cast : ℕ → ℤ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast at h1' h2'
  rw [block p hp.one_le, block p hp.one_le, block p hp.one_le, ← h2'] at h1'
  have hm : (m.factorial : ℤ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h3m : ((3 * m).factorial : ℤ) ≠ 0 := by exact_mod_cast (3 * m).factorial_ne_zero
  have h3 : (a (m * p) : ℤ) * (P p m * P p (3 * m)) = a m * P p (4 * m) := by
    have hne : (p : ℤ) ^ (4 * m) * m.factorial * (3 * m).factorial ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have : (p : ℤ) ^ (4 * m) = p ^ m * p ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    rw [this] at h1' ⊢
    linear_combination h1'
  set w := (f p).eval 0 with hw
  have h4 : (a (m * p) : ℤ) * w ^ (4 * m) ≡ a m * w ^ (4 * m) [ZMOD ((p : ℤ) ^ 3)] := by
    have e : w ^ (4 * m) = w ^ m * w ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    calc (a (m * p) : ℤ) * w ^ (4 * m) = a (m * p) * (w ^ m * w ^ (3 * m)) := by rw [e]
      _ ≡ a (m * p) * (P p m * P p (3 * m)) [ZMOD ((p : ℤ) ^ 3)] :=
        ((P_mod p hp h5 m).symm.mul (P_mod p hp h5 (3 * m)).symm).mul_left _
      _ = a m * P p (4 * m) := h3
      _ ≡ a m * w ^ (4 * m) [ZMOD ((p : ℤ) ^ 3)] := (P_mod p hp h5 (4 * m)).mul_left _
  have hcop : IsCoprime ((p : ℤ) ^ 3) (w ^ (4 * m)) := by
    apply IsCoprime.pow
    rw [hw, f_zero, Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_factorial_iff hp.one_lt.ne').2 (by rw [hp.minFac_eq]; have := hp.two_le; omega)
  have h5 : (a (m * p) : ℤ) ≡ a m [ZMOD ((p : ℤ) ^ 3)] := by
    rw [Int.modEq_iff_dvd] at h4 ⊢
    rw [← sub_mul] at h4
    exact hcop.dvd_of_dvd_mul_right h4
  exact_mod_cast h5

lemma a_ge (m : ℕ) (hm : 2 ≤ m) : 28 ≤ a m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    refine ih.trans ?_
    unfold a
    calc Nat.choose (4 * m) m ≤ Nat.choose (4 * m + 1) (m + 1) := by
          rw [Nat.choose_succ_succ]; omega
      _ ≤ Nat.choose (4 * (m + 1)) (m + 1) := Nat.choose_le_choose _ (by omega)

lemma red (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h : a (m * p) ≡ 4 [MOD (m * p) ^ 3]) :
    a m ≡ 4 [MOD p ^ 3] :=
  (step p m hp h5).symm.trans (h.of_dvd (pow_dvd_pow_of_dvd (Dvd.intro_left _ rfl) 3))

lemma big (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) (hl : a m < p ^ 3) :
    ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3] := by
  intro h
  have ha := a_ge m hm
  have h5 : 5 ≤ p := by
    by_contra hlt
    have : p ≤ 3 := by
      by_contra h'
      have : p = 4 := by omega
      subst this; revert hp; decide
    have := Nat.pow_le_pow_left this 3
    omega
  have h1 := red p m hp h5 h
  have := (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
  have := Nat.le_of_dvd (by omega) this
  omega

def b (n : ℕ) : ℕ := (4 * n).factorial / (n.factorial * (3 * n).factorial)

lemma a_eq_b (n : ℕ) : a n = b n := by
  rw [a, b, Nat.choose_eq_factorial_div_factorial (by omega), show 4 * n - n = 3 * n by omega]

lemma small1 : ∀ m ∈ Finset.Icc 2 12, ∀ p ∈ ({2, 3} : Finset ℕ), b (m * p) % (m * p) ^ 3 ≠ 4 % (m * p) ^ 3 := by
  decide +kernel

lemma small2 : ∀ p ∈ ({5, 7, 11} : Finset ℕ), b (p * p) % (p * p) ^ 3 ≠ 4 % (p * p) ^ 3 := by
  decide +kernel

def chk (m : ℕ) : Bool := decide (b m < 4200 ^ 3) &&
  (List.range 4200).all fun p => p < 5 || p % 2 == 0 || p % 3 == 0 || b m % p ^ 3 != 4 % p ^ 3 || (p == m && (p == 5 || p == 7 || p == 11))

lemma chk_all : ∀ m ∈ Finset.Icc 2 12, chk m = true := by decide +kernel

lemma small3 (m : ℕ) (hm : m < 13) (h2 : 2 ≤ m) : b m < 4200 ^ 3 ∧ ∀ p < 4200, 5 ≤ p → p % 2 ≠ 0 → p % 3 ≠ 0 →
    b m % p ^ 3 = 4 % p ^ 3 → p = m ∧ (p = 5 ∨ p = 7 ∨ p = 11) := by
  have h := chk_all m (Finset.mem_Icc.2 ⟨h2, by omega⟩)
  rw [chk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨of_decide_eq_true h.1, fun p hp h5 hp2 hp3 he => ?_⟩
  have h3 := h.2 p (List.mem_range.2 hp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h3
  rcases h3 with (((h3 | h3) | h3) | h3) | h3
  · omega
  · omega
  · omega
  · exact absurd he h3
  · exact ⟨h3.1, by tauto⟩

lemma fam (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    ¬ a (m * p) ≡ 4 [MOD (m * p) ^ 3] := by
  by_cases h5 : 5 ≤ p
  · obtain ⟨h1, h2⟩ := small3 m (by omega) hm
    rw [← a_eq_b] at h1 h2
    by_cases hl : p < 4200
    · intro h
      obtain ⟨rfl, h3⟩ := h2 p hl h5 (by have := hp.eq_one_or_self_of_dvd 2; omega) (by have := hp.eq_one_or_self_of_dvd 3; omega) (red p m hp h5 h)
      have := small2 p (by simpa using h3)
      rw [← a_eq_b] at this
      exact this h
    · exact big p m hp hm (h1.trans_le (Nat.pow_le_pow_left (by omega) 3))
  · have : p = 2 ∨ p = 3 := by
      have := hp.two_le
      by_contra h'
      have : p = 4 := by omega
      subst this; revert hp; decide
    have := small1 m (by simp; omega) p (by simpa using this)
    rw [← a_eq_b] at this
    exact this

lemma prime_dir (p : ℕ) (hp : p.Prime) : a p ≡ 4 [MOD p ^ 3] := by
  by_cases h5 : 5 ≤ p
  · have := step p 1 hp h5
    rwa [one_mul, show a 1 = 4 by decide] at this
  · have : p = 2 ∨ p = 3 := by
      have := hp.two_le
      by_contra h'
      have : p = 4 := by omega
      subst this; revert hp; decide
    rcases this with rfl | rfl <;> decide

end A005810c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005810_c2.main :=
  ⟨A005810c2.prime_dir, A005810c2.step, fun p m hp hm h => A005810c2.big p m hp hm h,
    fun p m hp hm h => A005810c2.fam p m hp hm h⟩
