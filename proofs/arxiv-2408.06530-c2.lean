import OMAStatements.S_arxiv_2408_06530_c2
import Mathlib

/-! Proof: jets are corrected one order at a time, multiplying a form of degree `s` at one point by linear functions
vanishing at the other points; the lower bound restricts to a line. -/

namespace JetProof
open MvPolynomial OMA.S_arxiv_2408_06530_c2

variable {k : Type} [Field k] {n : ℕ}

lemma mem_max (x : Fin n → k) (p : MvPolynomial (Fin n) k) : p ∈ maxIdeal x ↔ eval x p = 0 := RingHom.mem_ker

/-- first order Taylor expansion -/
lemma taylor1 (x : Fin n → k) (g : MvPolynomial (Fin n) k) :
    ∃ G : MvPolynomial (Fin n) k, G.totalDegree ≤ 1 ∧ G ∈ maxIdeal x ∧ g - C (eval x g) - G ∈ maxIdeal x ^ 2 := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨P, h1, h2, h3⟩ := hp
    obtain ⟨Q, h4, h5, h6⟩ := hq
    refine ⟨P + Q, (totalDegree_add _ _).trans (max_le h1 h4), add_mem h2 h5, ?_⟩
    convert add_mem h3 h6 using 1
    simp only [map_add]; ring
  | mul_X p i hp =>
    obtain ⟨P, h1, h2, h3⟩ := hp
    have hX : (X i - C (x i) : MvPolynomial (Fin n) k) ∈ maxIdeal x := by rw [mem_max]; simp
    have hpc : p - C (eval x p) ∈ maxIdeal x := by rw [mem_max]; simp
    refine ⟨C (x i) * P + C (eval x p) * (X i - C (x i)), ?_, ?_, ?_⟩
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simpa using h1)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub _ _).trans (by simp)
    · exact add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ hX)
    · have h4 : (p - C (eval x p)) * (X i - C (x i)) ∈ maxIdeal x ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hpc hX
      convert add_mem (Ideal.mul_mem_left _ (C (x i)) h3) h4 using 1
      simp only [map_mul, eval_X]; ring

/-- the leading form at a point -/
lemma leading (x : Fin n → k) (s : ℕ) (g : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal x ^ s) :
    ∃ G : MvPolynomial (Fin n) k, G.totalDegree ≤ s ∧ G ∈ maxIdeal x ^ s ∧ G - g ∈ maxIdeal x ^ (s + 1) := by
  induction s generalizing g with
  | zero =>
    refine ⟨C (eval x g), by simp, by simp, ?_⟩
    rw [zero_add, pow_one, mem_max]; simp
  | succ s ih =>
    rw [pow_succ'] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro u hu v hv
      obtain ⟨U, h1, h2, h3⟩ := taylor1 x u
      obtain ⟨V, h4, h5, h6⟩ := ih v hv
      rw [(mem_max x u).1 hu] at h3
      refine ⟨U * V, (totalDegree_mul _ _).trans (by omega), ?_, ?_⟩
      · rw [pow_succ']; exact Ideal.mul_mem_mul h2 h5
      · have e1 : (u - C 0 - U) * V ∈ maxIdeal x ^ (s + 1 + 1) := by
          rw [show s + 1 + 1 = 2 + s by ring, pow_add]; exact Ideal.mul_mem_mul h3 h5
        have e2 : u * (V - v) ∈ maxIdeal x ^ (s + 1 + 1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hu h6
        convert sub_mem e2 e1 using 1
        rw [C_0]; ring
    · rintro u v ⟨U, h1, h2, h3⟩ ⟨V, h4, h5, h6⟩
      refine ⟨U + V, (totalDegree_add _ _).trans (max_le h1 h4), add_mem h2 h5, ?_⟩
      convert add_mem h3 h6 using 1; ring

/-- a linear function that vanishes at `y` and is `1` at `x` -/
lemma separate {x y : Fin n → k} (h : y ≠ x) :
    ∃ l : MvPolynomial (Fin n) k, l.totalDegree ≤ 1 ∧ l ∈ maxIdeal y ∧ eval x l = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi' : x i - y i ≠ 0 := sub_ne_zero.2 (Ne.symm hi)
  refine ⟨C (x i - y i)⁻¹ * (X i - C (y i)), ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · rw [mem_max]; simp
  · simp [inv_mul_cancel₀ hi']

lemma interp (S : Finset (Fin n → k)) (f : (Fin n → k) → MvPolynomial (Fin n) k) (N : ℕ) :
    ∀ m : (Fin n → k) → ℕ, ∑ x ∈ S, m x = N →
      ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ N - 1 ∧ ∀ x ∈ S, p - f x ∈ maxIdeal x ^ m x := by
  classical
  induction N with
  | zero =>
    intro m hm
    refine ⟨0, by simp, fun x hx => ?_⟩
    rw [(Finset.sum_eq_zero_iff.1 hm) x hx]; simp
  | succ N ih =>
    intro m hm
    obtain ⟨x0, hx0, hpos⟩ : ∃ x ∈ S, 0 < m x := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_eq_zero (fun x hx => Nat.le_zero.1 (hcon x hx))
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hsplit := Finset.add_sum_erase S m hx0
    obtain ⟨p, hpd, hp⟩ := ih (Function.update m x0 s) (by
      rw [← Finset.add_sum_erase S _ hx0, Function.update_self,
        Finset.sum_congr rfl (fun y hy => Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _)]
      omega)
    have hg := hp x0 hx0
    rw [Function.update_self] at hg
    obtain ⟨G, hG1, hG2, hG3⟩ := leading x0 s (f x0 - p) (by rw [← neg_sub]; exact neg_mem hg)
    have hl : ∀ y, ∃ l : MvPolynomial (Fin n) k, y ≠ x0 →
        l.totalDegree ≤ 1 ∧ l ∈ maxIdeal y ∧ eval x0 l = 1 := by
      intro y
      by_cases h : y = x0
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨l, hl⟩ := separate h
        exact ⟨l, fun _ => hl⟩
    choose l hl using hl
    set P := ∏ y ∈ S.erase x0, l y ^ m y with hP
    have hPd : P.totalDegree ≤ ∑ y ∈ S.erase x0, m y := by
      refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      refine (totalDegree_pow _ _).trans ?_
      have := (hl y (Finset.ne_of_mem_erase hy)).1
      nlinarith
    have hP1 : P - 1 ∈ maxIdeal x0 := by
      rw [mem_max, map_sub, hP, map_prod, Finset.prod_eq_one, map_one, sub_self]
      intro y hy
      rw [map_pow, (hl y (Finset.ne_of_mem_erase hy)).2.2, one_pow]
    refine ⟨p + G * P, ?_, fun x hx => ?_⟩
    · refine (totalDegree_add _ _).trans (max_le (by omega) ((totalDegree_mul _ _).trans ?_))
      omega
    · by_cases hxx : x = x0
      · subst hxx
        rw [hs]
        have e1 : G * (P - 1) ∈ maxIdeal x ^ (s + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul hG2 hP1
        convert add_mem e1 hG3 using 1; ring
      · have h1 := hp x hx
        rw [Function.update_of_ne hxx] at h1
        have h2 : G * P ∈ maxIdeal x ^ m x := by
          refine Ideal.mul_mem_left _ _ ?_
          rw [hP, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxx, hx⟩)]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hl x hxx).2.1 _)
        convert add_mem h1 h2 using 1; ring

lemma upper {D : ℤ} {ℓ : ℕ} (h : (ℓ : ℤ) ≤ D) : JetAmple k n D ℓ := by
  intro S m hm f
  obtain ⟨p, hp, hp'⟩ := interp S f (ℓ + 1) m hm
  refine ⟨p, fun u hu => ?_, hp'⟩
  have := le_totalDegree hu
  simp only [Nat.add_sub_cancel] at hp
  omega

lemma lower (hn : 1 ≤ n) {D : ℤ} {ℓ : ℕ} (h : JetAmple k n D ℓ) : (ℓ : ℤ) ≤ D := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨p, hp, hp'⟩ := h {0} (fun _ => ℓ + 1) (by simp) (fun _ => X i0 ^ ℓ)
  have h1 := hp' 0 (by simp)
  let φ : MvPolynomial (Fin n) k →ₐ[k] Polynomial k := aeval (fun i => if i = i0 then Polynomial.X else 0)
  have hφ : ∀ q ∈ maxIdeal (0 : Fin n → k), φ q ∈ Ideal.span {(Polynomial.X : Polynomial k)} := by
    intro q hq
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    rw [mem_max] at hq
    refine Eq.trans ?_ hq
    have : ((Polynomial.evalRingHom (0 : k)).comp φ.toRingHom) = eval (0 : Fin n → k) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; by_cases hi : i = i0 <;> simp [φ, hi]
    exact congrArg (fun g => g q) this
  have h2 : φ (p - X i0 ^ ℓ) ∈ Ideal.span {(Polynomial.X : Polynomial k)} ^ (ℓ + 1) := by
    have h3 : (maxIdeal (0 : Fin n → k)).map φ.toRingHom ≤ Ideal.span {(Polynomial.X : Polynomial k)} :=
      Ideal.map_le_iff_le_comap.2 hφ
    have h4 := Ideal.mem_map_of_mem φ.toRingHom h1
    rw [Ideal.map_pow] at h4
    exact Ideal.pow_right_mono h3 _ h4
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  have h3 := h2 ℓ (Nat.lt_succ_self ℓ)
  have h4 : φ (X i0) = Polynomial.X := by simp [φ]
  rw [map_sub, map_pow, h4, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, sub_eq_zero] at h3
  have h5 : ∃ u ∈ p.support, (φ (monomial u (coeff u p))).coeff ℓ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_zero hcon] at h3
    exact zero_ne_one h3
  obtain ⟨u, hu, hu'⟩ := h5
  have h6 : (ℓ : ℤ) ≤ ((u.sum fun _ e => e : ℕ) : ℤ) := by
    have h7 : (φ (monomial u (coeff u p))).natDegree ≤ u.sum fun _ e => e := by
      simp only [φ, aeval_monomial]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add, Finsupp.prod, Finsupp.sum]
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine Polynomial.natDegree_pow_le.trans ?_
      have : (if i = i0 then (Polynomial.X : Polynomial k) else 0).natDegree ≤ 1 := by
        split_ifs <;> simp
      nlinarith
    exact_mod_cast (Polynomial.le_natDegree_of_ne_zero hu').trans h7
  exact h6.trans (hp u hu)

end JetProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530_c2.main := by
  intro k _ n ℓ hn
  have key : ∀ D : ℤ, OMA.S_arxiv_2408_06530_c2.JetAmple k n D ℓ ↔ (ℓ : ℤ) ≤ D :=
    fun D => ⟨JetProof.lower hn, JetProof.upper⟩
  refine ⟨key, fun a b => ?_⟩
  simp only [key, OMA.S_arxiv_2408_06530_c2.canonicalDegree]
  constructor
  · intro h
    have := h 1 le_rfl
    linarith
  · intro h e he
    have h0 : 0 ≤ ((a : ℤ) + 1) * (n + 1) + ℓ := by positivity
    nlinarith
