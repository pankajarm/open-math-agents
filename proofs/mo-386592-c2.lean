import OMAStatements.S_mo_386592_c2
import Mathlib

namespace W6P386592

open OMA.S_mo_386592_c2
open MvPolynomial

lemma prime_cases (Q : Ideal A) [hQ : Q.IsPrime] :
    Q = ⊥ ∨ (∃ f : A, Irreducible f ∧ Q = Ideal.span {f}) ∨
      ∃ z : Fin 2 → ℂ, Q = RingHom.ker (MvPolynomial.eval z) := by
  by_cases h0 : Q = ⊥
  · exact Or.inl h0
  right
  obtain ⟨f, hfQ, hf⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ h0
  by_cases h1 : Q = Ideal.span {f}
  · exact Or.inl ⟨f, hf.irreducible, h1⟩
  right
  have hmax : Q.IsMaximal := by
    by_contra hn
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    have hlt : Q < M := lt_of_le_of_ne hQM (fun h => hn (h ▸ hM))
    have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
    have hle : Ideal.span {f} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).2 hfQ
    let p0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : PrimeSpectrum A := ⟨Ideal.span {f}, hfp⟩
    let p2 : PrimeSpectrum A := ⟨Q, hQ⟩
    let p3 : PrimeSpectrum A := ⟨M, hM.isPrime⟩
    have h01 : p0 < p1 := by
      change (⊥ : Ideal A) < Ideal.span {f}
      exact bot_lt_iff_ne_bot.2 (fun h => hf.ne_zero (Ideal.span_singleton_eq_bot.1 h))
    have h12 : p1 < p2 := by
      change Ideal.span {f} < Q
      exact lt_of_le_of_ne hle (Ne.symm h1)
    have h23 : p2 < p3 := hlt
    let s : LTSeries (PrimeSpectrum A) :=
      (((RelSeries.singleton _ p0).snoc p1 (by simpa using h01)).snoc p2
        (by simpa using h12)).snoc p3 (by simpa using h23)
    have hs : s.length = 3 := by simp [s]
    have hd : ringKrullDim A = 2 := by
      have := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := ℂ) (ι := Fin 2)
      rw [this, ringKrullDim_eq_zero_of_field]; simp
    have := Order.LTSeries.length_le_krullDim s
    rw [hs] at this
    change ((3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A at this
    rw [hd] at this
    exact absurd this (by decide)
  obtain ⟨z, hz⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).1 hmax
  refine ⟨z, ?_⟩
  rw [hz]; ext p
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  rfl

lemma ker_max (z : Fin 2 → ℂ) : (RingHom.ker (MvPolynomial.eval z : A →+* ℂ)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)

lemma pointIdeal_eq (R : Subalgebra ℂ A) (z : Fin 2 → ℂ) :
    pointIdeal R z = (RingHom.ker (MvPolynomial.eval z : A →+* ℂ)).comap (algebraMap R A) := by
  ext p; simp [pointIdeal, RingHom.mem_ker]

lemma irr_line (b : A) (hb : 0 ∉ b.vars) : Irreducible (X 0 + b : A) := by
  have := irreducible_mul_X_add (R := ℂ) (1 : A) b 0 one_ne_zero (by simp) hb isRelPrime_one_left
  simpa using this

/-- a principal ideal of an irreducible is not maximal -/
lemma span_not_max (f : A) (hf : Irreducible f) : ¬ (Ideal.span {f}).IsMaximal := by
  intro hm
  obtain ⟨z, hz⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).1 hm
  have h (i : Fin 2) : f ∣ X i - C (z i) := by
    rw [← Ideal.mem_span_singleton, hz, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hx0 := h 0
  have hx1 := h 1
  have hi : Irreducible (X 0 - C (z 0) : A) := by
    have := irr_line (-C (z 0)) (by simp)
    rwa [← sub_eq_add_neg] at this
  have h3 : (X 0 - C (z 0) : A) ∣ X 1 - C (z 1) :=
    (hf.associated_of_dvd hi hx0).symm.dvd.trans hx1
  obtain ⟨g, hg⟩ := h3
  have := congrArg (MvPolynomial.eval ![z 0, z 1 + 1]) hg
  simp at this

lemma list_of_integral (R : Subalgebra ℂ A) (h : Algebra.IsIntegral R A) : HasPrimeList R := by
  have h0 : ∀ I : Ideal A, I ≠ ⊥ → I.comap (algebraMap R A) ≠ ⊥ := fun I hI hc =>
    hI (Ideal.eq_bot_of_comap_eq_bot hc)
  refine ⟨fun P => ⟨fun hP => ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨Q, _, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) P ⊥ (by
      intro p hp
      have : (p : A) = 0 := by simpa using hp
      have : p = 0 := Subtype.ext this
      simp [this])
    rcases prime_cases Q with h | ⟨f, hf, h⟩ | ⟨z, h⟩
    · left
      rw [← hQP, h]; ext p; simp
    · right; left
      exact ⟨f, hf, by rw [← hQP, h]; rfl⟩
    · right; right
      exact ⟨z, by rw [← hQP, h, pointIdeal_eq]⟩
  · rintro (rfl | ⟨f, hf, rfl⟩ | ⟨z, rfl⟩)
    · exact Ideal.isPrime_bot
    · have : (Ideal.span {f}).IsPrime :=
        (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
      exact Ideal.comap_isPrime _ _
    · rw [pointIdeal_eq]
      have := (ker_max z).isPrime
      exact Ideal.comap_isPrime _ _
  · intro f hf
    exact h0 _ (fun h => hf.ne_zero (Ideal.span_singleton_eq_bot.1 h))
  · intro z
    rw [pointIdeal_eq]
    refine h0 _ (fun h => ?_)
    have : (X 0 - C (z 0) : A) ∈ RingHom.ker (MvPolynomial.eval z : A →+* ℂ) := by
      simp [RingHom.mem_ker]
    rw [h, Ideal.mem_bot] at this
    have := congrArg (MvPolynomial.eval (fun i => z i + 1)) this
    simp at this
  · intro f z hf hc
    have hm : (curveIdeal R f).IsMaximal := by
      rw [hc]
      refine RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap ℂ R c, ?_⟩)
      simp [← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_eq]
    have : (Ideal.span {f}).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
    exact span_not_max f hf (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hm)

lemma negArg_mul (f g : A) : negArg (f * g) = negArg f * negArg g := map_mul _ _ _
lemma negArg_add (f g : A) : negArg (f + g) = negArg f + negArg g := map_add _ _ _
lemma negArg_X (i : Fin 2) : negArg (X i) = -X i := by simp [negArg]
lemma negArg_negArg (f : A) : negArg (negArg f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [negArg]
  | add p q hp hq => rw [negArg_add, negArg_add, hp, hq]
  | mul_X p i hp => rw [negArg_mul, negArg_mul, hp, negArg_X]; simp [negArg]

lemma negArg_mem {p : A} (hp : p ∈ R3) : negArg p = p := by
  refine Algebra.adjoin_induction (p := fun x _ => negArg x = x) ?_ ?_ ?_ ?_ hp
  · rintro x (rfl | rfl | rfl)
    · rw [pow_two, negArg_mul, negArg_X]; ring
    · rw [pow_two, negArg_mul, negArg_X]; ring
    · rw [negArg_mul, negArg_X, negArg_X]; ring
  · intro r; simp [negArg]
  · intro x y _ _ hx hy; rw [negArg_add, hx, hy]
  · intro x y _ _ hx hy; rw [negArg_mul, hx, hy]

lemma xx : (X 0 ^ 2 : A) ∈ R3 := Algebra.subset_adjoin (by simp)
lemma yy : (X 1 ^ 2 : A) ∈ R3 := Algebra.subset_adjoin (by simp)
lemma xy : (X 0 * X 1 : A) ∈ R3 := Algebra.subset_adjoin (by simp)

/-- even part plus odd part -/
lemma split (p : A) : ∃ a ∈ R3, ∃ b ∈ R3, ∃ c ∈ R3, p = a + (X 0 * b + X 1 * c) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, R3.algebraMap_mem a, 0, R3.zero_mem, 0, R3.zero_mem, by ring⟩
  | add p q hp hq =>
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hp
    obtain ⟨a', ha', b', hb', c', hc', rfl⟩ := hq
    exact ⟨a + a', R3.add_mem ha ha', b + b', R3.add_mem hb hb', c + c', R3.add_mem hc hc',
      by ring⟩
  | mul_X p i hp =>
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hp
    fin_cases i
    · exact ⟨X 0 ^ 2 * b + (X 0 * X 1) * c, R3.add_mem (R3.mul_mem xx hb) (R3.mul_mem xy hc),
        a, ha, 0, R3.zero_mem, by simp; ring⟩
    · exact ⟨(X 0 * X 1) * b + X 1 ^ 2 * c, R3.add_mem (R3.mul_mem xy hb) (R3.mul_mem yy hc),
        0, R3.zero_mem, a, ha, by simp; ring⟩

lemma mem_of_negArg {p : A} (hp : negArg p = p) : p ∈ R3 := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := split p
  rw [negArg_add, negArg_add, negArg_mul, negArg_mul, negArg_X, negArg_X, negArg_mem ha, negArg_mem hb,
    negArg_mem hc] at hp
  have : (2 : A) * (X 0 * b + X 1 * c) = 0 := by linear_combination -hp
  have h2 : (X 0 * b + X 1 * c : A) = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [h2, add_zero]; exact ha

lemma R34 : R3 ≤ R4 := Algebra.adjoin_mono (by
  intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
lemma dd : (X 0 - X 1 : A) ∈ R4 := Algebra.subset_adjoin (by simp)

/-- the conductor contains x - y -/
lemma cond (p : A) : (X 0 - X 1) * p ∈ R4 := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := split p
  have h1 : (X 0 ^ 2 - X 0 * X 1 : A) ∈ R4 := R4.sub_mem (R34 xx) (R34 xy)
  have h2 : (X 0 * X 1 - X 1 ^ 2 : A) ∈ R4 := R4.sub_mem (R34 xy) (R34 yy)
  have := R4.add_mem (R4.mul_mem dd (R34 ha))
    (R4.add_mem (R4.mul_mem h1 (R34 hb)) (R4.mul_mem h2 (R34 hc)))
  convert this using 1; ring

lemma int_of (R : Subalgebra ℂ A) (h : R3 ≤ R) : Algebra.IsIntegral R A := by
  have hX : ∀ i : Fin 2, IsIntegral R (X i : A) := by
    intro i
    have hm : (X i ^ 2 : A) ∈ R := by
      fin_cases i
      · exact h xx
      · exact h yy
    exact IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hm⟩ : R)))
  refine ⟨fun p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a => exact isIntegral_algebraMap (x := algebraMap ℂ R a)
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp => exact hp.mul (hX i)

lemma mem_curve {R : Subalgebra ℂ A} {f p : A} (hp : p ∈ R) :
    (⟨p, hp⟩ : R) ∈ curveIdeal R f ↔ f ∣ p := by
  rw [curveIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]; rfl

lemma mem_point {R : Subalgebra ℂ A} {z : Fin 2 → ℂ} {p : A} (hp : p ∈ R) :
    (⟨p, hp⟩ : R) ∈ pointIdeal R z ↔ MvPolynomial.eval z p = 0 := by
  rw [pointIdeal, RingHom.mem_ker]; rfl

lemma negArg_dvd {f g : A} : f ∣ g → negArg f ∣ negArg g := by
  rintro ⟨c, rfl⟩; exact ⟨negArg c, negArg_mul _ _⟩

lemma eval_negArg (z : Fin 2 → ℂ) (p : A) :
    MvPolynomial.eval (-z) p = MvPolynomial.eval z (negArg p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [negArg]
  | add p q hp hq => rw [negArg_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [negArg_mul, map_mul, map_mul, hp, negArg_X]; simp

lemma curve3 (f g : A) (hf : Irreducible f) (hg : Irreducible g) :
    curveIdeal R3 f = curveIdeal R3 g ↔ Associated f g ∨ Associated f (negArg g) := by
  constructor
  · intro h
    have hm : g * negArg g ∈ R3 := mem_of_negArg (by rw [negArg_mul, negArg_negArg, mul_comm])
    have h1 : f ∣ g * negArg g := (mem_curve hm).1 (h ▸ (mem_curve hm).2 ⟨_, rfl⟩)
    have hfl : Irreducible (negArg g) := by
      have hg' := hg
      constructor
      · intro hu
        apply hg.not_isUnit
        have := hu.map (MvPolynomial.aeval (fun i : Fin 2 => -(X i : A)) : A →ₐ[ℂ] A)
        change IsUnit (negArg (negArg g)) at this
        rwa [negArg_negArg] at this
      · intro a b hab
        have := congrArg negArg hab
        rw [negArg_negArg, negArg_mul] at this
        rcases hg.isUnit_or_isUnit this with hu | hu
        · left
          have := hu.map (MvPolynomial.aeval (fun i : Fin 2 => -(X i : A)) : A →ₐ[ℂ] A)
          change IsUnit (negArg (negArg a)) at this
          rwa [negArg_negArg] at this
        · right
          have := hu.map (MvPolynomial.aeval (fun i : Fin 2 => -(X i : A)) : A →ₐ[ℂ] A)
          change IsUnit (negArg (negArg b)) at this
          rwa [negArg_negArg] at this
    rcases hf.prime.dvd_or_dvd h1 with h2 | h2
    · exact Or.inl (hf.associated_of_dvd hg h2)
    · exact Or.inr (hf.associated_of_dvd hfl h2)
  · rintro (h | h)
    · rw [curveIdeal, curveIdeal, Ideal.span_singleton_eq_span_singleton.2 h]
    · ext ⟨p, hp⟩
      rw [mem_curve, mem_curve, h.dvd_iff_dvd_left]
      constructor
      · intro h
        have := negArg_dvd h
        rwa [negArg_negArg, negArg_mem hp] at this
      · intro h
        have := negArg_dvd h
        rwa [negArg_mem hp] at this

lemma point3 (z w : Fin 2 → ℂ) : pointIdeal R3 z = pointIdeal R3 w ↔ w = z ∨ w = -z := by
  constructor
  · intro h
    have key : ∀ (p : A), p ∈ R3 → MvPolynomial.eval w p = MvPolynomial.eval z p := by
      intro p hp
      have hm : p - C (MvPolynomial.eval z p) ∈ R3 := R3.sub_mem hp (R3.algebraMap_mem _)
      have := (mem_point hm).1 (h ▸ (mem_point hm).2 (by simp))
      simpa [sub_eq_zero] using this
    have h1 := key _ xx
    have h2 := key _ yy
    have h3 := key _ xy
    simp only [map_pow, map_mul, eval_X] at h1 h2 h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with a | a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with b | b
    · left; ext i; fin_cases i <;> simp [a, b]
    · rw [a, b] at h3
      have : z 0 * z 1 = 0 := by linear_combination (-1 / 2) * h3
      rcases mul_eq_zero.1 this with c | c
      · right; ext i; fin_cases i <;> simp [a, b, c]
      · left; ext i; fin_cases i <;> simp [a, b, c]
    · rw [a, b] at h3
      have : z 0 * z 1 = 0 := by linear_combination (-1 / 2) * h3
      rcases mul_eq_zero.1 this with c | c
      · left; ext i; fin_cases i <;> simp [a, b, c]
      · right; ext i; fin_cases i <;> simp [a, b, c]
    · right; ext i; fin_cases i <;> simp [a, b]
  · rintro (rfl | rfl)
    · rfl
    · ext ⟨p, hp⟩
      rw [mem_point, mem_point, eval_negArg, negArg_mem hp]

lemma prime_line : Irreducible (X 0 - X 1 : A) := by
  have := irr_line (-X 1) (by simp)
  rwa [← sub_eq_add_neg] at this

lemma curve4 (f g : A) (hf : Irreducible f) (hg : Irreducible g) :
    curveIdeal R4 f = curveIdeal R4 g ↔ Associated f g := by
  constructor
  · intro h
    have h1 : f ∣ (X 0 - X 1) * g :=
      (mem_curve (cond g)).1 (h ▸ (mem_curve (cond g)).2 ⟨_, mul_comm _ _⟩)
    have h2 : g ∣ (X 0 - X 1) * f :=
      (mem_curve (cond f)).1 (h ▸ (mem_curve (cond f)).2 ⟨_, mul_comm _ _⟩)
    rcases hf.prime.dvd_or_dvd h1 with h1 | h1
    · rcases hg.prime.dvd_or_dvd h2 with h2 | h2
      · exact (hf.associated_of_dvd prime_line h1).trans
          (hg.associated_of_dvd prime_line h2).symm
      · exact (hg.associated_of_dvd hf h2).symm
    · exact hf.associated_of_dvd hg h1
  · intro h
    rw [curveIdeal, curveIdeal, Ideal.span_singleton_eq_span_singleton.2 h]

lemma point4 (z w : Fin 2 → ℂ) :
    pointIdeal R4 z = pointIdeal R4 w ↔ w = z ∨ (z 0 = z 1 ∧ w = -z) := by
  constructor
  · intro h
    have h3 : pointIdeal R3 z = pointIdeal R3 w := by
      ext ⟨p, hp⟩
      have := SetLike.ext_iff.1 h ⟨p, R34 hp⟩
      rw [mem_point, mem_point] at this
      rw [mem_point, mem_point, this]
    rcases (point3 z w).1 h3 with h4 | h4
    · exact Or.inl h4
    · right
      refine ⟨?_, h4⟩
      have hm : (X 0 - X 1 : A) - C (z 0 - z 1) ∈ R4 := R4.sub_mem dd (R4.algebraMap_mem _)
      have := (mem_point hm).1 (h ▸ (mem_point hm).2 (by simp))
      rw [h4] at this
      simp at this
      linear_combination (-1 / 2) * this
  · rintro (rfl | ⟨h0, rfl⟩)
    · rfl
    · have key : ∀ p ∈ R4, MvPolynomial.eval (-z) p = MvPolynomial.eval z p := by
        intro p hp
        refine Algebra.adjoin_induction
          (p := fun x _ => MvPolynomial.eval (-z) x = MvPolynomial.eval z x) ?_ ?_ ?_ ?_ hp
        · rintro x (rfl | rfl | rfl | rfl) <;> simp [h0]
        · intro r; simp [MvPolynomial.algebraMap_eq]
        · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
        · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
      ext ⟨p, hp⟩
      rw [mem_point, mem_point, key p hp]


end W6P386592

open W6P386592
open MvPolynomial
open OMA.S_mo_386592_c2

theorem OMA.solution : type_of% @OMA.S_mo_386592_c2.main := by
  have h3 := list_of_integral R3 (int_of R3 le_rfl)
  have h4 := list_of_integral R4 (int_of R4 R34)
  exact ⟨list_of_integral, ⟨h3, curve3, point3⟩, ⟨h4, curve4, point4⟩⟩
