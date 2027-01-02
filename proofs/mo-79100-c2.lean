import OMAStatements.S_mo_79100_c2
import Mathlib

namespace LocInter
open scoped TensorProduct Polynomial
open OMA.S_mo_79100_c2

section
variable {A : Type} [CommRing A] (p q : Ideal A) [p.IsPrime] [q.IsPrime]

lemma disj_iff (p s : Ideal A) [p.IsPrime] :
    Disjoint (p.primeCompl : Set A) (s : Set A) ↔ s ≤ p := by
  rw [Set.disjoint_left]
  constructor
  · intro h x hx
    by_contra hxp
    exact h hxp hx
  · intro h x hx hxs
    exact hx (h hxs)

lemma under_prime (Q : Ideal (Inter A p q)) (hQ : Q.IsPrime) :
    (Q.comap (algebraMap A (Inter A p q))).IsPrime ∧ Q.comap (algebraMap A (Inter A p q)) ≤ p ∧
      Q.comap (algebraMap A (Inter A p q)) ≤ q := by
  refine ⟨Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro x hx
    by_contra hxp
    apply hQ.ne_top
    apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hx)
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Inter A p q)]
    exact (IsLocalization.map_units (Localization.AtPrime p) (⟨x, hxp⟩ : p.primeCompl)).map _
  · intro x hx
    by_contra hxp
    apply hQ.ne_top
    apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hx)
    have : algebraMap A (Inter A p q) x =
        (Algebra.TensorProduct.includeRight : Localization.AtPrime q →ₐ[A] Inter A p q)
          (algebraMap A (Localization.AtPrime q) x) := by
      rw [AlgHom.commutes]
    rw [this]
    exact (IsLocalization.map_units (Localization.AtPrime q) (⟨x, hxp⟩ : q.primeCompl)).map _

lemma exists_over (r : Ideal A) (hr : r.IsPrime) (hp : r ≤ p) (hq : r ≤ q) :
    ∃ Q : Ideal (Inter A p q), Q.IsPrime ∧ Q.comap (algebraMap A (Inter A p q)) = r := by
  set P : Ideal (Localization.AtPrime p) := r.map (algebraMap A (Localization.AtPrime p)) with hP
  have hd := (disj_iff p r).2 hp
  have hPp : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ r hr hd
  have hPc : P.comap (algebraMap A (Localization.AtPrime p)) = r :=
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl _ hr hd
  let M := Algebra.algebraMapSubmonoid (Localization.AtPrime p) q.primeCompl
  have hd' : Disjoint (M : Set (Localization.AtPrime p)) (P : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxP
    have : x ∈ P.comap (algebraMap A (Localization.AtPrime p)) := hxP
    rw [hPc] at this
    exact hx (hq this)
  refine ⟨P.map (algebraMap _ (Inter A p q)),
    IsLocalization.isPrime_of_isPrime_disjoint M _ P hPp hd', ?_⟩
  rw [IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Inter A p q), ← Ideal.comap_comap]
  have := IsLocalization.under_map_of_isPrime_disjoint M (Inter A p q) hPp hd'
  rw [Ideal.under_def] at this
  rw [this, hPc]

lemma le_of_under_le (Q Q' : Ideal (Inter A p q))
    (h : Q.comap (algebraMap A (Inter A p q)) ≤ Q'.comap (algebraMap A (Inter A p q))) :
    Q ≤ Q' := by
  let M := Algebra.algebraMapSubmonoid (Localization.AtPrime p) q.primeCompl
  rw [IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Inter A p q), ← Ideal.comap_comap,
    ← Ideal.comap_comap] at h
  have h1 := (IsLocalization.orderEmbedding p.primeCompl (Localization.AtPrime p)).le_iff_le.1 h
  exact (IsLocalization.orderEmbedding M (Inter A p q)).le_iff_le.1 h1

lemma local_iff : IsLocalRing (Inter A p q) ↔
    ∃ r : Ideal A, r.IsPrime ∧ r ≤ p ∧ r ≤ q ∧ ∀ s : Ideal A, s.IsPrime → s ≤ p → s ≤ q → s ≤ r := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := under_prime p q (IsLocalRing.maximalIdeal (Inter A p q)) inferInstance
    refine ⟨_, h1, h2, h3, fun s hs hsp hsq => ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := exists_over p q s hs hsp hsq
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hQ.ne_top)
  · rintro ⟨r, hr, hp, hq, hmax⟩
    obtain ⟨Q, hQ, rfl⟩ := exists_over p q r hr hp hq
    have key : ∀ m : Ideal (Inter A p q), m.IsMaximal → m = Q := by
      intro m hm
      obtain ⟨h1, h2, h3⟩ := under_prime p q m hm.isPrime
      exact hm.eq_of_le hQ.ne_top (le_of_under_le p q m Q (hmax _ h1 h2 h3))
    obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    exact IsLocalRing.of_unique_max_ideal ⟨m, hm, fun m' hm' => (key m' hm').trans (key m hm).symm⟩

end

section plane
variable {K : Type} [Field K]
open Polynomial

lemma mem_point (a b : K) (f : K[X][X]) : f ∈ pointIdeal K a b ↔ (f.eval (C b)).eval a = 0 := Iff.rfl

/-- No prime that lies under two points with different first coordinates contains all common primes. -/
lemma no_max (a b c d : K) (hac : a ≠ c) (r : Ideal K[X][X]) (hr : r.IsPrime)
    (h1 : r ≤ pointIdeal K a b) (h2 : r ≤ pointIdeal K c d)
    (hmax : ∀ s : Ideal K[X][X], s.IsPrime → s ≤ pointIdeal K a b → s ≤ pointIdeal K c d → s ≤ r) :
    False := by
  have hac' : a - c ≠ 0 := sub_ne_zero.2 hac
  have key : ∀ f : K[X], f.eval a = b → f.eval c = d → (X - C f : K[X][X]) ∈ r := by
    intro f hf hf'
    have hpr : (Ideal.span {(X - C f : K[X][X])}).IsPrime :=
      (Ideal.span_singleton_prime (X_sub_C_ne_zero f)).2 (prime_X_sub_C f)
    apply hmax _ hpr _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem, mem_point]; simp [hf]
    · rw [Ideal.span_singleton_le_iff_mem, mem_point]; simp [hf']
  let f : K[X] := C ((b - d) / (a - c)) * (X - C a) + C b
  have hf : f.eval a = b := by simp [f]
  have hf' : f.eval c = d := by simp [f]; field_simp; ring
  have k1 := key f hf hf'
  have k2 := key (f + (X - C a) * (X - C c)) (by simp [hf]) (by simp [hf'])
  have k3 : (C (X - C a) * C (X - C c) : K[X][X]) ∈ r := by
    have := r.sub_mem k1 k2
    convert this using 1
    simp only [map_add, map_mul]; ring
  rcases hr.mem_or_mem k3 with h | h
  · have := (mem_point _ _ _).1 (h2 h)
    simp at this
    exact hac' (by linear_combination -this)
  · have := (mem_point _ _ _).1 (h1 h)
    simp at this
    exact hac' this

lemma mem_point_swap (a b : K) (f : K[X][X]) :
    Bivariate.swap (R := K) f ∈ pointIdeal K a b ↔ f ∈ pointIdeal K b a := by
  have : ∀ (x y : K) (g : K[X][X]), g ∈ pointIdeal K x y ↔ aevalAeval x y g = 0 := by
    intro x y g
    rw [mem_point]
    have e : aevalAeval x y g = (g.eval (C y)).eval x := by
      induction g using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq]; simp
      | monomial n f => simp [← C_mul_X_pow_eq_monomial, aevalAeval, coe_aeval_eq_eval]
    rw [e]
  rw [this, this, Bivariate.aevalAeval_swap]

lemma plane_not (a b c d : K) (h : (a, b) ≠ (c, d)) :
    ¬ ∃ r : Ideal K[X][X], r.IsPrime ∧ r ≤ pointIdeal K a b ∧ r ≤ pointIdeal K c d ∧
      ∀ s : Ideal K[X][X], s.IsPrime → s ≤ pointIdeal K a b → s ≤ pointIdeal K c d → s ≤ r := by
  rintro ⟨r, hr, h1, h2, hmax⟩
  by_cases hac : a = c
  · have hbd : b ≠ d := by rintro rfl; exact h (by rw [hac])
    let e : K[X][X] →+* K[X][X] := (Bivariate.swap (R := K) : K[X][X] →+* K[X][X])
    have he : ∀ g, e (e g) = g := Bivariate.swap_swap_apply
    have hem : ∀ x y g, e g ∈ pointIdeal K x y ↔ g ∈ pointIdeal K y x := mem_point_swap
    refine no_max b a d c hbd (r.comap e) (Ideal.comap_isPrime _ _) ?_ ?_ ?_
    · intro g hg; exact (hem _ _ _).1 (h1 hg)
    · intro g hg; exact (hem _ _ _).1 (h2 hg)
    · intro s hs hs1 hs2 g hg
      have : s.comap e ≤ r := hmax _ (Ideal.comap_isPrime _ _)
        (fun x hx => (hem _ _ _).1 (hs1 hx)) (fun x hx => (hem _ _ _).1 (hs2 hx))
      exact this (show e (e g) ∈ s by rw [he]; exact hg)
  · exact no_max a b c d hac r hr h1 h2 hmax

end plane
end LocInter

open LocInter OMA.S_mo_79100_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_79100_c2.main := by
  refine ⟨fun A _ p q _ _ => local_iff p q, fun A _ _ _ p q hp hq => ?_, fun K _ a b c d h => ?_⟩
  · rw [local_iff]
    by_cases hpq : p ≤ q
    · exact ⟨p, hp, le_rfl, hpq, fun s _ h _ => h⟩
    by_cases hqp : q ≤ p
    · exact ⟨q, hq, hqp, le_rfl, fun s _ _ h => h⟩
    refine ⟨⊥, Ideal.isPrime_bot, bot_le, bot_le, fun s hs h1 h2 => ?_⟩
    by_contra hne
    have hs0 : s ≠ ⊥ := fun h => hne h.le
    have hm : s.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hs0 hs
    have e1 := hm.eq_of_le hp.ne_top h1
    exact hpq (e1 ▸ h2)
  · rw [local_iff]
    exact plane_not a b c d h
