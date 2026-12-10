import OMAStatements.S_mo_428504
import Mathlib

namespace W268c
open Finset
noncomputable section

abbrev Ex (n : ℕ) := OMA.S_mo_428504.Exponent n
abbrev Ed (n : ℕ) := OMA.S_mo_428504.Edge n

def poly {n : ℕ} (R : Type) [CommSemiring R] (L : List (Ex n)) : MvPolynomial (Ed n) R :=
  (L.map fun z => MvPolynomial.monomial z (1 : R)).sum

variable {n : ℕ} {R : Type} [CommSemiring R]

@[simp] lemma poly_nil : poly R ([] : List (Ex n)) = 0 := by simp [poly]

@[simp] lemma poly_cons (z : Ex n) (L : List (Ex n)) :
    poly R (z :: L) = MvPolynomial.monomial z 1 + poly R L := by simp [poly]

lemma poly_append (l r : List (Ex n)) : poly R (l ++ r) = poly R l + poly R r := by
  simp [poly]

lemma poly_map_add (a : Ex n) (L : List (Ex n)) :
    poly R (L.map (a + ·)) = MvPolynomial.monomial a 1 * poly R L := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, poly_cons, ih, mul_add, MvPolynomial.monomial_mul, mul_one]

lemma poly_combine (l r : List (Ex n)) :
    poly R (OMA.S_mo_428504.combine l r) = poly R l * poly R r := by
  unfold OMA.S_mo_428504.combine
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons, poly_append, ih, poly_map_add, poly_cons, add_mul]

lemma poly_productRows (ls : List (List (Ex n))) :
    poly R (OMA.S_mo_428504.productRows ls) = (ls.map (poly R)).prod := by
  induction ls with
  | nil =>
    simp only [OMA.S_mo_428504.productRows, poly_cons, poly_nil, add_zero, List.map_nil,
      List.prod_nil]
    rfl
  | cons l ls ih =>
    rw [OMA.S_mo_428504.productRows, poly_combine, ih, List.map_cons, List.prod_cons]

lemma coeff_poly [CharZero R] (z : Ex n) (L : List (Ex n)) :
    MvPolynomial.coeff z (poly R L) = (L.count z : R) := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [poly_cons, MvPolynomial.coeff_add, ih, MvPolynomial.coeff_monomial, List.count_cons]
    by_cases h : u = z
    · subst h; simp; ring
    · simp [h]

lemma poly_positiveRows (S : Finset (OMA.S_mo_428504.VertexSet n)) (k : ℕ) :
    poly R (OMA.S_mo_428504.positiveRows S k) =
      (∏ U ∈ insert Finset.univ S, poly R (OMA.S_mo_428504.matchingRows U)) ^ k := by
  unfold OMA.S_mo_428504.positiveRows
  rw [poly_productRows, List.map_replicate, List.prod_replicate, poly_productRows, List.map_map,
    Finset.prod_map_toList]
  rfl

lemma aeval_poly_matchingRows [Algebra R ℂ] (w : Ed n → ℂ) (U : OMA.S_mo_428504.VertexSet n) :
    MvPolynomial.aeval w (poly R (OMA.S_mo_428504.matchingRows U)) =
      OMA.S_mo_428504.weight w U := by
  unfold poly OMA.S_mo_428504.matchingRows OMA.S_mo_428504.weight
  rw [List.map_map, Finset.sum_map_toList, map_sum]
  apply Finset.sum_congr rfl
  intro M _
  simp only [Function.comp, OMA.S_mo_428504.matchingExponent]
  rw [MvPolynomial.monomial_sum_one, map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [← MvPolynomial.X, MvPolynomial.aeval_X]

lemma coeff_mul_poly [CharZero R] (g : MvPolynomial (Ed n) R) (z : Ex n) (L : List (Ex n)) :
    MvPolynomial.coeff z (g * poly R L) =
      ∑ a ∈ g.support, MvPolynomial.coeff a g * ((L.map (a + ·)).count z : R) := by
  conv_lhs => rw [g.as_sum]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  have : MvPolynomial.monomial a (MvPolynomial.coeff a g) =
      MvPolynomial.C (MvPolynomial.coeff a g) * MvPolynomial.monomial a (1 : R) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [this, mul_assoc, MvPolynomial.coeff_C_mul, ← poly_map_add, coeff_poly]

def polyOf (c : Ex n →₀ ℚ) : MvPolynomial (Ed n) ℚ := c.sum fun a q => MvPolynomial.monomial a q

lemma coeff_polyOf_mul (c : Ex n →₀ ℚ) (z : Ex n) (L : List (Ex n)) :
    MvPolynomial.coeff z (polyOf c * poly ℚ L) =
      c.sum fun a q => q * ((L.map (a + ·)).count z : ℚ) := by
  unfold polyOf Finsupp.sum
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  have : MvPolynomial.monomial a (c a) =
      MvPolynomial.C (c a) * MvPolynomial.monomial a (1 : ℚ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  beta_reduce
  rw [this, mul_assoc, MvPolynomial.coeff_C_mul, ← poly_map_add, coeff_poly]

lemma easy (S : Finset (OMA.S_mo_428504.VertexSet n)) (k : ℕ) (h : OMA.S_mo_428504.realizes S) :
    ¬ OMA.S_mo_428504.trade S k := by
  classical
  obtain ⟨w, hw0, hS⟩ := h
  rintro ⟨c, hc⟩
  have hid : poly ℚ (OMA.S_mo_428504.positiveRows S k) =
      ∑ U : OMA.S_mo_428504.Bad S, polyOf (c U) * poly ℚ (OMA.S_mo_428504.matchingRows U.val) := by
    ext z
    rw [coeff_poly, hc z, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [coeff_polyOf_mul]
  have h2 := congrArg (MvPolynomial.aeval (R := ℚ) w) hid
  rw [poly_positiveRows, map_pow, map_prod, map_sum] at h2
  have hR : ∑ U : OMA.S_mo_428504.Bad S, (MvPolynomial.aeval w)
      (polyOf (c U) * poly ℚ (OMA.S_mo_428504.matchingRows U.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro U _
    rw [map_mul, aeval_poly_matchingRows]
    have hU := U.prop
    rw [Finset.mem_sdiff] at hU
    have : OMA.S_mo_428504.weight w U.val = 0 := by
      by_contra hne
      apply hU.2
      have hm : (U.val) ∈ (OMA.S_mo_428504.admissible n).filter
          (fun V => OMA.S_mo_428504.weight w V ≠ 0) := Finset.mem_filter.2 ⟨hU.1, hne⟩
      rw [← hS] at hm
      exact hm
    rw [this, mul_zero]
  rw [hR] at h2
  refine pow_ne_zero k ?_ h2
  rw [Finset.prod_ne_zero_iff]
  intro U hU
  rw [aeval_poly_matchingRows]
  rcases Finset.mem_insert.1 hU with h | h
  · rw [h]; exact hw0
  · rw [hS, Finset.mem_filter] at h
    exact h.2

end
end W268c

namespace W268c
open Finset
noncomputable section

lemma exists_pi : ∃ π : ℂ →ₗ[ℚ] ℚ, π 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

lemma hard {n : ℕ} (S : Finset (OMA.S_mo_428504.VertexSet n))
    (hsub : S ⊆ OMA.S_mo_428504.admissible n) (hnr : ¬ OMA.S_mo_428504.realizes S) :
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → OMA.S_mo_428504.trade S k := by
  classical
  let P : OMA.S_mo_428504.VertexSet n → MvPolynomial (Ed n) ℂ :=
    fun U => poly ℂ (OMA.S_mo_428504.matchingRows U)
  let I : Ideal (MvPolynomial (Ed n) ℂ) :=
    Ideal.span (Set.range fun U : OMA.S_mo_428504.Bad S => P U.val)
  let F := ∏ U ∈ insert Finset.univ S, P U
  have hF : F ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    by_contra hne
    apply hnr
    have hne' : ∏ U ∈ insert Finset.univ S, OMA.S_mo_428504.weight x U ≠ 0 := by
      have : MvPolynomial.aeval x F = ∏ U ∈ insert Finset.univ S, OMA.S_mo_428504.weight x U := by
        simp only [F, map_prod, P, aeval_poly_matchingRows]
      rw [← this]; exact hne
    rw [Finset.prod_ne_zero_iff] at hne'
    refine ⟨x, hne' _ (Finset.mem_insert_self _ _), ?_⟩
    ext U
    rw [Finset.mem_filter]
    constructor
    · intro hU
      exact ⟨hsub hU, hne' U (Finset.mem_insert_of_mem hU)⟩
    · rintro ⟨hUa, hUw⟩
      by_contra hUS
      apply hUw
      have hmem : P U ∈ I := Ideal.subset_span
        ⟨⟨U, Finset.mem_sdiff.2 ⟨hUa, hUS⟩⟩, rfl⟩
      have := hx _ hmem
      simpa [P, aeval_poly_matchingRows] using this
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hF
  obtain ⟨k0, hk0⟩ := hF
  refine ⟨k0, fun k hk => ?_⟩
  have hFk : F ^ k ∈ I := by
    have : F ^ k = F ^ (k - k0) * F ^ k0 := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this]; exact Ideal.mul_mem_left _ _ hk0
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hFk
  obtain ⟨π, hπ⟩ := exists_pi
  refine ⟨fun U => Finsupp.onFinset (g U).support (fun a => π (MvPolynomial.coeff a (g U))) ?_, ?_⟩
  · intro a ha
    by_contra h
    rw [MvPolynomial.notMem_support_iff] at h
    rw [h, map_zero] at ha
    exact ha rfl
  intro z
  have hc := congrArg (MvPolynomial.coeff z) hg
  rw [MvPolynomial.coeff_sum] at hc
  have hL : MvPolynomial.coeff z (F ^ k) =
      ((OMA.S_mo_428504.positiveRows S k).count z : ℂ) := by
    rw [← coeff_poly, poly_positiveRows]
  rw [hL] at hc
  simp only [P, coeff_mul_poly] at hc
  have h2 := congrArg π hc
  have hcast : ∀ m : ℕ, π (m : ℂ) = (m : ℚ) := by
    intro m
    have : (m : ℂ) = m • (1 : ℂ) := by simp
    rw [this, map_nsmul, hπ]; simp
  rw [hcast] at h2
  rw [← h2, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finsupp.onFinset_sum _ (fun a => by simp), map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have : MvPolynomial.coeff a (g U) *
      ((List.map (fun x => a + x) (OMA.S_mo_428504.matchingRows U.val)).count z : ℂ) =
      ((List.map (fun x => a + x) (OMA.S_mo_428504.matchingRows U.val)).count z) •
        MvPolynomial.coeff a (g U) := by
    rw [nsmul_eq_mul, mul_comm]
  rw [this, map_nsmul, nsmul_eq_mul, mul_comm]

end
end W268c

open W268c in
theorem OMA.solution : type_of% @OMA.S_mo_428504.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n S
    constructor
    · intro h
      refine ⟨?_, fun k => easy S k h⟩
      obtain ⟨w, _, hS⟩ := h
      rw [hS]; exact Finset.filter_subset _ _
    · rintro ⟨hsub, hk⟩
      by_contra hnr
      obtain ⟨k0, hk0⟩ := hard S hsub hnr
      exact hk k0 (hk0 k0 le_rfl)
  · intro n
    let kS : Finset (OMA.S_mo_428504.VertexSet n) → ℕ := fun S =>
      if h : S ⊆ OMA.S_mo_428504.admissible n ∧ ¬ OMA.S_mo_428504.realizes S then
        Classical.choose (hard S h.1 h.2) else 0
    refine ⟨Finset.univ.sup kS, fun S => ?_⟩
    constructor
    · intro h
      refine ⟨?_, easy S _ h⟩
      obtain ⟨w, _, hS⟩ := h
      rw [hS]; exact Finset.filter_subset _ _
    · rintro ⟨hsub, hk⟩
      by_contra hnr
      have h : S ⊆ OMA.S_mo_428504.admissible n ∧ ¬ OMA.S_mo_428504.realizes S := ⟨hsub, hnr⟩
      apply hk
      apply Classical.choose_spec (hard S h.1 h.2)
      have : kS S ≤ Finset.univ.sup kS := Finset.le_sup (Finset.mem_univ S)
      simp only [kS, dif_pos h] at this
      exact this
