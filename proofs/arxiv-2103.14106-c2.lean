import OMAStatements.S_arxiv_2103_14106_c2
import Mathlib

namespace EGHLin
open OMA.S_arxiv_2103_14106_c2 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

noncomputable def lin (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ j, C (A i j) * X j

lemma lin_hom (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : (lin A i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (isHomogeneous_C (Fin n) (A i j)).mul (isHomogeneous_X K j)

noncomputable def sub (A : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (lin A)

lemma sub_comp (A B : Matrix (Fin n) (Fin n) K) (h : B * A = 1) :
    (sub A).comp (sub B) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, sub, aeval_X, AlgHom.id_apply]
  rw [lin, map_sum]
  simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
  simp only [lin, Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp

lemma sub_hom (A : Matrix (Fin n) (Fin n) K) {p : MvPolynomial (Fin n) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (sub A p).IsHomogeneous d := by
  have := hp.aeval (lin A) (lin_hom A)
  rwa [one_mul] at this

lemma sub_comp_hom (A : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n) K) (d : ℕ) :
    sub A (homogeneousComponent d p) = homogeneousComponent d (sub A p) := by
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  have h : ∀ i, homogeneousComponent d (sub A (homogeneousComponent i p)) =
      if d = i then sub A (homogeneousComponent i p) else 0 := fun i =>
    homogeneousComponent_of_mem (sub_hom A (homogeneousComponent_isHomogeneous i p))
  simp only [h]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simpa [Nat.lt_succ_iff] using hd

/-- The linear change of variables. -/
theorem core (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) (a : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : IsHomog I)
    (h : ∀ i, lin A i ^ a i ∈ I) : HasPowersModel a I := by
  obtain ⟨B, hAB, hBA⟩ := isUnit_iff_exists.1 hA
  let E : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
    AlgEquiv.ofAlgHom (sub A) (sub B) (sub_comp A B hBA) (sub_comp B A hAB)
  have hE : ∀ p, E p = sub A p := fun _ => rfl
  have hEs : ∀ p, E.symm p = sub B p := fun _ => rfl
  refine ⟨I.comap (sub A), ?_, fun i => ?_, fun i => ?_⟩
  · intro p hp d
    rw [Ideal.mem_comap, sub_comp_hom]
    exact hI _ hp d
  · rw [Ideal.mem_comap, map_pow, sub, aeval_X]
    exact h i
  · let e : homogeneousSubmodule (Fin n) K i ≃ₗ[K] homogeneousSubmodule (Fin n) K i :=
      E.toLinearEquiv.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ (by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact sub_hom A hq
        · intro hp
          exact ⟨sub B p, sub_hom B hp, E.apply_symm_apply p⟩))
    have he : ∀ q, (e q : MvPolynomial (Fin n) K) = sub A q := fun _ => rfl
    refine LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ e ?_)
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      change sub A (e.symm p : MvPolynomial (Fin n) K) ∈ I
      rw [← he, e.apply_symm_apply]
      exact hp

lemma lin_of_hom {l : MvPolynomial (Fin n) K} (hl : l.IsHomogeneous 1) :
    l = ∑ j, C (coeff (Finsupp.single j 1) l) * X j := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases hm : m.degree = 1
  · obtain ⟨j, rfl⟩ : ∃ j, m = Finsupp.single j 1 := by
      obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff m).1 (by rw [← hm]; rfl)
      exact ⟨j, hj⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      exact hb ((Finsupp.single_left_inj one_ne_zero).1 h)
    · simp
  · rw [hl.coeff_eq_zero (by rwa [Finsupp.degree] at hm ⊢)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, mul_zero]
    rintro rfl
    exact hm (by simp)

theorem part1 (a : Fin n → ℕ) (I : Ideal (MvPolynomial (Fin n) K))
    (l : Fin n → MvPolynomial (Fin n) K) (hI : IsHomog I)
    (hl : ∀ i, (l i).IsHomogeneous 1) (hli : LinearIndependent K l) (h : ∀ i, l i ^ a i ∈ I) :
    HasPowersModel a I := by
  let A : Matrix (Fin n) (Fin n) K := fun i j => coeff (Finsupp.single j 1) (l i)
  have hA : ∀ i, lin A i = l i := fun i => (lin_of_hom (hl i)).symm
  refine core A ?_ a I hI fun i => by rw [hA]; exact h i
  rw [← Matrix.linearIndependent_rows_iff_isUnit]
  let T : (Fin n → K) →ₗ[K] MvPolynomial (Fin n) K := Fintype.linearCombination K X
  refine LinearIndependent.of_comp T ?_
  have : T ∘ A.row = l := by
    funext i
    rw [← hA i, lin]
    change Fintype.linearCombination K X (A i) = _
    simp [Fintype.linearCombination_apply, smul_eq_C_mul]
  rwa [this]

/-! Binary quadrics. -/

noncomputable def qf (a b c : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2

noncomputable def lf (p q : K) : MvPolynomial (Fin 2) K := C p * X 0 + C q * X 1

lemma qf_of_hom {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous 2) : ∃ a b c, f = qf a b c := by
  refine ⟨coeff (Finsupp.single 0 2) f, coeff (Finsupp.single 0 1 + Finsupp.single 1 1) f,
    coeff (Finsupp.single 1 2) f, ?_⟩
  have e : ∀ a b c : K, qf a b c = monomial (Finsupp.single 0 2) a +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b + monomial (Finsupp.single 1 2) c := by
    intro a b c
    have h1 : (monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b : MvPolynomial (Fin 2) K) =
        C b * (X 0 * X 1) := by
      rw [X, X, monomial_mul, C_mul_monomial]; simp
    rw [h1, qf, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, C_mul_monomial]; simp
  rw [e]
  ext m
  simp only [coeff_add, coeff_monomial]
  by_cases hm : m 0 + m 1 = 2
  · have h3 : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
    rcases h3 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : m = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h0, h1]
      subst this
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
    · have : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      subst this
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
    · have : m = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0, h1]
      subst this
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
  · rw [hf.coeff_eq_zero (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; exact hm)]
    rw [if_neg, if_neg, if_neg, add_zero, add_zero]
    all_goals rintro rfl; simp at hm

/-- A binary quadratic form with vanishing discriminant is a square. -/
lemma square [IsAlgClosed K] (u v w : K) (h : v ^ 2 = 4 * u * w) : ∃ p q : K, qf u v w = lf p q ^ 2 := by
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) two_pos
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have key : ∀ q' : K, q' ^ 2 = w → v = 2 * p * q' → qf u v w = lf p q' ^ 2 := by
    intro q' h1 h2
    rw [h2, ← h1, ← hp]
    simp only [qf, lf, map_mul, map_pow, map_ofNat]
    ring
  have h1 : (v - 2 * p * q) * (v + 2 * p * q) = 0 := by
    linear_combination h - 4 * q ^ 2 * hp - 4 * u * hq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ⟨p, q, key q hq (by linear_combination h2)⟩
  · exact ⟨p, -q, key (-q) (by rw [neg_sq, hq]) (by linear_combination h2)⟩

/-- A pencil of binary quadratic forms contains a square. -/
lemma pencil [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (a b c a' b' c' : K) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ p q : K, C s * qf a b c + C t * qf a' b' c' = lf p q ^ 2 := by
  have hadd : ∀ s t : K, C s * qf a b c + C t * qf a' b' c' =
      qf (s * a + t * a') (s * b + t * b') (s * c + t * c') := by
    intro s t; simp only [qf, map_add, map_mul]; ring
  by_cases hA : b ^ 2 - 4 * a * c = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [hadd]
    exact square _ _ _ (by linear_combination hA)
  · set A := b ^ 2 - 4 * a * c with hAd
    set B := 2 * b * b' - 4 * (a * c' + a' * c) with hB
    set D := b' ^ 2 - 4 * a' * c' with hD
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - 4 * A * D) (n := 2) two_pos
    refine ⟨(-B + δ), 2 * A, Or.inr (mul_ne_zero h2 hA), ?_⟩
    rw [hadd]
    refine square _ _ _ ?_
    have : A * (-B + δ) ^ 2 + B * (-B + δ) * (2 * A) + D * (2 * A) ^ 2 = 0 := by
      linear_combination A * hδ
    rw [hAd, hB, hD] at this
    linear_combination this

lemma lf_not_unit {p q : K} {x : MvPolynomial (Fin 2) K} (h : lf p q * x = 1) : False := by
  have := congrArg (eval (fun _ => (0 : K))) h
  simp [lf] at this

/-- If the point where `l` vanishes is a zero of the quadratic form, then `l` divides it. -/
lemma dvd_of_zero {p q a b c : K} (hpq : p ≠ 0 ∨ q ≠ 0) (h : a * q ^ 2 - b * p * q + c * p ^ 2 = 0) :
    lf p q ∣ qf a b c := by
  have hu : ∀ x : K, x ≠ 0 → lf p q ∣ C x * qf a b c → lf p q ∣ qf a b c := by
    rintro x hx ⟨y, hy⟩
    refine ⟨C x⁻¹ * y, ?_⟩
    calc qf a b c = C (x⁻¹ * x) * qf a b c := by rw [inv_mul_cancel₀ hx, C_1, one_mul]
      _ = C x⁻¹ * (C x * qf a b c) := by rw [C_mul]; ring
      _ = _ := by rw [hy]; ring
  rcases hpq with hp | hq
  · refine hu (p ^ 2) (pow_ne_zero 2 hp) ⟨lf (a * p) (b * p - a * q), ?_⟩
    have h' : C (c * p ^ 2) = C (b * p * q - a * q ^ 2) := congrArg (C (σ := Fin 2)) (by linear_combination h)
    simp only [map_mul, map_sub, map_pow] at h'
    simp only [qf, lf, map_mul, map_sub, map_pow]
    linear_combination X 1 ^ 2 * h'
  · refine hu (q ^ 2) (pow_ne_zero 2 hq) ⟨lf (b * q - c * p) (c * q), ?_⟩
    have h' : C (a * q ^ 2) = C (b * p * q - c * p ^ 2) := congrArg (C (σ := Fin 2)) (by linear_combination h)
    simp only [map_mul, map_sub, map_pow] at h'
    simp only [qf, lf, map_mul, map_sub, map_pow]
    linear_combination X 0 ^ 2 * h'

/-- Two independent squares in the ideal finish the proof. -/
lemma finish (h2 : (2 : K) ≠ 0) (I : Ideal (MvPolynomial (Fin 2) K))
    (hI : IsHomog I) {p q a b c : K} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hl : lf p q ^ 2 ∈ I) (hk : qf a b c ∈ I) (hnd : ¬ lf p q ∣ qf a b c) :
    HasPowersModel (fun _ => 2) I := by
  have hγ : a * q ^ 2 - b * p * q + c * p ^ 2 ≠ 0 := fun h => hnd (dvd_of_zero hpq h)
  have hm : lf (2 * a * q - b * p) (b * q - 2 * c * p) ^ 2 ∈ I := by
    have : lf (2 * a * q - b * p) (b * q - 2 * c * p) ^ 2 =
        C (4 * (a * q ^ 2 - b * p * q + c * p ^ 2)) * qf a b c + C (b ^ 2 - 4 * a * c) * lf p q ^ 2 := by
      simp only [qf, lf, map_mul, map_sub, map_add, map_pow, map_ofNat]
      ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ hk) (I.mul_mem_left _ hl)
  refine core !![p, q; 2 * a * q - b * p, b * q - 2 * c * p] ?_ _ I hI fun i => ?_
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    intro h
    have : 2 * (a * q ^ 2 - b * p * q + c * p ^ 2) = 0 := by linear_combination -h
    exact (mul_ne_zero h2 hγ) this
  · fin_cases i
    · simpa [lin, Fin.sum_univ_two, lf] using hl
    · simpa [lin, Fin.sum_univ_two, lf] using hm

theorem part2 [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (I : Ideal (MvPolynomial (Fin 2) K))
    (f g : MvPolynomial (Fin 2) K) (hI : IsHomog I)
    (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous 2) (hf0 : f ≠ 0) (hreg : ∀ h, f ∣ g * h → f ∣ h)
    (hfI : f ∈ I) (hgI : g ∈ I) : HasPowersModel (fun _ => 2) I := by
  obtain ⟨a, b, c, rfl⟩ := qf_of_hom hf
  obtain ⟨a', b', c', rfl⟩ := qf_of_hom hg
  have hfu : ∀ x, qf a b c * x ≠ 1 := fun x h => by
    have := congrArg (eval (fun _ => (0 : K))) h
    simp [qf] at this
  obtain ⟨s, t, hst, p, q, hsq⟩ := pencil h2 a b c a' b' c'
  have hl : lf p q ^ 2 ∈ I := by
    rw [← hsq]; exact I.add_mem (I.mul_mem_left _ hfI) (I.mul_mem_left _ hgI)
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    have h0 : C s * qf a b c + C t * qf a' b' c' = 0 := by rw [hsq]; simp [lf]
    by_cases ht : t = 0
    · rw [ht, C_0, zero_mul, add_zero, mul_eq_zero] at h0
      exact (h0.resolve_right hf0 |> fun h => (hst.resolve_right (not_not.2 ht)) (C_eq_zero.1 h))
    · obtain ⟨x, hx⟩ := hreg 1 ⟨C (-(t⁻¹ * s)), by
        have h1 : (C t⁻¹ * C t : MvPolynomial (Fin 2) K) = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
        rw [C_neg, C_mul]
        linear_combination C t⁻¹ * h0 - qf a' b' c' * h1⟩
      exact hfu x hx.symm
  by_cases h1 : lf p q ∣ qf a b c
  · by_cases h3 : lf p q ∣ qf a' b' c'
    · exfalso
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h3
      obtain ⟨w, hw⟩ := hreg u ⟨v, by rw [hu, hv]; ring⟩
      have hu0 : u ≠ 0 := by rintro rfl; exact hf0 (by rw [hu, mul_zero])
      refine lf_not_unit (p := p) (q := q) (x := w) (mul_left_cancel₀ hu0 ?_)
      calc u * (lf p q * w) = (lf p q * u) * w := by ring
        _ = u * 1 := by rw [← hu, ← hw, mul_one]
    · exact finish h2 I hI hpq hl hgI h3
  · exact finish h2 I hI hpq hl hfI h1

end EGHLin

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K _ n a I l hI hl hli h
    exact EGHLin.part1 a I l hI hl hli h
  · intro K _ _ h2 I f g hI hf hg hf0 hreg hfI hgI
    exact EGHLin.part2 h2 I f g hI hf hg hf0 hreg hfI hgI
