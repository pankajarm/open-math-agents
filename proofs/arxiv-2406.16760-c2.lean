import OMAStatements.S_arxiv_2406_16760_c2
import Mathlib

namespace W24b
open MvPolynomial

variable {K : Type} [Field K] {p q r : ℕ}

abbrev S (p q : ℕ) : Type := Fin p ⊕ Fin q

/-- The bidegree. -/
def w : S p q → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

lemma weight_w (e : S p q →₀ ℕ) : Finsupp.weight w e = (∑ i, e (Sum.inl i), ∑ j, e (Sum.inr j)) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  ext <;> simp [w, Prod.fst_sum, Prod.snd_sum]

lemma comp_mul (f g : MvPolynomial (S p q) K) (m n : ℕ × ℕ) (hf : IsWeightedHomogeneous w f m) :
    weightedHomogeneousComponent w (n + m) (g * f) = weightedHomogeneousComponent w n g * f := by
  induction g using MvPolynomial.induction_on' with
  | monomial e c =>
    have h1 := isWeightedHomogeneous_monomial (R := K) w e c rfl
    by_cases h : Finsupp.weight w e = n
    · subst h
      rw [(h1.mul hf).weightedHomogeneousComponent_same, h1.weightedHomogeneousComponent_same]
    · rw [(h1.mul hf).weightedHomogeneousComponent_ne (n + m) (fun h' => h (add_right_cancel h').symm),
        h1.weightedHomogeneousComponent_ne n (Ne.symm h), zero_mul]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]

section
variable (f : Fin r → MvPolynomial (S p q) K)

noncomputable abbrev A := Algebra.adjoin K (Set.range f)

/-- The balanced monomials of small degree span all balanced polynomials over `K[f]`. -/
noncomputable def M (D : ℕ) : Submodule (A f) (MvPolynomial (S p q) K) :=
  Submodule.span (A f) ((fun e => monomial e 1) '' {e | ∃ d < D, Finsupp.weight w e = (d, d)})

lemma M_fg (D : ℕ) : (M f D).FG := by
  refine Submodule.fg_span (Set.Finite.image _ ?_)
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm (fun _ : S p q => D))).subset ?_
  rintro e ⟨d, hd, he⟩
  rw [weight_w, Prod.mk.injEq] at he
  intro s
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  rcases s with i | j
  · exact (Finset.single_le_sum (f := fun i => e (Sum.inl i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (by omega)
  · exact (Finset.single_le_sum (f := fun i => e (Sum.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (by omega)

lemma exists_big {n : ℕ} (a : Fin n → ℕ) (N : ℕ) (h : n * N < ∑ i, a i) : ∃ i, N ≤ a i := by
  by_contra! hc
  have : ∑ i, a i ≤ ∑ _i : Fin n, N := Finset.sum_le_sum fun i _ => (hc i).le
  simp at this; omega

lemma C_smul_mem (D : ℕ) (c : K) {g : MvPolynomial (S p q) K} (h : g ∈ M f D) : C c * g ∈ M f D := by
  have := (M f D).smul_mem (algebraMap K (A f) c) h
  rwa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, algebraMap_eq] at this

lemma balanced_mem (hf : ∀ k, IsWeightedHomogeneous w (f k) (1, 1)) (N : ℕ)
    (hN : ∀ i j, (X (Sum.inl i) * X (Sum.inr j)) ^ N ∈ Ideal.span (Set.range f)) (d : ℕ) :
    ∀ g : MvPolynomial (S p q) K, IsWeightedHomogeneous w g (d, d) → g ∈ M f ((p + q) * N + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro g hg
  rw [g.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hwe : Finsupp.weight w e = (d, d) := hg (mem_support_iff.1 he)
  rw [show monomial e (coeff e g) = C (coeff e g) * monomial e 1 by rw [C_mul_monomial, mul_one]]
  refine C_smul_mem f _ _ ?_
  by_cases hd : d < (p + q) * N + 1
  · exact Submodule.subset_span ⟨e, ⟨d, hd, hwe⟩, rfl⟩
  have hmem : (monomial e 1 : MvPolynomial (S p q) K) ∈ Ideal.span (Set.range f) := by
    have h2 := hwe
    rw [weight_w, Prod.mk.injEq] at h2
    have hb : (p + q) * N = p * N + q * N := add_mul _ _ _
    obtain ⟨i, hi⟩ := exists_big (fun i => e (Sum.inl i)) N (by omega)
    obtain ⟨j, hj⟩ := exists_big (fun j => e (Sum.inr j)) N (by omega)
    have hle : Finsupp.single (Sum.inl i) N + Finsupp.single (Sum.inr j) N ≤ e := by
      intro s
      rcases s with a | b
      · by_cases h : i = a
        · subst h; simpa using hi
        · simp [h]
      · by_cases h : j = b
        · subst h; simpa using hj
        · simp [h]
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    have : (monomial (Finsupp.single (Sum.inl i) N + Finsupp.single (Sum.inr j) N + e') 1 : MvPolynomial (S p q) K)
        = (X (Sum.inl i) * X (Sum.inr j)) ^ N * monomial e' 1 := by
      rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, one_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_right _ _ (hN i j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  have hd1 : ((d - 1, d - 1) : ℕ × ℕ) + (1, 1) = (d, d) := by
    ext <;> simp <;> omega
  have h3 := (isWeightedHomogeneous_monomial (R := K) w e 1 hwe).weightedHomogeneousComponent_same
  rw [← hc, map_sum] at h3
  rw [← hc, ← h3]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [smul_eq_mul, ← hd1, comp_mul _ _ _ _ (hf k)]
  have := (M f ((p + q) * N + 1)).smul_mem (⟨f k, Algebra.subset_adjoin ⟨k, rfl⟩⟩ : A f)
    (ih (d - 1) (by omega) _ (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (d - 1, d - 1) (c k)))
  rw [Algebra.smul_def] at this
  rw [mul_comm (weightedHomogeneousComponent _ _ _)]
  exact this

lemma prod_integral (hf : ∀ k, IsWeightedHomogeneous w (f k) (1, 1)) (N : ℕ)
    (hN : ∀ i j, (X (Sum.inl i) * X (Sum.inr j)) ^ N ∈ Ideal.span (Set.range f)) (i : Fin p) (j : Fin q) :
    IsIntegral (A f) (X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S p q) K) := by
  have h1 : (1 : MvPolynomial (S p q) K) ∈ M f ((p + q) * N + 1) :=
    balanced_mem f hf N hN 0 1 (isWeightedHomogeneous_one K w)
  refine isIntegral_of_smul_mem_submodule (M f ((p + q) * N + 1)) ?_ (M_fg f _) _ ?_
  · intro h
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro g hg
    rw [M] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, ⟨d, -, he⟩, rfl⟩ := hx
      refine balanced_mem f hf N hN (1 + d) _ ?_
      have h2 := ((isWeightedHomogeneous_X K w (Sum.inl i)).mul (isWeightedHomogeneous_X K w (Sum.inr j))).mul
        (isWeightedHomogeneous_monomial (R := K) w e 1 he)
      have h3 : w (Sum.inl i : S p q) + w (Sum.inr j : S p q) + (d, d) = (1 + d, 1 + d) := by
        ext <;> simp [w]
      rw [h3] at h2
      exact h2
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

/-- A system of bilinear equations without common zero off the axes has at least `p + q - 1` equations. -/
lemma bound [IsAlgClosed K] (hp : 0 < p) (hq : 0 < q) (hf : ∀ k, IsWeightedHomogeneous w (f k) (1, 1))
    (hz : ∀ x : S p q → K, (∀ k, aeval x (f k) = 0) → ∀ i j, x (Sum.inl i) * x (Sum.inr j) = 0) : p + q ≤ r + 1 := by
  classical
  have hrad : ∀ i j, (X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S p q) K) ∈ (Ideal.span (Set.range f)).radical := by
    intro i j
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro x hx
    rw [map_mul, aeval_X, aeval_X]
    exact hz x (fun k => hx _ (Ideal.subset_span ⟨k, rfl⟩)) i j
  choose n hn using hrad
  have hN : ∀ i j, (X (Sum.inl i) * X (Sum.inr j)) ^ (∑ i, ∑ j, n i j) ∈ Ideal.span (Set.range f) := by
    intro i j
    refine Ideal.pow_mem_of_pow_mem _ (hn i j) ?_
    exact (Finset.single_le_sum (f := fun j => n i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, n i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hint := prod_integral f hf _ hN
  let i0 : Fin p := ⟨0, hp⟩
  let j0 : Fin q := ⟨0, hq⟩
  let T : Set (MvPolynomial (S p q) K) := insert (X (Sum.inl i0)) (Set.range f)
  let B := Algebra.adjoin K T
  have hAB : A f ≤ B := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hint2 : ∀ i j, IsAlgebraic B (X (Sum.inl i) * X (Sum.inr j) : MvPolynomial (S p q) K) := by
    intro i j
    obtain ⟨P, hP, h0⟩ := hint i j
    refine IsIntegral.isAlgebraic ⟨P.map (Subalgebra.inclusion hAB).toRingHom, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact h0
  have hx0 : IsAlgebraic B (X (Sum.inl i0) : MvPolynomial (S p q) K) :=
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : B)
  have hnz : ∀ s : S p q, (X s : MvPolynomial (S p q) K) ∈ nonZeroDivisors _ :=
    fun s => mem_nonZeroDivisors_of_ne_zero (X_ne_zero s)
  have hy : ∀ j, IsAlgebraic B (X (Sum.inr j) : MvPolynomial (S p q) K) := fun j =>
    IsAlgebraic.of_mul (hnz _) hx0 (hint2 i0 j)
  have hx : ∀ i, IsAlgebraic B (X (Sum.inl i) : MvPolynomial (S p q) K) := fun i =>
    IsAlgebraic.of_mul (hnz (Sum.inr j0)) (hy j0) (by rw [mul_comm]; exact hint2 i j0)
  have halg : Algebra.IsAlgebraic B (MvPolynomial (S p q) K) := by
    constructor
    intro g
    have h1 : Algebra.adjoin K (Set.range (X : S p q → MvPolynomial (S p q) K)) ≤
        (Subalgebra.algebraicClosure B (MvPolynomial (S p q) K)).restrictScalars K := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨s | s, rfl⟩
      · exact hx s
      · exact hy s
    rw [adjoin_range_X] at h1
    exact h1 (Algebra.mem_top (x := g))
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K T
  rw [MvPolynomial.trdeg_of_isDomain] at h2
  have h3 : Cardinal.mk T ≤ (r + 1 : ℕ) := by
    refine (Cardinal.mk_insert_le).trans ?_
    have : Cardinal.mk (Set.range f) ≤ r := by simpa using Cardinal.mk_range_le (f := f)
    push_cast
    gcongr
  have h4 := h2.trans h3
  simp at h4
  exact_mod_cast h4

end

lemma useful [IsAlgClosed K] (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (U : Submodule K (V →ₗ[K] W))
    (hU : U ≠ ⊥) (h : ∀ u ∈ U, u ≠ 0 → Function.Injective u) :
    Module.finrank K U + Module.finrank K V ≤ Module.finrank K W + 1 := by
  have hp : 0 < Module.finrank K U := by
    have := Submodule.nontrivial_iff_ne_bot.2 hU
    exact Module.finrank_pos
  have hq : 0 < Module.finrank K V := by
    obtain ⟨u, -, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨v, hv⟩ : ∃ v, u v ≠ 0 := by
      by_contra! hc
      exact hu (LinearMap.ext hc)
    have : Nontrivial V := ⟨v, 0, fun h0 => hv (by rw [h0, map_zero])⟩
    exact Module.finrank_pos
  let bU := Module.finBasis K U
  let bV := Module.finBasis K V
  let bW := Module.finBasis K W
  let f : Fin (Module.finrank K W) → MvPolynomial (S (Module.finrank K U) (Module.finrank K V)) K := fun k =>
    ∑ i, ∑ j, C (bW.repr ((bU i : V →ₗ[K] W) (bV j)) k) * (X (Sum.inl i) * X (Sum.inr j))
  refine bound f hp hq ?_ ?_
  · intro k
    refine IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
    refine IsWeightedHomogeneous.C_mul ?_ _
    have := (isWeightedHomogeneous_X K w (Sum.inl i : S (Module.finrank K U) (Module.finrank K V))).mul
      (isWeightedHomogeneous_X K w (Sum.inr j : S (Module.finrank K U) (Module.finrank K V)))
    exact this
  · intro x hx i j
    let u : U := ∑ i, x (Sum.inl i) • bU i
    let v : V := ∑ j, x (Sum.inr j) • bV j
    have huv : (u : V →ₗ[K] W) v = 0 := by
      apply bW.repr.injective
      ext k
      have := hx k
      simp only [f, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at this
      rw [map_zero, Finsupp.zero_apply, ← this]
      simp only [u, v, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    by_cases hu : u = 0
    · rw [Fintype.linearIndependent_iff.1 bU.linearIndependent _ hu i, zero_mul]
    · have hv : v = 0 := h u u.2 (fun h0 => hu (Subtype.ext h0)) (huv.trans (map_zero _).symm)
      rw [Fintype.linearIndependent_iff.1 bV.linearIndependent _ hv j, mul_zero]

open Polynomial in
/-- Multiplication of polynomials of degree `< p` and `< q`. -/
lemma sharp (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ U : Submodule K ((Fin q → K) →ₗ[K] (Fin (p + q - 1) → K)),
      (∀ u ∈ U, u ≠ 0 → Function.Injective u) ∧ Module.finrank K U = p := by
  let eq := degreeLTEquiv K q
  let ep := degreeLTEquiv K p
  have hmem : ∀ (a : degreeLT K p) (b : degreeLT K q), (a : K[X]) * b ∈ degreeLT K (p + q - 1) := by
    intro a b
    by_cases h : (a : K[X]) * b = 0
    · rw [h]; exact Submodule.zero_mem _
    have ha := a.2
    have hb := b.2
    rw [mem_degreeLT] at *
    rw [degree_lt_iff_coeff_zero] at *
    intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : p ≤ x.1
    · rw [ha _ h1, zero_mul]
    · rw [hb _ (by omega), mul_zero]
  let L : (Fin p → K) →ₗ[K] (Fin q → K) →ₗ[K] (Fin (p + q - 1) → K) :=
    LinearMap.mk₂ K (fun a b => degreeLTEquiv K (p + q - 1) ⟨_, hmem (ep.symm a) (eq.symm b)⟩)
      (fun a a' b => by
        rw [← map_add]; congr 1; ext1; simp [add_mul])
      (fun c a b => by
        rw [← map_smul]; congr 1; ext1; simp)
      (fun a b b' => by
        rw [← map_add]; congr 1; ext1; simp [mul_add])
      (fun c a b => by
        rw [← map_smul]; congr 1; ext1; simp)
  have key : ∀ a b, L a b = 0 → a = 0 ∨ b = 0 := by
    intro a b h
    have h1 : (⟨_, hmem (ep.symm a) (eq.symm b)⟩ : degreeLT K (p + q - 1)) = 0 :=
      (degreeLTEquiv K (p + q - 1)).map_eq_zero_iff.1 h
    rcases mul_eq_zero.1 (congrArg Subtype.val h1) with h2 | h2
    · exact Or.inl (ep.symm.map_eq_zero_iff.1 (Subtype.ext h2))
    · exact Or.inr (eq.symm.map_eq_zero_iff.1 (Subtype.ext h2))
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : (fun _ => 1 : Fin q → K) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hq⟩)
    exact (key a (fun _ => 1) (by rw [ha]; rfl)).resolve_right h1
  refine ⟨LinearMap.range L, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ ha
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    exact (key a b hb).resolve_left (fun h => ha (by rw [h, map_zero]))
  · rw [LinearMap.finrank_range_of_inj hL]; simp

end W24b

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760_c2.main := by
  intro K _ _
  exact ⟨fun V W _ _ _ _ _ _ U hU h => W24b.useful V W U hU h, fun p q hp hq => W24b.sharp p q hp hq⟩
