import OMAStatements.S_mo_436687_c2
import Mathlib

/-!
Proof for `mo-436687-c2`.  Idea (dimension count): if `C = A B` with all entries of `A` of total degree at most 1
and `A` has `r` columns, then every entry of `C` lies in the `F`-span of the `r (k + 1)` polynomials
`b_j, X_1 b_j, …, X_k b_j`; so `dim span(C) ≤ r (k + 1)`.  The column `(1, X_1, X_1², …, X_1^(n-1))` has `n`
linearly independent entries, each of degree less than `n` in every variable, so every factorization of it with
affine `A` of width `w` has `n ≤ w (k + 1)`, and for `n > k (k + 1)` there is none with at most `k` columns.
-/

namespace MO436687c2

open MvPolynomial

/-- The `k + 1` monomials of total degree at most 1: `1, X_1, …, X_k`. -/
noncomputable def mon {F : Type} [Field F] (k : ℕ) : Option (Fin k) → MvPolynomial (Fin k) F
  | none => 1
  | some l => X l

/-- An exponent vector of total degree at most 1 is `0` or a unit vector. -/
lemma exp_cases {k : ℕ} (s : Fin k →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ 1) :
    s = 0 ∨ ∃ l, s = Finsupp.single l 1 := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
  by_cases h0 : s = 0
  · exact Or.inl h0
  right
  obtain ⟨l, hl⟩ : ∃ l, s l ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact h0 (Finsupp.ext hcon)
  refine ⟨l, Finsupp.ext fun l' => ?_⟩
  have h1 : s l ≤ ∑ i, s i :=
    Finset.single_le_sum (f := fun i => s i) (fun i _ => Nat.zero_le _) (Finset.mem_univ l)
  by_cases hll : l' = l
  · subst hll
    rw [Finsupp.single_eq_same]
    omega
  · have h2 : s l + s l' ≤ ∑ i, s i := by
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (s := {l, l'}) (t := Finset.univ)
        (f := fun i => s i) (Finset.subset_univ _) (fun i _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hll)] at h3
    rw [Finsupp.single_apply, if_neg (Ne.symm hll)]
    omega

lemma monomial_eq_mon {F : Type} [Field F] {k : ℕ} (s : Fin k →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ 1) :
    ∃ t, monomial s (1 : F) = mon k t := by
  rcases exp_cases s hs with rfl | ⟨l, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some l, rfl⟩

/-- The dimension bound: affine `a` with `r` columns gives `dim span (entries of a * b) ≤ r (k + 1)`. -/
theorem bound {F : Type} [Field F] {k n r : ℕ} (a : Matrix (Fin n) (Fin r) (MvPolynomial (Fin k) F))
    (b : Matrix (Fin r) (Fin 1) (MvPolynomial (Fin k) F)) (ha : ∀ i j, (a i j).totalDegree ≤ 1) :
    Module.finrank F (Submodule.span F (Set.range fun i : Fin n => (a * b) i 0)) ≤ r * (k + 1) := by
  classical
  set g : Fin r × Option (Fin k) → MvPolynomial (Fin k) F := fun p => mon k p.2 * b p.1 0 with hg
  have hle : Submodule.span F (Set.range fun i : Fin n => (a * b) i 0) ≤
      Submodule.span F (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    have key : a i j * b j 0 =
        ∑ v ∈ (a i j).support, coeff v (a i j) • (monomial v (1 : F) * b j 0) := by
      conv_lhs => rw [(a i j).as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [key]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    obtain ⟨t, ht⟩ := monomial_eq_mon (F := F) v ((le_totalDegree hv).trans (ha i j))
    rw [ht]
    exact Submodule.subset_span ⟨(j, t), rfl⟩
  have : Module.Finite F (Submodule.span F (Set.range g)) :=
    Module.Finite.span_of_finite F (Set.finite_range g)
  calc Module.finrank F (Submodule.span F (Set.range fun i : Fin n => (a * b) i 0))
      ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin r × Option (Fin k)) := finrank_range_le_card g
    _ = r * (k + 1) := by simp

/-- The powers `1, X_0, …, X_0^(n-1)` are linearly independent. -/
lemma powers_independent (F : Type) [Field F] {k : ℕ} (x0 : Fin k) (n : ℕ) :
    LinearIndependent F (fun i : Fin n => (X x0 : MvPolynomial (Fin k) F) ^ (i : ℕ)) := by
  have h := (basisMonomials (Fin k) F).linearIndependent.comp
    (fun i : Fin n => Finsupp.single x0 (i : ℕ)) (by
      intro i j hij
      exact Fin.ext (Finsupp.single_injective x0 hij))
  have he : (fun i : Fin n => (X x0 : MvPolynomial (Fin k) F) ^ (i : ℕ)) =
      (basisMonomials (Fin k) F) ∘ (fun i : Fin n => Finsupp.single x0 (i : ℕ)) := by
    funext i
    simp [X_pow_eq_monomial]
  rw [he]
  exact h

/-- The column `(1, X_0, …, X_0^(n-1))`: each entry has degree less than `n` in every variable, every
factorization with affine `a` of width at most `width` has `n ≤ width * (k + 1)`, and so there is none of width
at most `k` when `n > k (k + 1)`. -/
theorem worst_column (F : Type) [Field F] (k n : ℕ) (hk : 1 ≤ k) :
    ∃ c : Matrix (Fin n) (Fin 1) (MvPolynomial (Fin k) F),
      (∀ i j, degreeOf j (c i 0) < n) ∧
      (∀ width : ℕ, OMA.S_mo_436687_c2.HasFactorization c width → n ≤ width * (k + 1)) ∧
      (k * (k + 1) < n → ¬ OMA.S_mo_436687_c2.HasFactorization c k) := by
  classical
  have x0 : Fin k := ⟨0, hk⟩
  have key : ∀ width : ℕ, OMA.S_mo_436687_c2.HasFactorization
      (fun (i : Fin n) (_ : Fin 1) => (X x0 : MvPolynomial (Fin k) F) ^ (i : ℕ)) width →
      n ≤ width * (k + 1) := by
    rintro width ⟨r, hr, a, b, hab, ha⟩
    have h1 := bound a b ha
    rw [hab] at h1
    have h2 := finrank_span_eq_card (powers_independent F x0 n)
    rw [Fintype.card_fin] at h2
    calc n = Module.finrank F (Submodule.span F
          (Set.range fun i : Fin n => (X x0 : MvPolynomial (Fin k) F) ^ (i : ℕ))) := h2.symm
      _ ≤ r * (k + 1) := h1
      _ ≤ width * (k + 1) := Nat.mul_le_mul_right _ hr
  refine ⟨fun i _ => X x0 ^ (i : ℕ), ?_, key, fun hn h => ?_⟩
  · intro i j
    calc degreeOf j ((X x0 : MvPolynomial (Fin k) F) ^ (i : ℕ))
        ≤ (i : ℕ) * degreeOf j (X x0 : MvPolynomial (Fin k) F) := degreeOf_pow_le _ _ _
      _ ≤ (i : ℕ) * 1 := Nat.mul_le_mul_left _ (by rw [degreeOf_X]; split_ifs <;> simp)
      _ < n := by rw [mul_one]; exact i.2
  · have := key k h
    omega

end MO436687c2

theorem OMA.solution : type_of% @OMA.S_mo_436687_c2.main := by
  intro F _ k
  refine ⟨?_, fun hk n => MO436687c2.worst_column F k n hk⟩
  rintro n width c ⟨r, hr, a, b, rfl, ha⟩
  exact (MO436687c2.bound a b ha).trans (Nat.mul_le_mul_right _ hr)
