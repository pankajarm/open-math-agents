import OMAStatements.S_mo_206473
import Mathlib

-- Credit: @pankajarm

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- the quadratic extension of k[X] -/
noncomputable abbrev Bq (f : Polynomial k) : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k))

theorem theta_ker (f : Polynomial k) :
    Ideal.span ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)) ≤
      RingHom.ker (MvPolynomial.aeval (R := k) ![AdjoinRoot.of _ Polynomial.X,
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k))]).toRingHom := by
  rw [Ideal.span_le]
  intro _ ha
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change MvPolynomial.aeval _ _ = 0
  rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply,
    AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_sub,
    AdjoinRoot.mk_self]

/-- the comparison map to the quadratic extension -/
noncomputable def theta (f : Polynomial k) : HyperellipticCoordRing f →ₐ[k] Bq f :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![AdjoinRoot.of _ Polynomial.X,
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k))])
    (fun a ha => RingHom.mem_ker.1 (theta_ker f ha))

theorem theta_x (f : Polynomial k) : theta f (coordX f) = AdjoinRoot.of _ Polynomial.X := by
  exact MvPolynomial.aeval_X _ 0

theorem theta_y (f : Polynomial k) : theta f (coordY f) = AdjoinRoot.root _ := by
  exact MvPolynomial.aeval_X _ 1

theorem theta_P (f : Polynomial k) (P : Polynomial k) :
    theta f (Polynomial.aeval (coordX f) P) = AdjoinRoot.of _ P := by
  rw [← Polynomial.aeval_algHom_apply, theta_x, ← AdjoinRoot.algebraMap_eq,
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]

theorem nf_zero (f : Polynomial k) (P Q : Polynomial k)
    (h : Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f = 0) :
    P = 0 ∧ Q = 0 := by
  have h2 := congrArg (theta f) h
  rw [map_add, map_mul, theta_P, theta_P, theta_y, map_zero] at h2
  have h3 : AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k))
      (Polynomial.C P + Polynomial.C Q * Polynomial.X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; exact h2
  rw [AdjoinRoot.mk_eq_zero] at h3
  have hm : (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k)).Monic :=
    Polynomial.monic_X_pow_sub_C f (by norm_num)
  have hdeg : (Polynomial.C P + Polynomial.C Q * Polynomial.X : Polynomial (Polynomial k)).degree <
      (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k)).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    calc (Polynomial.C P + Polynomial.C Q * Polynomial.X : Polynomial (Polynomial k)).degree
          ≤ 1 := by
          apply (Polynomial.degree_add_le _ _).trans
          apply max_le
          · exact Polynomial.degree_C_le.trans (by norm_num)
          · exact (Polynomial.degree_C_mul_X_le Q).trans le_rfl
      _ < 2 := by norm_num
  have h4 := Polynomial.eq_zero_of_dvd_of_degree_lt h3 hdeg
  have c0 := congrArg (fun p => Polynomial.coeff p 0) h4
  have c1 := congrArg (fun p => Polynomial.coeff p 1) h4
  simp at c0 c1
  exact ⟨c0, c1⟩

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem memLT_iff (P : Polynomial k) (n : ℕ) : P ∈ degreeLT k (n + 1) ↔ P.natDegree ≤ n := by
  rw [Polynomial.mem_degreeLT]
  by_cases hP : P = 0
  · subst hP
    simp only [Polynomial.degree_zero, Polynomial.natDegree_zero, zero_le, iff_true]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hP]
    constructor
    · intro h
      have : P.natDegree < n + 1 := by exact_mod_cast h
      omega
    · intro h
      have : P.natDegree < n + 1 := by omega
      exact_mod_cast this

theorem memLT_Q (Q : Polynomial k) (m : ℕ) :
    Q ∈ degreeLT k (m - 2) ↔ ((m < 3 → Q = 0) ∧ (3 ≤ m → Q.natDegree ≤ m - 3)) := by
  by_cases hm : m < 3
  · have h0 : m - 2 = 0 := by omega
    rw [h0, Polynomial.mem_degreeLT]
    simp only [Nat.cast_zero, hm, true_implies, show ¬ (3 ≤ m) by omega, false_implies, and_true]
    constructor
    · intro h
      by_contra hQ
      rw [Polynomial.degree_eq_natDegree hQ] at h
      have : Q.natDegree < 0 := by exact_mod_cast h
      omega
    · intro h
      subst h
      simp only [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
  · have h0 : m - 2 = (m - 3) + 1 := by omega
    rw [h0, memLT_iff]
    simp only [hm, false_implies, true_and, show 3 ≤ m by omega, true_implies]

/-- parametrization of degBound -/
noncomputable def nfMap (f : Polynomial k) (m : ℕ) :
    (degreeLT k (m + 1) × degreeLT k (m - 2)) →ₗ[k] HyperellipticCoordRing f where
  toFun pq := Polynomial.aeval (coordX f) (pq.1 : Polynomial k) +
    Polynomial.aeval (coordX f) (pq.2 : Polynomial k) * coordY f
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, RingHom.id_apply,
      smul_add, smul_mul_assoc]

theorem nfMap_inj (f : Polynomial k) (m : ℕ) : Function.Injective (nfMap f m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro pq h
  obtain ⟨h1, h2⟩ := nf_zero f _ _ h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem nfMap_range (f : Polynomial k) (m : ℕ) :
    LinearMap.range (nfMap f m) = degBound f m := by
  ext g
  constructor
  · rintro ⟨⟨P, Q⟩, rfl⟩
    obtain ⟨hQ1, hQ2⟩ := (memLT_Q (Q : Polynomial k) m).1 Q.2
    exact ⟨P, Q, rfl, (memLT_iff _ m).1 P.2, hQ1, hQ2⟩
  · rintro ⟨P, Q, rfl, hP, hQ1, hQ2⟩
    exact ⟨⟨⟨P, (memLT_iff P m).2 hP⟩, ⟨Q, (memLT_Q Q m).2 ⟨hQ1, hQ2⟩⟩⟩, rfl⟩

/-- degBound as a product -/
noncomputable def degBoundEquiv (f : Polynomial k) (m : ℕ) :
    (degreeLT k (m + 1) × degreeLT k (m - 2)) ≃ₗ[k] degBound f m :=
  (LinearEquiv.ofInjective _ (nfMap_inj f m)).trans (LinearEquiv.ofEq _ _ (nfMap_range f m))

theorem degBound_fin (f : Polynomial k) (m : ℕ) : FiniteDimensional k (degBound f m) :=
  Module.Finite.equiv (degBoundEquiv f m)

theorem degBound_finrank (f : Polynomial k) (m : ℕ) :
    Module.finrank k (degBound f m) = (m + 1) + (m - 2) := by
  rw [← (degBoundEquiv f m).finrank_eq, Module.finrank_prod,
    (Polynomial.degreeLTEquiv k (m + 1)).finrank_eq,
    (Polynomial.degreeLTEquiv k (m - 2)).finrank_eq]
  simp

theorem equiv_of_finrank {f : Polynomial k} (V : Submodule k (HyperellipticCoordRing f)) (N : ℕ)
    (hV : FiniteDimensional k V) (h : Module.finrank k V = N) :
    Nonempty ((Fin N → k) ≃ₗ[k] V) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (by simp [h])⟩

theorem case1_dim (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n) :=
  equiv_of_finrank _ _ (degBound_fin f (2 * n))
    (by rw [H0_2K, degBound_finrank]; omega)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- the variable u -/
noncomputable abbrev vu : MvPolynomial (Fin 5) k := MvPolynomial.X 0
/-- the variable v -/
noncomputable abbrev vv : MvPolynomial (Fin 5) k := MvPolynomial.X 1
/-- the variable w -/
noncomputable abbrev vw : MvPolynomial (Fin 5) k := MvPolynomial.X 2
/-- the variable a -/
noncomputable abbrev va : MvPolynomial (Fin 5) k := MvPolynomial.X 3
/-- the variable b -/
noncomputable abbrev vb : MvPolynomial (Fin 5) k := MvPolynomial.X 4

/-- standard monomials in u v w -/
def isAB (g : MvPolynomial (Fin 5) k) : Prop :=
  (∃ d m : ℕ, g = vu ^ d * vv ^ m) ∨ (∃ r j : ℕ, g = vv ^ r * vw ^ j)

/-- all standard monomials -/
def gens1 : Set (MvPolynomial (Fin 5) k) :=
  {g | isAB g ∨ (∃ h, isAB h ∧ g = va * h) ∨ (∃ j : ℕ, g = vb * vw ^ j)}

/-- the span of the standard monomials plus the ideal -/
noncomputable def M1 (f : Polynomial k) : Submodule k (MvPolynomial (Fin 5) k) :=
  (case1Ideal f).restrictScalars k ⊔ Submodule.span k gens1

theorem r1J (f : Polynomial k) : vu * vw - vv ^ 2 ∈ case1Ideal f :=
  Ideal.subset_span (by simp)
theorem r2J (f : Polynomial k) : vv * va - vu * vb ∈ case1Ideal f :=
  Ideal.subset_span (by simp)
theorem r3J (f : Polynomial k) : vw * va - vv * vb ∈ case1Ideal f :=
  Ideal.subset_span (by simp)
theorem r4J (f : Polynomial k) : va ^ 2 - vu * case1Cubic f ∈ case1Ideal f :=
  Ideal.subset_span (by simp)
theorem r5J (f : Polynomial k) : va * vb - vv * case1Cubic f ∈ case1Ideal f :=
  Ideal.subset_span (by simp)
theorem r6J (f : Polynomial k) : vb ^ 2 - vw * case1Cubic f ∈ case1Ideal f :=
  Ideal.subset_span (by simp)

theorem memJ (f : Polynomial k) {s : MvPolynomial (Fin 5) k} (h : s ∈ case1Ideal f) : s ∈ M1 f :=
  Submodule.mem_sup_left h

theorem memG (f : Polynomial k) {s : MvPolynomial (Fin 5) k} (h : s ∈ gens1) : s ∈ M1 f :=
  Submodule.mem_sup_right (Submodule.subset_span h)

theorem mem_of_sub (f : Polynomial k) {s g : MvPolynomial (Fin 5) k} (h : s - g ∈ case1Ideal f)
    (hg : g ∈ M1 f) : s ∈ M1 f := by
  have := (M1 f).add_mem (memJ f h) hg
  simpa using this

theorem isAB_A (d m : ℕ) : isAB (vu ^ d * vv ^ m : MvPolynomial (Fin 5) k) := Or.inl ⟨d, m, rfl⟩
theorem isAB_B (r j : ℕ) : isAB (vv ^ r * vw ^ j : MvPolynomial (Fin 5) k) := Or.inr ⟨r, j, rfl⟩

theorem isAB_w (j : ℕ) : isAB (vw ^ j : MvPolynomial (Fin 5) k) := Or.inr ⟨0, j, by ring⟩
theorem isAB_one : isAB (1 : MvPolynomial (Fin 5) k) := Or.inl ⟨0, 0, by ring⟩

theorem uvw_AB (f : Polynomial k) (i : Fin 5) (hi : i.val < 3) (g : MvPolynomial (Fin 5) k)
    (hg : isAB g) : ∃ g', isAB g' ∧ MvPolynomial.X i * g - g' ∈ case1Ideal f := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
    rcases i with ⟨i, hi2⟩
    interval_cases i <;> simp
  rcases hi' with rfl | rfl | rfl
  · rcases hg with ⟨d, m, rfl⟩ | ⟨r, j, rfl⟩
    · exact ⟨_, isAB_A (d + 1) m, by rw [show MvPolynomial.X 0 * (vu ^ d * vv ^ m) -
        (vu ^ (d + 1) * vv ^ m : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩
    · rcases j with _ | j
      · exact ⟨_, isAB_A 1 r, by rw [show MvPolynomial.X 0 * (vv ^ r * vw ^ 0) -
          (vu ^ 1 * vv ^ r : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩
      · refine ⟨_, isAB_B (r + 2) j, ?_⟩
        rw [show MvPolynomial.X 0 * (vv ^ r * vw ^ (j + 1)) - (vv ^ (r + 2) * vw ^ j :
          MvPolynomial (Fin 5) k) = (vu * vw - vv ^ 2) * (vv ^ r * vw ^ j) by ring]
        exact Ideal.mul_mem_right _ _ (r1J f)
  · rcases hg with ⟨d, m, rfl⟩ | ⟨r, j, rfl⟩
    · exact ⟨_, isAB_A d (m + 1), by rw [show MvPolynomial.X 1 * (vu ^ d * vv ^ m) -
        (vu ^ d * vv ^ (m + 1) : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩
    · exact ⟨_, isAB_B (r + 1) j, by rw [show MvPolynomial.X 1 * (vv ^ r * vw ^ j) -
        (vv ^ (r + 1) * vw ^ j : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩
  · rcases hg with ⟨d, m, rfl⟩ | ⟨r, j, rfl⟩
    · rcases d with _ | d
      · exact ⟨_, isAB_B m 1, by rw [show MvPolynomial.X 2 * (vu ^ 0 * vv ^ m) -
          (vv ^ m * vw ^ 1 : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩
      · refine ⟨_, isAB_A d (m + 2), ?_⟩
        rw [show MvPolynomial.X 2 * (vu ^ (d + 1) * vv ^ m) - (vu ^ d * vv ^ (m + 2) :
          MvPolynomial (Fin 5) k) = (vu * vw - vv ^ 2) * (vu ^ d * vv ^ m) by ring]
        exact Ideal.mul_mem_right _ _ (r1J f)
    · exact ⟨_, isAB_B r (j + 1), by rw [show MvPolynomial.X 2 * (vv ^ r * vw ^ j) -
        (vv ^ r * vw ^ (j + 1) : MvPolynomial (Fin 5) k) = 0 by ring]; exact Ideal.zero_mem _⟩

theorem uvw_gen (f : Polynomial k) (i : Fin 5) (hi : i.val < 3) (g : MvPolynomial (Fin 5) k)
    (hg : g ∈ gens1) : MvPolynomial.X i * g ∈ M1 f := by
  rcases hg with hg | ⟨h, hh, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨g', hg', hd⟩ := uvw_AB f i hi g hg
    exact mem_of_sub f hd (memG f (Or.inl hg'))
  · obtain ⟨g', hg', hd⟩ := uvw_AB f i hi h hh
    refine mem_of_sub f (g := va * g') ?_ (memG f (Or.inr (Or.inl ⟨g', hg', rfl⟩)))
    rw [show MvPolynomial.X i * (va * h) - va * g' = va * (MvPolynomial.X i * h - g') by ring]
    exact Ideal.mul_mem_left _ _ hd
  · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨i, hi2⟩
      interval_cases i <;> simp
    rcases hi' with rfl | rfl | rfl
    · refine mem_of_sub f (g := va * (vv ^ 1 * vw ^ j))
        ?_ (memG f (Or.inr (Or.inl ⟨_, isAB_B 1 j, rfl⟩)))
      rw [show MvPolynomial.X 0 * (vb * vw ^ j) - va * (vv ^ 1 * vw ^ j) =
        -((vv * va - vu * vb) * vw ^ j : MvPolynomial (Fin 5) k) by ring]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (r2J f))
    · refine mem_of_sub f (g := va * (vv ^ 0 * vw ^ (j + 1)))
        ?_ (memG f (Or.inr (Or.inl ⟨_, isAB_B 0 (j + 1), rfl⟩)))
      rw [show MvPolynomial.X 1 * (vb * vw ^ j) - va * (vv ^ 0 * vw ^ (j + 1)) =
        -((vw * va - vv * vb) * vw ^ j : MvPolynomial (Fin 5) k) by ring]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (r3J f))
    · refine memG f (Or.inr (Or.inr ⟨j + 1, by ring⟩))

theorem M1_mulX_of (f : Polynomial k) (i : Fin 5)
    (hgen : ∀ g ∈ gens1, MvPolynomial.X i * g ∈ M1 f) (s : MvPolynomial (Fin 5) k)
    (hs : s ∈ M1 f) : MvPolynomial.X i * s ∈ M1 f := by
  have hspan : ∀ t ∈ Submodule.span k gens1, MvPolynomial.X i * t ∈ M1 f := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact (M1 f).add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact (M1 f).smul_mem c hx
  obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.1 hs
  rw [mul_add]
  exact (M1 f).add_mem (memJ f (Ideal.mul_mem_left _ _ hj)) (hspan t ht)

theorem M1_uvw (f : Polynomial k) (i : Fin 5) (hi : i.val < 3) (s : MvPolynomial (Fin 5) k)
    (hs : s ∈ M1 f) : MvPolynomial.X i * s ∈ M1 f :=
  M1_mulX_of f i (uvw_gen f i hi) s hs

theorem M1_cubic (f : Polynomial k) (s : MvPolynomial (Fin 5) k) (hs : s ∈ M1 f) :
    case1Cubic f * s ∈ M1 f := by
  have h0 := M1_uvw f 0 (by decide)
  have h1 := M1_uvw f 1 (by decide)
  have h2 := M1_uvw f 2 (by decide)
  have e : case1Cubic f * s =
      MvPolynomial.X 2 * (MvPolynomial.X 2 * (MvPolynomial.X 2 * s)) +
      f.coeff 5 • (MvPolynomial.X 1 * (MvPolynomial.X 2 * (MvPolynomial.X 2 * s))) +
      f.coeff 4 • (MvPolynomial.X 0 * (MvPolynomial.X 2 * (MvPolynomial.X 2 * s))) +
      f.coeff 3 • (MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 2 * s))) +
      f.coeff 2 • (MvPolynomial.X 0 * (MvPolynomial.X 0 * (MvPolynomial.X 2 * s))) +
      f.coeff 1 • (MvPolynomial.X 0 * (MvPolynomial.X 0 * (MvPolynomial.X 1 * s))) +
      f.coeff 0 • (MvPolynomial.X 0 * (MvPolynomial.X 0 * (MvPolynomial.X 0 * s))) := by
    simp only [case1Cubic, MvPolynomial.smul_eq_C_mul]
    ring
  rw [e]
  have hsm := fun c (x : MvPolynomial (Fin 5) k) (hx : x ∈ M1 f) => (M1 f).smul_mem c hx
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact h2 _ (h2 _ (h2 _ hs))
  · exact hsm _ _ (h1 _ (h2 _ (h2 _ hs)))
  · exact hsm _ _ (h0 _ (h2 _ (h2 _ hs)))
  · exact hsm _ _ (h0 _ (h1 _ (h2 _ hs)))
  · exact hsm _ _ (h0 _ (h0 _ (h2 _ hs)))
  · exact hsm _ _ (h0 _ (h0 _ (h1 _ hs)))
  · exact hsm _ _ (h0 _ (h0 _ (h0 _ hs)))

theorem ab_gen (f : Polynomial k) (i : Fin 5) (hi : 3 ≤ i.val) (g : MvPolynomial (Fin 5) k)
    (hg : g ∈ gens1) : MvPolynomial.X i * g ∈ M1 f := by
  have hi' : i = 3 ∨ i = 4 := by
    rcases i with ⟨i, hi2⟩
    interval_cases i <;> simp
  have hGM : ∀ h, isAB h → h ∈ M1 f := fun h hh => memG f (Or.inl hh)
  rcases hi' with rfl | rfl
  · rcases hg with hg | ⟨h, hh, rfl⟩ | ⟨j, rfl⟩
    · exact memG f (Or.inr (Or.inl ⟨g, hg, rfl⟩))
    · refine mem_of_sub f (g := vu * (case1Cubic f * h)) ?_
        (M1_uvw f 0 (by decide) _ (M1_cubic f _ (hGM h hh)))
      rw [show MvPolynomial.X 3 * (va * h) - vu * (case1Cubic f * h) =
        (va ^ 2 - vu * case1Cubic f) * h by ring]
      exact Ideal.mul_mem_right _ _ (r4J f)
    · refine mem_of_sub f (g := vv * (case1Cubic f * vw ^ j)) ?_
        (M1_uvw f 1 (by decide) _ (M1_cubic f _ (hGM _ (isAB_w j))))
      rw [show MvPolynomial.X 3 * (vb * vw ^ j) - vv * (case1Cubic f * vw ^ j) =
        (va * vb - vv * case1Cubic f) * vw ^ j by ring]
      exact Ideal.mul_mem_right _ _ (r5J f)
  · rcases hg with (⟨d, m, rfl⟩ | ⟨r, j, rfl⟩) | ⟨h, hh, rfl⟩ | ⟨j, rfl⟩
    · rcases d with _ | d
      · rcases m with _ | m
        · exact memG f (Or.inr (Or.inr ⟨0, by ring⟩))
        · refine mem_of_sub f (g := va * (vv ^ m * vw ^ 1)) ?_
            (memG f (Or.inr (Or.inl ⟨_, isAB_B m 1, rfl⟩)))
          rw [show MvPolynomial.X 4 * (vu ^ 0 * vv ^ (m + 1)) - va * (vv ^ m * vw ^ 1) =
            -((vw * va - vv * vb) * vv ^ m : MvPolynomial (Fin 5) k) by ring]
          exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (r3J f))
      · refine mem_of_sub f (g := va * (vu ^ d * vv ^ (m + 1))) ?_
          (memG f (Or.inr (Or.inl ⟨_, isAB_A d (m + 1), rfl⟩)))
        rw [show MvPolynomial.X 4 * (vu ^ (d + 1) * vv ^ m) - va * (vu ^ d * vv ^ (m + 1)) =
          -((vv * va - vu * vb) * (vu ^ d * vv ^ m) : MvPolynomial (Fin 5) k) by ring]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (r2J f))
    · rcases r with _ | r
      · exact memG f (Or.inr (Or.inr ⟨j, by ring⟩))
      · refine mem_of_sub f (g := va * (vv ^ r * vw ^ (j + 1))) ?_
          (memG f (Or.inr (Or.inl ⟨_, isAB_B r (j + 1), rfl⟩)))
        rw [show MvPolynomial.X 4 * (vv ^ (r + 1) * vw ^ j) - va * (vv ^ r * vw ^ (j + 1)) =
          -((vw * va - vv * vb) * (vv ^ r * vw ^ j) : MvPolynomial (Fin 5) k) by ring]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (r3J f))
    · refine mem_of_sub f (g := vv * (case1Cubic f * h)) ?_
        (M1_uvw f 1 (by decide) _ (M1_cubic f _ (hGM h hh)))
      rw [show MvPolynomial.X 4 * (va * h) - vv * (case1Cubic f * h) =
        (va * vb - vv * case1Cubic f) * h by ring]
      exact Ideal.mul_mem_right _ _ (r5J f)
    · refine mem_of_sub f (g := vw * (case1Cubic f * vw ^ j)) ?_
        (M1_uvw f 2 (by decide) _ (M1_cubic f _ (hGM _ (isAB_w j))))
      rw [show MvPolynomial.X 4 * (vb * vw ^ j) - vw * (case1Cubic f * vw ^ j) =
        (vb ^ 2 - vw * case1Cubic f) * vw ^ j by ring]
      exact Ideal.mul_mem_right _ _ (r6J f)

theorem M1_top (f : Polynomial k) (s : MvPolynomial (Fin 5) k) : s ∈ M1 f := by
  have hX : ∀ i : Fin 5, ∀ s ∈ M1 f, MvPolynomial.X i * s ∈ M1 f := by
    intro i
    by_cases hi : i.val < 3
    · exact M1_uvw f i hi
    · exact M1_mulX_of f i (ab_gen f i (by omega))
  induction s using MvPolynomial.induction_on with
  | C c =>
    rw [← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul]
    exact (M1 f).smul_mem c (memG f (Or.inl isAB_one))
  | add p q hp hq => exact (M1 f).add_mem hp hq
  | mul_X p i hp => rw [mul_comm]; exact hX i p hp

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem Bmonic (f : Polynomial k) :
    (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k)).Monic :=
  Polynomial.monic_X_pow_sub_C f (by norm_num)

/-- power basis of the quadratic extension -/
noncomputable def pbB (f : Polynomial k) : PowerBasis (Polynomial k) (Bq f) :=
  AdjoinRoot.powerBasis' (Bmonic f)

theorem pbB_dim (f : Polynomial k) : (pbB f).dim = 2 := by
  change (Polynomial.X ^ 2 - Polynomial.C f : Polynomial (Polynomial k)).natDegree = 2
  exact Polynomial.natDegree_X_pow_sub_C

/-- index 0 -/
def i0 (f : Polynomial k) : Fin (pbB f).dim := ⟨0, by rw [pbB_dim]; norm_num⟩
/-- index 1 -/
def i1 (f : Polynomial k) : Fin (pbB f).dim := ⟨1, by rw [pbB_dim]; norm_num⟩

theorem i0_ne_i1 (f : Polynomial k) : i0 f ≠ i1 f := by
  intro h
  have := congrArg Fin.val h
  simp [i0, i1] at this

theorem basis_i0 (f : Polynomial k) : (pbB f).basis (i0 f) = 1 := by
  rw [PowerBasis.basis_eq_pow]
  simp [i0]

theorem basis_i1 (f : Polynomial k) : (pbB f).basis (i1 f) = AdjoinRoot.root _ := by
  rw [PowerBasis.basis_eq_pow]
  simp [i1, pbB, AdjoinRoot.powerBasis']

/-- coefficient functional on the coordinate ring -/
noncomputable def cf (f : Polynomial k) (i : Fin (pbB f).dim) (m : ℕ) :
    HyperellipticCoordRing f →ₗ[k] k :=
  (Polynomial.lcoeff k m) ∘ₗ ((Finsupp.lapply (R := Polynomial k) (M := Polynomial k) i).restrictScalars k ∘ₗ
    ((pbB f).basis.repr.toLinearMap.restrictScalars k)) ∘ₗ (theta f).toLinearMap

theorem cf_apply (f : Polynomial k) (i : Fin (pbB f).dim) (m : ℕ) (a : HyperellipticCoordRing f) :
    cf f i m a = ((pbB f).basis.repr (theta f a) i).coeff m := rfl

theorem theta_xm (f : Polynomial k) (m : ℕ) :
    theta f (coordX f ^ m) = (Polynomial.X ^ m : Polynomial k) • (pbB f).basis (i0 f) := by
  rw [basis_i0, Algebra.smul_def, mul_one, map_pow, theta_x, map_pow]
  rfl

theorem theta_xmy (f : Polynomial k) (m : ℕ) :
    theta f (coordX f ^ m * coordY f) =
      (Polynomial.X ^ m : Polynomial k) • (pbB f).basis (i1 f) := by
  rw [basis_i1, Algebra.smul_def, map_mul, map_pow, theta_x, theta_y, map_pow]
  rfl

theorem cf_xm (f : Polynomial k) (i : Fin (pbB f).dim) (m' m : ℕ) :
    cf f i m' (coordX f ^ m) = if i = i0 f ∧ m' = m then 1 else 0 := by
  rw [cf_apply, theta_xm, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hi : i0 f = i
  · subst hi
    simp [Polynomial.coeff_X_pow]
  · simp [hi, Ne.symm hi]

theorem cf_xmy (f : Polynomial k) (i : Fin (pbB f).dim) (m' m : ℕ) :
    cf f i m' (coordX f ^ m * coordY f) = if i = i1 f ∧ m' = m then 1 else 0 := by
  rw [cf_apply, theta_xmy, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hi : i1 f = i
  · subst hi
    simp [Polynomial.coeff_X_pow]
  · simp [hi, Ne.symm hi]

/-- standard monomial for x^m U^n -/
noncomputable def std0 (m n : ℕ) : MvPolynomial (Fin 5) k :=
  if m ≤ n then vu ^ (n - m) * vv ^ m else vv ^ (2 * n - m) * vw ^ (m - n)

/-- standard monomial for x^m y U^n -/
noncomputable def std1 (m n : ℕ) : MvPolynomial (Fin 5) k :=
  if m ≤ 2 * (n - 2) then va * std0 m (n - 2) else vb * std0 (m - 1) (n - 2)

/-- the degree-n piece of the left inverse -/
noncomputable def psiN (f : Polynomial k) (n : ℕ) :
    HyperellipticCoordRing f →ₗ[k] MvPolynomial (Fin 5) k :=
  ∑ m ∈ Finset.range (2 * n + 1), ((cf f (i0 f) m).smulRight (std0 m n) +
    (cf f (i1 f) m).smulRight (std1 m n))

/-- left inverse of case1Map on standard monomials -/
noncomputable def psi1 (f : Polynomial k) :
    Polynomial (HyperellipticCoordRing f) →ₗ[k] MvPolynomial (Fin 5) k :=
  Polynomial.lsum (psiN f)

theorem psi1_mono (f : Polynomial k) (n : ℕ) (a : HyperellipticCoordRing f) :
    psi1 f (Polynomial.C a * Polynomial.X ^ n) = psiN f n a := by
  rw [psi1, Polynomial.lsum_apply, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index]
  exact map_zero _

theorem psiN_xm (f : Polynomial k) (n m : ℕ) (hm : m ≤ 2 * n) :
    psiN f n (coordX f ^ m) = std0 m n := by
  simp only [psiN, LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, cf_xm, Ne.symm (i0_ne_i1 f), false_and, if_false, zero_smul,
    add_zero, true_and, ite_smul, one_smul]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.2 (by omega))]

theorem psiN_xmy (f : Polynomial k) (n m : ℕ) (hm : m ≤ 2 * n) :
    psiN f n (coordX f ^ m * coordY f) = std1 m n := by
  simp only [psiN, LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, cf_xmy, i0_ne_i1 f, false_and, if_false, zero_smul,
    zero_add, true_and, ite_smul, one_smul]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.2 (by omega))]

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem c1u (f : Polynomial k) : case1Map f vu = Polynomial.X := by
  simp [case1Map]
theorem c1v (f : Polynomial k) : case1Map f vv = Polynomial.C (coordX f) * Polynomial.X := by
  simp [case1Map]
theorem c1w (f : Polynomial k) : case1Map f vw = Polynomial.C (coordX f ^ 2) * Polynomial.X := by
  simp [case1Map]
theorem c1a (f : Polynomial k) : case1Map f va = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by
  simp [case1Map]
theorem c1b (f : Polynomial k) :
    case1Map f vb = Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by
  simp [case1Map]

theorem c1_A (f : Polynomial k) (d m : ℕ) :
    case1Map f (vu ^ d * vv ^ m) = Polynomial.C (coordX f ^ m) * Polynomial.X ^ (d + m) := by
  rw [map_mul, map_pow, map_pow, c1u, c1v, map_pow]
  ring

theorem c1_B (f : Polynomial k) (r j : ℕ) :
    case1Map f (vv ^ r * vw ^ j) =
      Polynomial.C (coordX f ^ (r + 2 * j)) * Polynomial.X ^ (r + j) := by
  rw [map_mul, map_pow, map_pow, c1v, c1w]
  simp only [map_pow, map_mul]
  ring

theorem std0_A (d m : ℕ) : (std0 m (d + m) : MvPolynomial (Fin 5) k) = vu ^ d * vv ^ m := by
  rw [std0, if_pos (by omega), show d + m - m = d by omega]

theorem std0_B (r j : ℕ) :
    (std0 (r + 2 * j) (r + j) : MvPolynomial (Fin 5) k) = vv ^ r * vw ^ j := by
  rw [std0]
  split_ifs with h
  · have hj : j = 0 := by omega
    subst hj
    simp
  · rw [show 2 * (r + j) - (r + 2 * j) = r by omega, show r + 2 * j - (r + j) = j by omega]

theorem psi_AB (f : Polynomial k) (g : MvPolynomial (Fin 5) k) (hg : isAB g) :
    ∃ m n, m ≤ 2 * n ∧ case1Map f g = Polynomial.C (coordX f ^ m) * Polynomial.X ^ n ∧
      std0 m n = g := by
  rcases hg with ⟨d, m, rfl⟩ | ⟨r, j, rfl⟩
  · exact ⟨m, d + m, by omega, c1_A f d m, std0_A d m⟩
  · exact ⟨r + 2 * j, r + j, by omega, c1_B f r j, std0_B r j⟩

theorem psi_left_gen (f : Polynomial k) (g : MvPolynomial (Fin 5) k) (hg : g ∈ gens1) :
    psi1 f (case1Map f g) = g := by
  rcases hg with hg | ⟨h, hh, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨m, n, hmn, h1, h2⟩ := psi_AB f g hg
    rw [h1, psi1_mono, psiN_xm f n m hmn, h2]
  · obtain ⟨m, n, hmn, h1, h2⟩ := psi_AB f h hh
    have e : case1Map f (va * h) =
        Polynomial.C (coordX f ^ m * coordY f) * Polynomial.X ^ (n + 2) := by
      rw [map_mul, c1a, h1, map_mul]; ring
    rw [e, psi1_mono, psiN_xmy f (n + 2) m (by omega), std1, if_pos (by omega),
      show n + 2 - 2 = n by omega, h2]
  · have e : case1Map f (vb * vw ^ j) =
        Polynomial.C (coordX f ^ (2 * j + 1) * coordY f) * Polynomial.X ^ (j + 2) := by
      rw [map_mul, c1b, map_pow, c1w]
      simp only [map_pow, map_mul]
      ring
    rw [e, psi1_mono, psiN_xmy f (j + 2) (2 * j + 1) (by omega), std1, if_neg (by omega),
      show j + 2 - 2 = j by omega, show 2 * j + 1 - 1 = 2 * j by omega]
    have h := std0_B (k := k) 0 j
    simp only [zero_add] at h
    rw [h]
    ring

theorem psi_left (f : Polynomial k) (t : MvPolynomial (Fin 5) k)
    (ht : t ∈ Submodule.span k gens1) : psi1 f (case1Map f t) = t := by
  induction ht using Submodule.span_induction with
  | mem x hx => exact psi_left_gen f x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

theorem case1_ker_le (f : Polynomial k)
    (hle : case1Ideal f ≤ RingHom.ker (case1Map f).toRingHom) :
    RingHom.ker (case1Map f).toRingHom ≤ case1Ideal f := by
  intro s hs
  rw [RingHom.mem_ker] at hs
  obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.1 (M1_top f s)
  have hj0 : case1Map f j = 0 := RingHom.mem_ker.1 (hle hj)
  have ht0 : case1Map f t = 0 := by
    have : case1Map f (j + t) = 0 := hs
    rw [map_add, hj0, zero_add] at this
    exact this
  have : t = 0 := by rw [← psi_left f t ht, ht0, map_zero]
  rw [this, add_zero]
  exact hj

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem coordY_sq2 (f : Polynomial k) :
    coordY f ^ 2 = Polynomial.aeval (coordX f) f := by
  unfold coordY coordX
  have h : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span
      ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k))) (MvPolynomial.X 0)) f =
      Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) := by
    have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (Ideal.span
      ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))) (MvPolynomial.X 0) f
    rw [Ideal.Quotient.mkₐ_eq_mk] at h1
    exact h1
  rw [h, ← map_pow, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem qcond_iff (Q : Polynomial k) (m : ℕ) :
    ((m < 3 → Q = 0) ∧ (3 ≤ m → Q.natDegree ≤ m - 3)) ↔ (Q = 0 ∨ Q.natDegree + 3 ≤ m) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hm : m < 3
    · exact Or.inl (h1 hm)
    · exact Or.inr (by have := h2 (by omega); omega)
  · rintro (h | h)
    · subst h; simp
    · exact ⟨fun hm => by omega, fun _ => by omega⟩

theorem mem_db (f : Polynomial k) (m : ℕ) (P Q : Polynomial k) (hP : P.natDegree ≤ m)
    (hQ : Q = 0 ∨ Q.natDegree + 3 ≤ m) :
    Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f ∈ degBound f m :=
  ⟨P, Q, rfl, hP, ((qcond_iff Q m).2 hQ).1, ((qcond_iff Q m).2 hQ).2⟩

theorem db_cases (f : Polynomial k) (m : ℕ) (g : HyperellipticCoordRing f)
    (hg : g ∈ degBound f m) : ∃ P Q : Polynomial k,
      g = Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f ∧
      P.natDegree ≤ m ∧ (Q = 0 ∨ Q.natDegree + 3 ≤ m) := by
  obtain ⟨P, Q, rfl, hP, h1, h2⟩ := hg
  exact ⟨P, Q, rfl, hP, (qcond_iff Q m).1 ⟨h1, h2⟩⟩

theorem cond_mul (P Q : Polynomial k) (m m' : ℕ) (hP : P.natDegree ≤ m)
    (hQ : Q = 0 ∨ Q.natDegree + 3 ≤ m') :
    P * Q = 0 ∨ (P * Q).natDegree + 3 ≤ m + m' := by
  rcases hQ with h | h
  · left; rw [h, mul_zero]
  · right
    have := Polynomial.natDegree_mul_le (p := P) (q := Q)
    omega

theorem cond_add (A B : Polynomial k) (M : ℕ) (hA : A = 0 ∨ A.natDegree + 3 ≤ M)
    (hB : B = 0 ∨ B.natDegree + 3 ≤ M) : A + B = 0 ∨ (A + B).natDegree + 3 ≤ M := by
  rcases hA with h | h
  · rw [h, zero_add]; exact hB
  rcases hB with h' | h'
  · rw [h', add_zero]; exact Or.inr h
  · right
    have := Polynomial.natDegree_add_le A B
    omega

theorem db_mul (f : Polynomial k) (hf6 : f.natDegree = 6) (m m' : ℕ)
    (g g' : HyperellipticCoordRing f) (hg : g ∈ degBound f m) (hg' : g' ∈ degBound f m') :
    g * g' ∈ degBound f (m + m') := by
  obtain ⟨P, Q, rfl, hP, hQ⟩ := db_cases f m g hg
  obtain ⟨P', Q', rfl, hP', hQ'⟩ := db_cases f m' g' hg'
  have e : (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) *
      (Polynomial.aeval (coordX f) P' + Polynomial.aeval (coordX f) Q' * coordY f) =
      Polynomial.aeval (coordX f) (P * P' + Q * Q' * f) +
        Polynomial.aeval (coordX f) (P * Q' + Q * P') * coordY f := by
    simp only [map_add, map_mul]
    rw [← coordY_sq2]
    ring
  rw [e]
  refine mem_db f _ _ _ ?_ ?_
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by omega)
    · rcases hQ with h | h
      · rw [h]; simp
      rcases hQ' with h' | h'
      · rw [h']; simp
      have h1 := Polynomial.natDegree_mul_le (p := Q * Q') (q := f)
      have h2 := Polynomial.natDegree_mul_le (p := Q) (q := Q')
      omega
  · refine cond_add _ _ _ (cond_mul P Q' m m' hP hQ') ?_
    rw [mul_comm Q P', add_comm m m']
    exact cond_mul P' Q m' m hP' hQ

/-- carrier closed under multiplication -/
theorem carrier_mul (f : Polynomial k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hmul : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b ∈ H (i + j))
    (F G : Polynomial (HyperellipticCoordRing f)) (hF : F ∈ gradedSectionCarrier f H)
    (hG : G ∈ gradedSectionCarrier f H) : F * G ∈ gradedSectionCarrier f H := by
  intro n
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  exact hmul _ _ _ (hF x.1) _ (hG x.2)

theorem carrier_CX (f : Polynomial k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (g : HyperellipticCoordRing f) (d : ℕ) (hg : g ∈ H d) :
    Polynomial.C g * Polynomial.X ^ d ∈ gradedSectionCarrier f H := by
  intro n
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact hg
  · exact Submodule.zero_mem _

theorem carrier_add (f : Polynomial k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (F G : Polynomial (HyperellipticCoordRing f)) (hF : F ∈ gradedSectionCarrier f H)
    (hG : G ∈ gradedSectionCarrier f H) : F + G ∈ gradedSectionCarrier f H := by
  intro n
  rw [Polynomial.coeff_add]
  exact Submodule.add_mem _ (hF n) (hG n)

theorem one_db (f : Polynomial k) (m : ℕ) : (1 : HyperellipticCoordRing f) ∈ degBound f m := by
  have := mem_db f m 1 0 (by simp) (Or.inl rfl)
  simpa using this

theorem case1_range_sub (f : Polynomial k) (hf6 : f.natDegree = 6) (s : MvPolynomial (Fin 5) k) :
    case1Map f s ∈ gradedSectionCarrier f (H0_2K f) := by
  have hmul : ∀ i j, ∀ a ∈ H0_2K f i, ∀ b ∈ H0_2K f j, a * b ∈ H0_2K f (i + j) := by
    intro i j a ha b hb
    have := db_mul f hf6 _ _ a b ha hb
    rw [H0_2K, show 2 * (i + j) = 2 * i + 2 * j by ring]
    exact this
  induction s using MvPolynomial.induction_on with
  | C c =>
    rw [case1Map, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, ← mul_one (Polynomial.C _),
      ← pow_zero (Polynomial.X : Polynomial (HyperellipticCoordRing f))]
    apply carrier_CX
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_db f _)
  | add p q hp hq => rw [map_add]; exact carrier_add f _ _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine carrier_mul f _ hmul _ _ hp ?_
    have hx : coordX f ∈ degBound f 2 := by
      have := mem_db f 2 Polynomial.X 0 (by simp) (Or.inl rfl)
      simpa using this
    have hy : coordY f ∈ degBound f 4 := by
      have := mem_db f 4 0 1 (by simp) (Or.inr (by simp))
      simpa using this
    have hxy : coordX f * coordY f ∈ degBound f 4 := by
      have := mem_db f 4 0 Polynomial.X (by simp) (Or.inr (by simp))
      simpa using this
    fin_cases i
    · change case1Map f vu ∈ _
      rw [c1u, ← one_mul Polynomial.X, ← map_one Polynomial.C, ← pow_one Polynomial.X]
      exact carrier_CX f _ _ 1 (one_db f _)
    · change case1Map f vv ∈ _
      rw [c1v, ← pow_one Polynomial.X]
      exact carrier_CX f _ _ 1 hx
    · change case1Map f vw ∈ _
      rw [c1w, ← pow_one Polynomial.X]
      refine carrier_CX f _ _ 1 ?_
      have := mem_db f 2 (Polynomial.X ^ 2) 0 (by simp) (Or.inl rfl)
      simp only [map_pow, Polynomial.aeval_X, map_zero, zero_mul, add_zero] at this
      exact this
    · change case1Map f va ∈ _
      rw [c1a]
      exact carrier_CX f _ _ 2 hy
    · change case1Map f vb ∈ _
      rw [c1b]
      exact carrier_CX f _ _ 2 hxy

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem inR0 (f : Polynomial k) (i n : ℕ) (h : i ≤ 2 * n) :
    ∃ g, isAB g ∧ case1Map f g = Polynomial.C (coordX f ^ i) * Polynomial.X ^ n := by
  by_cases hin : i ≤ n
  · refine ⟨_, isAB_A (n - i) i, ?_⟩
    rw [c1_A, show n - i + i = n by omega]
  · refine ⟨_, isAB_B (2 * n - i) (i - n), ?_⟩
    rw [c1_B, show 2 * n - i + 2 * (i - n) = i by omega, show 2 * n - i + (i - n) = n by omega]

theorem inR1 (f : Polynomial k) (i n : ℕ) (h : i + 3 ≤ 2 * n) :
    Polynomial.C (coordX f ^ i * coordY f) * Polynomial.X ^ n ∈ (case1Map f).range := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  by_cases hi : i ≤ 2 * n'
  · obtain ⟨g, -, hg⟩ := inR0 f i n' hi
    refine ⟨va * g, ?_⟩
    change case1Map f (va * g) = _
    rw [map_mul, c1a, hg, map_mul]; ring
  · have hi' : i = 2 * n' + 1 := by omega
    subst hi'
    refine ⟨vb * vw ^ n', ?_⟩
    change case1Map f (vb * vw ^ n') = _
    rw [map_mul, c1b, map_pow, c1w]
    simp only [map_pow, map_mul]
    ring

theorem case1_range_sup (f : Polynomial k) (F : Polynomial (HyperellipticCoordRing f))
    (hF : F ∈ gradedSectionCarrier f (H0_2K f)) : F ∈ (case1Map f).range := by
  rw [F.as_sum_support_C_mul_X_pow]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  obtain ⟨P, Q, he, hP, hQ⟩ := db_cases f (2 * n) _ (hF n)
  rw [he, map_add, add_mul]
  refine Subalgebra.add_mem _ ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range (p := P), map_sum, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    obtain ⟨g, -, hg⟩ := inR0 f i n (by omega)
    rw [← Polynomial.smul_C, smul_mul_assoc]
    have hmem : Polynomial.C (coordX f ^ i) * Polynomial.X ^ n ∈ (case1Map f).range := ⟨g, hg⟩
    exact Subalgebra.smul_mem _ hmem _
  · rcases hQ with hQ | hQ
    · rw [hQ]; simp
    rw [Polynomial.aeval_eq_sum_range (p := Q), Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [smul_mul_assoc, ← Polynomial.smul_C, smul_mul_assoc]
    exact Subalgebra.smul_mem _ (inR1 f i n (by omega)) _

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem X_dvd_of_eval (P : Polynomial k) (h : P.eval 0 = 0) : (Polynomial.X : Polynomial k) ∣ P := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h]

theorem hensel1 (F : Polynomial k) (b : k) (hb : b ≠ 0) (h2 : (2 : k) ≠ 0)
    (hF : F.eval 0 = b ^ 2) (N : ℕ) :
    ∃ Y : Polynomial k, Y.eval 0 = b ∧ (Polynomial.X : Polynomial k) ^ N ∣ Y ^ 2 - F := by
  induction N with
  | zero => exact ⟨Polynomial.C b, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨Y, hY0, hY⟩ := ih
    set e := Y ^ 2 - F with he
    have he0 : e.eval 0 = 0 := by rw [he]; simp [hY0, hF]
    refine ⟨Y - Polynomial.C (2 * b)⁻¹ * e,
      by rw [Polynomial.eval_sub, Polynomial.eval_mul, he0, mul_zero, sub_zero, hY0], ?_⟩
    have hc : 2 * Polynomial.C (2 * b)⁻¹ = Polynomial.C b⁻¹ := by
      rw [show (2 : Polynomial k) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]
      congr 1
      field_simp
    have e1 : (Y - Polynomial.C (2 * b)⁻¹ * e) ^ 2 - F =
        e * (e * Polynomial.C (2 * b)⁻¹ ^ 2) + e * (1 - Polynomial.C b⁻¹ * Y) := by
      rw [he]; linear_combination (-(Y * (Y ^ 2 - F))) * hc
    rw [e1, pow_succ]
    have hx1 : (Polynomial.X : Polynomial k) ∣ 1 - Polynomial.C b⁻¹ * Y :=
      X_dvd_of_eval _ (by simp [hY0, hb])
    have hx2 : (Polynomial.X : Polynomial k) ∣ e * Polynomial.C (2 * b)⁻¹ ^ 2 :=
      dvd_mul_of_dvd_left (X_dvd_of_eval _ he0) _
    exact dvd_add (mul_dvd_mul hY hx2) (mul_dvd_mul hY hx1)

theorem comp_add_expand (F Xn h : Polynomial k) : ∃ q : Polynomial k,
    F.comp (Xn + h) = F.comp Xn + (Polynomial.derivative F).comp Xn * h + q * h ^ 2 := by
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion (F.map Polynomial.C) Xn h
  refine ⟨q, ?_⟩
  rw [Polynomial.derivative_map] at hq
  simp only [Polynomial.eval_map] at hq
  exact hq

theorem hensel2 (F : Polynomial k) (hF0 : F.eval 0 = 0)
    (hF1 : (Polynomial.derivative F).eval 0 ≠ 0) (N : ℕ) :
    ∃ Xn : Polynomial k, Xn.eval 0 = 0 ∧
      (Polynomial.X : Polynomial k) ^ N ∣ F.comp Xn - Polynomial.X ^ 2 := by
  induction N with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨Xn, hX0, hX⟩ := ih
    set c := (Polynomial.derivative F).eval 0 with hc
    set e := F.comp Xn - Polynomial.X ^ 2 with he
    have he0 : e.eval 0 = 0 := by
      rw [he, Polynomial.eval_sub, Polynomial.eval_comp, hX0, hF0]; simp
    refine ⟨Xn + (-(Polynomial.C c⁻¹ * e)),
      by rw [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, he0, mul_zero, neg_zero,
        add_zero, hX0], ?_⟩
    obtain ⟨q, hq⟩ := comp_add_expand F Xn (-(Polynomial.C c⁻¹ * e))
    have e1 : F.comp (Xn + -(Polynomial.C c⁻¹ * e)) - Polynomial.X ^ 2 =
        e * (e * (q * Polynomial.C c⁻¹ ^ 2)) +
          e * (1 - Polynomial.C c⁻¹ * (Polynomial.derivative F).comp Xn) := by
      rw [hq, he]; ring
    rw [e1, pow_succ]
    have hx1 : (Polynomial.X : Polynomial k) ∣
        1 - Polynomial.C c⁻¹ * (Polynomial.derivative F).comp Xn :=
      X_dvd_of_eval _ (by simp [Polynomial.eval_comp, hX0, ← hc, hF1])
    have hx2 : (Polynomial.X : Polynomial k) ∣ e * (q * Polynomial.C c⁻¹ ^ 2) :=
      dvd_mul_of_dvd_left (X_dvd_of_eval _ he0) _
    exact dvd_add (mul_dvd_mul hX hx2) (mul_dvd_mul hX hx1)

theorem hensel2_sq (F : Polynomial k) (hF0 : F.eval 0 = 0)
    (hF1 : (Polynomial.derivative F).eval 0 ≠ 0) (N : ℕ) (hN : 2 ≤ N) (Xn : Polynomial k)
    (hX0 : Xn.eval 0 = 0) (hX : (Polynomial.X : Polynomial k) ^ N ∣ F.comp Xn - Polynomial.X ^ 2) :
    (Polynomial.X : Polynomial k) ^ 2 ∣ Xn := by
  have h1 : (Polynomial.X : Polynomial k) ^ 2 ∣ F.comp Xn - Polynomial.X ^ 2 :=
    (pow_dvd_pow _ hN).trans hX
  have h2 : (Polynomial.X : Polynomial k) ^ 2 ∣ F.comp Xn := by
    have := dvd_add h1 (dvd_refl ((Polynomial.X : Polynomial k) ^ 2))
    simpa using this
  obtain ⟨q, hq⟩ := comp_add_expand F 0 Xn
  rw [zero_add] at hq
  have hc0 : F.comp 0 = Polynomial.C (F.eval 0) := by
    rw [Polynomial.comp, Polynomial.eval₂_at_zero]; simp [Polynomial.coeff_zero_eq_eval_zero]
  have hd0 : (Polynomial.derivative F).comp 0 = Polynomial.C ((Polynomial.derivative F).eval 0) := by
    rw [Polynomial.comp, Polynomial.eval₂_at_zero]; simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [hc0, hd0, hF0, map_zero, zero_add] at hq
  have hXX : (Polynomial.X : Polynomial k) ∣ Xn := X_dvd_of_eval _ hX0
  have h3 : (Polynomial.X : Polynomial k) ^ 2 ∣ q * Xn ^ 2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXX 2) _
  have h4 : (Polynomial.X : Polynomial k) ^ 2 ∣
      Polynomial.C ((Polynomial.derivative F).eval 0) * Xn := by
    have := dvd_sub h2 h3
    rw [hq] at this
    simpa using this
  have hu : IsUnit (Polynomial.C ((Polynomial.derivative F).eval 0)) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ hF1)
  exact (hu.dvd_mul_left).1 h4

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- truncated polynomial ring k[t]/(t^N) -/
noncomputable abbrev jetR (k : Type*) [Field k] (N : ℕ) : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial k) ^ N)

theorem jet_aeval (N : ℕ) (P0 : Polynomial k) (f : Polynomial k) :
    Polynomial.aeval (AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P0) f =
      AdjoinRoot.mk _ (f.comp P0) := by
  have := Polynomial.aeval_algHom_apply (AdjoinRoot.mkₐ ((Polynomial.X : Polynomial k) ^ N)) P0 f
  rw [AdjoinRoot.coe_mkₐ] at this
  rw [this, Polynomial.comp_eq_aeval]

theorem homG_ker (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) :
    ∀ a ∈ Ideal.span ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} : Set (MvPolynomial (Fin 2) k)),
      MvPolynomial.aeval (R := k) ![AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P0,
        AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P1] a = 0 := by
  intro a ha
  have hle : Ideal.span ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} : Set (MvPolynomial (Fin 2) k)) ≤
      RingHom.ker (MvPolynomial.aeval (R := k) ![AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P0,
        AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P1]).toRingHom := by
    rw [Ideal.span_le]
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change MvPolynomial.aeval _ _ = 0
    rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
      MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [jet_aeval, ← map_pow, ← map_sub, AdjoinRoot.mk_eq_zero]
    exact h
  exact RingHom.mem_ker.1 (hle ha)

/-- the jet homomorphism -/
noncomputable def homG (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) :
    HyperellipticCoordRing f →ₐ[k] jetR k N :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![AdjoinRoot.mk _ P0, AdjoinRoot.mk _ P1])
    (homG_ker f N P0 P1 h)

theorem homG_x (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) :
    homG f N P0 P1 h (coordX f) = AdjoinRoot.mk _ P0 :=
  MvPolynomial.aeval_X _ 0

theorem homG_y (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) :
    homG f N P0 P1 h (coordY f) = AdjoinRoot.mk _ P1 :=
  MvPolynomial.aeval_X _ 1

theorem homG_P (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (P : Polynomial k) :
    homG f N P0 P1 h (Polynomial.aeval (coordX f) P) = AdjoinRoot.mk _ (P.comp P0) := by
  rw [← Polynomial.aeval_algHom_apply, homG_x, jet_aeval]

theorem homG_nf (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (P Q : Polynomial k) :
    homG f N P0 P1 h (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      AdjoinRoot.mk _ (P.comp P0 + Q.comp P0 * P1) := by
  rw [map_add, map_mul, homG_P, homG_P, homG_y, map_add, map_mul]

theorem homG_kill (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (a b : k)
    (ha : P0.eval 0 = a) (hb : P1.eval 0 = b) (g : HyperellipticCoordRing f)
    (hg : g ∈ pointIdeal f a b ^ N) : homG f N P0 P1 h g = 0 := by
  have hI : Ideal.map (homG f N P0 P1 h) (pointIdeal f a b) ≤
      Ideal.span {AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) Polynomial.X} := by
    rw [pointIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hz with rfl | rfl
    · rw [map_sub, homG_x, AlgHom.commutes, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      change _ ∣ AdjoinRoot.mk _ P0 - AdjoinRoot.mk _ (Polynomial.C a)
      rw [← map_sub]
      obtain ⟨c, hc⟩ := X_dvd_of_eval (P0 - Polynomial.C a) (by simp [ha])
      rw [hc, map_mul]
      exact dvd_mul_right _ _
    · rw [map_sub, homG_y, AlgHom.commutes, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
      change _ ∣ AdjoinRoot.mk _ P1 - AdjoinRoot.mk _ (Polynomial.C b)
      rw [← map_sub]
      obtain ⟨c, hc⟩ := X_dvd_of_eval (P1 - Polynomial.C b) (by simp [hb])
      rw [hc, map_mul]
      exact dvd_mul_right _ _
  have h1 : homG f N P0 P1 h g ∈ Ideal.map (homG f N P0 P1 h) (pointIdeal f a b ^ N) :=
    Ideal.mem_map_of_mem _ hg
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hI N h1
  rw [Ideal.span_singleton_pow, ← map_pow, AdjoinRoot.mk_self, Ideal.span_singleton_eq_bot.2 rfl] at h2
  exact h2

/-- coefficient functional on jets -/
noncomputable def jc (N i : ℕ) : jetR k N →ₗ[k] k :=
  (Polynomial.lcoeff k i) ∘ₗ ((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow N)))

theorem jc_mk (N i : ℕ) (hi : i < N) (P : Polynomial k) :
    jc N i (AdjoinRoot.mk _ P) = P.coeff i := by
  change (P %ₘ (Polynomial.X ^ N)).coeff i = P.coeff i
  conv_rhs => rw [← Polynomial.modByMonic_add_div P (Polynomial.X ^ N)]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero]

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem unit_inv_mod (U : Polynomial k) (hU : U.eval 0 ≠ 0) (n : ℕ) :
    ∃ V : Polynomial k, (Polynomial.X : Polynomial k) ^ n ∣ U * V - 1 := by
  have h1 : IsCoprime U (Polynomial.X : Polynomial k) := by
    obtain ⟨q, hq⟩ := X_dvd_of_eval (U - Polynomial.C (U.eval 0)) (by simp)
    refine ⟨Polynomial.C (U.eval 0)⁻¹, -(Polynomial.C (U.eval 0)⁻¹ * q), ?_⟩
    have hc : Polynomial.C (U.eval 0)⁻¹ * Polynomial.C (U.eval 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hU, map_one]
    linear_combination (Polynomial.C (U.eval 0)⁻¹) * hq + hc
  obtain ⟨a, b, hab⟩ := h1.pow_right (n := n)
  exact ⟨a, ⟨-b, by linear_combination hab⟩⟩

theorem loc_surj1 (a : k) (U : Polynomial k) (hU : U.eval 0 ≠ 0) (n : ℕ) (R : Polynomial k) :
    ∃ P : Polynomial k, (P = 0 ∨ P.natDegree < n) ∧
      (Polynomial.X : Polynomial k) ^ n ∣ U * P.comp (Polynomial.X + Polynomial.C a) - R := by
  obtain ⟨V, hV⟩ := unit_inv_mod U hU n
  have hm : ((Polynomial.X : Polynomial k) ^ n).Monic := Polynomial.monic_X_pow n
  refine ⟨((R * V) %ₘ (Polynomial.X ^ n)).comp (Polynomial.X - Polynomial.C a), ?_, ?_⟩
  · by_cases h0 : (R * V) %ₘ (Polynomial.X ^ n) = 0
    · left; rw [h0, Polynomial.zero_comp]
    · right
      rw [Polynomial.natDegree_comp]
      simp only [Polynomial.natDegree_X_sub_C, mul_one]
      have hn : n ≠ 0 := by
        rintro rfl
        simp at h0
      have := Polynomial.natDegree_modByMonic_lt (R * V) hm (by
        intro h; have := congrArg Polynomial.natDegree h; simp at this; omega)
      simpa using this
  · rw [Polynomial.comp_assoc]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
      Polynomial.comp_X]
    have e : U * ((R * V) %ₘ (Polynomial.X ^ n)) - R =
        R * (U * V - 1) - U * (Polynomial.X ^ n * ((R * V) /ₘ (Polynomial.X ^ n))) := by
      have := Polynomial.modByMonic_add_div (R * V) (Polynomial.X ^ n : Polynomial k)
      linear_combination U * this
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hV _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem lead_step (j : ℕ) (R E : Polynomial k) (hR : (Polynomial.X : Polynomial k) ^ j ∣ R)
    (E' : Polynomial k) (hE : E = Polynomial.X ^ j * E') (hE0 : E'.eval 0 ≠ 0) :
    ∃ c : k, (Polynomial.X : Polynomial k) ^ (j + 1) ∣ R - Polynomial.C c * E := by
  obtain ⟨R', rfl⟩ := hR
  refine ⟨R'.eval 0 / E'.eval 0, ?_⟩
  rw [hE, pow_succ]
  have : R' - Polynomial.C (R'.eval 0 / E'.eval 0) * E' =
      R' - Polynomial.C (R'.eval 0 / E'.eval 0) * E' := rfl
  have h1 : (Polynomial.X : Polynomial k) ∣ R' - Polynomial.C (R'.eval 0 / E'.eval 0) * E' :=
    X_dvd_of_eval _ (by simp [div_mul_cancel₀ _ hE0])
  have e : Polynomial.X ^ j * R' - Polynomial.C (R'.eval 0 / E'.eval 0) * (Polynomial.X ^ j * E') =
      Polynomial.X ^ j * (R' - Polynomial.C (R'.eval 0 / E'.eval 0) * E') := by ring
  rw [e]
  exact mul_dvd_mul_left _ h1

theorem loc_surj2 (Xn W U : Polynomial k) (hXn : Xn = Polynomial.X ^ 2 * W)
    (hW : W.eval 0 ≠ 0) (hU : U.eval 0 ≠ 0) (n : ℕ) (R : Polynomial k) :
    ∃ P Q : Polynomial k, (∀ i, n ≤ 2 * i → P.coeff i = 0) ∧
      (∀ i, n ≤ 2 * i + 1 → Q.coeff i = 0) ∧
      (Polynomial.X : Polynomial k) ^ n ∣ U * (P.comp Xn + Q.comp Xn * Polynomial.X) - R := by
  suffices h : ∀ m, m ≤ n → ∀ R : Polynomial k, (Polynomial.X : Polynomial k) ^ (n - m) ∣ R →
      ∃ P Q : Polynomial k, (∀ i, n ≤ 2 * i → P.coeff i = 0) ∧
      (∀ i, n ≤ 2 * i + 1 → Q.coeff i = 0) ∧
      (Polynomial.X : Polynomial k) ^ n ∣ U * (P.comp Xn + Q.comp Xn * Polynomial.X) - R by
    exact h n le_rfl R (by simp)
  intro m
  induction m with
  | zero =>
    intro _ R hR
    refine ⟨0, 0, fun _ _ => by simp, fun _ _ => by simp, ?_⟩
    simpa using hR
  | succ m ih =>
    intro hm R hR
    set j := n - (m + 1) with hj
    have hjn : j < n := by omega
    have hj1 : j + 1 = n - m := by omega
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · -- even: use P
      have hE : U * Xn ^ i = Polynomial.X ^ j * (U * W ^ i) := by
        rw [hXn, hi]; ring
      obtain ⟨c, hc⟩ := lead_step j R _ hR _ hE (by simp [hU, hW])
      rw [hj1] at hc
      obtain ⟨P1, Q1, hP1, hQ1, hd⟩ := ih (by omega) _ hc
      refine ⟨P1 + Polynomial.C c * Polynomial.X ^ i, Q1, ?_, hQ1, ?_⟩
      · intro i' hi'
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hP1 i' hi', if_neg (by omega),
          add_zero]
      · have e : U * ((P1 + Polynomial.C c * Polynomial.X ^ i).comp Xn + Q1.comp Xn * Polynomial.X) - R
            = (U * (P1.comp Xn + Q1.comp Xn * Polynomial.X) - (R - Polynomial.C c * (U * Xn ^ i))) := by
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.X_pow_comp]
          ring
        rw [e]
        exact hd
    · -- odd: use Q
      have hE : U * (Xn ^ i * Polynomial.X) = Polynomial.X ^ j * (U * W ^ i) := by
        rw [hXn, hi]; ring
      obtain ⟨c, hc⟩ := lead_step j R _ hR _ hE (by simp [hU, hW])
      rw [hj1] at hc
      obtain ⟨P1, Q1, hP1, hQ1, hd⟩ := ih (by omega) _ hc
      refine ⟨P1, Q1 + Polynomial.C c * Polynomial.X ^ i, hP1, ?_, ?_⟩
      · intro i' hi'
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, hQ1 i' hi', if_neg (by omega),
          add_zero]
      · have e : U * (P1.comp Xn + (Q1 + Polynomial.C c * Polynomial.X ^ i).comp Xn * Polynomial.X) - R
            = (U * (P1.comp Xn + Q1.comp Xn * Polynomial.X) -
              (R - Polynomial.C c * (U * (Xn ^ i * Polynomial.X)))) := by
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.X_pow_comp]
          ring
        rw [e]
        exact hd

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem sq_dvd_of_deriv (f : Polynomial k) (a : k) (h0 : f.eval a = 0)
    (h1 : (Polynomial.derivative f).eval a = 0) : (Polynomial.X - Polynomial.C a) ^ 2 ∣ f := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.2 h0
  have hd : (Polynomial.derivative f).eval a = g.eval a := by
    rw [hg]; simp [Polynomial.derivative_mul]
  rw [hd] at h1
  obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.2 h1
  exact ⟨g', by rw [hg, hg']; ring⟩

theorem shift_comp (f : Polynomial k) (a : k) (Xn : Polynomial k) :
    (f.comp (Polynomial.X + Polynomial.C a)).comp Xn = f.comp (Xn + Polynomial.C a) := by
  rw [Polynomial.comp_assoc]; simp

theorem type2_data (f : Polynomial k) (a : k) (h0 : f.eval a = 0)
    (hns : ¬ (Polynomial.X - Polynomial.C a) ^ 2 ∣ f) (N : ℕ) :
    ∃ Xn W : Polynomial k, Xn = Polynomial.X ^ 2 * W ∧ W.eval 0 ≠ 0 ∧
      (Polynomial.X : Polynomial k) ^ N ∣ Polynomial.X ^ 2 - f.comp (Xn + Polynomial.C a) := by
  set F := f.comp (Polynomial.X + Polynomial.C a) with hF
  have hF0 : F.eval 0 = 0 := by simp [hF, Polynomial.eval_comp, h0]
  have hF1 : (Polynomial.derivative F).eval 0 ≠ 0 := by
    intro h
    apply hns
    apply sq_dvd_of_deriv f a h0
    rw [hF, Polynomial.derivative_comp] at h
    simpa [Polynomial.eval_comp] using h
  obtain ⟨Xn, hX0, hX⟩ := hensel2 F hF0 hF1 (N + 3)
  obtain ⟨W, hW⟩ := hensel2_sq F hF0 hF1 (N + 3) (by omega) Xn hX0 hX
  refine ⟨Xn, W, hW, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := comp_add_expand F 0 Xn
    rw [zero_add] at hq
    have hc0 : F.comp 0 = Polynomial.C (F.eval 0) := by
      rw [Polynomial.comp, Polynomial.eval₂_at_zero]; simp [Polynomial.coeff_zero_eq_eval_zero]
    have hd0 : (Polynomial.derivative F).comp 0 =
        Polynomial.C ((Polynomial.derivative F).eval 0) := by
      rw [Polynomial.comp, Polynomial.eval₂_at_zero]; simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [hc0, hd0, hF0, map_zero, zero_add] at hq
    have h3 : (Polynomial.X : Polynomial k) ^ 3 ∣ F.comp Xn - Polynomial.X ^ 2 :=
      (pow_dvd_pow _ (by omega)).trans hX
    rw [hq, hW] at h3
    have e : Polynomial.C ((Polynomial.derivative F).eval 0) * (Polynomial.X ^ 2 * W) +
        q * (Polynomial.X ^ 2 * W) ^ 2 - Polynomial.X ^ 2 =
        Polynomial.X ^ 2 * (Polynomial.C ((Polynomial.derivative F).eval 0) * W - 1 +
          q * Polynomial.X ^ 2 * W ^ 2) := by ring
    rw [e, show (3 : ℕ) = 2 + 1 from rfl, pow_add] at h3
    have h4 := (mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero)).1 h3
    rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h4
    simp at h4
    intro hW0
    rw [hW0] at h4
    simp at h4
  · rw [← shift_comp, ← hF]
    have := (pow_dvd_pow (Polynomial.X : Polynomial k) (show N ≤ N + 3 by omega)).trans hX
    rw [← dvd_neg]
    convert this using 1
    ring

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem deg_of_coeff (P : Polynomial k) (n c : ℕ) (h : ∀ i, n ≤ 2 * i + c → P.coeff i = 0) :
    P = 0 ∨ 2 * P.natDegree + c < n := by
  by_cases hP : P = 0
  · exact Or.inl hP
  · right
    by_contra hc
    exact hP (Polynomial.leadingCoeff_eq_zero.1 (h _ (by omega)))

theorem ls_type1 (f : Polynomial k) (n m : ℕ) (hnm : n ≤ m) (a : k) (Y : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ n ∣ Y ^ 2 - f.comp (Polynomial.X + Polynomial.C a))
    (U : Polynomial k) (hU : U.eval 0 ≠ 0) (R : Polynomial k) :
    ∃ g ∈ degBound f m, AdjoinRoot.mk _ U * homG f n _ _ h g = AdjoinRoot.mk _ R := by
  obtain ⟨P, hP, hd⟩ := loc_surj1 a U hU n R
  refine ⟨Polynomial.aeval (coordX f) P, ?_, ?_⟩
  · have hdeg : P.natDegree ≤ m := by
      rcases hP with hP | hP
      · rw [hP]; simp
      · omega
    have := mem_db f m P 0 hdeg (Or.inl rfl)
    simpa using this
  · rw [homG_P, ← map_mul, AdjoinRoot.mk_eq_mk]
    exact hd

theorem ls_type2 (f : Polynomial k) (n : ℕ) (a : k) (Xn W : Polynomial k)
    (hXn : Xn = Polynomial.X ^ 2 * W) (hW : W.eval 0 ≠ 0)
    (h : (Polynomial.X : Polynomial k) ^ n ∣ Polynomial.X ^ 2 - f.comp (Xn + Polynomial.C a))
    (U : Polynomial k) (hU : U.eval 0 ≠ 0) (R : Polynomial k) :
    ∃ g ∈ degBound f (2 * n), AdjoinRoot.mk _ U * homG f n _ _ h g = AdjoinRoot.mk _ R := by
  obtain ⟨P, Q, hP, hQ, hd⟩ := loc_surj2 Xn W U hXn hW hU n R
  refine ⟨Polynomial.aeval (coordX f) (P.comp (Polynomial.X - Polynomial.C a)) +
    Polynomial.aeval (coordX f) (Q.comp (Polynomial.X - Polynomial.C a)) * coordY f, ?_, ?_⟩
  · have hP' := deg_of_coeff P n 0 (by simpa using hP)
    have hQ' := deg_of_coeff Q n 1 hQ
    refine mem_db f _ _ _ ?_ ?_
    · rw [Polynomial.natDegree_comp]
      simp only [Polynomial.natDegree_X_sub_C, mul_one]
      rcases hP' with h0 | h0
      · rw [h0]; simp
      · omega
    · rcases hQ' with h0 | h0
      · left; rw [h0, Polynomial.zero_comp]
      · right
        rw [Polynomial.natDegree_comp]
        simp only [Polynomial.natDegree_X_sub_C, mul_one]
        omega
  · rw [homG_nf, ← map_mul, AdjoinRoot.mk_eq_mk]
    have e1 : (P.comp (Polynomial.X - Polynomial.C a)).comp (Xn + Polynomial.C a) = P.comp Xn := by
      rw [Polynomial.comp_assoc]; simp
    have e2 : (Q.comp (Polynomial.X - Polynomial.C a)).comp (Xn + Polynomial.C a) = Q.comp Xn := by
      rw [Polynomial.comp_assoc]; simp
    rw [e1, e2]
    exact hd

instance jetR_fin (n : ℕ) : Module.Finite k (jetR k n) :=
  (Polynomial.monic_X_pow (R := k) n).finite_adjoinRoot

theorem finrank_jet (n : ℕ) : Module.finrank k (jetR k n) = n := by
  rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := k) n)).finrank]
  simp

/-- the upper bound principle -/
theorem finrank_le_of_jets (f : Polynomial k) (m : ℕ) (H : Submodule k (HyperellipticCoordRing f))
    {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (Λ : HyperellipticCoordRing f →ₗ[k] T) (hH : H ≤ degBound f m) (hk : ∀ g ∈ H, Λ g = 0)
    (hs : ∀ t, ∃ g ∈ degBound f m, Λ g = t) :
    Module.finrank k H + Module.finrank k T ≤ Module.finrank k (degBound f m) := by
  have := degBound_fin f m
  set Λ' := Λ ∘ₗ (degBound f m).subtype
  have hsurj : Function.Surjective Λ' := by
    intro t
    obtain ⟨g, hg, rfl⟩ := hs t
    exact ⟨⟨g, hg⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Λ'
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at hrn
  have hle : H ≤ (LinearMap.ker Λ').map (degBound f m).subtype := by
    intro g hg
    exact ⟨⟨g, hH hg⟩, hk g hg, rfl⟩
  have h1 := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq] at h1
  omega

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- local surjectivity property of a jet homomorphism -/
def LSprop (f : Polynomial k) (n m : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ n ∣ P1 ^ 2 - f.comp P0) : Prop :=
  ∀ U : Polynomial k, U.eval 0 ≠ 0 → ∀ R : Polynomial k,
    ∃ g ∈ degBound f m, AdjoinRoot.mk _ U * homG f n P0 P1 h g = AdjoinRoot.mk _ R

theorem point_pkg (f : Polynomial k) (h2 : (2 : k) ≠ 0) (a b : k) (hab : f.eval a = b ^ 2)
    (hns : b = 0 → ¬ (Polynomial.X - Polynomial.C a) ^ 2 ∣ f) (n : ℕ) :
    ∃ P0 P1 : Polynomial k, ∃ h : (Polynomial.X : Polynomial k) ^ n ∣ P1 ^ 2 - f.comp P0,
      P0.eval 0 = a ∧ P1.eval 0 = b ∧ LSprop f n (2 * n) P0 P1 h := by
  by_cases hb : b = 0
  · subst hb
    have h0 : f.eval a = 0 := by rw [hab]; ring
    obtain ⟨Xn, W, hXn, hW, hd⟩ := type2_data f a h0 (hns rfl) n
    refine ⟨Xn + Polynomial.C a, Polynomial.X, hd, by simp [hXn], by simp, ?_⟩
    intro U hU R
    exact ls_type2 f n a Xn W hXn hW hd U hU R
  · obtain ⟨Y, hY0, hY⟩ := hensel1 (f.comp (Polynomial.X + Polynomial.C a)) b hb h2
      (by simp [Polynomial.eval_comp, hab]) n
    refine ⟨Polynomial.X + Polynomial.C a, Y, hY, by simp, hY0, ?_⟩
    intro U hU R
    exact ls_type1 f n (2 * n) (by omega) a Y hY U hU R

theorem homG_sub_const (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (c : k) :
    homG f N P0 P1 h (coordX f - algebraMap k _ c) = AdjoinRoot.mk _ (P0 - Polynomial.C c) := by
  rw [map_sub, homG_x, AlgHom.commutes, map_sub]
  rfl

theorem pow_db (f : Polynomial k) (c : k) (n : ℕ) :
    (coordX f - algebraMap k _ c) ^ n ∈ degBound f n := by
  have := mem_db f n ((Polynomial.X - Polynomial.C c) ^ n) 0
    (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]) (Or.inl rfl)
  simpa [Polynomial.aeval_def] using this

theorem gen_mem (f : Polynomial k) (a b : k) :
    coordX f - algebraMap k _ a ∈ pointIdeal f a b :=
  Ideal.subset_span (by simp)

theorem case2_upper (f : Polynomial k) (h2 : (2 : k) ≠ 0) (h6 : f.natDegree = 6) (α β : k)
    (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2)
    (hα : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) (hβ : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (n : ℕ) (hn : 1 ≤ n) : Module.finrank k (H0_node f α β n) ≤ 4 * n - 1 := by
  obtain ⟨Pp, Qp, hp, hp0, hp1, LSp⟩ := point_pkg f h2 0 (-α) (by rw [h0]; ring)
    (fun h => by rw [neg_eq_zero] at h; simpa using hα h) n
  obtain ⟨Pq, Qq, hq, hq0, hq1, LSq⟩ := point_pkg f h2 1 (-β) (by rw [h1]; ring)
    (fun h => by rw [neg_eq_zero] at h; simpa using hβ h) n
  have key := finrank_le_of_jets f (3 * n) (H0_node f α β n)
    ((homG f n Pp Qp hp).toLinearMap.prod (homG f n Pq Qq hq).toLinearMap) inf_le_left ?_ ?_
  · rw [Module.finrank_prod, finrank_jet, degBound_finrank] at key
    omega
  · intro g hg
    rw [H0_node, Submodule.mem_inf, Submodule.mem_inf, Submodule.restrictScalars_mem,
      Submodule.restrictScalars_mem] at hg
    change ((homG f n Pp Qp hp) g, (homG f n Pq Qq hq) g) = (0, 0)
    rw [homG_kill f n Pp Qp hp 0 (-α) hp0 hp1 g hg.2.1,
      homG_kill f n Pq Qq hq 1 (-β) hq0 hq1 g hg.2.2]
  · rintro ⟨t1, t2⟩
    obtain ⟨R1, rfl⟩ := AdjoinRoot.mk_surjective t1
    obtain ⟨R2, rfl⟩ := AdjoinRoot.mk_surjective t2
    obtain ⟨g1, hg1, he1⟩ := LSp ((Pp - Polynomial.C 1) ^ n) (by simp [hp0]) R1
    obtain ⟨g2, hg2, he2⟩ := LSq (Pq ^ n) (by simp [hq0]) R2
    refine ⟨(coordX f - algebraMap k _ 1) ^ n * g1 + (coordX f - algebraMap k _ 0) ^ n * g2,
      ?_, ?_⟩
    · have e : 3 * n = n + 2 * n := by ring
      rw [e]
      exact Submodule.add_mem _ (db_mul f h6 _ _ _ _ (pow_db f 1 n) hg1)
        (db_mul f h6 _ _ _ _ (pow_db f 0 n) hg2)
    · have k1 : homG f n Pq Qq hq ((coordX f - algebraMap k _ 1) ^ n * g1) = 0 :=
        homG_kill f n Pq Qq hq 1 (-β) hq0 hq1 _
          (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (gen_mem f 1 (-β)) n))
      have k2 : homG f n Pp Qp hp ((coordX f - algebraMap k _ 0) ^ n * g2) = 0 :=
        homG_kill f n Pp Qp hp 0 (-α) hp0 hp1 _
          (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (gen_mem f 0 (-α)) n))
      change (homG f n Pp Qp hp _, homG f n Pq Qq hq _) = _
      rw [map_add, map_add, k1, k2, add_zero, zero_add]
      refine Prod.ext ?_ ?_
      · change homG f n Pp Qp hp _ = _
        rw [map_mul, map_pow, homG_sub_const, ← map_pow, he1]
      · change homG f n Pq Qq hq _ = _
        rw [map_mul, map_pow, homG_sub_const, map_zero, sub_zero, ← map_pow, he2]

theorem case3_upper (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α : k)
    (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) : Module.finrank k (H0_cusp f α n) ≤ 4 * n - 1 := by
  obtain ⟨Y, hY0, hY⟩ := hensel1 (f.comp (Polynomial.X + Polynomial.C 0)) (-α) (neg_ne_zero.2 hα) h2
      (by simp [Polynomial.eval_comp, h0]) (2 * n)
  have key := finrank_le_of_jets f (3 * n) (H0_cusp f α n)
    (homG f (2 * n) _ _ hY).toLinearMap inf_le_left ?_ ?_
  · rw [finrank_jet, degBound_finrank] at key
    omega
  · intro g hg
    rw [H0_cusp, Submodule.mem_inf, Submodule.restrictScalars_mem] at hg
    exact homG_kill f (2 * n) _ _ hY 0 (-α) (by simp) hY0 g hg.2
  · intro t
    obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective t
    obtain ⟨g, hg, he⟩ := ls_type1 f (2 * n) (3 * n) (by omega) 0 Y hY 1 (by simp) R
    refine ⟨g, hg, ?_⟩
    rw [map_one, one_mul] at he
    exact he

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- D0 -/
noncomputable def D0e (f : Polynomial k) (δ : k) : HyperellipticCoordRing f :=
  coordX f * (coordX f - algebraMap k _ δ)
/-- L + y -/
noncomputable def we (f : Polynomial k) (l₀ l₁ : k) : HyperellipticCoordRing f :=
  (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f
/-- image of T -/
noncomputable def Tce (f : Polynomial k) (δ l₀ l₁ : k) : HyperellipticCoordRing f :=
  coordX f * (we f l₀ l₁ ^ 2 - coordX f ^ 2 * D0e f δ ^ 2)

theorem g4_0 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 0) = Polynomial.C (D0e f δ) * Polynomial.X := by
  simp [deg4Map, D0e]
theorem g4_1 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 1) =
      Polynomial.C (coordX f * D0e f δ) * Polynomial.X := by
  simp [deg4Map, D0e]
theorem g4_2 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 2) = Polynomial.C (we f l₀ l₁) * Polynomial.X := by
  simp [deg4Map, we]
theorem g4_3 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 3) = Polynomial.C (Tce f δ l₀ l₁) * Polynomial.X ^ 2 := by
  simp [deg4Map, Tce, we, D0e]

/-- the degree n piece of the image -/
noncomputable def Vn (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) :
    Submodule k (HyperellipticCoordRing f) where
  carrier := {c | Polynomial.C c * Polynomial.X ^ n ∈ (deg4Map f δ l₀ l₁).range}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add, add_mul] at *
    exact Subalgebra.add_mem _ ha hb
  zero_mem' := by
    change Polynomial.C 0 * Polynomial.X ^ n ∈ (deg4Map f δ l₀ l₁).range
    rw [map_zero, zero_mul]
    exact Subalgebra.zero_mem _
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    rw [← Polynomial.smul_C, smul_mul_assoc]
    exact Subalgebra.smul_mem _ ha c

theorem Vn_mem (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) (s : MvPolynomial (Fin 4) k)
    (c : HyperellipticCoordRing f)
    (h : deg4Map f δ l₀ l₁ s = Polynomial.C c * Polynomial.X ^ n) : c ∈ Vn f δ l₀ l₁ n :=
  ⟨s, h⟩

theorem Vn_mul (f : Polynomial k) (δ l₀ l₁ : k) (n m : ℕ) (a b : HyperellipticCoordRing f)
    (ha : a ∈ Vn f δ l₀ l₁ n) (hb : b ∈ Vn f δ l₀ l₁ m) : a * b ∈ Vn f δ l₀ l₁ (n + m) := by
  change Polynomial.C (a * b) * Polynomial.X ^ (n + m) ∈ (deg4Map f δ l₀ l₁).range
  have : Polynomial.C (a * b) * Polynomial.X ^ (n + m) =
      (Polynomial.C a * Polynomial.X ^ n) * (Polynomial.C b * Polynomial.X ^ m) := by
    rw [map_mul, pow_add]; ring
  rw [this]
  exact Subalgebra.mul_mem _ ha hb

theorem Vn_D0 (f : Polynomial k) (δ l₀ l₁ : k) : D0e f δ ∈ Vn f δ l₀ l₁ 1 :=
  Vn_mem f δ l₀ l₁ 1 _ _ (by rw [g4_0, pow_one])
theorem Vn_xD0 (f : Polynomial k) (δ l₀ l₁ : k) : coordX f * D0e f δ ∈ Vn f δ l₀ l₁ 1 :=
  Vn_mem f δ l₀ l₁ 1 _ _ (by rw [g4_1, pow_one])
theorem Vn_w (f : Polynomial k) (δ l₀ l₁ : k) : we f l₀ l₁ ∈ Vn f δ l₀ l₁ 1 :=
  Vn_mem f δ l₀ l₁ 1 _ _ (by rw [g4_2, pow_one])
theorem Vn_T (f : Polynomial k) (δ l₀ l₁ : k) : Tce f δ l₀ l₁ ∈ Vn f δ l₀ l₁ 2 :=
  Vn_mem f δ l₀ l₁ 2 _ _ (by rw [g4_3])

theorem Vn_pow (f : Polynomial k) (δ l₀ l₁ : k) (a : HyperellipticCoordRing f) (n : ℕ)
    (ha : a ∈ Vn f δ l₀ l₁ 1) : a ^ n ∈ Vn f δ l₀ l₁ n := by
  induction n with
  | zero =>
    change Polynomial.C (a ^ 0) * Polynomial.X ^ 0 ∈ (deg4Map f δ l₀ l₁).range
    simp only [pow_zero, map_one, mul_one]
    exact Subalgebra.one_mem _
  | succ n ih => rw [pow_succ a n]; exact Vn_mul f δ l₀ l₁ n 1 _ _ ih ha

/-- range is contained in the graded carrier for any multiplicative H containing generators -/
theorem g4_range_sub (f : Polynomial k) (δ l₀ l₁ : k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hmul : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b ∈ H (i + j)) (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hD : D0e f δ ∈ H 1) (hxD : coordX f * D0e f δ ∈ H 1) (hw : we f l₀ l₁ ∈ H 1)
    (hT : Tce f δ l₀ l₁ ∈ H 2) (s : MvPolynomial (Fin 4) k) :
    deg4Map f δ l₀ l₁ s ∈ gradedSectionCarrier f H := by
  induction s using MvPolynomial.induction_on with
  | C c =>
    rw [deg4Map, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, ← mul_one (Polynomial.C _),
      ← pow_zero (Polynomial.X : Polynomial (HyperellipticCoordRing f))]
    apply carrier_CX
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ h1
  | add p q hp hq => rw [map_add]; exact carrier_add f _ _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine carrier_mul f _ hmul _ _ hp ?_
    fin_cases i
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 0) ∈ _
      rw [g4_0, ← pow_one Polynomial.X]; exact carrier_CX f _ _ 1 hD
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 1) ∈ _
      rw [g4_1, ← pow_one Polynomial.X]; exact carrier_CX f _ _ 1 hxD
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 2) ∈ _
      rw [g4_2, ← pow_one Polynomial.X]; exact carrier_CX f _ _ 1 hw
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 3) ∈ _
      rw [g4_3]; exact carrier_CX f _ _ 2 hT

theorem Vn_le_H (f : Polynomial k) (δ l₀ l₁ : k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hr : ∀ s, deg4Map f δ l₀ l₁ s ∈ gradedSectionCarrier f H) (n : ℕ) :
    Vn f δ l₀ l₁ n ≤ H n := by
  rintro c ⟨s, hs⟩
  have := hr s n
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
  rw [hs, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at this
  exact this

theorem carrier_sub_range (f : Polynomial k) (δ l₀ l₁ : k)
    (H : ℕ → Submodule k (HyperellipticCoordRing f)) (hV : ∀ n, H n ≤ Vn f δ l₀ l₁ n)
    (F : Polynomial (HyperellipticCoordRing f)) (hF : F ∈ gradedSectionCarrier f H) :
    F ∈ (deg4Map f δ l₀ l₁).range := by
  rw [F.as_sum_support_C_mul_X_pow]
  exact Subalgebra.sum_mem _ fun n _ => hV n (hF n)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem nf_exists (f : Polynomial k) (g : HyperellipticCoordRing f) :
    ∃ P Q : Polynomial k, g = Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective g
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 0, by simp [Polynomial.aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨P1, Q1, h1⟩ := hp
    obtain ⟨P2, Q2, h2⟩ := hq
    exact ⟨P1 + P2, Q1 + Q2, by rw [map_add, h1, h2]; simp only [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨P, Q, h⟩ := hp
    rw [map_mul, h]
    fin_cases i
    · refine ⟨Polynomial.X * P, Polynomial.X * Q, ?_⟩
      change _ * coordX f = _
      simp only [map_mul, Polynomial.aeval_X]; ring
    · refine ⟨Q * f, P, ?_⟩
      change _ * coordY f = _
      simp only [map_mul]
      rw [← coordY_sq2]; ring

theorem mulD_inj (f : Polynomial k) (D : Polynomial k) (hD : D ≠ 0) (g : HyperellipticCoordRing f)
    (h : Polynomial.aeval (coordX f) D * g = 0) : g = 0 := by
  obtain ⟨P, Q, rfl⟩ := nf_exists f g
  have e : Polynomial.aeval (coordX f) D *
      (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      Polynomial.aeval (coordX f) (D * P) + Polynomial.aeval (coordX f) (D * Q) * coordY f := by
    simp only [map_mul]; ring
  rw [e] at h
  obtain ⟨h1, h2⟩ := nf_zero f _ _ h
  rw [mul_eq_zero] at h1 h2
  rw [h1.resolve_left hD, h2.resolve_left hD]
  simp

theorem add_one_rank {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    [FiniteDimensional k W] (l : V →ₗ[k] k) (hl : ∀ w ∈ W, l w = 0) (e : V) (he : l e ≠ 0) :
    Module.finrank k (W ⊔ Submodule.span k {e} : Submodule k V) = Module.finrank k W + 1 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span k {e})
  have h2 : W ⊓ Submodule.span k {e} = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvW, hvS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvS
    have := hl _ hvW
    rw [map_smul, smul_eq_mul, mul_eq_zero] at this
    rcases this with h | h
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact absurd h he
  rw [h2, finrank_bot, finrank_span_singleton he0] at h1
  omega

theorem vanish_sup {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (l : V →ₗ[k] k) (hl : ∀ w ∈ W, l w = 0) (e : V) (he : l e = 0) :
    ∀ w ∈ (W ⊔ Submodule.span k {e} : Submodule k V), l w = 0 := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [map_add, map_smul, hl a ha, he, smul_zero, add_zero]

theorem step4 {V : Type*} [AddCommGroup V] [Module k V] (W U : Submodule k V)
    [FiniteDimensional k U] (hWU : W ≤ U) (e1 e2 e3 e4 : V)
    (h1 : e1 ∈ U) (h2 : e2 ∈ U) (h3 : e3 ∈ U) (h4 : e4 ∈ U)
    (l1 l2 l3 l4 : V →ₗ[k] k)
    (v1 : ∀ w ∈ W, l1 w = 0) (v2 : ∀ w ∈ W, l2 w = 0) (v3 : ∀ w ∈ W, l3 w = 0)
    (v4 : ∀ w ∈ W, l4 w = 0)
    (a1 : l1 e1 ≠ 0) (b1 : l2 e1 = 0) (b2 : l2 e2 ≠ 0)
    (c1 : l4 e1 = 0) (c2 : l4 e2 = 0) (c4 : l4 e4 ≠ 0)
    (d1 : l3 e1 = 0) (d2 : l3 e2 = 0) (d4 : l3 e4 = 0) (d3 : l3 e3 ≠ 0) :
    Module.finrank k W + 4 ≤ Module.finrank k U := by
  have fW : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWU
  set W1 := W ⊔ Submodule.span k {e1}
  set W2 := W1 ⊔ Submodule.span k {e2}
  set W3 := W2 ⊔ Submodule.span k {e4}
  set W4 := W3 ⊔ Submodule.span k {e3}
  have s1 : W1 ≤ U := sup_le hWU (by rw [Submodule.span_le]; simpa using h1)
  have s2 : W2 ≤ U := sup_le s1 (by rw [Submodule.span_le]; simpa using h2)
  have s3 : W3 ≤ U := sup_le s2 (by rw [Submodule.span_le]; simpa using h4)
  have s4 : W4 ≤ U := sup_le s3 (by rw [Submodule.span_le]; simpa using h3)
  have f1 : FiniteDimensional k W1 := Submodule.finiteDimensional_of_le s1
  have f2 : FiniteDimensional k W2 := Submodule.finiteDimensional_of_le s2
  have f3 : FiniteDimensional k W3 := Submodule.finiteDimensional_of_le s3
  have r1 : Module.finrank k W1 = Module.finrank k W + 1 := add_one_rank W l1 v1 e1 a1
  have r2 : Module.finrank k W2 = Module.finrank k W1 + 1 :=
    add_one_rank W1 l2 (vanish_sup W l2 v2 e1 b1) e2 b2
  have r3 : Module.finrank k W3 = Module.finrank k W2 + 1 := add_one_rank W2 l4 (vanish_sup W1 l4 (vanish_sup W l4 v4 e1 c1) e2 c2) e4 c4
  have r4 : Module.finrank k W4 = Module.finrank k W3 + 1 := add_one_rank W3 l3 (vanish_sup W2 l3 (vanish_sup W1 l3 (vanish_sup W l3 v3 e1 d1)
    e2 d2) e4 d4) e3 d3
  have := Submodule.finrank_mono s4
  omega

theorem step3 {V : Type*} [AddCommGroup V] [Module k V] (U : Submodule k V)
    [FiniteDimensional k U] (e1 e2 e3 : V)
    (h1 : e1 ∈ U) (h2 : e2 ∈ U) (h3 : e3 ∈ U) (l1 l2 l3 : V →ₗ[k] k)
    (a1 : l1 e1 ≠ 0) (b0 : l2 e1 = 0) (a2 : l2 e2 ≠ 0) (b1 : l3 e1 = 0) (b2 : l3 e2 = 0)
    (a3 : l3 e3 ≠ 0) : 3 ≤ Module.finrank k U := by
  have hWU : (⊥ : Submodule k V) ≤ U := bot_le
  have v : ∀ l : V →ₗ[k] k, ∀ w ∈ (⊥ : Submodule k V), l w = 0 := by
    intro l w hw; rw [(Submodule.mem_bot k).1 hw, map_zero]
  set W1 := (⊥ : Submodule k V) ⊔ Submodule.span k {e1}
  set W2 := W1 ⊔ Submodule.span k {e2}
  set W3 := W2 ⊔ Submodule.span k {e3}
  have s1 : W1 ≤ U := sup_le hWU (by rw [Submodule.span_le]; simpa using h1)
  have s2 : W2 ≤ U := sup_le s1 (by rw [Submodule.span_le]; simpa using h2)
  have s3 : W3 ≤ U := sup_le s2 (by rw [Submodule.span_le]; simpa using h3)
  have f1 : FiniteDimensional k W1 := Submodule.finiteDimensional_of_le s1
  have f2 : FiniteDimensional k W2 := Submodule.finiteDimensional_of_le s2
  have r1 : Module.finrank k W1 = Module.finrank k (⊥ : Submodule k V) + 1 :=
    add_one_rank _ l1 (v l1) e1 a1
  have r2 : Module.finrank k W2 = Module.finrank k W1 + 1 :=
    add_one_rank W1 l2 (vanish_sup _ l2 (v l2) e1 b0) e2 a2
  have r3 : Module.finrank k W3 = Module.finrank k W2 + 1 :=
    add_one_rank W2 l3 (vanish_sup W1 l3 (vanish_sup _ l3 (v l3) e1 b1) e2 b2) e3 a3
  have := Submodule.finrank_mono s3
  rw [finrank_bot] at r1
  omega

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem theta_nf (f : Polynomial k) (P Q : Polynomial k) :
    theta f (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      P • (pbB f).basis (i0 f) + Q • (pbB f).basis (i1 f) := by
  rw [map_add, map_mul, theta_P, theta_P, theta_y, basis_i0, basis_i1, Algebra.smul_def,
    Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]

theorem cf_nf0 (f : Polynomial k) (P Q : Polynomial k) (j : ℕ) :
    cf f (i0 f) j (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      P.coeff j := by
  rw [cf_apply, theta_nf, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (i0_ne_i1 f)]
  simp

theorem cf_nf1 (f : Polynomial k) (P Q : Polynomial k) (j : ℕ) :
    cf f (i1 f) j (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      Q.coeff j := by
  rw [cf_apply, theta_nf, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm (i0_ne_i1 f))]
  simp

/-- the polynomial D0 -/
noncomputable def D0p (δ : k) : Polynomial k := Polynomial.X * (Polynomial.X - Polynomial.C δ)

theorem D0e_eq (f : Polynomial k) (δ : k) : D0e f δ = Polynomial.aeval (coordX f) (D0p δ) := by
  simp [D0e, D0p, Polynomial.aeval_def, Polynomial.eval₂_C, Algebra.algebraMap_eq_smul_one]

theorem D0p_ne (δ : k) : D0p δ ≠ 0 :=
  mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero δ)

theorem D0p_deg (δ : k) : (D0p δ).natDegree = 2 := by
  rw [D0p, Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero δ)]
  simp

theorem xD0_monic (δ : k) (m : ℕ) : ((Polynomial.X * D0p δ) ^ m).Monic := by
  apply Polynomial.Monic.pow
  exact Polynomial.monic_X.mul (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ))

theorem xD0_deg (δ : k) (m : ℕ) : ((Polynomial.X * D0p δ) ^ m).natDegree = 3 * m := by
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (D0p_ne δ), D0p_deg]
  simp; ring

theorem xD0_pow_eq (f : Polynomial k) (δ : k) (m : ℕ) :
    (coordX f * D0e f δ) ^ m = Polynomial.aeval (coordX f) ((Polynomial.X * D0p δ) ^ m) +
      Polynomial.aeval (coordX f) (0 : Polynomial k) * coordY f := by
  rw [D0e_eq]; simp

theorem we_eq (f : Polynomial k) (l₀ l₁ : k) :
    we f l₀ l₁ = Polynomial.aeval (coordX f) (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) +
      Polynomial.aeval (coordX f) (1 : Polynomial k) * coordY f := by
  simp [we, Polynomial.aeval_C]

theorem e2_eq (f : Polynomial k) (δ l₀ l₁ : k) (m : ℕ) :
    (coordX f * D0e f δ) ^ m * we f l₀ l₁ =
      Polynomial.aeval (coordX f) ((Polynomial.X * D0p δ) ^ m *
        (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X)) +
      Polynomial.aeval (coordX f) ((Polynomial.X * D0p δ) ^ m) * coordY f := by
  rw [we_eq, D0e_eq]; simp only [map_mul, map_pow, map_one, map_add, Polynomial.aeval_X]; ring

theorem D0_mul_nf (f : Polynomial k) (δ : k) (P Q : Polynomial k) :
    D0e f δ * (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
      Polynomial.aeval (coordX f) (D0p δ * P) + Polynomial.aeval (coordX f) (D0p δ * Q) * coordY f := by
  rw [D0e_eq]; simp only [map_mul]; ring

theorem lower_gen (f : Polynomial k) (δ l₀ l₁ : k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hVH : ∀ n, Vn f δ l₀ l₁ n ≤ H n) (hHdeg : ∀ n, H n ≤ degBound f (3 * n))
    (hfun : ∀ m, 2 ≤ m → ∃ l3 l4 : HyperellipticCoordRing f →ₗ[k] k,
      (∀ g ∈ H (m - 1), l3 (D0e f δ * g) = 0) ∧ (∀ g ∈ H (m - 1), l4 (D0e f δ * g) = 0) ∧
      l3 ((coordX f * D0e f δ) ^ m) = 0 ∧ l3 ((coordX f * D0e f δ) ^ (m - 1) * we f l₀ l₁) = 0 ∧
      l3 (Tce f δ l₀ l₁ * we f l₀ l₁ ^ (m - 2)) = 0 ∧ l3 (we f l₀ l₁ ^ m) ≠ 0 ∧
      l4 ((coordX f * D0e f δ) ^ m) = 0 ∧ l4 ((coordX f * D0e f δ) ^ (m - 1) * we f l₀ l₁) = 0 ∧
      l4 (Tce f δ l₀ l₁ * we f l₀ l₁ ^ (m - 2)) ≠ 0) :
    ∀ n, 1 ≤ n → 4 * n - 1 ≤ Module.finrank k (Vn f δ l₀ l₁ n) := by
  have fin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n) := fun n => by
    have := degBound_fin f (3 * n)
    exact Submodule.finiteDimensional_of_le ((hVH n).trans (hHdeg n))
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have eD : D0e f δ = Polynomial.aeval (coordX f) (D0p δ) +
        Polynomial.aeval (coordX f) (0 : Polynomial k) * coordY f := by rw [D0e_eq]; simp
    have eX : coordX f * D0e f δ = Polynomial.aeval (coordX f) ((Polynomial.X * D0p δ) ^ 1) +
        Polynomial.aeval (coordX f) (0 : Polynomial k) * coordY f := by
      rw [← xD0_pow_eq, pow_one]
    have c2 : (D0p δ).coeff 2 = 1 := by
      have := (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)).coeff_natDegree
      rw [← D0p, D0p_deg] at this; exact this
    have c3 : (D0p δ).coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [D0p_deg]; norm_num)
    have c3' : ((Polynomial.X * D0p δ) ^ 1).coeff 3 = 1 := by
      have := (xD0_monic δ 1).coeff_natDegree
      rw [xD0_deg] at this; exact this
    have a1 : cf f (i0 f) 2 (D0e f δ) ≠ 0 := by rw [eD, cf_nf0, c2]; exact one_ne_zero
    have b1 : cf f (i1 f) 0 (D0e f δ) = 0 := by rw [eD, cf_nf1]; simp
    have b0 : cf f (i0 f) 3 (D0e f δ) = 0 := by rw [eD, cf_nf0, c3]
    have a2 : cf f (i0 f) 3 (coordX f * D0e f δ) ≠ 0 := by
      rw [eX, cf_nf0, c3']; exact one_ne_zero
    have b2 : cf f (i1 f) 0 (coordX f * D0e f δ) = 0 := by rw [eX, cf_nf1]; simp
    have a3 : cf f (i1 f) 0 (we f l₀ l₁) ≠ 0 := by rw [we_eq, cf_nf1]; simp
    have key := step3 (Vn f δ l₀ l₁ 1) (D0e f δ) (coordX f * D0e f δ) (we f l₀ l₁)
      (Vn_D0 f δ l₀ l₁) (Vn_xD0 f δ l₀ l₁) (Vn_w f δ l₀ l₁)
      (cf f (i0 f) 2) (cf f (i0 f) 3) (cf f (i1 f) 0) a1 b0 a2 b1 b2 a3
    omega
  | succ n hn ih =>
    have hm2 : 2 ≤ n + 1 := by omega
    obtain ⟨l3, l4, v3, v4, d1, d2, d4, d3, c1, c2, c4⟩ := hfun (n + 1) hm2
    rw [Nat.add_sub_cancel] at v3 v4 d2 c2
    obtain ⟨W, hWdef⟩ : ∃ W : Submodule k (HyperellipticCoordRing f),
        W = Submodule.map (LinearMap.mulLeft k (D0e f δ)) (Vn f δ l₀ l₁ n) := ⟨_, rfl⟩
    have hinj : Function.Injective (LinearMap.mulLeft k (D0e f δ)) := by
      intro a b hab
      have : D0e f δ * (a - b) = 0 := by
        rw [mul_sub]; exact sub_eq_zero.2 hab
      rw [D0e_eq] at this
      exact sub_eq_zero.1 (mulD_inj f _ (D0p_ne δ) _ this)
    have hW : Module.finrank k W = Module.finrank k (Vn f δ l₀ l₁ n) := by
      rw [hWdef]; exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
    have hDW : ∀ w ∈ W, ∃ g ∈ Vn f δ l₀ l₁ n, w = D0e f δ * g := by
      rw [hWdef]; rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    have hWU : W ≤ Vn f δ l₀ l₁ (n + 1) := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := hDW w hw
      have := Vn_mul f δ l₀ l₁ 1 n _ _ (Vn_D0 f δ l₀ l₁) hg
      rw [add_comm] at this
      exact this
    have h1 : (coordX f * D0e f δ) ^ (n + 1) ∈ Vn f δ l₀ l₁ (n + 1) :=
      Vn_pow f δ l₀ l₁ _ _ (Vn_xD0 f δ l₀ l₁)
    have h2 : (coordX f * D0e f δ) ^ n * we f l₀ l₁ ∈ Vn f δ l₀ l₁ (n + 1) :=
      Vn_mul f δ l₀ l₁ n 1 _ _ (Vn_pow f δ l₀ l₁ _ _ (Vn_xD0 f δ l₀ l₁)) (Vn_w f δ l₀ l₁)
    have h3 : we f l₀ l₁ ^ (n + 1) ∈ Vn f δ l₀ l₁ (n + 1) :=
      Vn_pow f δ l₀ l₁ _ _ (Vn_w f δ l₀ l₁)
    have h4 : Tce f δ l₀ l₁ * we f l₀ l₁ ^ (n + 1 - 2) ∈ Vn f δ l₀ l₁ (n + 1) := by
      have hp : we f l₀ l₁ ^ (n + 1 - 2) ∈ Vn f δ l₀ l₁ (n + 1 - 2) :=
        Vn_pow f δ l₀ l₁ _ _ (Vn_w f δ l₀ l₁)
      have := Vn_mul f δ l₀ l₁ 2 (n + 1 - 2) _ _ (Vn_T f δ l₀ l₁) hp
      have e : 2 + (n + 1 - 2) = n + 1 := by omega
      rw [e] at this
      exact this
    have w1 : ∀ w ∈ W, cf f (i0 f) (3 * (n + 1)) w = 0 := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := hDW w hw
      obtain ⟨P, Q, rfl, hP, -⟩ := db_cases f _ g (hHdeg n (hVH n hg))
      rw [D0_mul_nf, cf_nf0]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := Polynomial.natDegree_mul_le (p := D0p δ) (q := P)
      rw [D0p_deg] at this
      omega
    have w2 : ∀ w ∈ W, cf f (i1 f) (3 * n) w = 0 := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := hDW w hw
      obtain ⟨P, Q, rfl, -, hQ⟩ := db_cases f _ g (hHdeg n (hVH n hg))
      rw [D0_mul_nf, cf_nf1]
      rcases hQ with hQ | hQ
      · rw [hQ]; simp
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have := Polynomial.natDegree_mul_le (p := D0p δ) (q := Q)
        rw [D0p_deg] at this
        omega
    have w3 : ∀ w ∈ W, l3 w = 0 := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := hDW w hw
      exact v3 g (hVH n hg)
    have w4 : ∀ w ∈ W, l4 w = 0 := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := hDW w hw
      exact v4 g (hVH n hg)
    have a1 : cf f (i0 f) (3 * (n + 1)) ((coordX f * D0e f δ) ^ (n + 1)) ≠ 0 := by
      rw [xD0_pow_eq, cf_nf0]
      have := (xD0_monic δ (n + 1)).coeff_natDegree
      rw [xD0_deg] at this; rw [this]; exact one_ne_zero
    have b1 : cf f (i1 f) (3 * n) ((coordX f * D0e f δ) ^ (n + 1)) = 0 := by
      rw [xD0_pow_eq, cf_nf1]; simp
    have b2 : cf f (i1 f) (3 * n) ((coordX f * D0e f δ) ^ n * we f l₀ l₁) ≠ 0 := by
      rw [e2_eq, cf_nf1]
      have := (xD0_monic δ n).coeff_natDegree
      rw [xD0_deg] at this; rw [this]; exact one_ne_zero
    have := fin (n + 1)
    have key := step4 W (Vn f δ l₀ l₁ (n + 1)) hWU _ _ _ _ h1 h2 h3 h4
      _ _ l3 l4 w1 w2 w3 w4 a1 b1 b2 c1 c2 c4 d1 d2 d4 d3
    omega

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- the maximal ideal of the jet ring -/
noncomputable def Jt (N : ℕ) : Ideal (jetR k N) :=
  Ideal.span {AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) Polynomial.X}

theorem jet_alg (N : ℕ) (c : k) :
    algebraMap k (jetR k N) c = AdjoinRoot.mk _ (Polynomial.C c) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply]; rfl

theorem Jt_pow (N r : ℕ) : (Jt (k := k) N) ^ r =
    Ideal.span {AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) (Polynomial.X ^ r)} := by
  rw [Jt, Ideal.span_singleton_pow, map_pow]

theorem mk_Jt (N r : ℕ) (P : Polynomial k) (h : (Polynomial.X : Polynomial k) ^ r ∣ P) :
    AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) P ∈ (Jt N) ^ r := by
  obtain ⟨c, rfl⟩ := h
  rw [Jt_pow, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem jc_Jt (N r i : ℕ) (hi : i < r) (hN : i < N) (z : jetR k N) (hz : z ∈ (Jt N) ^ r) :
    jc N i z = 0 := by
  rw [Jt_pow, Ideal.mem_span_singleton'] at hz
  obtain ⟨w, rfl⟩ := hz
  induction w using AdjoinRoot.induction_on with
  | ih W =>
    rw [← map_mul, jc_mk N i hN, mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]

theorem jc_lead (N m : ℕ) (hm : m < N) (U : Polynomial k) :
    jc N m (AdjoinRoot.mk ((Polynomial.X : Polynomial k) ^ N) (Polynomial.X ^ m * U)) = U.eval 0 := by
  rw [jc_mk N m hm, mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]

theorem homG_Jt (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (a b : k)
    (ha : P0.eval 0 = a) (hb : P1.eval 0 = b) (r : ℕ) (g : HyperellipticCoordRing f)
    (hg : g ∈ pointIdeal f a b ^ r) : homG f N P0 P1 h g ∈ (Jt N) ^ r := by
  have hI : Ideal.map (homG f N P0 P1 h) (pointIdeal f a b) ≤ Jt N := by
    rw [pointIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe]
    rcases hz with rfl | rfl
    · rw [map_sub, homG_x, AlgHom.commutes, jet_alg, ← map_sub]
      have := mk_Jt (k := k) N 1 (P0 - Polynomial.C a)
        (by rw [pow_one]; exact X_dvd_of_eval _ (by simp [ha]))
      rwa [pow_one] at this
    · rw [map_sub, homG_y, AlgHom.commutes, jet_alg, ← map_sub]
      have := mk_Jt (k := k) N 1 (P1 - Polynomial.C b)
        (by rw [pow_one]; exact X_dvd_of_eval _ (by simp [hb]))
      rwa [pow_one] at this
  have h1 : homG f N P0 P1 h g ∈ Ideal.map (homG f N P0 P1 h) (pointIdeal f a b ^ r) :=
    Ideal.mem_map_of_mem _ hg
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hI r h1

theorem pow_mem_Jt {N : ℕ} (z : jetR k N) (s r : ℕ) (hz : z ∈ (Jt N) ^ s) :
    z ^ r ∈ (Jt N) ^ (s * r) := by
  rw [pow_mul]; exact Ideal.pow_mem_pow hz r

theorem mul_mem_Jt {N : ℕ} (z w : jetR k N) (s r : ℕ) (hz : z ∈ (Jt N) ^ s)
    (hw : w ∈ (Jt N) ^ r) : z * w ∈ (Jt N) ^ (s + r) := by
  rw [pow_add]; exact Ideal.mul_mem_mul hz hw

theorem Jt_mono {N : ℕ} (z : jetR k N) (s r : ℕ) (h : r ≤ s) (hz : z ∈ (Jt N) ^ s) :
    z ∈ (Jt N) ^ r := Ideal.pow_le_pow_right h hz

theorem jc_Jt' (N r m : ℕ) (hi : m < r) (hN : m < N) (z : jetR k N) (s : ℕ) (hs : r ≤ s)
    (hz : z ∈ (Jt N) ^ s) : jc N m z = 0 :=
  jc_Jt N r m hi hN z (Jt_mono z s r hs hz)

/-- evaluation at a point of the curve -/
noncomputable def evPt (f : Polynomial k) (a c : k) (h : c ^ 2 = f.eval a) :
    HyperellipticCoordRing f →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, c]) (by
    intro z hz
    have hle : Ideal.span ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} : Set (MvPolynomial (Fin 2) k)) ≤
        RingHom.ker (MvPolynomial.aeval (R := k) ![a, c]).toRingHom := by
      rw [Ideal.span_le]
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change MvPolynomial.aeval _ _ = 0
      rw [map_sub, map_pow, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
        MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Polynomial.coe_aeval_eq_eval, h, sub_self]
    exact RingHom.mem_ker.1 (hle hz))

theorem evPt_x (f : Polynomial k) (a c : k) (h : c ^ 2 = f.eval a) :
    evPt f a c h (coordX f) = a :=
  MvPolynomial.aeval_X _ 0

theorem evPt_y (f : Polynomial k) (a c : k) (h : c ^ 2 = f.eval a) :
    evPt f a c h (coordY f) = c :=
  MvPolynomial.aeval_X _ 1

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem homG_D0 (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (δ : k) :
    homG f N P0 P1 h (D0e f δ) = AdjoinRoot.mk _ (P0 * (P0 - Polynomial.C δ)) := by
  rw [D0e, map_mul, homG_sub_const, homG_x, ← map_mul]

theorem homG_we (f : Polynomial k) (N : ℕ) (P0 P1 : Polynomial k)
    (h : (Polynomial.X : Polynomial k) ^ N ∣ P1 ^ 2 - f.comp P0) (l₀ l₁ : k) :
    homG f N P0 P1 h (we f l₀ l₁) =
      AdjoinRoot.mk _ (Polynomial.C l₀ + Polynomial.C l₁ * P0 + P1) := by
  rw [we, map_add, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, homG_x, homG_y, jet_alg,
    jet_alg, ← map_mul, ← map_add, ← map_add]

theorem Tce_split (f : Polynomial k) (δ l₀ l₁ : k) (j : ℕ) :
    Tce f δ l₀ l₁ * we f l₀ l₁ ^ j = coordX f * we f l₀ l₁ ^ (j + 2) -
      coordX f ^ 3 * D0e f δ ^ 2 * we f l₀ l₁ ^ j := by
  rw [Tce]; ring

theorem mem_pt_of_node (f : Polynomial k) (α β : k) (n : ℕ) (g : HyperellipticCoordRing f)
    (hg : g ∈ H0_node f α β n) : g ∈ pointIdeal f 0 (-α) ^ n ∧ g ∈ pointIdeal f 1 (-β) ^ n := by
  have h := (Submodule.mem_inf.1 hg).2
  exact ⟨(Submodule.mem_inf.1 h).1, (Submodule.mem_inf.1 h).2⟩

/-- the separating functional at a type 2 point (jet coefficient) -/
theorem type2_fun (f : Polynomial k) (a : k) (h0 : f.eval a = 0)
    (hns : ¬ (Polynomial.X - Polynomial.C a) ^ 2 ∣ f) (m : ℕ) :
    ∃ Xn W : Polynomial k, ∃ hd : (Polynomial.X : Polynomial k) ^ (m + 1) ∣
        Polynomial.X ^ 2 - f.comp (Xn + Polynomial.C a),
      Xn = Polynomial.X ^ 2 * W ∧ W.eval 0 ≠ 0 ∧
      homG f (m + 1) (Xn + Polynomial.C a) Polynomial.X hd (coordX f - algebraMap k _ a) ∈
        (Jt (m + 1)) ^ 2 ∧
      homG f (m + 1) (Xn + Polynomial.C a) Polynomial.X hd (coordY f) ∈ (Jt (m + 1)) ^ 1 ∧
      ∀ r, ∀ g ∈ pointIdeal f a 0 ^ r,
        homG f (m + 1) (Xn + Polynomial.C a) Polynomial.X hd g ∈ (Jt (m + 1)) ^ r := by
  obtain ⟨Xn, W, hXn, hW, hd⟩ := type2_data f a h0 hns (m + 1)
  refine ⟨Xn, W, hd, hXn, hW, ?_, ?_, ?_⟩
  · rw [homG_sub_const, add_sub_cancel_right]
    exact mk_Jt _ 2 _ ⟨W, hXn⟩
  · rw [homG_y]; exact mk_Jt _ 1 _ (by rw [pow_one])
  · intro r g hg
    exact homG_Jt f _ _ _ hd a 0 (by simp [hXn]) (by simp) r g hg

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem node_p (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α β : k) (h0 : f.eval 0 = α ^ 2)
    (hα : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ l3 : HyperellipticCoordRing f →ₗ[k] k,
      (∀ g ∈ H0_node f α β (m - 1), l3 (D0e f 1 * g) = 0) ∧
      l3 ((coordX f * D0e f 1) ^ m) = 0 ∧
      l3 ((coordX f * D0e f 1) ^ (m - 1) * we f α (β - α)) = 0 ∧
      l3 (Tce f 1 α (β - α) * we f α (β - α) ^ (m - 2)) = 0 ∧
      l3 (we f α (β - α) ^ m) ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  by_cases hα0 : α = 0
  · subst hα0
    have h0' : f.eval 0 = 0 := by rw [h0]; ring
    have hns : ¬ (Polynomial.X - Polynomial.C 0) ^ 2 ∣ f := by
      rw [map_zero, sub_zero]; exact hα rfl
    obtain ⟨Xn, W, hd, hXn, hW, hx, hy, hkill⟩ := type2_fun f 0 h0' hns (j + 2)
    rw [show coordX f - algebraMap k (HyperellipticCoordRing f) 0 = coordX f by
      rw [map_zero, sub_zero]] at hx
    have hD : homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd (D0e f 1) ∈
        (Jt (j + 2 + 1)) ^ 2 := by
      rw [D0e, map_mul]; exact Ideal.mul_mem_right _ _ hx
    have hxD : homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd (coordX f * D0e f 1) ∈
        (Jt (j + 2 + 1)) ^ 2 := by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ hD
    have hwf : homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd (we f 0 (β - 0)) =
        AdjoinRoot.mk _ (Polynomial.X * (1 + Polynomial.C (β - 0) * Polynomial.X * W)) := by
      rw [homG_we]; congr 1; rw [hXn]; simp only [map_zero]; ring
    have hw : homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd (we f 0 (β - 0)) ∈
        (Jt (j + 2 + 1)) ^ 1 := by
      rw [hwf]; exact mk_Jt _ 1 _ (by rw [pow_one]; exact dvd_mul_right _ _)
    refine ⟨jc (j + 2 + 1) (j + 2) ∘ₗ
      (homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd).toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
      <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · intro g hg
      have hg0 := (mem_pt_of_node f 0 β _ g hg).1
      rw [neg_zero] at hg0
      have hg' := hkill (j + 1) g hg0
      rw [map_mul]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 + (j + 1)) (by omega)
        (mul_mem_Jt _ _ _ _ hD hg')
    · rw [map_pow]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * (j + 2)) (by omega)
        (pow_mem_Jt _ _ _ hxD)
    · rw [map_mul, map_pow]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * (j + 1) + 1) (by omega)
        (mul_mem_Jt _ _ _ _ (pow_mem_Jt _ _ _ hxD) hw)
    · rw [Tce_split, map_sub, map_sub]
      have e1 : jc (j + 2 + 1) (j + 2) (homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd
          (coordX f * we f 0 (β - 0) ^ (j + 2))) = 0 := by
        rw [map_mul, map_pow]
        exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 + 1 * (j + 2)) (by omega)
          (mul_mem_Jt _ _ _ _ hx (pow_mem_Jt _ _ _ hw))
      have e2 : jc (j + 2 + 1) (j + 2) (homG f (j + 2 + 1) (Xn + Polynomial.C 0) Polynomial.X hd
          (coordX f ^ 3 * D0e f 1 ^ 2 * we f 0 (β - 0) ^ j)) = 0 := by
        rw [map_mul (homG _ _ _ _ hd), map_mul (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd)]
        exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * 2 + 1 * j) (by omega)
          (mul_mem_Jt _ _ _ _ (Ideal.mul_mem_left _ _ (pow_mem_Jt _ _ _ hD)) (pow_mem_Jt _ _ _ hw))
      rw [e1, e2, sub_zero]
    · rw [map_pow, hwf, ← map_pow (AdjoinRoot.mk _), mul_pow, jc_lead _ _ (by omega)]
      simp
  · have hE : α ^ 2 = f.eval 0 := h0.symm
    have hx : evPt f 0 α hE (coordX f) = 0 := evPt_x f 0 α hE
    have hD : evPt f 0 α hE (D0e f 1) = 0 := by rw [D0e, map_mul, hx, zero_mul]
    have hT : evPt f 0 α hE (Tce f 1 α (β - α)) = 0 := by rw [Tce, map_mul, hx, zero_mul]
    have hw : evPt f 0 α hE (we f α (β - α)) = 2 * α := by
      rw [we, map_add, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hx, evPt_y]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    refine ⟨(evPt f 0 α hE).toLinearMap, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [AlgHom.toLinearMap_apply]
    · intro g _; rw [map_mul, hD, zero_mul]
    · rw [map_pow, map_mul, hx, zero_mul, zero_pow (by omega)]
    · rw [map_mul, map_pow, map_mul, hx, zero_mul, zero_pow (by omega), zero_mul]
    · rw [map_mul, hT, zero_mul]
    · rw [map_pow, hw]; exact pow_ne_zero _ (mul_ne_zero h2 hα0)

theorem node_q (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α β : k) (h1 : f.eval 1 = β ^ 2)
    (hβ : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ l4 : HyperellipticCoordRing f →ₗ[k] k,
      (∀ g ∈ H0_node f α β (m - 1), l4 (D0e f 1 * g) = 0) ∧
      l4 ((coordX f * D0e f 1) ^ m) = 0 ∧
      l4 ((coordX f * D0e f 1) ^ (m - 1) * we f α (β - α)) = 0 ∧
      l4 (Tce f 1 α (β - α) * we f α (β - α) ^ (m - 2)) ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  by_cases hβ0 : β = 0
  · subst hβ0
    have h1' : f.eval 1 = 0 := by rw [h1]; ring
    have hns : ¬ (Polynomial.X - Polynomial.C 1) ^ 2 ∣ f := by
      rw [map_one]; exact hβ rfl
    obtain ⟨Xn, W, hd, hXn, hW, hx1, hy, hkill⟩ := type2_fun f 1 h1' hns (j + 2)
    have hD : homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd (D0e f 1) ∈
        (Jt (j + 2 + 1)) ^ 2 := by
      rw [D0e, map_mul]; exact Ideal.mul_mem_left _ _ hx1
    have hxD : homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd (coordX f * D0e f 1) ∈
        (Jt (j + 2 + 1)) ^ 2 := by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ hD
    have hwf : homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd (we f α (0 - α)) =
        AdjoinRoot.mk _ (Polynomial.X * (1 - Polynomial.C α * Polynomial.X * W)) := by
      rw [homG_we]; congr 1; rw [hXn]; simp only [map_sub, map_zero, map_one]; ring
    have hw : homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd (we f α (0 - α)) ∈
        (Jt (j + 2 + 1)) ^ 1 := by
      rw [hwf]; exact mk_Jt _ 1 _ (by rw [pow_one]; exact dvd_mul_right _ _)
    refine ⟨jc (j + 2 + 1) (j + 2) ∘ₗ
      (homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd).toLinearMap, ?_, ?_, ?_, ?_⟩
      <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · intro g hg
      have hg0 := (mem_pt_of_node f α 0 _ g hg).2
      rw [neg_zero] at hg0
      have hg' := hkill (j + 1) g hg0
      rw [map_mul]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 + (j + 1)) (by omega)
        (mul_mem_Jt _ _ _ _ hD hg')
    · rw [map_pow]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * (j + 2)) (by omega)
        (pow_mem_Jt _ _ _ hxD)
    · rw [map_mul, map_pow]
      exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * (j + 1) + 1) (by omega)
        (mul_mem_Jt _ _ _ _ (pow_mem_Jt _ _ _ hxD) hw)
    · rw [Tce_split, map_sub, map_sub]
      have e2 : jc (j + 2 + 1) (j + 2) (homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd
          (coordX f ^ 3 * D0e f 1 ^ 2 * we f α (0 - α) ^ j)) = 0 := by
        rw [map_mul (homG _ _ _ _ hd), map_mul (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd), map_pow (homG _ _ _ _ hd)]
        exact jc_Jt' _ (j + 3) (j + 2) (by omega) (by omega) _ (2 * 2 + 1 * j) (by omega)
          (mul_mem_Jt _ _ _ _ (Ideal.mul_mem_left _ _ (pow_mem_Jt _ _ _ hD)) (pow_mem_Jt _ _ _ hw))
      have e1 : jc (j + 2 + 1) (j + 2) (homG f (j + 2 + 1) (Xn + Polynomial.C 1) Polynomial.X hd
          (coordX f * we f α (0 - α) ^ (j + 2))) = 1 := by
        rw [map_mul, map_pow, homG_x, hwf, ← map_pow (AdjoinRoot.mk _), ← map_mul (AdjoinRoot.mk _),
          show (Xn + Polynomial.C 1) * (Polynomial.X * (1 - Polynomial.C α * Polynomial.X * W)) ^ (j + 2) =
            Polynomial.X ^ (j + 2) * ((Xn + Polynomial.C 1) *
              (1 - Polynomial.C α * Polynomial.X * W) ^ (j + 2)) by rw [mul_pow]; ring,
          jc_lead _ _ (by omega), hXn]
        simp
      rw [e1, e2, sub_zero]; exact one_ne_zero
  · have hE : β ^ 2 = f.eval 1 := h1.symm
    have hx : evPt f 1 β hE (coordX f) = 1 := evPt_x f 1 β hE
    have hD : evPt f 1 β hE (D0e f 1) = 0 := by
      rw [D0e, map_mul, map_sub, hx, AlgHom.commutes]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    have hw : evPt f 1 β hE (we f α (β - α)) = 2 * β := by
      rw [we, map_add, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hx, evPt_y]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    have hT : evPt f 1 β hE (Tce f 1 α (β - α)) = (2 * β) ^ 2 := by
      rw [Tce, map_mul, map_sub, map_pow, map_mul, map_pow, map_pow, hw, hD, hx]; ring
    refine ⟨(evPt f 1 β hE).toLinearMap, ?_, ?_, ?_, ?_⟩ <;>
      simp only [AlgHom.toLinearMap_apply]
    · intro g _; rw [map_mul, hD, zero_mul]
    · rw [map_pow, map_mul, hD, mul_zero, zero_pow (by omega)]
    · rw [map_mul, map_pow, map_mul, hD, mul_zero, zero_pow (by omega), zero_mul]
    · rw [map_mul, map_pow, hT, hw, ← pow_add]; exact pow_ne_zero _ (mul_ne_zero h2 hβ0)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem cusp_fun (f : Polynomial k) (h2 : (2 : k) ≠ 0) (α : k) (h0 : f.eval 0 = α ^ 2)
    (hα : α ≠ 0) (l₁ : k) (H : ℕ → Submodule k (HyperellipticCoordRing f)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ l3 l4 : HyperellipticCoordRing f →ₗ[k] k,
      (∀ g ∈ H (m - 1), l3 (D0e f 0 * g) = 0) ∧ (∀ g ∈ H (m - 1), l4 (D0e f 0 * g) = 0) ∧
      l3 ((coordX f * D0e f 0) ^ m) = 0 ∧ l3 ((coordX f * D0e f 0) ^ (m - 1) * we f α l₁) = 0 ∧
      l3 (Tce f 0 α l₁ * we f α l₁ ^ (m - 2)) = 0 ∧ l3 (we f α l₁ ^ m) ≠ 0 ∧
      l4 ((coordX f * D0e f 0) ^ m) = 0 ∧ l4 ((coordX f * D0e f 0) ^ (m - 1) * we f α l₁) = 0 ∧
      l4 (Tce f 0 α l₁ * we f α l₁ ^ (m - 2)) ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  obtain ⟨Y, hY0, hY⟩ := hensel1 f α hα h2 h0 2
  have hd : (Polynomial.X : Polynomial k) ^ 2 ∣ Y ^ 2 - f.comp Polynomial.X := by
    rw [Polynomial.comp_X]; exact hY
  have hD : homG f 2 Polynomial.X Y hd (D0e f 0) = 0 := by
    rw [homG_D0, AdjoinRoot.mk_eq_zero, map_zero, sub_zero, pow_two]
  have hwf : homG f 2 Polynomial.X Y hd (we f α l₁) =
      AdjoinRoot.mk _ (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) := homG_we _ _ _ _ _ _ _
  have hV : (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y).eval 0 = 2 * α := by
    simp [hY0]; ring
  have hT : homG f 2 Polynomial.X Y hd (Tce f 0 α l₁ * we f α l₁ ^ j) =
      AdjoinRoot.mk _ (Polynomial.X ^ 1 *
        (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) ^ (j + 2)) := by
    rw [Tce, map_mul, map_mul, map_sub, map_pow, map_pow, map_mul, map_pow, map_pow, hD, hwf,
      homG_x]
    rw [show (Polynomial.X : Polynomial k) ^ 1 *
        (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) ^ (j + 2) =
        Polynomial.X * (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) ^ 2 *
        (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) ^ j by ring,
      map_mul (AdjoinRoot.mk _), map_mul (AdjoinRoot.mk _), map_pow (AdjoinRoot.mk _),
      map_pow (AdjoinRoot.mk _)]
    ring
  have h3 : homG f 2 Polynomial.X Y hd (we f α l₁ ^ (j + 2)) =
      AdjoinRoot.mk _ (Polynomial.X ^ 0 *
        (Polynomial.C α + Polynomial.C l₁ * Polynomial.X + Y) ^ (j + 2)) := by
    rw [map_pow, hwf, ← map_pow (AdjoinRoot.mk _), pow_zero, one_mul]
  have hz : ∀ g, homG f 2 Polynomial.X Y hd (D0e f 0 * g) = 0 := by
    intro g; rw [map_mul, hD, zero_mul]
  have h1 : homG f 2 Polynomial.X Y hd ((coordX f * D0e f 0) ^ (j + 2)) = 0 := by
    rw [map_pow, map_mul, hD, mul_zero, zero_pow (by omega)]
  have h2' : homG f 2 Polynomial.X Y hd ((coordX f * D0e f 0) ^ (j + 1) * we f α l₁) = 0 := by
    rw [map_mul, map_pow, map_mul, hD, mul_zero, zero_pow (by omega), zero_mul]
  refine ⟨jc 2 0 ∘ₗ (homG f 2 Polynomial.X Y hd).toLinearMap,
    jc 2 1 ∘ₗ (homG f 2 Polynomial.X Y hd).toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  · intro g _; rw [hz, map_zero]
  · intro g _; rw [hz, map_zero]
  · rw [h1, map_zero]
  · rw [h2', map_zero]
  · rw [hT, jc_mk 2 0 (by norm_num), pow_one, Polynomial.coeff_X_mul_zero]
  · rw [h3, jc_lead 2 0 (by norm_num), Polynomial.eval_pow, hV]
    exact pow_ne_zero _ (mul_ne_zero h2 hα)
  · rw [h1, map_zero]
  · rw [h2', map_zero]
  · rw [hT, jc_lead 2 1 (by norm_num), Polynomial.eval_pow, hV]
    exact pow_ne_zero _ (mul_ne_zero h2 hα)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem D0_db (f : Polynomial k) (δ : k) : D0e f δ ∈ degBound f 3 := by
  have := mem_db f 3 (D0p δ) 0 (by rw [D0p_deg]; norm_num) (Or.inl rfl)
  rw [map_zero, zero_mul, add_zero, ← D0e_eq] at this
  exact this

theorem xD0_db (f : Polynomial k) (δ : k) : coordX f * D0e f δ ∈ degBound f 3 := by
  have := mem_db f 3 ((Polynomial.X * D0p δ) ^ 1) 0 (by rw [xD0_deg]) (Or.inl rfl)
  rw [← xD0_pow_eq, pow_one] at this
  exact this

theorem w_db (f : Polynomial k) (l₀ l₁ : k) : we f l₀ l₁ ∈ degBound f 3 := by
  have := mem_db f 3 (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) 1
    (by compute_degree <;> norm_num) (Or.inr (by simp))
  rw [← we_eq] at this
  exact this

theorem T_db (f : Polynomial k) (δ l₀ l₁ : k) (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      Polynomial.X ^ 2 * (Polynomial.X * (Polynomial.X - Polynomial.C δ)) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C δ) * G) :
    Tce f δ l₀ l₁ ∈ degBound f 6 := by
  have hy2 := (coordY_sq2 f).trans (congrArg (Polynomial.aeval (coordX f)) hfG)
  simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hy2
  have heq : Tce f δ l₀ l₁ = Polynomial.aeval (coordX f) (Polynomial.X *
      (Polynomial.C 2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
        Polynomial.X * (Polynomial.X - Polynomial.C δ) * G)) +
      Polynomial.aeval (coordX f) (Polynomial.C 2 * Polynomial.X *
        (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X)) * coordY f := by
    simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [Tce, we, D0e]
    have h2 : algebraMap k (HyperellipticCoordRing f) 2 = 2 := map_ofNat _ 2
    rw [h2]
    linear_combination (coordX f) * hy2
  rw [heq]
  apply mem_db
  · have h1 : (Polynomial.C (2 : k) * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2).natDegree
        ≤ 2 := by compute_degree
    have h2 : (Polynomial.X * (Polynomial.X - Polynomial.C δ)).natDegree ≤ 2 := by compute_degree
    have h3 : (Polynomial.X * (Polynomial.X - Polynomial.C δ) * G).natDegree ≤ 5 :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have h4 := (Polynomial.natDegree_add_le
      (Polynomial.C (2 : k) * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2)
      (Polynomial.X * (Polynomial.X - Polynomial.C δ) * G)).trans (max_le (h1.trans (by norm_num)) h3)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X]; omega
  · right
    have : (Polynomial.C (2 : k) * Polynomial.X *
        (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X)).natDegree ≤ 2 := by compute_degree
    omega

theorem db0 (f : Polynomial k) (g : HyperellipticCoordRing f) (hg : g ∈ degBound f 0) :
    ∃ c : k, g = algebraMap k _ c := by
  obtain ⟨P, Q, rfl, hP, hQ⟩ := db_cases f 0 g hg
  rcases hQ with hQ | hQ
  · refine ⟨P.coeff 0, ?_⟩
    rw [hQ, map_zero, zero_mul, add_zero, Polynomial.eq_C_of_natDegree_le_zero hP,
      Polynomial.aeval_C, Polynomial.coeff_C_zero]
  · omega

theorem H0_le_V0 (f : Polynomial k) (δ l₀ l₁ : k) (g : HyperellipticCoordRing f)
    (hg : g ∈ degBound f 0) : g ∈ Vn f δ l₀ l₁ 0 := by
  obtain ⟨c, rfl⟩ := db0 f g hg
  have h1 := Vn_pow f δ l₀ l₁ _ 0 (Vn_D0 f δ l₀ l₁)
  rw [pow_zero] at h1
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c h1

theorem gen_memY (f : Polynomial k) (a b : k) :
    coordY f - algebraMap k _ b ∈ pointIdeal f a b :=
  Ideal.subset_span (by simp)

/-- assembling the dimension/range statements from the four ingredients -/
theorem assemble (f : Polynomial k) (δ l₀ l₁ : k) (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hmul : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b ∈ H (i + j)) (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hD : D0e f δ ∈ H 1) (hxD : coordX f * D0e f δ ∈ H 1) (hw : we f l₀ l₁ ∈ H 1)
    (hT : Tce f δ l₀ l₁ ∈ H 2) (hHdeg : ∀ n, H n ≤ degBound f (3 * n))
    (hup : ∀ n, 1 ≤ n → Module.finrank k (H n) ≤ 4 * n - 1)
    (hfun : ∀ m, 2 ≤ m → ∃ l3 l4 : HyperellipticCoordRing f →ₗ[k] k,
      (∀ g ∈ H (m - 1), l3 (D0e f δ * g) = 0) ∧ (∀ g ∈ H (m - 1), l4 (D0e f δ * g) = 0) ∧
      l3 ((coordX f * D0e f δ) ^ m) = 0 ∧ l3 ((coordX f * D0e f δ) ^ (m - 1) * we f l₀ l₁) = 0 ∧
      l3 (Tce f δ l₀ l₁ * we f l₀ l₁ ^ (m - 2)) = 0 ∧ l3 (we f l₀ l₁ ^ m) ≠ 0 ∧
      l4 ((coordX f * D0e f δ) ^ m) = 0 ∧ l4 ((coordX f * D0e f δ) ^ (m - 1) * we f l₀ l₁) = 0 ∧
      l4 (Tce f δ l₀ l₁ * we f l₀ l₁ ^ (m - 2)) ≠ 0) :
    (∀ n, Vn f δ l₀ l₁ n = H n) ∧
    Set.range (deg4Map f δ l₀ l₁) = gradedSectionCarrier f H ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) := by
  have hr := g4_range_sub f δ l₀ l₁ H hmul h1 hD hxD hw hT
  have hVH := Vn_le_H f δ l₀ l₁ H hr
  have low := lower_gen f δ l₀ l₁ H hVH hHdeg hfun
  have fin : ∀ n, FiniteDimensional k (H n) := fun n => by
    have := degBound_fin f (3 * n)
    exact Submodule.finiteDimensional_of_le (hHdeg n)
  have heq : ∀ n, Vn f δ l₀ l₁ n = H n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine le_antisymm (hVH 0) ?_
      intro g hg
      exact H0_le_V0 f δ l₀ l₁ g (by simpa using hHdeg 0 hg)
    · have := fin n
      apply Submodule.eq_of_le_of_finrank_le (hVH n)
      have a := low n hn
      have b := hup n hn
      omega
  refine ⟨heq, ?_, ?_⟩
  · ext F
    constructor
    · rintro ⟨s, rfl⟩; exact hr s
    · intro hF
      exact carrier_sub_range f δ l₀ l₁ H (fun n => (heq n).ge) F hF
  · intro n hn
    have := fin n
    refine equiv_of_finrank _ _ this ?_
    rw [← heq n]
    have a := low n hn
    have b := hup n hn
    rw [← heq n] at b
    omega

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem node_mem (f : Polynomial k) (α β : k) (n : ℕ) (g : HyperellipticCoordRing f)
    (h1 : g ∈ degBound f (3 * n)) (h2 : g ∈ pointIdeal f 0 (-α) ^ n)
    (h3 : g ∈ pointIdeal f 1 (-β) ^ n) : g ∈ H0_node f α β n :=
  Submodule.mem_inf.2 ⟨h1, Submodule.mem_inf.2
    ⟨(Submodule.restrictScalars_mem k _ _).2 h2, (Submodule.restrictScalars_mem k _ _).2 h3⟩⟩

theorem cusp_mem (f : Polynomial k) (α : k) (n : ℕ) (g : HyperellipticCoordRing f)
    (h1 : g ∈ degBound f (3 * n)) (h2 : g ∈ pointIdeal f 0 (-α) ^ (2 * n)) :
    g ∈ H0_cusp f α n :=
  Submodule.mem_inf.2 ⟨h1, (Submodule.restrictScalars_mem k _ _).2 h2⟩

theorem node_mid (f : Polynomial k) (h2 : (2 : k) ≠ 0) (h6 : f.natDegree = 6) (α β : k)
    (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2)
    (hα : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) (hβ : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C α + Polynomial.C (β - α) * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C 1)) ^ 2 + X * (X - Polynomial.C 1) * G) :
    (∀ n, Vn f 1 α (β - α) n = H0_node f α β n) ∧
    Set.range (deg4Map f 1 α (β - α)) = gradedSectionCarrier f (H0_node f α β) ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) := by
  have xp : coordX f ∈ pointIdeal f 0 (-α) := by
    have := gen_mem f 0 (-α); rwa [map_zero, sub_zero] at this
  have xq : coordX f - algebraMap k _ 1 ∈ pointIdeal f 1 (-β) := gen_mem f 1 (-β)
  have Dp : D0e f 1 ∈ pointIdeal f 0 (-α) := by rw [D0e]; exact Ideal.mul_mem_right _ _ xp
  have Dq : D0e f 1 ∈ pointIdeal f 1 (-β) := by rw [D0e]; exact Ideal.mul_mem_left _ _ xq
  have wp : we f α (β - α) ∈ pointIdeal f 0 (-α) := by
    rw [show we f α (β - α) = (coordY f - algebraMap k _ (-α)) +
        algebraMap k _ (β - α) * coordX f by rw [we, map_neg]; ring]
    exact add_mem (gen_memY f 0 (-α)) (Ideal.mul_mem_left _ _ xp)
  have wq : we f α (β - α) ∈ pointIdeal f 1 (-β) := by
    rw [show we f α (β - α) = (coordY f - algebraMap k _ (-β)) +
        algebraMap k _ (β - α) * (coordX f - algebraMap k _ 1) by
      rw [we, map_neg, map_sub, map_one]; ring]
    exact add_mem (gen_memY f 1 (-β)) (Ideal.mul_mem_left _ _ xq)
  have Tp : ∀ (I : Ideal (HyperellipticCoordRing f)), D0e f 1 ∈ I → we f α (β - α) ∈ I →
      Tce f 1 α (β - α) ∈ I ^ 2 := by
    intro I hD hw
    rw [Tce]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.pow_mem_pow hw 2)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hD 2)))
  have hmul : ∀ i j, ∀ a ∈ H0_node f α β i, ∀ b ∈ H0_node f α β j,
      a * b ∈ H0_node f α β (i + j) := by
    intro i j a ha b hb
    obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.1 ha
    obtain ⟨ha2, ha3⟩ := Submodule.mem_inf.1 ha2
    obtain ⟨hb1, hb2⟩ := Submodule.mem_inf.1 hb
    obtain ⟨hb2, hb3⟩ := Submodule.mem_inf.1 hb2
    refine node_mem f α β _ _ ?_ ?_ ?_
    · rw [mul_add]; exact db_mul f h6 _ _ a b ha1 hb1
    · rw [pow_add (pointIdeal f 0 (-α)) i j]
      exact Ideal.mul_mem_mul ((Submodule.restrictScalars_mem k _ _).1 ha2)
        ((Submodule.restrictScalars_mem k _ _).1 hb2)
    · rw [pow_add (pointIdeal f 1 (-β)) i j]
      exact Ideal.mul_mem_mul ((Submodule.restrictScalars_mem k _ _).1 ha3)
        ((Submodule.restrictScalars_mem k _ _).1 hb3)
  have hone : (1 : HyperellipticCoordRing f) ∈ H0_node f α β 0 :=
    node_mem f α β 0 1 (one_db f _) (by rw [pow_zero (pointIdeal f 0 (-α)), Ideal.one_eq_top]; exact Submodule.mem_top)
      (by rw [pow_zero (pointIdeal f 1 (-β)), Ideal.one_eq_top]; exact Submodule.mem_top)
  exact assemble f 1 α (β - α) (H0_node f α β) hmul hone
    (node_mem f α β 1 _ (D0_db f 1) (by rw [pow_one (pointIdeal f 0 (-α))]; exact Dp) (by rw [pow_one (pointIdeal f 1 (-β))]; exact Dq))
    (node_mem f α β 1 _ (xD0_db f 1) (by rw [pow_one (pointIdeal f 0 (-α))]; exact Ideal.mul_mem_left _ _ Dp)
      (by rw [pow_one (pointIdeal f 1 (-β))]; exact Ideal.mul_mem_left _ _ Dq))
    (node_mem f α β 1 _ (w_db f _ _) (by rw [pow_one (pointIdeal f 0 (-α))]; exact wp) (by rw [pow_one (pointIdeal f 1 (-β))]; exact wq))
    (node_mem f α β 2 _ (T_db f 1 α (β - α) G hG4 hfG) (Tp _ Dp wp) (Tp _ Dq wq))
    (fun n => inf_le_left)
    (fun n hn => case2_upper f h2 h6 α β h0 h1 hα hβ n hn)
    (fun m hm => by
      obtain ⟨l3, a1, a2, a3, a4, a5⟩ := node_p f h2 α β h0 hα m hm
      obtain ⟨l4, b1, b2, b3, b4⟩ := node_q f h2 α β h1 hβ m hm
      exact ⟨l3, l4, a1, b1, a2, a3, a4, a5, b2, b3, b4⟩)

theorem cusp_mid (f : Polynomial k) (h2 : (2 : k) ≠ 0) (h6 : f.natDegree = 6) (α : k)
    (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) (l₁ : k)
    (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C α + Polynomial.C l₁ * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C 0)) ^ 2 + X * (X - Polynomial.C 0) * G) :
    (∀ n, Vn f 0 α l₁ n = H0_cusp f α n) ∧
    Set.range (deg4Map f 0 α l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) := by
  have x0 : coordX f - algebraMap k _ 0 ∈ pointIdeal f 0 (-α) := gen_mem f 0 (-α)
  have xp : coordX f ∈ pointIdeal f 0 (-α) := by
    have := x0; rwa [map_zero, sub_zero] at this
  have Dp : D0e f 0 ∈ pointIdeal f 0 (-α) ^ 2 := by
    rw [D0e, pow_two (pointIdeal f 0 (-α))]; exact Ideal.mul_mem_mul xp x0
  have hy2 := (coordY_sq2 f).trans (congrArg (Polynomial.aeval (coordX f)) hfG)
  simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    map_zero, sub_zero] at hy2
  have key : algebraMap k _ (2 * α) * we f α l₁ =
      (coordY f - algebraMap k _ (-α)) ^ 2 -
        coordX f ^ 2 * (algebraMap k _ l₁ ^ 2 + coordX f ^ 4 + Polynomial.aeval (coordX f) G) := by
    have h2' : algebraMap k (HyperellipticCoordRing f) 2 = 2 := map_ofNat _ 2
    rw [we, map_mul, map_neg, h2']
    linear_combination (-1 : HyperellipticCoordRing f) * hy2
  have wp : we f α l₁ ∈ pointIdeal f 0 (-α) ^ 2 := by
    have e : we f α l₁ = algebraMap k _ (2 * α)⁻¹ * (algebraMap k _ (2 * α) * we f α l₁) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero h2 hα), map_one, one_mul]
    rw [e, key]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.pow_mem_pow (gen_memY f 0 (-α)) 2)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow xp 2)))
  have Tp : Tce f 0 α l₁ ∈ pointIdeal f 0 (-α) ^ (2 * 2) := by
    rw [Tce, pow_mul (pointIdeal f 0 (-α))]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.pow_mem_pow wp 2)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow Dp 2)))
  have hmul : ∀ i j, ∀ a ∈ H0_cusp f α i, ∀ b ∈ H0_cusp f α j,
      a * b ∈ H0_cusp f α (i + j) := by
    intro i j a ha b hb
    obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.1 ha
    obtain ⟨hb1, hb2⟩ := Submodule.mem_inf.1 hb
    refine cusp_mem f α _ _ ?_ ?_
    · rw [mul_add]; exact db_mul f h6 _ _ a b ha1 hb1
    · rw [mul_add, pow_add (pointIdeal f 0 (-α)) (2 * i) (2 * j)]
      exact Ideal.mul_mem_mul ((Submodule.restrictScalars_mem k _ _).1 ha2)
        ((Submodule.restrictScalars_mem k _ _).1 hb2)
  have hone : (1 : HyperellipticCoordRing f) ∈ H0_cusp f α 0 :=
    cusp_mem f α 0 1 (one_db f _) (by rw [mul_zero, pow_zero (pointIdeal f 0 (-α)), Ideal.one_eq_top]; exact Submodule.mem_top)
  exact assemble f 0 α l₁ (H0_cusp f α) hmul hone
    (cusp_mem f α 1 _ (D0_db f 0) (by rw [mul_one]; exact Dp))
    (cusp_mem f α 1 _ (xD0_db f 0) (by rw [mul_one]; exact Ideal.mul_mem_left _ _ Dp))
    (cusp_mem f α 1 _ (w_db f _ _) (by rw [mul_one]; exact wp))
    (cusp_mem f α 2 _ (T_db f 0 α l₁ G hG4 hfG) Tp)
    (fun n => inf_le_left)
    (fun n hn => case3_upper f h2 α h0 hα n hn)
    (fun m hm => cusp_fun f h2 α h0 hα l₁ (H0_cusp f α) m hm)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- weights of the generators X0 X1 X2 T -/
def wt4 : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- images of the generators -/
noncomputable def e4 (f : Polynomial k) (δ l₀ l₁ : k) : Fin 4 → HyperellipticCoordRing f :=
  ![D0e f δ, coordX f * D0e f δ, we f l₀ l₁, Tce f δ l₀ l₁]

theorem deg4Map_eq (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ = MvPolynomial.aeval
      (fun i => Polynomial.C (e4 f δ l₀ l₁ i) * Polynomial.X ^ (wt4 i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X]
  fin_cases i
  · change deg4Map f δ l₀ l₁ (MvPolynomial.X 0) =
      Polynomial.C (e4 f δ l₀ l₁ 0) * Polynomial.X ^ wt4 0
    rw [g4_0]; simp [e4, wt4]
  · change deg4Map f δ l₀ l₁ (MvPolynomial.X 1) =
      Polynomial.C (e4 f δ l₀ l₁ 1) * Polynomial.X ^ wt4 1
    rw [g4_1]; simp [e4, wt4]
  · change deg4Map f δ l₀ l₁ (MvPolynomial.X 2) =
      Polynomial.C (e4 f δ l₀ l₁ 2) * Polynomial.X ^ wt4 2
    rw [g4_2]; simp [e4, wt4]
  · change deg4Map f δ l₀ l₁ (MvPolynomial.X 3) =
      Polynomial.C (e4 f δ l₀ l₁ 3) * Polynomial.X ^ wt4 3
    rw [g4_3]; simp [e4, wt4]

theorem aeval_monomial_graded {A : Type*} [CommRing A] [Algebra k A] (e : Fin 4 → A)
    (d : Fin 4 →₀ ℕ) (c : k) :
    MvPolynomial.aeval (fun i => Polynomial.C (e i) * Polynomial.X ^ (wt4 i))
      (MvPolynomial.monomial d c) =
      Polynomial.C (algebraMap k A c * d.prod (fun i n => e i ^ n)) *
        Polynomial.X ^ (Finsupp.weight wt4 d) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, mul_assoc]
  congr 3
  apply Finset.sum_congr rfl
  intro i _; ring

/-- the degree-n coefficient map -/
noncomputable def psiW (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) :
    MvPolynomial (Fin 4) k →ₗ[k] HyperellipticCoordRing f :=
  ((Polynomial.lcoeff (HyperellipticCoordRing f) n).restrictScalars k) ∘ₗ
    (deg4Map f δ l₀ l₁).toLinearMap

theorem psiW_apply (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) (p : MvPolynomial (Fin 4) k) :
    psiW f δ l₀ l₁ n p = (deg4Map f δ l₀ l₁ p).coeff n := rfl

theorem hom_graded (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) (p : MvPolynomial (Fin 4) k)
    (hp : p.IsWeightedHomogeneous wt4 n) :
    deg4Map f δ l₀ l₁ p = Polynomial.C (psiW f δ l₀ l₁ n p) * Polynomial.X ^ n := by
  have key : ∃ a, deg4Map f δ l₀ l₁ p = Polynomial.C a * Polynomial.X ^ n := by
    rw [p.as_sum, map_sum]
    refine ⟨∑ d ∈ p.support, algebraMap k _ (p.coeff d) * d.prod (fun i m => e4 f δ l₀ l₁ i ^ m),
      ?_⟩
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [deg4Map_eq, aeval_monomial_graded, hp (MvPolynomial.mem_support_iff.1 hd)]
  obtain ⟨a, ha⟩ := key
  rw [psiW_apply, ha, Polynomial.coeff_C_mul_X_pow, if_pos rfl]

theorem psiW_comp (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) (p : MvPolynomial (Fin 4) k) :
    psiW f δ l₀ l₁ n p = psiW f δ l₀ l₁ n (MvPolynomial.weightedHomogeneousComponent wt4 n p) := by
  classical
  have hq : psiW f δ l₀ l₁ n (p - MvPolynomial.weightedHomogeneousComponent wt4 n p) = 0 := by
    rw [(p - MvPolynomial.weightedHomogeneousComponent wt4 n p).as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [psiW_apply, deg4Map_eq, aeval_monomial_graded, Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_weightedHomogeneousComponent, if_pos h.symm, sub_self] at hd
    exact hd rfl
  rw [map_sub, sub_eq_zero] at hq
  exact hq

theorem mem_of_comps {I : Ideal (MvPolynomial (Fin 4) k)} (p : MvPolynomial (Fin 4) k)
    (h : ∀ n, MvPolynomial.weightedHomogeneousComponent wt4 n p ∈ I) : p ∈ I := by
  classical
  have e : p = ∑ m ∈ p.support.image (Finsupp.weight wt4),
      MvPolynomial.weightedHomogeneousComponent wt4 m p := by
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rfl
    · by_contra hne
      exact hd (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hne))
  rw [e]
  exact Ideal.sum_mem _ fun n _ => h n

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- weight n polynomials -/
noncomputable abbrev Pw (k : Type*) [Field k] (n : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k wt4 n

theorem wh_cast {p : MvPolynomial (Fin 4) k} {m m' : ℕ} (h : p.IsWeightedHomogeneous wt4 m)
    (e : m = m') : p.IsWeightedHomogeneous wt4 m' := e ▸ h

theorem whX (i : Fin 4) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 (wt4 i) :=
  MvPolynomial.isWeightedHomogeneous_X k wt4 i

theorem whC (c : k) {p : MvPolynomial (Fin 4) k} {m : ℕ} (h : p.IsWeightedHomogeneous wt4 m) :
    (MvPolynomial.C c * p).IsWeightedHomogeneous wt4 m :=
  wh_cast ((MvPolynomial.isWeightedHomogeneous_C wt4 c).mul h) (zero_add m)

theorem whM (a b c e : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e :
      MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 (a + b + c + 2 * e) :=
  wh_cast (((((whX 0).pow a).mul ((whX 1).pow b)).mul ((whX 2).pow c)).mul ((whX 3).pow e))
    (by simp [wt4]; ring)

theorem whM' (b c e : ℕ) :
    (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e :
      MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 (b + c + 2 * e) :=
  wh_cast ((((whX 1).pow b).mul ((whX 2).pow c)).mul ((whX 3).pow e)) (by simp [wt4]; ring)

theorem mono_eq (d : Fin 4 →₀ ℕ) :
    MvPolynomial.monomial d (1 : k) = MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
      MvPolynomial.X 2 ^ d 2 * MvPolynomial.X 3 ^ d 3 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_four]

theorem weight_eq (d : Fin 4 →₀ ℕ) : Finsupp.weight wt4 d = d 0 + d 1 + d 2 + 2 * d 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
  simp [wt4]; ring

/-- auxiliary weight 2 polynomial -/
noncomputable def K2p (δ l₀ l₁ g₀ g₁ g₂ : k) : MvPolynomial (Fin 4) k :=
  MvPolynomial.C δ * MvPolynomial.X 3 +
    MvPolynomial.C 2 * (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
      MvPolynomial.X 2 +
    MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 + MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 +
    MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 2

/-- auxiliary weight 3 polynomial -/
noncomputable def K3p (l₀ g₀ g₁ g₂ : k) : MvPolynomial (Fin 4) k :=
  MvPolynomial.C (2 * l₀) * MvPolynomial.X 2 ^ 3 +
    MvPolynomial.C g₂ * MvPolynomial.X 1 * MvPolynomial.X 3 +
    MvPolynomial.C g₁ * MvPolynomial.X 0 * MvPolynomial.X 3 +
    MvPolynomial.C g₀ * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C (2 * l₀) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
    MvPolynomial.C g₀ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0

theorem K2_hom (δ l₀ l₁ g₀ g₁ g₂ : k) : K2p δ l₀ l₁ g₀ g₁ g₂ ∈ Pw k 2 := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 0
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 1
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 2
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 2 := whX 3
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (whC δ h3) ?_) ?_) ?_) ?_
  · exact wh_cast ((whC 2 ((whC l₁ h1).add (whC l₀ h0))).mul h2) rfl
  · exact whC g₂ (wh_cast (h1.pow 2) rfl)
  · exact wh_cast ((whC g₁ h1).mul h0) rfl
  · exact whC g₀ (wh_cast (h0.pow 2) rfl)

theorem K3_hom (l₀ g₀ g₁ g₂ : k) : K3p l₀ g₀ g₁ g₂ ∈ Pw k 3 := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 0
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 1
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 1 := whX 2
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k).IsWeightedHomogeneous wt4 2 := whX 3
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact whC (2 * l₀) (wh_cast (h2.pow 3) rfl)
  · exact wh_cast ((whC g₂ h1).mul h3) rfl
  · exact wh_cast ((whC g₁ h0).mul h3) rfl
  · exact wh_cast ((whC g₀ h0).mul (h2.pow 2)) rfl
  · exact wh_cast ((whC (2 * l₀) (h1.pow 2)).mul h2) rfl
  · exact wh_cast ((whC g₀ (h1.pow 2)).mul h0) rfl

theorem id1 (b c : ℕ) :
    (MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ (c + 2) * MvPolynomial.X 3 ^ 0 :
      MvPolynomial (Fin 4) k) =
      MvPolynomial.X 1 ^ (b + 3) * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ 0 +
      MvPolynomial.X 0 * (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ 1) -
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * deg4Rel1 := by
  simp only [deg4Rel1]; ring

theorem id2 (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (b c e : ℕ) :
    (MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ (e + 1) :
      MvPolynomial (Fin 4) k) =
      MvPolynomial.C (g₃ + δ) * (MvPolynomial.X 1 ^ (b + 3) * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e *
        K2p δ l₀ l₁ g₀ g₁ g₂) +
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e *
        deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  simp only [deg4Rel2, K2p]; ring

theorem id3 (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (b c e : ℕ) :
    (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ (e + 2) :
      MvPolynomial (Fin 4) k) =
      MvPolynomial.C δ * (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (c + 2) * MvPolynomial.X 3 ^ (e + 1)) +
      MvPolynomial.C (2 * l₁) * (MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ (c + 3) *
        MvPolynomial.X 3 ^ e) +
      MvPolynomial.C g₃ * (MvPolynomial.X 1 ^ (b + 2) * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ (e + 1)) -
      MvPolynomial.C (2 * l₁) * (MvPolynomial.X 1 ^ (b + 3) * MvPolynomial.X 2 ^ (c + 1) *
        MvPolynomial.X 3 ^ e) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e *
        K3p l₀ g₀ g₁ g₂) +
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e *
        deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  simp only [deg4Rel3, K3p, map_mul]; ring

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

open Classical in
/-- the new spanning monomials in weight n -/
noncomputable def Sfin (k : Type*) [Field k] (n : ℕ) : Finset (MvPolynomial (Fin 4) k) :=
  if n = 1 then {MvPolynomial.X 1, MvPolynomial.X 2} else
    {MvPolynomial.X 1 ^ n, MvPolynomial.X 1 ^ (n - 1) * MvPolynomial.X 2, MvPolynomial.X 2 ^ n,
      MvPolynomial.X 2 ^ (n - 2) * MvPolynomial.X 3}

/-- a small spanning subspace of the weight n part modulo the ideal -/
noncomputable def Bsub (k : Type*) [Field k] : ℕ → Submodule k (MvPolynomial (Fin 4) k)
  | 0 => Submodule.span k ((({1} : Finset (MvPolynomial (Fin 4) k))) : Set (MvPolynomial (Fin 4) k))
  | n + 1 => (Bsub k n).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
      Submodule.span k (Sfin k (n + 1) : Set (MvPolynomial (Fin 4) k))

open Classical in
theorem Sfin_card (n : ℕ) : (Sfin k n).card ≤ if n = 1 then 2 else 4 := by
  unfold Sfin
  split_ifs
  · exact Finset.card_le_two
  · exact Finset.card_le_four

theorem Bsub_fin (n : ℕ) : FiniteDimensional k (Bsub k n) := by
  induction n with
  | zero =>
    show FiniteDimensional k (Submodule.span k ((({1} : Finset (MvPolynomial (Fin 4) k))) :
      Set (MvPolynomial (Fin 4) k)))
    infer_instance
  | succ n ih =>
    show FiniteDimensional k ↥((Bsub k n).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
      Submodule.span k (Sfin k (n + 1) : Set (MvPolynomial (Fin 4) k)))
    infer_instance

theorem span_fin_le (s : Finset (MvPolynomial (Fin 4) k)) :
    Module.finrank k (Submodule.span k (s : Set (MvPolynomial (Fin 4) k))) ≤ s.card :=
  finrank_span_finset_le_card s

theorem Bsub_dim0 : Module.finrank k (Bsub k 0) ≤ 1 := by
  show Module.finrank k (Submodule.span k ((({1} : Finset (MvPolynomial (Fin 4) k))) :
      Set (MvPolynomial (Fin 4) k))) ≤ 1
  exact (span_fin_le _).trans (by simp)

theorem Bsub_dim (n : ℕ) : Module.finrank k (Bsub k (n + 1)) ≤ 4 * (n + 1) - 1 := by
  induction n with
  | zero =>
    have h0 := Bsub_fin (k := k) 0
    have h1 := (Submodule.finrank_add_le_finrank_add_finrank
      ((Bsub k 0).map (LinearMap.mulLeft k (MvPolynomial.X 0)))
      (Submodule.span k (Sfin k 1 : Set (MvPolynomial (Fin 4) k))))
    have h2 := Submodule.finrank_map_le (LinearMap.mulLeft k (MvPolynomial.X 0 : MvPolynomial (Fin 4) k))
      (Bsub k 0)
    have h3 := span_fin_le (Sfin k 1)
    have h4 := Sfin_card (k := k) 1
    have h5 := Bsub_dim0 (k := k)
    rw [if_pos rfl] at h4
    show Module.finrank k ↥((Bsub k 0).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
      Submodule.span k (Sfin k 1 : Set (MvPolynomial (Fin 4) k))) ≤ _
    omega
  | succ n ih =>
    have h0 := Bsub_fin (k := k) (n + 1)
    have h1 := (Submodule.finrank_add_le_finrank_add_finrank
      ((Bsub k (n + 1)).map (LinearMap.mulLeft k (MvPolynomial.X 0)))
      (Submodule.span k (Sfin k (n + 2) : Set (MvPolynomial (Fin 4) k))))
    have h2 := Submodule.finrank_map_le (LinearMap.mulLeft k (MvPolynomial.X 0 : MvPolynomial (Fin 4) k))
      (Bsub k (n + 1))
    have h3 := span_fin_le (Sfin k (n + 2))
    have h4 := Sfin_card (k := k) (n + 2)
    simp only [show n + 2 ≠ 1 by omega, if_false] at h4
    show Module.finrank k ↥((Bsub k (n + 1)).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
      Submodule.span k (Sfin k (n + 2) : Set (MvPolynomial (Fin 4) k))) ≤ _
    omega

theorem sA (n : ℕ) (hn : 1 ≤ n) : (MvPolynomial.X 1 ^ n * MvPolynomial.X 2 ^ 0 *
    MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k) ∈
    Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k)) := by
  apply Submodule.subset_span
  by_cases h1 : n = 1
  · subst h1; simp [Sfin]
  · simp [Sfin, h1]

theorem sB (n : ℕ) (hn : 1 ≤ n) : (MvPolynomial.X 1 ^ (n - 1) * MvPolynomial.X 2 ^ 1 *
    MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k) ∈
    Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k)) := by
  apply Submodule.subset_span
  by_cases h1 : n = 1
  · subst h1; simp [Sfin]
  · simp [Sfin, h1]

theorem sC (n : ℕ) (hn : 1 ≤ n) : (MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ n *
    MvPolynomial.X 3 ^ 0 : MvPolynomial (Fin 4) k) ∈
    Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k)) := by
  apply Submodule.subset_span
  by_cases h1 : n = 1
  · subst h1; simp [Sfin]
  · simp [Sfin, h1]

theorem sD (n : ℕ) (hn : 2 ≤ n) : (MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ (n - 2) *
    MvPolynomial.X 3 ^ 1 : MvPolynomial (Fin 4) k) ∈
    Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k)) := by
  apply Submodule.subset_span
  have h1 : n ≠ 1 := by omega
  simp [Sfin, h1]

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

/-- target of the reduction in weight n -/
noncomputable def Zsub (I : Ideal (MvPolynomial (Fin 4) k)) (n : ℕ) :
    Submodule k (MvPolynomial (Fin 4) k) :=
  (Pw k (n - 1)).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
    Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k)) ⊔ I.restrictScalars k

theorem zS {I : Ideal (MvPolynomial (Fin 4) k)} {n : ℕ} {x : MvPolynomial (Fin 4) k}
    (h : x ∈ Submodule.span k (Sfin k n : Set (MvPolynomial (Fin 4) k))) : x ∈ Zsub I n :=
  (le_sup_left : _ ≤ Zsub I n) ((le_sup_right : _ ≤ (Pw k (n - 1)).map
    (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔ _) h)

theorem zI {I : Ideal (MvPolynomial (Fin 4) k)} {n : ℕ} {x : MvPolynomial (Fin 4) k}
    (h : x ∈ I) : x ∈ Zsub I n :=
  (le_sup_right : I.restrictScalars k ≤ Zsub I n) ((Submodule.restrictScalars_mem k I x).2 h)

theorem zX {I : Ideal (MvPolynomial (Fin 4) k)} {n : ℕ} {r : MvPolynomial (Fin 4) k}
    (h : r ∈ Pw k (n - 1)) : MvPolynomial.X 0 * r ∈ Zsub I n :=
  (le_sup_left : _ ≤ Zsub I n) ((le_sup_left : (Pw k (n - 1)).map
    (LinearMap.mulLeft k (MvPolynomial.X 0)) ≤ _) (Submodule.mem_map_of_mem h))

theorem redStep (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) (hn : 1 ≤ n) :
    ∀ M b c e : ℕ, 3 * e + c ≤ M → b + c + 2 * e = n →
      (MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ e : MvPolynomial (Fin 4) k) ∈
        Zsub (deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃) n := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro b c e hM hw
  have r1 : (deg4Rel1 : MvPolynomial (Fin 4) k) ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (by simp)
  have r2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (by simp)
  have r3 : deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (by simp)
  by_cases he0 : e = 0
  · subst he0
    by_cases hc0 : c = 0
    · subst hc0
      have : b = n := by omega
      subst this; exact zS (sA b hn)
    by_cases hc1 : c = 1
    · subst hc1
      have : b = n - 1 := by omega
      subst this; exact zS (sB n hn)
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    by_cases hb0 : b = 0
    · subst hb0
      have : c' + 2 = n := by omega
      rw [this]; exact zS (sC n hn)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [id1]
    refine sub_mem (add_mem ?_ ?_) (zI (Ideal.mul_mem_left _ _ r1))
    · exact ih (3 * 0 + c') (by omega) (b' + 3) c' 0 le_rfl (by omega)
    · exact zX (wh_cast (whM' b' c' 1) (by omega))
  by_cases hbe : b = 0 ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := hbe
    have : c = n - 2 := by omega
    subst this; exact zS (sD n (by omega))
  by_cases he1 : e = 1
  · subst he1
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have key := id2 δ l₀ l₁ g₀ g₁ g₂ g₃ b' c 0
    rw [zero_add] at key
    rw [key]
    refine add_mem (add_mem ?_ ?_) (zI (Ideal.mul_mem_left _ _ r2))
    · rw [MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (ih (3 * 0 + c) (by omega) (b' + 3) c 0 le_rfl (by omega))
    · exact zX (wh_cast ((whM' b' c 0).mul (K2_hom δ l₀ l₁ g₀ g₁ g₂)) (by omega))
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  rw [id3 δ l₀ l₁ g₀ g₁ g₂ g₃ b c e']
  refine add_mem (add_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
    (zI (Ideal.mul_mem_left _ _ r3))
  · rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (ih (3 * (e' + 1) + (c + 2)) (by omega) b (c + 2) (e' + 1) le_rfl (by omega))
  · rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (ih (3 * e' + (c + 3)) (by omega) (b + 1) (c + 3) e' le_rfl (by omega))
  · rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (ih (3 * (e' + 1) + c) (by omega) (b + 2) c (e' + 1) le_rfl (by omega))
  · rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _
      (ih (3 * e' + (c + 1)) (by omega) (b + 3) (c + 1) e' le_rfl (by omega))
  · exact zX (wh_cast ((whM' b c e').mul (K3_hom l₀ g₀ g₁ g₂)) (by omega))

theorem mono_smul (d : Fin 4 →₀ ℕ) (c : k) :
    MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : k) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem Pw_le_Z (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) (hn : 1 ≤ n) :
    Pw k n ≤ Zsub (deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃) n := by
  intro p hp
  rw [p.as_sum]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  have hw : Finsupp.weight wt4 d = n := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [weight_eq] at hw
  rw [mono_smul, mono_eq]
  apply Submodule.smul_mem
  by_cases ha : d 0 = 0
  · rw [ha, pow_zero, one_mul]
    exact redStep δ l₀ l₁ g₀ g₁ g₂ g₃ n hn _ _ _ _ le_rfl (by omega)
  · obtain ⟨a, ha'⟩ : ∃ a, d 0 = a + 1 := ⟨d 0 - 1, by omega⟩
    rw [ha', show (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (a + 1) * MvPolynomial.X 1 ^ d 1 *
        MvPolynomial.X 2 ^ d 2 * MvPolynomial.X 3 ^ d 3 = MvPolynomial.X 0 *
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 *
          MvPolynomial.X 3 ^ d 3) by ring]
    exact zX (wh_cast (whM a (d 1) (d 2) (d 3)) (by omega))

theorem Bsub_succ (n : ℕ) : Bsub k (n + 1) = (Bsub k n).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔
      Submodule.span k (Sfin k (n + 1) : Set (MvPolynomial (Fin 4) k)) := rfl

theorem Pw_le_B (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) :
    Pw k n ≤ Bsub k n ⊔ (deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃).restrictScalars k := by
  induction n with
  | zero =>
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ (fun d hd => ?_)
    have hw : Finsupp.weight wt4 d = 0 := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [weight_eq] at hw
    rw [mono_smul, mono_eq]
    apply Submodule.smul_mem
    rw [show d 0 = 0 by omega, show d 1 = 0 by omega, show d 2 = 0 by omega,
      show d 3 = 0 by omega]
    simp only [pow_zero, mul_one]
    apply (le_sup_left : Bsub k 0 ≤ _)
    exact Submodule.subset_span (by simp)
  | succ n ih =>
    refine (Pw_le_Z δ l₀ l₁ g₀ g₁ g₂ g₃ (n + 1) (by omega)).trans ?_
    refine sup_le (sup_le ?_ ?_) le_sup_right
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨b, hb, i, hi, rfl⟩ := Submodule.mem_sup.1 (ih hr)
      rw [LinearMap.mulLeft_apply, mul_add]
      refine add_mem ?_ ?_
      · apply (le_sup_left : Bsub k (n + 1) ≤ _)
        rw [Bsub_succ]
        exact (le_sup_left : (Bsub k n).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ≤ _)
          (Submodule.mem_map_of_mem hb)
      · apply (le_sup_right : _ ≤ Bsub k (n + 1) ⊔ _)
        exact (Submodule.restrictScalars_mem k _ _).2
          (Ideal.mul_mem_left _ _ ((Submodule.restrictScalars_mem k _ _).1 hi))
    · refine le_trans ?_ (le_sup_left : Bsub k (n + 1) ≤ _)
      rw [Bsub_succ]
      exact le_sup_right

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem ker_gen (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hI : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom)
    (hfin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n))
    (hlow : ∀ n, 1 ≤ n → 4 * n - 1 ≤ Module.finrank k (Vn f δ l₀ l₁ n))
    (hlow0 : 1 ≤ Module.finrank k (Vn f δ l₀ l₁ 0)) :
    RingHom.ker (deg4Map f δ l₀ l₁).toRingHom ≤ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  intro p hp
  have hp0 : deg4Map f δ l₀ l₁ p = 0 := hp
  have hψI : ∀ (m : ℕ), ∀ x ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃, psiW f δ l₀ l₁ m x = 0 := by
    intro m x hx
    have : deg4Map f δ l₀ l₁ x = 0 := hI hx
    rw [psiW_apply, this, Polynomial.coeff_zero]
  apply mem_of_comps
  intro n
  have hq : MvPolynomial.weightedHomogeneousComponent wt4 n p ∈ Pw k n :=
    MvPolynomial.weightedHomogeneousComponent_mem wt4 p n
  have hψq : psiW f δ l₀ l₁ n (MvPolynomial.weightedHomogeneousComponent wt4 n p) = 0 := by
    rw [← psiW_comp, psiW_apply, hp0, Polynomial.coeff_zero]
  obtain ⟨b, hb, i, hi, hbi⟩ := Submodule.mem_sup.1 (Pw_le_B δ l₀ l₁ g₀ g₁ g₂ g₃ n hq)
  have hfB := Bsub_fin (k := k) n
  have hrange : Vn f δ l₀ l₁ n ≤
      LinearMap.range (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype) := by
    rintro c ⟨s, hs⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hc' : psiW f δ l₀ l₁ n s = c := by
      rw [psiW_apply, hs, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    obtain ⟨b', hb', i', hi', hbi'⟩ := Submodule.mem_sup.1
      (Pw_le_B δ l₀ l₁ g₀ g₁ g₂ g₃ n (MvPolynomial.weightedHomogeneousComponent_mem wt4 s n))
    refine ⟨⟨b', hb'⟩, ?_⟩
    show psiW f δ l₀ l₁ n b' = c
    have h1 := psiW_comp f δ l₀ l₁ n s
    rw [← hbi', map_add, hψI n i' ((Submodule.restrictScalars_mem k _ _).1 hi'), add_zero] at h1
    rw [← h1, hc']
  have hdim : Module.finrank k (Bsub k n) ≤
      Module.finrank k (LinearMap.range (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)) := by
    have h1 := Submodule.finrank_mono hrange
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := Bsub_dim0 (k := k); omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := Bsub_dim (k := k) m
      have := hlow (m + 1) (by omega)
      omega
  have hker := LinearMap.finrank_range_add_finrank_ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)
  have hk0 : Module.finrank k (LinearMap.ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)) = 0 := by
    omega
  rw [Submodule.finrank_eq_zero] at hk0
  have hb0 : (⟨b, hb⟩ : Bsub k n) ∈ LinearMap.ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype) := by
    show psiW f δ l₀ l₁ n b = 0
    have h1 : psiW f δ l₀ l₁ n (MvPolynomial.weightedHomogeneousComponent wt4 n p) =
        psiW f δ l₀ l₁ n b + psiW f δ l₀ l₁ n i := by rw [← map_add, hbi]
    rw [hψq, hψI n i ((Submodule.restrictScalars_mem k _ _).1 hi), add_zero] at h1
    exact h1.symm
  rw [hk0, Submodule.mem_bot] at hb0
  have hb00 : b = 0 := congrArg Subtype.val hb0
  rw [← hbi, hb00, zero_add]
  exact (Submodule.restrictScalars_mem k _ _).1 hi

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem ker_from_mid (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hI : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom)
    (hV : ∀ n, Vn f δ l₀ l₁ n = H n) (hHdeg : ∀ n, H n ≤ degBound f (3 * n))
    (hD : ∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) :
    RingHom.ker (deg4Map f δ l₀ l₁).toRingHom ≤ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  have hfin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n) := fun n => by
    have := degBound_fin f (3 * n)
    rw [hV n]
    exact Submodule.finiteDimensional_of_le (hHdeg n)
  refine ker_gen f δ l₀ l₁ g₀ g₁ g₂ g₃ hI hfin ?_ ?_
  · intro n hn
    obtain ⟨e⟩ := hD n hn
    rw [hV n, ← e.finrank_eq, Module.finrank_fin_fun]
  · have h1 : degBound f 0 ≤ Vn f δ l₀ l₁ 0 := fun g hg => H0_le_V0 f δ l₀ l₁ g hg
    have := hfin 0
    have h2 := Submodule.finrank_mono h1
    rw [degBound_finrank] at h2
    omega

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem psi_inj (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hI : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom)
    (hfin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n))
    (hlow : ∀ n, 1 ≤ n → 4 * n - 1 ≤ Module.finrank k (Vn f δ l₀ l₁ n))
    (hlow0 : 1 ≤ Module.finrank k (Vn f δ l₀ l₁ 0)) (n : ℕ)
    (b : MvPolynomial (Fin 4) k) (hb : b ∈ Bsub k n) (h : psiW f δ l₀ l₁ n b = 0) : b = 0 := by
  have hψI : ∀ (m : ℕ), ∀ x ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃, psiW f δ l₀ l₁ m x = 0 := by
    intro m x hx
    have : deg4Map f δ l₀ l₁ x = 0 := hI hx
    rw [psiW_apply, this, Polynomial.coeff_zero]
  have hfB := Bsub_fin (k := k) n
  have hrange : Vn f δ l₀ l₁ n ≤
      LinearMap.range (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype) := by
    rintro c ⟨s, hs⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hc' : psiW f δ l₀ l₁ n s = c := by
      rw [psiW_apply, hs, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    obtain ⟨b', hb', i', hi', hbi'⟩ := Submodule.mem_sup.1
      (Pw_le_B δ l₀ l₁ g₀ g₁ g₂ g₃ n (MvPolynomial.weightedHomogeneousComponent_mem wt4 s n))
    refine ⟨⟨b', hb'⟩, ?_⟩
    show psiW f δ l₀ l₁ n b' = c
    have h1 := psiW_comp f δ l₀ l₁ n s
    rw [← hbi', map_add, hψI n i' ((Submodule.restrictScalars_mem k _ _).1 hi'), add_zero] at h1
    rw [← h1, hc']
  have hdim : Module.finrank k (Bsub k n) ≤
      Module.finrank k (LinearMap.range (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)) := by
    have := hfin n
    have h1 := Submodule.finrank_mono hrange
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := Bsub_dim0 (k := k); omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := Bsub_dim (k := k) m
      have := hlow (m + 1) (by omega)
      omega
  have hker := LinearMap.finrank_range_add_finrank_ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)
  have hk0 : Module.finrank k (LinearMap.ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype)) = 0 := by
    omega
  rw [Submodule.finrank_eq_zero] at hk0
  have hb0 : (⟨b, hb⟩ : Bsub k n) ∈ LinearMap.ker (psiW f δ l₀ l₁ n ∘ₗ (Bsub k n).subtype) := h
  rw [hk0, Submodule.mem_bot] at hb0
  exact congrArg Subtype.val hb0

theorem tri (a b c : ℕ) (h : a + b + c ≤ 3) (h' : ¬ (b = 1 ∧ c = 2)) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c : MvPolynomial (Fin 4) k) ∈
      Bsub k (a + b + c) := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul, zero_add]
    rcases Nat.eq_zero_or_pos (b + c) with h0 | hpos
    · rw [h0, show b = 0 by omega, show c = 0 by omega, pow_zero, pow_zero, mul_one]
      exact Submodule.subset_span (by simp)
    obtain ⟨m, hm⟩ : ∃ m, b + c = m + 1 := ⟨b + c - 1, by omega⟩
    rw [hm, Bsub_succ]
    apply (le_sup_right : _ ≤ (Bsub k m).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔ _)
    rw [← hm]
    by_cases hc0 : c = 0
    · subst hc0; simpa using sA (k := k) (b + 0) (by omega)
    by_cases hc1 : c = 1
    · subst hc1
      have := sB (k := k) (b + 1) (by omega)
      simpa using this
    by_cases hb0 : b = 0
    · subst hb0; simpa using sC (k := k) (0 + c) (by omega)
    exfalso; omega
  | succ a ih =>
    have := ih (by omega)
    rw [show a + 1 + b + c = (a + b + c) + 1 by ring, Bsub_succ]
    apply (le_sup_left : (Bsub k (a + b + c)).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ≤ _)
    rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (a + 1) * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ c = LinearMap.mulLeft k (MvPolynomial.X 0)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) by
      rw [LinearMap.mulLeft_apply]; ring]
    exact Submodule.mem_map_of_mem this

theorem embed_mono (d : Fin 3 →₀ ℕ) (c : k) :
    embed3to4 (MvPolynomial.monomial d c) =
      c • (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 :
        MvPolynomial (Fin 4) k) := by
  rw [embed3to4, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_three, Algebra.smul_def]
  simp

theorem deg3_eq (d : Fin 3 →₀ ℕ) : Finsupp.weight (1 : Fin 3 → ℕ) d = d 0 + d 1 + d 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
  simp

/-- the exponent of X1 X2^2 -/
noncomputable def d012 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2

theorem Pw_embed (Q : MvPolynomial (Fin 3) k) (n : ℕ) (hQ : Q.IsHomogeneous n) :
    embed3to4 Q ∈ Pw k n := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun d hdQ => ?_)
  have hw : d 0 + d 1 + d 2 = n := by
    rw [← deg3_eq]; exact hQ (MvPolynomial.mem_support_iff.1 hdQ)
  rw [embed_mono]
  apply Submodule.smul_mem
  have := whM (k := k) (d 0) (d 1) (d 2) 0
  rw [pow_zero, mul_one] at this
  exact wh_cast this (by omega)

theorem Bsub_embed (Q : MvPolynomial (Fin 3) k) (n : ℕ) (hn : n ≤ 3) (hQ : Q.IsHomogeneous n)
    (hd : MvPolynomial.coeff d012 Q = 0) : embed3to4 Q ∈ Bsub k n ∧ embed3to4 Q ∈ Pw k n := by
  rw [Q.as_sum, map_sum]
  constructor <;> refine Submodule.sum_mem _ (fun d hdQ => ?_) <;>
    have hw : d 0 + d 1 + d 2 = n := by
      rw [← deg3_eq]; exact hQ (MvPolynomial.mem_support_iff.1 hdQ)
  · rw [embed_mono]
    apply Submodule.smul_mem
    rw [← hw]
    refine tri _ _ _ (by omega) ?_
    rintro ⟨h1, h2⟩
    have : d = d012 := by
      ext i
      fin_cases i <;> simp [d012, Finsupp.single_apply] <;> omega
    rw [this] at hdQ
    exact (MvPolynomial.mem_support_iff.1 hdQ) hd
  · rw [embed_mono]
    apply Submodule.smul_mem
    have := whM (k := k) (d 0) (d 1) (d 2) 0
    rw [pow_zero, mul_one] at this
    exact wh_cast this (by omega)

/-- test homomorphism detecting X0 * T -/
noncomputable def kap (k : Type*) [Field k] : MvPolynomial (Fin 4) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![(1 : Polynomial k), 0, 0, Polynomial.X]

theorem kap_embed (Q : MvPolynomial (Fin 3) k) : (kap k (embed3to4 Q)).coeff 1 = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [kap, embed3to4, Polynomial.coeff_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    fin_cases i <;> simp [kap, embed3to4] at hp ⊢ <;> exact hp

theorem embed_inj : Function.Injective (embed3to4 (k := k)) := by
  have : (embed3to4 (k := k)) = MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [embed3to4] <;> rfl
  rw [this]
  exact MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)

end OMA.X328C

namespace OMA.X328C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem nocubic_gen (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hI : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom)
    (hfin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n))
    (hlow : ∀ n, 1 ≤ n → 4 * n - 1 ≤ Module.finrank k (Vn f δ l₀ l₁ n))
    (hlow0 : 1 ≤ Module.finrank k (Vn f δ l₀ l₁ 0)) :
    ∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
      deg4Map f δ l₀ l₁ (embed3to4 P) = 0 → P = 0 := by
  intro P hP h0
  have hR1 : psiW f δ l₀ l₁ 3 deg4Rel1 = 0 := by
    have : deg4Map f δ l₀ l₁ deg4Rel1 = 0 := hI (Ideal.subset_span (by simp))
    rw [psiW_apply, this, Polynomial.coeff_zero]
  have key : ∀ n, n ≤ 3 → ∀ Q : MvPolynomial (Fin 3) k, Q.IsHomogeneous n →
      psiW f δ l₀ l₁ n (embed3to4 Q) = 0 → Q = 0 := by
    intro n hn Q hQ hψ
    have hQ'd : MvPolynomial.coeff d012
        (Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)) = 0 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, if_pos rfl, sub_self]
    have hQ'h : (Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)).IsHomogeneous n := by
      intro d hd
      have hne : d ≠ d012 := by
        rintro rfl; exact hd hQ'd
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne),
        sub_zero] at hd
      exact hQ hd
    obtain ⟨hB, -⟩ := Bsub_embed _ n hn hQ'h hQ'd
    have em : embed3to4 (MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)) =
        MvPolynomial.coeff d012 Q • (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 :
          MvPolynomial (Fin 4) k) := by
      rw [embed_mono]; simp [d012, Finsupp.single_apply]
    have heQ : embed3to4 Q = embed3to4 (Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)) +
        MvPolynomial.coeff d012 Q • (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) := by
      rw [map_sub, em, sub_add_cancel]
    by_cases h3 : n = 3
    · subst h3
      have hX13 : (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) k) ∈ Bsub k 3 := by
        have := tri (k := k) 0 3 0 (by norm_num) (by omega)
        simpa using this
      have hX3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ∈ Bsub k 2 := by
        rw [Bsub_succ]
        apply (le_sup_right : _ ≤ (Bsub k 1).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ⊔ _)
        exact Submodule.subset_span (by simp [Sfin])
      have hX0T : (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ∈ Bsub k 3 := by
        rw [Bsub_succ]
        apply (le_sup_left : (Bsub k 2).map (LinearMap.mulLeft k (MvPolynomial.X 0)) ≤ _)
        exact Submodule.mem_map_of_mem hX3
      have hbB : embed3to4 (Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)) +
          MvPolynomial.coeff d012 Q • (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 3) ∈
          Bsub k 3 :=
        add_mem hB (Submodule.smul_mem _ _ (add_mem hX13 hX0T))
      have hbe : embed3to4 (Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q)) +
          MvPolynomial.coeff d012 Q • (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 3) =
          embed3to4 Q + MvPolynomial.coeff d012 Q • deg4Rel1 := by
        rw [heQ]; simp only [deg4Rel1, MvPolynomial.smul_eq_C_mul]; ring
      have hψb : psiW f δ l₀ l₁ 3 (embed3to4 (Q - MvPolynomial.monomial d012
          (MvPolynomial.coeff d012 Q)) + MvPolynomial.coeff d012 Q •
          (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 3)) = 0 := by
        rw [hbe, map_add, map_smul, hψ, hR1, smul_zero, add_zero]
      have hb0 := psi_inj f δ l₀ l₁ g₀ g₁ g₂ g₃ hI hfin hlow hlow0 3 _ hbB hψb
      have hlam : MvPolynomial.coeff d012 Q = 0 := by
        have h1 := congrArg (fun p => (kap k p).coeff 1) hb0
        simp only [map_add, map_smul, Polynomial.coeff_add, Polynomial.coeff_smul, kap_embed,
          zero_add, map_zero, Polynomial.coeff_zero] at h1
        have hk : (kap k (MvPolynomial.X 1 ^ 3)).coeff 1 +
            (kap k (MvPolynomial.X 0 * MvPolynomial.X 3)).coeff 1 = 1 := by
          simp [kap]
        rw [hk, smul_eq_mul, mul_one] at h1
        exact h1
      have : embed3to4 Q = 0 := by
        rw [hlam, zero_smul, add_zero] at hb0
        rw [heQ, hlam, zero_smul, add_zero, hb0]
      exact embed_inj (by rw [this, map_zero])
    · have hlam : MvPolynomial.coeff d012 Q = 0 := by
        by_contra hne
        have := hQ hne
        rw [deg3_eq] at this
        simp [d012, Finsupp.single_apply] at this
        omega
      have hQQ : Q - MvPolynomial.monomial d012 (MvPolynomial.coeff d012 Q) = Q := by
        rw [hlam, map_zero, sub_zero]
      rw [hQQ] at hB
      have hb0 := psi_inj f δ l₀ l₁ g₀ g₁ g₂ g₃ hI hfin hlow hlow0 n _ hB hψ
      exact embed_inj (by rw [hb0, map_zero])
  have hsum := MvPolynomial.sum_homogeneousComponent P
  have hcomp : ∀ n, MvPolynomial.homogeneousComponent n P = 0 := by
    intro n
    by_cases hn : n ≤ P.totalDegree
    · apply key n (by omega) _ (MvPolynomial.homogeneousComponent_isHomogeneous n P)
      have h1 : psiW f δ l₀ l₁ n (embed3to4 P) = 0 := by
        rw [psiW_apply, h0, Polynomial.coeff_zero]
      rw [← hsum, map_sum, map_sum, Finset.sum_eq_single n] at h1
      · exact h1
      · intro m _ hmn
        rw [psiW_apply, hom_graded f δ l₀ l₁ m _
          (Pw_embed _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P)),
          Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hmn)]
      · intro hn'
        exact absurd (Finset.mem_range.2 (by omega)) hn'
    · exact MvPolynomial.homogeneousComponent_eq_zero n P (by omega)
  rw [← hsum]
  exact Finset.sum_eq_zero (fun n _ => hcomp n)

theorem nocubic_from_mid (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hI : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom)
    (hV : ∀ n, Vn f δ l₀ l₁ n = H n) (hHdeg : ∀ n, H n ≤ degBound f (3 * n))
    (hD : ∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) :
    ∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
      deg4Map f δ l₀ l₁ (embed3to4 P) = 0 → P = 0 := by
  have hfin : ∀ n, FiniteDimensional k (Vn f δ l₀ l₁ n) := fun n => by
    have := degBound_fin f (3 * n)
    rw [hV n]
    exact Submodule.finiteDimensional_of_le (hHdeg n)
  refine nocubic_gen f δ l₀ l₁ g₀ g₁ g₂ g₃ hI hfin ?_ ?_
  · intro n hn
    obtain ⟨e⟩ := hD n hn
    rw [hV n, ← e.finrank_eq, Module.finrank_fin_fun]
  · have h1 : degBound f 0 ≤ Vn f δ l₀ l₁ 0 := fun g hg => H0_le_V0 f δ l₀ l₁ g hg
    have := hfin 0
    have h2 := Submodule.finrank_mono h1
    rw [degBound_finrank] at h2
    omega

end OMA.X328C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem coordY_sq (f : Polynomial k) :
    coordY f ^ 2 = Polynomial.aeval (coordX f) f := by
  unfold coordY coordX
  have h : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span
      ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k))) (MvPolynomial.X 0)) f =
      Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) := by
    have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (Ideal.span
      ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
        Set (MvPolynomial (Fin 2) k)))) (MvPolynomial.X 0) f
    rw [Ideal.Quotient.mkₐ_eq_mk] at h1
    exact h1
  rw [h, ← map_pow, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem dm_X (f : Polynomial k) (δ l₀ l₁ : k) (i : Fin 4) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X i) =
      ![Polynomial.C (coordX f * (coordX f - algebraMap k _ δ)) * Polynomial.X,
      Polynomial.C (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) * Polynomial.X,
      Polynomial.C ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f) * Polynomial.X,
      Polynomial.C (coordX f * (((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f) ^ 2 -
        coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) * Polynomial.X ^ 2] i := by
  rw [deg4Map, MvPolynomial.aeval_X]

theorem dm_X0 (f : Polynomial k) (δ l₀ l₁ : k) : deg4Map f δ l₀ l₁ (MvPolynomial.X 0) =
    Polynomial.C (coordX f * (coordX f - algebraMap k _ δ)) * Polynomial.X := dm_X f δ l₀ l₁ 0
theorem dm_X1 (f : Polynomial k) (δ l₀ l₁ : k) : deg4Map f δ l₀ l₁ (MvPolynomial.X 1) =
    Polynomial.C (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) * Polynomial.X :=
  dm_X f δ l₀ l₁ 1
theorem dm_X2 (f : Polynomial k) (δ l₀ l₁ : k) : deg4Map f δ l₀ l₁ (MvPolynomial.X 2) =
    Polynomial.C ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f) * Polynomial.X :=
  dm_X f δ l₀ l₁ 2
theorem dm_X3 (f : Polynomial k) (δ l₀ l₁ : k) : deg4Map f δ l₀ l₁ (MvPolynomial.X 3) =
    Polynomial.C (coordX f * (((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f) ^ 2 -
        coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) * Polynomial.X ^ 2 :=
  dm_X f δ l₀ l₁ 3
theorem dm_C (f : Polynomial k) (δ l₀ l₁ : k) (c : k) : deg4Map f δ l₀ l₁ (MvPolynomial.C c) =
    Polynomial.C (algebraMap k _ c) := by
  rw [deg4Map, MvPolynomial.aeval_C, Polynomial.algebraMap_apply]

theorem rel2_ker (f : Polynomial k) (δ l₀ l₁ g₀ g₁ g₂ g₃ : k)
    (hf : coordY f ^ 2 = (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) ^ 2 +
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 +
      (coordX f * (coordX f - algebraMap k _ δ)) * (algebraMap k _ (g₃ + δ) * coordX f ^ 3 +
        algebraMap k _ g₂ * coordX f ^ 2 + algebraMap k _ g₁ * coordX f + algebraMap k _ g₀)) :
    deg4Map f δ l₀ l₁ deg4Rel1 = 0 ∧
    deg4Map f δ l₀ l₁ (deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃) = 0 ∧
    deg4Map f δ l₀ l₁ (deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃) = 0 := by
  have hC := congrArg (Polynomial.C (R := HyperellipticCoordRing f)) hf
  simp only [map_add, map_mul, map_pow, map_sub] at hC
  simp only [deg4Rel1, deg4Rel2, deg4Rel3, map_sub, map_mul, map_add, map_pow,
    dm_X0, dm_X1, dm_X2, dm_X3, dm_C, map_ofNat]
  set cx := Polynomial.C (coordX f)
  set cy := Polynomial.C (coordY f)
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (cx ^ 2 * (cx - Polynomial.C (algebraMap k _ δ)) ^ 2 * X ^ 3) * hC
  · set cd := Polynomial.C (algebraMap k (HyperellipticCoordRing f) δ)
    set cL := Polynomial.C (algebraMap k (HyperellipticCoordRing f) l₀) +
      Polynomial.C (algebraMap k (HyperellipticCoordRing f) l₁) * cx
    linear_combination (-(cx * (cx - cd)) * (cx ^ 3 - cd * cx ^ 2 - cL - cy) *
      (cx ^ 3 - cd * cx ^ 2 + cL + cy) * X ^ 4) * hC

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem e34_X (i : Fin 3) : (embed3to4 (k := k)) (MvPolynomial.X i) =
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] i := by
  rw [embed3to4, MvPolynomial.aeval_X]

theorem e34_C (c : k) : (embed3to4 (k := k)) (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [embed3to4, MvPolynomial.aeval_C]; rfl

theorem aff_X (i : Fin 3) : (affineChartAt001 (k := k)) (MvPolynomial.X i) =
    ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) k)] i := by
  rw [affineChartAt001, MvPolynomial.aeval_X]

theorem aff_C (c : k) : (affineChartAt001 (k := k)) (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [affineChartAt001, MvPolynomial.aeval_C]; rfl

theorem elim_id (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * deg4Rel1 -
      MvPolynomial.X 0 * deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) := by
  have h0 : (embed3to4 (k := k)) (MvPolynomial.X 0) = MvPolynomial.X 0 := by rw [e34_X]; rfl
  have h1 : (embed3to4 (k := k)) (MvPolynomial.X 1) = MvPolynomial.X 1 := by rw [e34_X]; rfl
  have h2 : (embed3to4 (k := k)) (MvPolynomial.X 2) = MvPolynomial.X 2 := by rw [e34_X]; rfl
  simp only [deg4Quartic, deg4Rel1, deg4Rel2, map_sub, map_mul, map_add, map_pow, e34_C, h0, h1,
    h2]
  ring

theorem qAff_eq (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) =
      MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) -
      MvPolynomial.C (2 : k) * (MvPolynomial.C l₁ * MvPolynomial.X 1 +
        MvPolynomial.C l₀ * MvPolynomial.X 0) * MvPolynomial.X 0 ^ 2 -
      (MvPolynomial.X 1 ^ 4 + MvPolynomial.C g₃ * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 +
        MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 4) := by
  have h0 : (affineChartAt001 (k := k)) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [aff_X]; rfl
  have h1 : (affineChartAt001 (k := k)) (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    rw [aff_X]; rfl
  have h2 : (affineChartAt001 (k := k)) (MvPolynomial.X 2) = 1 := by rw [aff_X]; rfl
  simp only [deg4Quartic, map_sub, map_mul, map_add, map_pow, aff_C, h0, h1, h2]
  ring

end OMA.X301C

namespace OMA.X301C

open OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem mono1 (i : Fin 2) (a : ℕ) (c : k) :
    MvPolynomial.monomial (Finsupp.single i a) c = MvPolynomial.C c * MvPolynomial.X i ^ a :=
  (MvPolynomial.C_mul_X_pow_eq_monomial).symm

theorem mono2 (a b : ℕ) (c : k) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  have : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
      MvPolynomial.monomial (Finsupp.single 0 a) c * MvPolynomial.monomial (Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.monomial_mul, mul_one]
  rw [this, mono1, mono1, map_one, one_mul]

theorem qAff_mono (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) δ -
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (2 * l₁) -
      MvPolynomial.monomial (Finsupp.single 0 3) (2 * l₀) -
      MvPolynomial.monomial (Finsupp.single 1 4) 1 -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) g₃ -
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) g₂ -
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) g₁ -
      MvPolynomial.monomial (Finsupp.single 0 4) g₀ := by
  rw [qAff_eq]
  simp only [mono2, mono1, map_mul, map_one, map_ofNat]
  ring

theorem qAff_coeffs (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    (let qAff := affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃);
      MvPolynomial.coeff 0 qAff = 0 ∧
      MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
      MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
      MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
      MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -δ ∧
      MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
      MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * l₀) := by
  intro qAff
  simp only [qAff, qAff_mono, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
    Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply, Finsupp.add_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  norm_num

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem G_exists (f : Polynomial k) (hm : f.Monic) (h6 : f.natDegree = 6) (δ l₀ l₁ : k)
    (hdiv : X * (X - Polynomial.C δ) ∣
      f - (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 - X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2) :
    ∃ G : Polynomial k, G.natDegree < 4 ∧
      f = (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 + X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 +
        X * (X - Polynomial.C δ) * G := by
  obtain ⟨G, hG⟩ := hdiv
  refine ⟨G, ?_, by rw [← hG]; ring⟩
  have hD : (X * (X - Polynomial.C δ) : Polynomial k).Monic := monic_X.mul (monic_X_sub_C δ)
  have hDd : (X * (X - Polynomial.C δ) : Polynomial k).natDegree = 2 := by
    rw [monic_X.natDegree_mul (monic_X_sub_C δ), natDegree_X, natDegree_X_sub_C]
  have hM : (X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 : Polynomial k).Monic :=
    (monic_X.pow 2).mul (hD.pow 2)
  have hMd : (X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 : Polynomial k).natDegree = 6 := by
    rw [(monic_X.pow 2).natDegree_mul (hD.pow 2), natDegree_X_pow, (hD).natDegree_pow, hDd]
  have h1 : (f - X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2).degree < 6 := by
    have := degree_sub_lt (p := f) (q := X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2)
      (by rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hM.ne_zero, h6, hMd])
      hm.ne_zero (by rw [hm.leadingCoeff, hM.leadingCoeff])
    rwa [degree_eq_natDegree hm.ne_zero, h6] at this
  have h2 : ((Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 : Polynomial k).degree < 6 := by
    have : ((Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 : Polynomial k).natDegree ≤ 2 := by
      compute_degree
    exact lt_of_le_of_lt (degree_le_of_natDegree_le this) (by decide)
  have h3 : (X * (X - Polynomial.C δ) * G).degree < 6 := by
    rw [← hG]
    have : f - (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 - X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2
      = (f - X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2) - (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 := by
      ring
    rw [this]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1 h2)
  by_cases hG0 : G = 0
  · rw [hG0]; simp
  · rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hG0), hD.natDegree_mul' hG0, hDd] at h3
    have : 2 + G.natDegree < 6 := by exact_mod_cast h3
    omega

theorem hf_of_G (f : Polynomial k) (δ l₀ l₁ : k) (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hf : f = (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 + X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 +
        X * (X - Polynomial.C δ) * G) :
    coordY f ^ 2 = (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) ^ 2 +
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 +
      (coordX f * (coordX f - algebraMap k _ δ)) *
        (algebraMap k _ ((G.coeff 3 - δ) + δ) * coordX f ^ 3 +
        algebraMap k _ (G.coeff 2) * coordX f ^ 2 + algebraMap k _ (G.coeff 1) * coordX f +
        algebraMap k _ (G.coeff 0)) := by
  have hev := congrArg (fun p => Polynomial.aeval (coordX f) p) hf
  rw [coordY_sq, hev, sub_add_cancel]
  have hGs := Polynomial.aeval_eq_sum_range' (R := k) hG4 (coordX f)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Algebra.smul_def, mul_one] at hGs
  simp only [map_add, map_mul, map_pow, map_sub, aeval_C, aeval_X, hGs]
  ring

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem div_node (f : Polynomial k) (α β : k) (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2) :
    X * (X - Polynomial.C (1 : k)) ∣
      f - (Polynomial.C α + Polynomial.C (β - α) * X) ^ 2 -
        X ^ 2 * (X * (X - Polynomial.C (1 : k))) ^ 2 := by
  set F := f - (Polynomial.C α + Polynomial.C (β - α) * X) ^ 2 -
        X ^ 2 * (X * (X - Polynomial.C (1 : k))) ^ 2 with hF
  have e0 : F.eval 0 = 0 := by simp [hF, h0]
  have e1 : F.eval 1 = 0 := by simp [hF, h1]
  have hX : X ∣ F := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, e0]
  obtain ⟨F1, hF1⟩ := hX
  have e1' : F1.eval 1 = 0 := by
    have := e1; rw [hF1, eval_mul, eval_X, one_mul] at this; exact this
  have hX1 : X - Polynomial.C 1 ∣ F1 := dvd_iff_isRoot.mpr e1'
  obtain ⟨F2, hF2⟩ := hX1
  exact ⟨F2, by rw [hF1, hF2]; ring⟩

theorem div_cusp (f : Polynomial k) (α : k) (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0)
    (h2 : (2 : k) ≠ 0) :
    X * (X - Polynomial.C (0 : k)) ∣
      f - (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * X) ^ 2 -
        X ^ 2 * (X * (X - Polynomial.C (0 : k))) ^ 2 := by
  set c := f.coeff 1 / (2 * α) with hc
  set F := f - (Polynomial.C α + Polynomial.C c * X) ^ 2 -
        X ^ 2 * (X * (X - Polynomial.C (0 : k))) ^ 2 with hF
  have hF' : F = f - (Polynomial.C (α ^ 2) + Polynomial.C (2 * α * c) * X +
      Polynomial.C (c ^ 2) * X ^ 2) - X ^ 6 := by
    rw [hF]; simp only [map_zero, sub_zero, map_mul, map_pow, map_ofNat]; ring
  have e0 : F.eval 0 = 0 := by simp [hF, h0]
  have hX : X ∣ F := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, e0]
  obtain ⟨F1, hF1⟩ := hX
  have c1 : F.coeff 1 = 0 := by
    rw [hF']
    simp only [coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    norm_num
    rw [hc]; field_simp; ring
  have hX2 : X ∣ F1 := by
    rw [X_dvd_iff]
    have := c1; rw [hF1, coeff_X_mul] at this; exact this
  obtain ⟨F2, hF2⟩ := hX2
  exact ⟨F2, by rw [hF1, hF2]; simp only [map_zero, sub_zero]; ring⟩

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

variable {k : Type*} [Field k]

theorem c1_X (f : Polynomial k) (i : Fin 5) : case1Map f (MvPolynomial.X i) =
    ![Polynomial.X,
      Polynomial.C (coordX f) * Polynomial.X,
      Polynomial.C (coordX f ^ 2) * Polynomial.X,
      Polynomial.C (coordY f) * Polynomial.X ^ 2,
      Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2] i := by
  rw [case1Map, MvPolynomial.aeval_X]

theorem c1_C (f : Polynomial k) (c : k) : case1Map f (MvPolynomial.C c) =
    Polynomial.C (algebraMap k _ c) := by
  rw [case1Map, MvPolynomial.aeval_C, Polynomial.algebraMap_apply]

theorem case1_rels (f : Polynomial k) (hm : f.Monic) (h6 : f.natDegree = 6) :
    ∀ r ∈ ({MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4,
      MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4,
      MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f,
      MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f,
      MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f} : Set (MvPolynomial (Fin 5) k)),
      case1Map f r = 0 := by
  have x0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by rw [c1_X]; rfl
  have x1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by
    rw [c1_X]; rfl
  have x2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by
    rw [c1_X]; rfl
  have x3 : case1Map f (MvPolynomial.X 3) = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by
    rw [c1_X]; rfl
  have x4 : case1Map f (MvPolynomial.X 4) =
      Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by rw [c1_X]; rfl
  have hs := Polynomial.aeval_eq_sum_range' (p := f) (n := 7) (by omega) (coordX f)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Algebra.smul_def, mul_one] at hs
  rw [show f.coeff 6 = 1 by rw [← h6]; exact hm, map_one, one_mul] at hs
  have hY := coordY_sq f
  rw [hs] at hY
  have hC := congrArg (Polynomial.C (R := HyperellipticCoordRing f)) hY
  simp only [map_add, map_mul, map_pow] at hC
  have hF : case1Map f (case1Cubic f) = Polynomial.C (Polynomial.aeval (coordX f) f) *
      Polynomial.X ^ 3 := by
    rw [hs]
    simp only [case1Cubic, map_add, map_mul, map_pow, x0, x1, x2, c1_C, Polynomial.algebraMap_apply]
    ring
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_sub, map_mul, map_pow, x0, x1, x2]; ring
  · simp only [map_sub, map_mul, map_pow, x0, x1, x3, x4]; ring
  · simp only [map_sub, map_mul, map_pow, x1, x2, x3, x4]; ring
  · rw [map_sub, map_mul, map_pow, hF, x0, x3, ← coordY_sq]; simp only [map_pow, map_mul]; ring
  · rw [map_sub, map_mul, map_mul, hF, x1, x3, x4, ← coordY_sq]; simp only [map_pow, map_mul]; ring
  · rw [map_sub, map_mul, map_pow, hF, x2, x4, ← coordY_sq]; simp only [map_pow, map_mul]; ring

theorem case1_le_ker (f : Polynomial k) (hm : f.Monic) (h6 : f.natDegree = 6) :
    case1Ideal f ≤ RingHom.ker (case1Map f).toRingHom := by
  rw [case1Ideal, Ideal.span_le]
  intro r hr
  exact case1_rels f hm h6 r hr

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

-- HARD PARTS: kernel inclusion, range, dimensions, no cubic relations (proved in OMA.X328C).
theorem case1_hard {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : Polynomial k) (hm : f.Monic)
    (h6 : f.natDegree = 6) :
    RingHom.ker (case1Map f).toRingHom ≤ case1Ideal f ∧
      Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n)) := by
  refine ⟨OMA.X328C.case1_ker_le f (case1_le_ker f hm h6), ?_, fun n hn => OMA.X328C.case1_dim f n hn⟩
  ext F
  constructor
  · rintro ⟨s, rfl⟩
    exact OMA.X328C.case1_range_sub f h6 s
  · intro hF
    exact OMA.X328C.case1_range_sup f F hF

theorem deg4_le_ker {k : Type*} [Field k] (f : Polynomial k) (δ l₀ l₁ : k) (G : Polynomial k)
    (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 + X * (X - Polynomial.C δ) * G) :
    deg4Ideal δ l₀ l₁ (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - δ) ≤
      RingHom.ker (deg4Map f δ l₀ l₁).toRingHom := by
  have h := rel2_ker f δ l₀ l₁ (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - δ)
    (hf_of_G f δ l₀ l₁ G hG4 hfG)
  rw [deg4Ideal, Ideal.span_le]
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end OMA.X301C

namespace OMA.X301C

open Polynomial OMA.S_mo_206473

theorem node_hard {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : Polynomial k) (hm : f.Monic)
    (h6 : f.natDegree = 6) (α β : k) (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2)
    (hα : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) (hβ : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C α + Polynomial.C (β - α) * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C 1)) ^ 2 + X * (X - Polynomial.C 1) * G) :
    RingHom.ker (deg4Map f 1 α (β - α)).toRingHom ≤
        deg4Ideal 1 α (β - α) (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - 1) ∧
      Set.range (deg4Map f 1 α (β - α)) = gradedSectionCarrier f (H0_node f α β) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 1 α (β - α) (embed3to4 P) = 0 → P = 0) := by
  -- range and dimensions: proved (X328) via lower bound V_n >= 4n-1 and upper bound
  obtain ⟨hV, hR, hD⟩ := OMA.X328C.node_mid f h2 h6 α β h0 h1 hα hβ G hG4 hfG
  refine ⟨OMA.X328C.ker_from_mid f 1 α (β - α) _ _ _ _ (H0_node f α β)
    (deg4_le_ker f 1 α (β - α) G hG4 hfG) hV (fun n => inf_le_left) hD, hR, hD, ?_⟩
  exact OMA.X328C.nocubic_from_mid f 1 α (β - α) _ _ _ _ (H0_node f α β)
    (deg4_le_ker f 1 α (β - α) G hG4 hfG) hV (fun n => inf_le_left) hD

theorem cusp_hard {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : Polynomial k) (hm : f.Monic)
    (h6 : f.natDegree = 6) (α : k) (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0)
    (G : Polynomial k) (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C 0)) ^ 2 + X * (X - Polynomial.C 0) * G) :
    RingHom.ker (deg4Map f 0 α (f.coeff 1 / (2 * α))).toRingHom ≤
        deg4Ideal 0 α (f.coeff 1 / (2 * α)) (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - 0) ∧
      Set.range (deg4Map f 0 α (f.coeff 1 / (2 * α))) = gradedSectionCarrier f (H0_cusp f α) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 0 α (f.coeff 1 / (2 * α)) (embed3to4 P) = 0 → P = 0) := by
  obtain ⟨hV, hR, hD⟩ := OMA.X328C.cusp_mid f h2 h6 α h0 hα _ G hG4 hfG
  refine ⟨OMA.X328C.ker_from_mid f 0 α _ _ _ _ _ (H0_cusp f α)
    (deg4_le_ker f 0 α _ G hG4 hfG) hV (fun n => inf_le_left) hD, hR, hD, ?_⟩
  exact OMA.X328C.nocubic_from_mid f 0 α _ _ _ _ _ (H0_cusp f α)
    (deg4_le_ker f 0 α _ G hG4 hfG) hV (fun n => inf_le_left) hD


theorem quartic_zero {k : Type*} [Field k] (f : Polynomial k) (δ l₀ l₁ : k) (G : Polynomial k)
    (hG4 : G.natDegree < 4)
    (hfG : f = (Polynomial.C l₀ + Polynomial.C l₁ * X) ^ 2 +
      X ^ 2 * (X * (X - Polynomial.C δ)) ^ 2 + X * (X - Polynomial.C δ) * G) :
    deg4Map f δ l₀ l₁ (embed3to4
      (deg4Quartic δ l₀ l₁ (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - δ))) = 0 := by
  have h := rel2_ker f δ l₀ l₁ (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - δ)
    (hf_of_G f δ l₀ l₁ G hG4 hfG)
  rw [← neg_neg (embed3to4 _), ← elim_id, map_neg, map_sub, map_mul, map_mul, h.1, h.2.1]
  simp

theorem solve206473 :
    ∀ (k : Type*) [Field k], (2 : k) ≠ 0 →
    ∀ (f : Polynomial k), f.Monic → f.natDegree = 6 →
    (RingHom.ker (case1Map f).toRingHom = case1Ideal f ∧
      Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n)) ∧
      case1Map f (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) = 0) ∧
    (∀ α β : k,
      f.eval 0 = α ^ 2 → f.eval 1 = β ^ 2 →
      (α = 0 → ¬ (Polynomial.X ^ 2 ∣ f)) →
      (β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) →
      ∃ g₀ g₁ g₂ g₃ : k,
        let l₀ : k := α
        let l₁ : k := β - α
        let Q := deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
        RingHom.ker (deg4Map f 1 l₀ l₁).toRingHom = deg4Ideal 1 l₀ l₁ g₀ g₁ g₂ g₃ ∧
        Set.range (deg4Map f 1 l₀ l₁) = gradedSectionCarrier f (H0_node f α β) ∧
        (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
        (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 1 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
        ((MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
            MvPolynomial.X 0 * deg4Rel2 1 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
        deg4Map f 1 l₀ l₁ (embed3to4 Q) = 0 ∧
        (let qAff := affineChartAt001 Q;
          MvPolynomial.coeff 0 qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -1 ∧
          MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1)) ∧
    (∀ α : k,
      f.eval 0 = α ^ 2 → α ≠ 0 →
      ∃ g₀ g₁ g₂ g₃ : k,
        let l₀ : k := α
        let l₁ : k := f.coeff 1 / (2 * α)
        let Q := deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
        RingHom.ker (deg4Map f 0 l₀ l₁).toRingHom = deg4Ideal 0 l₀ l₁ g₀ g₁ g₂ g₃ ∧
        Set.range (deg4Map f 0 l₀ l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
        (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
        (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
          deg4Map f 0 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
        (MvPolynomial.X 1 * deg4Rel1 -
            MvPolynomial.X 0 * deg4Rel2 0 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
        deg4Map f 0 l₀ l₁ (embed3to4 Q) = 0 ∧
        (let qAff := affineChartAt001 Q;
          MvPolynomial.coeff 0 qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = 0 ∧
          MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
          MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * α)) := by
  intro k _ h2 f hm h6
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H1, H2, H3⟩ := case1_hard h2 f hm h6
    exact ⟨le_antisymm H1 (case1_le_ker f hm h6), H2, H3, case1_rels f hm h6 _ (by simp)⟩
  · intro α β h0 h1 hα hβ
    obtain ⟨G, hG4, hfG⟩ := G_exists f hm h6 1 α (β - α) (div_node f α β h0 h1)
    obtain ⟨H1, H2, H3, H4⟩ := node_hard h2 f hm h6 α β h0 h1 hα hβ G hG4 hfG
    refine ⟨G.coeff 0, G.coeff 1, G.coeff 2, G.coeff 3 - 1, ?_⟩
    dsimp only
    have hel := elim_id (1 : k) α (β - α) (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - 1)
    rw [map_one, one_mul] at hel
    obtain ⟨c0, c1, c2, c3, c4, c5, _⟩ :=
      qAff_coeffs (1 : k) α (β - α) (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - 1)
    exact ⟨le_antisymm H1 (deg4_le_ker f 1 α (β - α) G hG4 hfG), H2, H3, H4, hel,
      quartic_zero f 1 α (β - α) G hG4 hfG, c0, c1, c2, c3, c4, c5⟩
  · intro α h0 hα
    obtain ⟨G, hG4, hfG⟩ := G_exists f hm h6 0 α (f.coeff 1 / (2 * α)) (div_cusp f α h0 hα h2)
    obtain ⟨H1, H2, H3, H4⟩ := cusp_hard h2 f hm h6 α h0 hα G hG4 hfG
    refine ⟨G.coeff 0, G.coeff 1, G.coeff 2, G.coeff 3 - 0, ?_⟩
    dsimp only
    have hel := elim_id (0 : k) α (f.coeff 1 / (2 * α)) (G.coeff 0) (G.coeff 1) (G.coeff 2)
      (G.coeff 3 - 0)
    rw [map_zero, zero_mul, sub_zero] at hel
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := qAff_coeffs (0 : k) α (f.coeff 1 / (2 * α))
      (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3 - 0)
    rw [neg_zero] at c4
    exact ⟨le_antisymm H1 (deg4_le_ker f 0 α _ G hG4 hfG), H2, H3, H4, hel,
      quartic_zero f 0 α _ G hG4 hfG, c0, c1, c2, c3, c4, c5, c6⟩

end OMA.X301C

theorem OMA.solution : type_of% @OMA.S_mo_206473.main := OMA.X301C.solve206473
