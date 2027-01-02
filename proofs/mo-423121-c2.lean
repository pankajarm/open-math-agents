import OMAStatements.S_mo_423121_c2
import Mathlib

namespace P423121c2
open MvPowerSeries Finsupp

variable {k : Type} [Field k] {n : ℕ}

/-- Every power series is a constant plus a combination of the variables. -/
lemma decomp (f : MvPowerSeries (Fin n) k) :
    ∃ g : Fin n → MvPowerSeries (Fin n) k, f = C (constantCoeff f) + ∑ i, X i * g i := by
  classical
  have hs : ∀ d : Fin n →₀ ℕ, d ≠ 0 → ∃ i, d i ≠ 0 := fun d hd => by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext h)
  let s : (Fin n →₀ ℕ) → Option (Fin n) := fun d => if h : d ≠ 0 then some (hs d h).choose else none
  have s1 : ∀ d (h : d ≠ 0), s d = some (hs d h).choose := fun d h => dif_pos h
  let g : Fin n → MvPowerSeries (Fin n) k := fun i e =>
    if s (single i 1 + e) = some i then coeff (single i 1 + e) f else 0
  have hg : ∀ i e, coeff e (g i) = if s (single i 1 + e) = some i then coeff (single i 1 + e) f else 0 :=
    fun _ _ => rfl
  refine ⟨g, ?_⟩
  ext d
  rw [map_add, map_sum]
  have hterm : ∀ i, coeff d (X i * g i) = if s d = some i then coeff d f else 0 := by
    intro i
    rw [X_def, coeff_monomial_mul]
    by_cases hi : single i 1 ≤ d
    · rw [if_pos hi, one_mul, hg, add_tsub_cancel_of_le hi]
    · rw [if_neg hi, if_neg]
      intro h
      by_cases hd : d ≠ 0
      · rw [s1 d hd] at h
        have h2 := (hs d hd).choose_spec
        rw [Option.some.inj h] at h2
        exact hi (by simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.mpr h2)
      · simp only [s, dif_neg hd] at h
        exact absurd h (by simp)
  simp_rw [hterm]
  by_cases hd : d = 0
  · subst hd
    have : s 0 = none := dif_neg (by simp)
    simp [this]
  · rw [s1 d hd]
    simp [coeff_C, hd]

/-- A derivation that kills every variable is zero. -/
lemma der_zero (D : Derivation k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k))
    (h : ∀ i, D (X i) = 0) : D = 0 := by
  classical
  have key : ∀ (N : ℕ) (f : MvPowerSeries (Fin n) k) (d : Fin n →₀ ℕ), d.degree < N →
      coeff d (D f) = 0 := by
    intro N
    induction N with
    | zero => intro f d hd; omega
    | succ N ih =>
      intro f d hd
      obtain ⟨g, hg⟩ := decomp f
      have hC : D (C (constantCoeff f)) = 0 := D.map_algebraMap (constantCoeff f)
      rw [hg, map_add, hC, zero_add, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Derivation.leibniz, h i, smul_zero, add_zero, smul_eq_mul, X_def, coeff_monomial_mul]
      split_ifs with hi
      · rw [one_mul]
        refine ih _ _ ?_
        have h1 : d.degree = (single i 1 + (d - single i 1)).degree := by
          rw [add_tsub_cancel_of_le hi]
        rw [map_add, Finsupp.degree_single] at h1
        omega
      · rfl
  ext f d
  simpa using key (d.degree + 1) f d (Nat.lt_succ_self _)

/-- The values on the variables, as a linear map. -/
noncomputable def ev : Derivation k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k)
    →ₗ[MvPowerSeries (Fin n) k] (Fin n → MvPowerSeries (Fin n) k) where
  toFun D i := D (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pderiv_X' (i j : Fin n) :
    pderiv k i (X j : MvPowerSeries (Fin n) k) = if i = j then 1 else 0 := by
  classical
  split_ifs with h
  · subst h; exact pderiv_X_self
  · ext d
    rw [coeff_pderiv, coeff_X, if_neg, zero_mul, map_zero]
    intro h2
    have := DFunLike.congr_fun h2 i
    simp [Ne.symm h] at this

lemma ev_bij : Function.Bijective (ev (k := k) (n := n)) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro D hD
    exact der_zero D fun i => congrFun hD i
  · intro v
    refine ⟨∑ i, v i • pderiv k i, ?_⟩
    funext j
    change Derivation.coeFnAddMonoidHom (∑ i, v i • pderiv k i) (X j) = v j
    rw [map_sum, Finset.sum_apply]
    have : ∀ i, Derivation.coeFnAddMonoidHom (v i • pderiv k i) (X j : MvPowerSeries (Fin n) k) =
        v i * (if i = j then 1 else 0) := fun i => by
      rw [← pderiv_X' (k := k) i j]; rfl
    simp [this]

lemma not_ft (hn : 1 ≤ n) : ¬ Algebra.FiniteType k (MvPowerSeries (Fin n) k) := by
  intro h
  have : IsJacobsonRing (MvPowerSeries (Fin n) k) :=
    isJacobsonRing_of_finiteType (A := k)
  let i : Fin n := ⟨0, hn⟩
  have h1 : (⊥ : Ideal (MvPowerSeries (Fin n) k)).jacobson = ⊥ :=
    IsJacobsonRing.out inferInstance (Ideal.IsPrime.isRadical Ideal.isPrime_bot)
  have h2 : (X i : MvPowerSeries (Fin n) k) ∈ (⊥ : Ideal (MvPowerSeries (Fin n) k)).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_constantCoeff]
    simp
  rw [h1, Ideal.mem_bot] at h2
  have := congrArg (coeff (single i 1)) h2
  simp [coeff_X] at this

end P423121c2

theorem OMA.solution : type_of% @OMA.S_mo_423121_c2.main := by
  intro k _ n hn
  let e := LinearEquiv.ofBijective _ (P423121c2.ev_bij (k := k) (n := n))
  let b := Module.Basis.ofEquivFun e
  refine ⟨P423121c2.not_ft hn, ⟨b, fun i j => ?_⟩, Module.Finite.of_basis b, Module.Projective.of_basis b⟩
  have h : e (b i) = Pi.single i 1 := by
    simp [b]
  have h2 := congrFun h j
  change (b i) (MvPowerSeries.X j) = _ at h2
  rw [h2, Pi.single_apply]
  simp [eq_comm]
