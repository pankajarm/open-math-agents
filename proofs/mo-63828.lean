import OMAStatements.S_mo_63828
import Mathlib

namespace OMA.W208

open Polynomial

theorem nt (r q d : ℕ) (h2 : 2 ≤ q) (hr : r ∣ q - 2) (hd : 1 ≤ d) (h1 : r ∣ q ^ d - 1) :
    r ≤ 2 ^ d - 1 := by
  have e1 : 2 ≡ q [MOD r] := (Nat.modEq_iff_dvd' h2).mpr hr
  have e2 : 2 ^ d ≡ q ^ d [MOD r] := e1.pow d
  have hq1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  have e3 : 1 ≡ q ^ d [MOD r] := (Nat.modEq_iff_dvd' hq1).mpr h1
  have e4 : 1 ≡ 2 ^ d [MOD r] := e3.trans e2.symm
  have h22 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have : r ∣ 2 ^ d - 1 := (Nat.modEq_iff_dvd' h22).mp e4
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  exact Nat.le_of_dvd hpos this

theorem exists_r (F : Type) [Field F] [Fintype F] (m : ℕ)
    (hq : 2 ^ (m + 2) + 4 < Fintype.card F) :
    ∃ r : ℕ, r ∣ Fintype.card F - 2 ∧ (r : F) ≠ 0 ∧ 2 ^ m < r := by
  have hm : 2 ^ m * 4 = 2 ^ (m + 2) := by ring
  by_cases h2 : (2 : F) = 0
  · have hc : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hc2 : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hc
    obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
    rw [hc2] at hn
    have hn2 : 2 ≤ (n : ℕ) := by
      by_contra hlt
      have : (n : ℕ) = 1 := by have := n.pos; omega
      rw [this] at hn
      have : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by omega⟩
    have hq2 : Fintype.card F = 2 * 2 ^ k := by rw [hn, hk, pow_succ]; ring
    refine ⟨2 ^ k - 1, ?_, ?_, ?_⟩
    · rw [hq2]
      exact ⟨2, by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega⟩
    · have hk1 : 1 ≤ k := by omega
      have : ((2 ^ k - 1 : ℕ) : F) = (2 : F) ^ k - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; simp
      rw [this, h2, zero_pow (by omega)]
      simp
    · have : 2 ^ k * 2 = 2 ^ (k + 1) := by ring
      rw [hq2] at hq
      omega
  · refine ⟨Fintype.card F - 2, dvd_rfl, ?_, ?_⟩
    · have hle : 2 ≤ Fintype.card F := by omega
      rw [Nat.cast_sub hle, FiniteField.cast_card_eq_zero]
      simpa using h2
    · omega

theorem exists_zeta (F : Type) [Field F] [Fintype F] (m : ℕ)
    (hq : 2 ^ (m + 2) + 4 < Fintype.card F) :
    ∃ ζ : AlgebraicClosure F, ζ ^ (Fintype.card F - 1) = ζ ∧
      ∀ g : F[X], g ≠ 0 → g.natDegree ≤ m → aeval ζ g ≠ 0 := by
  obtain ⟨r, hr, hr0, hrm⟩ := exists_r F m hq
  set K := AlgebraicClosure F
  have hrK : (r : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]
    exact (_root_.map_ne_zero _).mpr hr0
  have : NeZero (r : K) := ⟨hrK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K r
  have hr0' : r ≠ 0 := by rintro rfl; simp at hrK
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr0'
  have hq2 : 2 ≤ Fintype.card F := le_trans (by omega : 2 ≤ 4) (le_trans (Nat.le_add_left 4 _) hq.le)
  refine ⟨ζ, ?_, ?_⟩
  · have : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one_iff_dvd _ |>.mpr hr, one_mul]
  · intro g hg hgm hzero
    have hx : IsIntegral F ζ := IsAlgebraic.isIntegral (show IsAlgebraic F ζ from ⟨g, hg, hzero⟩)
    have hdeg := minpoly.degree_le_of_ne_zero F ζ hg hzero
    have hdm : (minpoly F ζ).natDegree ≤ m := by
      have := Polynomial.natDegree_le_natDegree hdeg
      omega
    have hd1 := minpoly.natDegree_pos hx
    set d := (minpoly F ζ).natDegree
    have : FiniteDimensional F (IntermediateField.adjoin F {ζ}) := IntermediateField.adjoin.finiteDimensional hx
    have : Finite (IntermediateField.adjoin F {ζ}) := Module.finite_of_finite F
    let : Fintype (IntermediateField.adjoin F {ζ}) := Fintype.ofFinite _
    have hcard : Fintype.card (IntermediateField.adjoin F {ζ}) = Fintype.card F ^ d := by
      rw [Module.card_eq_pow_finrank (K := F), IntermediateField.adjoin.finrank hx]
    let x : (IntermediateField.adjoin F {ζ}) := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
    have hx1 : x ^ Fintype.card (IntermediateField.adjoin F {ζ}) = x := FiniteField.pow_card x
    have hz : ζ ^ (Fintype.card F ^ d) = ζ := by
      rw [← hcard]
      have := congrArg (fun y : (IntermediateField.adjoin F {ζ}) => (y : K)) hx1
      simpa [x] using this
    have hpos : 1 ≤ Fintype.card F ^ d := Nat.one_le_pow _ _ (by omega)
    have hz1 : ζ ^ (Fintype.card F ^ d - 1) = 1 := by
      have e : Fintype.card F ^ d = (Fintype.card F ^ d - 1) + 1 := by omega
      rw [e, pow_succ] at hz
      exact (mul_eq_right₀ hζ0).mp hz
    have hdv : r ∣ Fintype.card F ^ d - 1 := hζ.dvd_of_pow_eq_one _ hz1
    have := nt r (Fintype.card F) d hq2 hr hd1 hdv
    have h3 : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hdm
    omega

theorem in_range (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] (y : K)
    (hy : y ^ (Fintype.card F - 1) = 1) : ∃ c : F, algebraMap F K c = y := by
  classical
  by_contra hne
  push Not at hne
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  set p : K[X] := X ^ (Fintype.card F - 1) - C 1 with hp
  have hp0 : p ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero
  have hpd : p.natDegree = Fintype.card F - 1 := by
    rw [hp]; exact Polynomial.natDegree_X_pow_sub_C
  let Z : Finset K := insert y ((Finset.univ.filter fun c : F => c ≠ 0).image (algebraMap F K))
  have hZ : Z.val ⊆ p.roots := by
    intro z hz
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, hp]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hz' : z ∈ Z := hz
    rcases Finset.mem_insert.mp hz' with rfl | hz2
    · rw [hy]; simp
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz2
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c (Finset.mem_filter.mp hc).2]
      simp
  have hcardZ : Z.card = Fintype.card F := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (algebraMap F K).injective,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · omega
    · intro h
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h
      exact hne c hc
  have := Polynomial.card_le_degree_of_subset_roots hZ
  omega

theorem eval_d (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (ζ : K)
    (A : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then ζ else 0) (OMA.S_mo_63828.d A) =
      aeval ζ A.charpoly := by
  unfold OMA.S_mo_63828.d
  rw [AlgHom.map_det, Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.scalar_apply]

end OMA.W208

theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  intro t
  refine ⟨2 ^ (2 * t + 2) + 4, ?_⟩
  intro F _ _ hq A B hinj hmem
  obtain ⟨ζ, hζ, hdeg⟩ := OMA.W208.exists_zeta F (2 * t) hq
  let φ := MvPolynomial.aeval (R := F)
    (fun ij : Fin (2 * t) × Fin (2 * t) => if ij.1 = ij.2 then ζ else 0)
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hI : OMA.S_mo_63828.I F (2 * t) ≤ RingHom.ker φ := by
    unfold OMA.S_mo_63828.I
    rw [Ideal.span_le]
    rintro _ ⟨ij, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, φ, MvPolynomial.aeval_X]
    split_ifs
    · rw [hζ, sub_self]
    · rw [zero_pow (by omega), sub_self]
  have h0 := hI hmem
  rw [RingHom.mem_ker, map_mul, map_prod, map_prod] at h0
  simp only [map_sub, map_pow, map_one, φ, OMA.W208.eval_d] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact hdeg _ (A i).charpoly_monic.ne_zero (by simp) hi
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    rw [sub_eq_zero] at hi
    obtain ⟨c, hc⟩ := OMA.W208.in_range F (AlgebraicClosure F) _ hi
    have ht : 1 ≤ t := by have := i.isLt; omega
    have hdegB : (B i).charpoly.degree = ((2 * t : ℕ) : WithBot ℕ) := by
      rw [Matrix.charpoly_degree_eq_dim]; simp
    have hlt : (Polynomial.C c).degree < (B i).charpoly.degree := by
      rw [hdegB]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      exact_mod_cast (show 0 < 2 * t by omega)
    have hmon := (B i).charpoly_monic.sub_of_left hlt
    apply hdeg ((B i).charpoly - Polynomial.C c) hmon.ne_zero
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_C, Matrix.charpoly_natDegree_eq_dim]; simp; omega
    · rw [map_sub, Polynomial.aeval_C, hc, sub_self]
