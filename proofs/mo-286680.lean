import OMAStatements.S_mo_286680
import Mathlib
-- Credit: @pankajarm
-- The construction of the quintic X^5 - 4X + 2 with Galois group S5 is adapted from
-- Mathlib's Archive/Wiedijk100Theorems/AbelRuffini.lean (Thomas Browning).

open Function Polynomial Polynomial.Gal Ideal

namespace OMA.X286680AR

instance splitsQC {p : ℚ[X]} : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := splits_ℚ_ℂ

/-- The quintic `X^5 - 4X + 2`. -/
noncomputable def Φ (R : Type) [CommRing R] (a b : ℕ) : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R : Type} [CommRing R] (a b : ℕ)

@[simp]
theorem map_Phi {S : Type} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by
  simp [Φ]

@[simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

@[simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi42 : Irreducible (Φ ℚ 4 2) := by
  rw [← map_Phi 4 2 (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · rw [span_singleton_prime (by norm_num), Int.prime_iff_natAbs_prime]
      norm_num
    · rw [leadingCoeff_Phi, mem_span_singleton]
      norm_num
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp [Φ, coeff_X_pow, coeff_X]
    · simp only [degree_Phi]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      norm_num
  all_goals exact Monic.isPrimitive (monic_Phi 4 2)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem gal_Phi (hab : b < a) (h_irred : Irreducible (Φ ℚ a b)) :
    Bijective (galActionHom (Φ ℚ a b) ℂ) := by
  apply galActionHom_bijective_of_prime_degree' h_irred
  · simp only [natDegree_Phi]; norm_num
  · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
  · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact real_roots_Phi_ge a b hab

theorem gal_not_solvable : ¬ Group.IsSolvable (Φ ℚ 4 2).Gal := by
  intro h
  have h_irred := irreducible_Phi42
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective (gal_Phi 4 2 (by norm_num) h_irred).2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi 4 2 h_irred.separable]

end OMA.X286680AR

open OMA.X286680AR in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286680.main) := by
  intro h
  haveI : IsGalois ℚ (Φ ℚ 4 2).SplittingField :=
    @IsGalois.of_separable_splitting_field _ _ _ _ _ _ (Polynomial.IsSplittingField.splittingField _)
      irreducible_Phi42.separable
  obtain ⟨B, _, _, φ, m, hm, hgal, hsolv⟩ := h (Φ ℚ 4 2).SplittingField
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  let ψ : (Φ ℚ 4 2).SplittingField →ₐ[ℚ] B ⧸ m := (Ideal.Quotient.mkₐ ℚ m).comp φ
  letI : Algebra (Φ ℚ 4 2).SplittingField (B ⧸ m) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ (Φ ℚ 4 2).SplittingField (B ⧸ m) :=
    IsScalarTower.of_algebraMap_eq (fun x => (ψ.commutes x).symm)
  haveI : Normal ℚ (B ⧸ m) := hgal.to_normal
  have hs := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := (Φ ℚ 4 2).SplittingField)
    (B ⧸ m)
  haveI := hsolv
  exact gal_not_solvable (Group.isSolvable_of_surjective hs)
