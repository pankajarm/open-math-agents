import OMAStatements.S_mo_53075
import Mathlib

theorem OMA.solution53075aux (K : Type) [Field K] [CharZero K]
    (hK : ∀ x : K, ∃ q : ℚ, algebraMap ℚ K q = x) : IsCyclotomicExtension {2} ℚ K := by
  rw [IsCyclotomicExtension.iff_singleton]
  refine ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := hK x
  exact Subalgebra.algebraMap_mem _ q

theorem OMA.solution53075aux2 : ∀ x : ZMod 3, x ≠ 0 → ¬ x = 1 → -1 = x ^ ((3 ^ 1 - 1) / 2) := by
  decide

theorem OMA.solution53075aux3 {R : Type} [AddCommMonoid R] (g : ZMod 3 → R) :
    (∑ x : ZMod 3, g x) = g 0 + g 1 + g 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

theorem OMA.solution53075aux4 : ¬ ((2 : ZMod 3) = 0) := by decide

theorem OMA.solution53075aux5 : ZMod.val (1 : ZMod 3) = 1 := rfl

theorem OMA.solution53075aux6 : ZMod.val (2 : ZMod 3) = 2 := rfl

open NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro h
  have hcyc2 :=
    OMA.solution53075aux ℚ (fun x => ⟨x, by simp⟩)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcyc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  let ζ : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  let reduce : 𝓞 ℚ →+* ZMod 3 :=
    (Int.castRingHom (ZMod 3)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hred : Function.Surjective reduce := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨Rat.ringOfIntegersEquiv.symm n, ?_⟩
    simp [reduce]
  let P : Ideal (𝓞 ℚ) := RingHom.ker reduce
  have hP : P.IsPrime := RingHom.ker_isPrime reduce
  have h3P : ((3 : ℕ) : 𝓞 ℚ) ∈ P := by
    show reduce ((3 : ℕ) : 𝓞 ℚ) = 0
    rw [map_natCast]; exact ZMod.natCast_self 3
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (R := 𝓞 ℚ) (S := 𝓞 (CyclotomicField 3 ℚ)) P (by
      intro x hx
      have : x = 0 := by
        rw [RingHom.mem_ker] at hx
        exact (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ))) (by simpa using hx)
      rw [this]; exact P.zero_mem)
  let χ : ZMod 3 → 𝓞 ℚ := fun x => if x = 1 then 1 else -1
  have hord : orderOf ((3 : ℕ) : ZMod 2) = 1 := by
    rw [orderOf_eq_one_iff]; decide
  have hχ : ∀ x ≠ (0 : ZMod 3), χ x ^ 2 = 1 ∧
      reduce (χ x) = x ^ ((3 ^ orderOf ((3 : ℕ) : ZMod 2) - 1) / 2) := by
    rw [hord]
    intro x hx
    by_cases h1 : x = 1
    · subst h1
      have e : χ 1 = 1 := if_pos rfl
      rw [e, map_one]; simp
    · have e : χ x = -1 := if_neg h1
      rw [e, map_neg, map_one]
      refine ⟨by simp, ?_⟩
      exact OMA.solution53075aux2 x hx h1
  have := h 2 3 (by norm_num) (by norm_num) (by norm_num) ℚ (CyclotomicField 3 ℚ) ζ hζ P hP h3P Q hQ hQP
    (ZMod 3) reduce hred rfl χ hχ 0
  simp only [hord, Finset.sum_range_one, Finset.prod_range_one, OMA.S_mo_53075.digit,
    Algebra.trace_self_apply] at this
  norm_num at this
  have hz := hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
  rw [OMA.solution53075aux3] at this
  simp [Finset.sum_range_succ] at hz this
  rw [if_neg OMA.solution53075aux4, OMA.solution53075aux5, OMA.solution53075aux6, pow_one] at this
  have h3Q : ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    rw [← hQP, Ideal.mem_comap, map_natCast] at h3P
    exact h3P
  have e : (1 : 𝓞 (CyclotomicField 3 ℚ)) =
      ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) + (hζ.toInteger + hζ.toInteger ^ 2 - 1) := by
    linear_combination -hz
  have h1 : (1 : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    rw [e]; exact Q.add_mem h3Q this
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
