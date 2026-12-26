import OMAStatements.S_mo_503270
import Mathlib

open OMA.S_mo_503270

theorem OMA.solution : type_of% @OMA.S_mo_503270.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G L K V _ _ _ _ _ loc logarithm H _ hloc hlog P hP
    have hex : ∃ n : ℕ, 0 < n ∧ n • loc P ∈ H := by
      have aux : ∀ x y : ℕ, x < y → (QuotientAddGroup.mk (x • loc P) : L ⧸ H) = QuotientAddGroup.mk (y • loc P) →
          ∃ n : ℕ, 0 < n ∧ n • loc P ∈ H := by
        intro x y hxy he
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hxy
        refine ⟨n+1, Nat.succ_pos _, ?_⟩
        have := QuotientAddGroup.eq.1 he
        have e : -(x • loc P) + (x + n + 1) • loc P = (n+1) • loc P := by
          rw [add_assoc, add_nsmul]; abel
        rwa [e] at this
      obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (QuotientAddGroup.mk (n • loc P) : L ⧸ H))
      rcases lt_or_gt_of_ne hne with h | h
      · exact aux x y h hxy
      · exact aux y x h hxy.symm
    obtain ⟨n, hn, hnH⟩ := hex
    rw [linearIndependent_unique_iff]
    intro h0
    have h1 : logarithm (n • loc P) = logarithm 0 := by
      rw [map_nsmul]
      have : logarithm (loc P) = 0 := h0
      rw [this, smul_zero, map_zero]
    have h2 := hlog hnH H.zero_mem h1
    apply hP n hn
    apply hloc
    rw [map_nsmul, map_zero]
    exact h2
  · intro r K V _ _ _ _ A d v f hA hd hf
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hAc : ∀ i, ∑ j, (A i j : K) * c j = 0 := by
      intro i
      have h := congrArg (f i) hc
      rw [map_sum, map_zero] at h
      simp_rw [map_smul, hf, smul_eq_mul] at h
      have : d i * ∑ j, (A i j : K) * c j = 0 := by
        rw [Finset.mul_sum, ← h]
        exact Finset.sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.1 this).resolve_left (hd i)
    have hdet : (A.map (Int.cast : ℤ → K)).det ≠ 0 := by
      intro h0
      have h := (Int.castRingHom K).map_det A
      apply hA
      have : (Int.castRingHom K) A.det = 0 := h.trans h0
      simpa using this
    have hmul : (A.map (Int.cast : ℤ → K)).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      exact hAc i
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) i
  · intro X B q T hT hq
    refine ⟨?_, ?_⟩
    · have : q ⁻¹' T = ⋃ b ∈ T, q ⁻¹' {b} := by
        ext x; simp
      rw [this]
      exact hT.biUnion hq
    · intro J C _ _ _ ι j π G hπ hG hj x hx hxc
      have hcl : IsClosed (π ⁻¹' (ι '' T)) := (hT.image ι).isClosed.preimage hπ
      have := closure_minimal hG hcl hxc
      rw [Set.mem_preimage, hj] at this
      obtain ⟨b, hb, hbe⟩ := this
      exact hx (ι.injective hbe ▸ hb)
  · intro m hm
    have hmK : ∀ K : Type, ∀ [Field K] [CharZero K], (m : K) ≠ 0 := fun K _ _ =>
      Nat.cast_ne_zero.2 hm.ne'
    refine ⟨?_, ?_⟩
    · have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (radicand m : ℚ)) := by
        rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
        intro b hb
        have hsq : IsSquare ((radicand m : ℕ) : ℚ) := ⟨b, by rw [← hb]; ring⟩
        rw [Rat.isSquare_natCast_iff] at hsq
        obtain ⟨r, hr⟩ := hsq
        unfold radicand at hr
        have hn : 2 ≤ m * (m ^ 2 + 1) := by nlinarith
        set n := m * (m ^ 2 + 1)
        have : n < r := by nlinarith
        nlinarith
      exact hirr
    · intro K _ _ y hy
      have hm0 : (m : K) ≠ 0 := hmK K
      have hA : y ^ 2 = (m : K) ^ 6 + 2 * (m : K) ^ 4 + (m : K) ^ 2 + 1 := by
        unfold radicand at hy
        push_cast at hy
        linear_combination hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        have h1 : ((m ^ 6 + 2 * m ^ 4 + m ^ 2 + 1 : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.2 (by positivity)
        push_cast at h1
        apply h1
        linear_combination -hA
      have hy2 : y ≠ -y := by
        intro h
        apply hy0
        have : (2 : K) * y = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      refine ⟨hA, ?_, ?_⟩
      · rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
        refine ⟨?_, Or.inr ?_⟩
        · simp only [rankOneCurve]
          linear_combination hA
        · simpa [rankOneCurve] using hy2
      · have hns : (rankZeroCurve K).Nonsingular (1 / (m : K) ^ 2) (y / (m : K) ^ 3) := by
          rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
          refine ⟨?_, Or.inr ?_⟩
          · simp only [rankZeroCurve]
            rw [div_pow, hA]
            field_simp
            ring
          · have : y / (m : K) ^ 3 ≠ 0 := div_ne_zero hy0 (pow_ne_zero _ hm0)
            simp only [rankZeroCurve]
            intro h
            apply this
            linear_combination h / 2
        refine ⟨hns, ?_⟩
        intro P
        have hx : (1 / (m : K) ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero _ hm0)
        have hPn : P ∉ rationalImages K := by
          intro hP
          rcases hP with h | h | h
          · exact absurd h (by simp [P])
          · simp only [plusPoint, P] at h
            injection h with h1
            exact hx h1
          · simp only [minusPoint, P] at h
            injection h with h1
            exact hx h1
        refine ⟨hPn, ?_⟩
        intro J _ _ _ π G z hπ hG hz hzc
        have hfin : (rationalImages K).Finite :=
          ((Set.finite_singleton _).insert _).insert _
        have hcl : IsClosed (π ⁻¹' rationalImages K) := hfin.isClosed.preimage hπ
        have := closure_minimal hG hcl hzc
        rw [Set.mem_preimage, hz] at this
        exact hPn this
