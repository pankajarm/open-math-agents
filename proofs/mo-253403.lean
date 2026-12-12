import OMAStatements.S_mo_253403
import Mathlib

-- Credit: @pankajarm

open Polynomial

theorem lemA (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (H : Type) [Group H] [Finite H] [MulSemiringAction H U] [FaithfulSMul H U]
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card H = p) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite H
  set L := FixedPoints.subfield H U
  have hfin : Module.finrank L U = p := by
    rw [FixedPoints.finrank_eq_card, Fintype.card_eq_nat_card, hcard]
  have : IsGalois L U := ⟨⟩
  have : IsCyclic H := isCyclic_of_prime_card hcard
  have : IsCyclic (U ≃ₐ[L] U) :=
    isCyclic_of_surjective (FixedPoints.toAlgAutMulEquiv H U).toMonoidHom
      (FixedPoints.toAlgAutMulEquiv H U).surjective
  have hNZ : NeZero (p : U) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot U p
  have hint : IsIntegral L ζ := IsIntegral.of_finite L ζ
  have h1 : (minpoly L ζ).natDegree ∣ p := hfin ▸ minpoly.degree_dvd hint
  have h2 : (minpoly L ζ).natDegree ≤ p - 1 := by
    have hd : minpoly L ζ ∣ cyclotomic p L := by
      apply minpoly.dvd
      have := hζ.isRoot_cyclotomic hp.pos
      rw [IsRoot, ← map_cyclotomic p (algebraMap L U), eval_map] at this
      rw [aeval_def]; exact this
    have := natDegree_le_of_dvd hd (cyclotomic_ne_zero p L)
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at this
    exact this
  have h3 : (minpoly L ζ).natDegree = 1 := by
    rcases (Nat.dvd_prime hp).mp h1 with h | h
    · exact h
    · have := hp.two_le; omega
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp h3
  have hzp : IsPrimitiveRoot z p :=
    (IsPrimitiveRoot.map_iff_of_injective (algebraMap L U).injective).mp (hz ▸ hζ)
  have hK : (primitiveRoots (Module.finrank L U) L).Nonempty :=
    ⟨z, by rw [hfin, mem_primitiveRoots hp.pos]; exact hzp⟩
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic L U hK
  have hirr := irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα
  rw [hfin] at hirr
  have hnp : ∀ b : L, b ^ p ≠ a := fun b =>
    pow_ne_of_irreducible_X_pow_sub_C hirr dvd_rfl hp.ne_one b
  have hirr2 := X_pow_sub_C_irreducible_of_prime_pow hp hp2 2 hnp
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L U a)
    (pow_pos hp.pos 2)
  have hm : minpoly L β = X ^ (p ^ 2) - C a := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hirr2
    · simp [hβ]
    · exact monic_X_pow_sub_C a (pow_pos hp.pos 2).ne'
  have hle := minpoly.natDegree_le (A := L) β
  rw [hm, natDegree_X_pow_sub_C, hfin] at hle
  have := hp.two_le
  nlinarith

theorem lemB (U : Type) [Field U] [CharZero U] [IsAlgClosed U]
    (G : Type) [Group G] [MulSemiringAction G U] [FaithfulSMul G U]
    (j : U) (hj : j ^ 2 = -1) (h : G) (hh : h * h = 1) (hne : h ≠ 1) (hfix : h • j = j) :
    False := by
  have : ∃ γ : U, h • γ ≠ γ := by
    by_contra hc
    push_neg at hc
    exact hne (FaithfulSMul.eq_of_smul_eq_smul (fun a => by rw [hc a, one_smul]))
  obtain ⟨γ, hγ⟩ := this
  have hhh : ∀ x : U, h • h • x = x := fun x => by rw [← mul_smul, hh, one_smul]
  set α := γ - h • γ with hαdef
  have hα0 : α ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hα : h • α = -α := by
    rw [hαdef, smul_sub, hhh]; ring
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α (by norm_num : 0 < 2)
  have hsq : (h • β) ^ 2 = (j * β) ^ 2 := by
    rw [← smul_pow', hβ, hα, mul_pow, hj, ← hβ]; ring
  have hβ0 : β ≠ 0 := by rintro rfl; apply hα0; rw [← hβ]; ring
  have hk : ∀ c : U, c * c = -1 → h • c = c → h • β = c * β → False := by
    intro c hc hcf h1
    have e : β = -β := by
      calc β = h • h • β := (hhh β).symm
        _ = c * (c * β) := by rw [h1, smul_mul', hcf, h1]
        _ = -β := by rw [← mul_assoc, hc]; ring
    have : (2 : U) * β = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h2 | h2
    · norm_num at h2
    · exact hβ0 h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · exact hk j (by rw [← sq, hj]) hfix h1
  · exact hk (-j) (by rw [neg_mul_neg, ← sq, hj]) (by rw [smul_neg, hfix]) (by rw [h1]; ring)

theorem cardLeTwo : ∀ (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G U] [FaithfulSMul G U],
    Nat.card G ≤ 2 := by
  intro U _ _ _ G _ _ _ _
  classical
  letI := Fintype.ofFinite G
  have hsub : ∀ K : Subgroup G, FaithfulSMul K U := fun K =>
    ⟨fun {x y} hxy => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (fun a => hxy a))⟩
  by_contra hc
  push_neg at hc
  by_cases hodd : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card G
  · obtain ⟨p, hp, hp2, hdvd⟩ := hodd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (by simpa only [Nat.card_eq_fintype_card] using hdvd)
    have := hsub (Subgroup.zpowers g)
    exact lemA U (Subgroup.zpowers g) p hp hp2 (by rw [Nat.card_zpowers, hg])
  · push_neg at hodd
    obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : U) (by norm_num : 0 < 2)
    have horb : MulAction.orbit G j ⊆ ({j, -j} : Set U) := by
      rintro _ ⟨g, rfl⟩
      have : (g • j) ^ 2 = j ^ 2 := by rw [← smul_pow', hj, smul_neg, smul_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
      · simp [h]
      · simp [h]
    have hcardo : Nat.card (MulAction.orbit G j) ≤ 2 := by
      rw [Nat.card_coe_set_eq]
      calc (MulAction.orbit G j).ncard ≤ ({j, -j} : Set U).ncard :=
            Set.ncard_le_ncard horb (Set.toFinite _)
        _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    have hos : Nat.card (MulAction.orbit G j) * Nat.card (MulAction.stabilizer G j) = Nat.card G := by
      rw [← Nat.card_prod]; exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G j)
    set S := MulAction.stabilizer G j
    have hS : 2 ≤ Nat.card S := by
      by_contra h
      push_neg at h
      have : Nat.card (MulAction.orbit G j) * Nat.card S ≤ 2 * 1 :=
        Nat.mul_le_mul hcardo (by omega)
      omega
    have hSd : Nat.card S ∣ Nat.card G := ⟨Nat.card (MulAction.orbit G j), by rw [← hos]; ring⟩
    have hm := Nat.minFac_prime (show Nat.card S ≠ 1 by omega)
    have hm2 : (Nat.card S).minFac = 2 := by
      by_contra h
      exact hodd _ hm h ((Nat.minFac_dvd _).trans hSd)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card (G := S) 2
      (by rw [Fintype.card_eq_nat_card, ← hm2]; exact Nat.minFac_dvd _)
    have hs' : orderOf (s : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hs
    apply lemB U G j hj (s : G)
    · rw [← sq, ← hs', pow_orderOf_eq_one]
    · intro h1; rw [h1, orderOf_one] at hs'; omega
    · exact s.2

theorem OMA.solution : type_of% @OMA.S_mo_253403.main := cardLeTwo
