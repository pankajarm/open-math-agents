import OMAStatements.S_wp_property_b_c2
import Mathlib

namespace V1PropB

open OMA.S_wp_property_b_c2 Classical

theorem card_disj (N : ℕ) (T : Finset (Fin N)) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun Y => Disjoint T Y)).card =
      2 ^ (N - T.card) := by
  have : (Finset.univ : Finset (Finset (Fin N))).filter (fun Y => Disjoint T Y) = Tᶜ.powerset := by
    ext Y; simp [Finset.subset_compl_iff_disjoint_left]
  rw [this, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

theorem card_sup (N : ℕ) (T : Finset (Fin N)) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun Y => T ⊆ Y)).card =
      2 ^ (N - T.card) := by
  have : (Finset.univ : Finset (Finset (Fin N))).filter (fun Y => T ⊆ Y) =
      (Tᶜ.powerset).image compl := by
    ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · intro h; exact ⟨Yᶜ, Finset.compl_subset_compl.mpr h, compl_compl Y⟩
    · rintro ⟨W, hW, rfl⟩; exact Finset.subset_compl_comm.mp hW
  rw [this, Finset.card_image_of_injective _ compl_injective, Finset.card_powerset,
    Finset.card_compl, Fintype.card_fin]

theorem erdos (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (C : Finset (Set (Fin N)))
    (hC : ∀ S ∈ C, S.ncard = n) (hk : C.card < 2 ^ (n - 1)) : HasPropertyB C := by
  by_cases hNn : N < n
  · have hCe : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      have h1 := hC S hS
      have h2 : S.ncard ≤ N := by
        have := Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega
    exact ⟨Set.univ, ∅, disjoint_bot_right, Set.union_empty _, by simp [hCe]⟩
  push Not at hNn
  let bad : Finset (Finset (Fin N)) := C.biUnion (fun S =>
    (Finset.univ.filter (fun Y => Disjoint S.toFinset Y)) ∪
      (Finset.univ.filter (fun Y => S.toFinset ⊆ Y)))
  have hbad : bad.card < (Finset.univ : Finset (Finset (Fin N))).card := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    calc bad.card ≤ ∑ S ∈ C, ((Finset.univ.filter (fun Y => Disjoint S.toFinset Y)) ∪
          (Finset.univ.filter (fun Y => S.toFinset ⊆ Y))).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ C, 2 * 2 ^ (N - n) := by
          apply Finset.sum_le_sum; intro S hS
          have hT : S.toFinset.card = n := by rw [← Set.ncard_eq_toFinset_card']; exact hC S hS
          refine (Finset.card_union_le _ _).trans ?_
          rw [card_disj, card_sup, hT]; omega
      _ = C.card * (2 * 2 ^ (N - n)) := by rw [Finset.sum_const, smul_eq_mul]
      _ < 2 ^ (n - 1) * (2 * 2 ^ (N - n)) :=
          Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ = 2 ^ N := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
  obtain ⟨Y, -, hY⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨(Y : Set (Fin N)), (Y : Set (Fin N))ᶜ, disjoint_compl_right, Set.union_compl_self _,
    fun S hS => ?_⟩
  simp only [bad, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_exists, not_and, not_or] at hY
  obtain ⟨h1, h2⟩ := hY S hS
  constructor
  · rw [Finset.not_disjoint_iff] at h1
    obtain ⟨x, hx1, hx2⟩ := h1
    exact ⟨x, Set.mem_toFinset.mp hx1, hx2⟩
  · rw [Finset.not_subset] at h2
    obtain ⟨x, hx1, hx2⟩ := h2
    exact ⟨x, Set.mem_toFinset.mp hx1, hx2⟩

theorem complete_family (n : ℕ) : (2 * n - 1).choose n ∈ noPropertyBSizes n := by
  refine ⟨2 * n - 1, (Finset.univ.powersetCard n).image (fun T : Finset (Fin (2 * n - 1)) =>
    (T : Set (Fin (2 * n - 1)))), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Finset.coe_injective, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp hT).2
  · rintro ⟨Y, Z, hd, hu, hall⟩
    have hsum : Y.toFinset.card + Z.toFinset.card = 2 * n - 1 := by
      rw [← Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hd), ← Set.toFinset_union]
      simp [hu]
    have key : ∀ W V : Set (Fin (2 * n - 1)), n ≤ W.toFinset.card →
        (∀ S ∈ (Finset.univ.powersetCard n).image (fun T : Finset (Fin (2 * n - 1)) =>
          (T : Set (Fin (2 * n - 1)))), (S ∩ V).Nonempty) → Disjoint W V → False := by
      intro W V hW hV hWV
      obtain ⟨T, hTW, hTc⟩ := Finset.exists_subset_card_eq hW
      obtain ⟨x, hxT, hxV⟩ := hV (T : Set _) (Finset.mem_image.mpr ⟨T, by
        simp [Finset.mem_powersetCard, hTc], rfl⟩)
      exact Set.disjoint_left.mp hWV (Set.mem_toFinset.mp (hTW hxT)) hxV
    by_cases hY : n ≤ Y.toFinset.card
    · exact key Y Z hY (fun S hS => (hall S hS).2) hd
    · have hZ : n ≤ Z.toFinset.card := by omega
      exact key Z Y hZ (fun S hS => (hall S hS).1) hd.symm

end V1PropB

open V1PropB OMA.S_wp_property_b_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_property_b_c2.main := by
  intro n hn
  refine ⟨?_, Nat.sInf_le (complete_family n)⟩
  apply le_csInf ⟨_, complete_family n⟩
  rintro k ⟨N, C, hk, hC, hB⟩
  by_contra hlt
  push Not at hlt
  exact hB (erdos n hn N C hC (hk ▸ hlt))
