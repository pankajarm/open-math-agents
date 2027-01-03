import OMAStatements.S_mo_317189_c2
import Mathlib

/-!
# Proof of `mo-317189-c2`

Credit: @pankajarm; question asked on MathOverflow by Hailong Dao (MathOverflow 317189; with
comment by Seva); parent statement `statements/mo-317189.lean` by @caa1982; first refutation
`proofs/mo-317189.lean` by @caa1982 (PR #27444); shorter refutation on main by @nerotulip90.

* Conjunct (1): `{0, 1, 3, 4}` refutes the `d = 1` Question 2 claim (reusing @caa1982 / @nerotulip90).
* Conjunct (2): For every `d ≥ 1`, the spanning set
  `A_d = {t • e_0 | t ∈ {0, 1, 3, 4}} ∪ {e_i | i ≠ 0} ⊆ ℤ^d`
  has `|A_d| ≤ d + 3`, `|2 A_d| ≥ 9 + 4(d - 1) + C(d, 2)`, and
  `|3 A_d| ≤ 13 + 9(d - 1) + 4 C(d, 2) + C(d + 1, 3)`, yielding a defect of `-3` for Question 1
  and `-1` for Question 2 in every dimension `d ≥ 1`.
* Conjunct (3): For any `B_3` set `A` of size `k ≥ d`, `|2 A| = C(k + 1, 2)` and
  `|3 A| = C(k + 2, 3)` via bijection with `A.sym 2` and `A.sym 3`; both inequalities then reduce
  to `(k - d)(k - d - 1)(k - d - 2) ≥ 0` and `(k - d + 1)(k - d)(k - d - 1) ≥ 0`.
* Conjunct (4): An arithmetic progression `A` of length `m ≥ 1` and step `r ≠ 0` has `|A| = m`,
  `|2 A| = 2 m - 1`, and `|3 A| = 3 m - 2`, giving exact equality in both `d = 1` inequalities.
-/

namespace OMA.P317189C2

open Pointwise Finset OMA.S_mo_317189_c2

private lemma choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma choose_three_mul_six (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 := choose_two_mul_two k
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel] at h2 ih ⊢
        have hsubA : r + 1 + 1 - 2 = r := by omega
        have hsubB : r + 1 + 1 + 1 - 2 = r + 1 := by omega
        rw [hsubA] at ih
        rw [hsubB]
        have h3 : 6 * (r + 1 + 1).choose 2 = 3 * ((r + 1 + 1) * (r + 1)) := by omega
        nlinarith

private lemma card_finset_sym {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    (s.sym k).card = (s.card + k - 1).choose k := by
  have heq : s.sym k = Finset.univ.image (fun t : Sym s k => t.map Subtype.val) := by
    ext x
    simp only [Finset.mem_sym_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨x.val.attach.map fun a => ⟨a.1, hx a.1 a.2⟩, by simp⟩, ?_⟩
      apply Subtype.ext
      change (x.val.attach.map fun a => (⟨a.1, hx a.1 a.2⟩ : s)).map Subtype.val = x.val
      rw [Multiset.map_map]
      simp
    · rintro ⟨t, rfl⟩ a ha
      obtain ⟨b, _, rfl⟩ := Sym.mem_map.mp ha
      exact b.2
  have hinj : Function.Injective (fun t : Sym s k => t.map Subtype.val) := by
    intro t1 t2 h
    apply Subtype.ext
    exact Multiset.map_injective Subtype.val_injective (congrArg Subtype.val h)
  rw [heq, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.multichoose_eq]

private lemma part1 :
    ¬ ∀ A : Finset ℤ, (∃ a ∈ A, a ≠ 0) → 2 * (A + A).card ≤ (A + A + A).card + A.card :=
  fun h => absurd (h {0, 1, 3, 4} (by decide)) (by decide)

private lemma part2 (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : Finset (Fin d → ℤ),
      Submodule.span ℝ ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (A : Set (Fin d → ℤ))) = ⊤ ∧
      (A + A + A).card + (d + 2).choose 2 * A.card <
        (d + 2) * (A + A).card + (d + 2).choose 3 ∧
      (A + A + A).card + (d + 1).choose 2 * A.card <
        (d + 1) * (A + A).card + (d + 1).choose 3 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let S0 : Finset ℤ := {0, 1, 3, 4}
  let J : Finset (Fin d) := Finset.univ.erase i0
  have hJ_card : J.card = d - 1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  let A0 : Finset (Fin d → ℤ) := S0.image (fun t => Pi.single i0 t)
  let A1 : Finset (Fin d → ℤ) := J.image (fun j => Pi.single j (1 : ℤ))
  let A : Finset (Fin d → ℤ) := A0 ∪ A1
  have hA_card : A.card ≤ d + 3 := by
    calc A.card ≤ A0.card + A1.card := card_union_le _ _
      _ ≤ S0.card + J.card := Nat.add_le_add card_image_le card_image_le
      _ = 4 + (d - 1) := by rw [hJ_card]; rfl
      _ = d + 3 := by omega
  let B0 : Finset (Fin d → ℤ) := (Finset.Icc (0 : ℤ) 8).image (fun t => Pi.single i0 t)
  let B1 : Finset (Fin d → ℤ) :=
    (S0 ×ˢ J).image (fun p => Pi.single i0 p.1 + Pi.single p.2 (1 : ℤ))
  let B2 : Finset (Fin d → ℤ) :=
    (J.sym 2).image (fun s => (s.val.map fun j => (Pi.single j (1 : ℤ) : Fin d → ℤ)).sum)
  have hB0_sub : B0 ⊆ A + A := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hdecomp : ∃ a ∈ S0, ∃ b ∈ S0, a + b = t := by
      rw [mem_Icc] at ht
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, 0, by decide, by norm_num⟩
      · exact ⟨0, by decide, 1, by decide, by norm_num⟩
      · exact ⟨1, by decide, 1, by decide, by norm_num⟩
      · exact ⟨0, by decide, 3, by decide, by norm_num⟩
      · exact ⟨1, by decide, 3, by decide, by norm_num⟩
      · exact ⟨1, by decide, 4, by decide, by norm_num⟩
      · exact ⟨3, by decide, 3, by decide, by norm_num⟩
      · exact ⟨3, by decide, 4, by decide, by norm_num⟩
      · exact ⟨4, by decide, 4, by decide, by norm_num⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hdecomp
    rw [mem_add]
    refine ⟨Pi.single i0 a, mem_union_left _ (mem_image_of_mem _ ha),
      Pi.single i0 b, mem_union_left _ (mem_image_of_mem _ hb), ?_⟩
    rw [← Pi.single_add, hab]
  have hB1_sub : B1 ⊆ A + A := by
    intro x hx
    obtain ⟨⟨t, j⟩, hp, rfl⟩ := mem_image.mp hx
    rw [mem_product] at hp
    exact add_mem_add (mem_union_left _ (mem_image_of_mem _ hp.1))
      (mem_union_right _ (mem_image_of_mem _ hp.2))
  have hB2_sub : B2 ⊆ A + A := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    rcases s with ⟨m, hm⟩
    obtain ⟨j1, j2, hmj⟩ := Multiset.card_eq_two.mp hm
    have hmem : ∀ j ∈ m, j ∈ J := fun j hj => (Finset.mem_sym_iff.mp hs) j hj
    have hj1 : j1 ∈ J := hmem j1 (by rw [hmj]; simp)
    have hj2 : j2 ∈ J := hmem j2 (by rw [hmj]; simp)
    subst hmj
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    exact add_mem_add (mem_union_right _ (mem_image_of_mem _ hj1))
      (mem_union_right _ (mem_image_of_mem _ hj2))
  have hB0_card : B0.card = 9 := by
    rw [card_image_of_injective _ (Pi.single_injective i0)]
    decide
  have hB1_card : B1.card = 4 * (d - 1) := by
    rw [card_image_of_injOn]
    · rw [card_product, hJ_card]; rfl
    · rintro ⟨t1, j1⟩ h1 ⟨t2, j2⟩ h2 heq
      rw [mem_coe, mem_product] at h1 h2
      have hj1 : j1 ≠ i0 := (mem_erase.mp h1.2).1
      have hj2 : j2 ≠ i0 := (mem_erase.mp h2.2).1
      have ht : t1 = t2 := by
        have h0 := congrFun heq i0
        simp [Pi.single_eq_of_ne hj1.symm, Pi.single_eq_of_ne hj2.symm] at h0
        exact h0
      have hj : j1 = j2 := by
        by_contra hne
        have h1' := congrFun heq j1
        simp [Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hne] at h1'
      exact Prod.ext ht hj
  have hB2_card : B2.card = d.choose 2 := by
    rw [card_image_of_injOn]
    · rw [card_finset_sym, hJ_card]
      have : d - 1 + 2 - 1 = d := by omega
      rw [this]
    · intro s1 _ s2 _ heq
      ext j
      have hcnt : ∀ (s : Sym (Fin d) 2) (x : Fin d),
          ((s.val.map fun k => (Pi.single k (1 : ℤ) : Fin d → ℤ)).sum) x =
            (Multiset.count x s.val : ℤ) := by
        intro s x
        rcases s with ⟨m, hm⟩
        obtain ⟨j1, j2, rfl⟩ := Multiset.card_eq_two.mp hm
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, Pi.add_apply, Pi.single_apply,
          Multiset.count_cons, Multiset.count_singleton]
        by_cases h1 : x = j1 <;> by_cases h2 : x = j2 <;> simp [h1, h2, add_comm]
      have hx := congrFun heq j
      dsimp only at hx
      rw [hcnt s1 j, hcnt s2 j] at hx
      exact_mod_cast hx
  have hsum_tail : ∀ v : Fin d → ℤ,
      (v ∈ B0 → ∑ j ∈ J, v j = 0) ∧
      (v ∈ B1 → ∑ j ∈ J, v j = 1) ∧
      (v ∈ B2 → ∑ j ∈ J, v j = 2) := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · intro hv
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      refine sum_eq_zero fun j hj => ?_
      exact Pi.single_eq_of_ne (mem_erase.mp hj).1 _
    · intro hv
      obtain ⟨⟨t, j0⟩, hp, rfl⟩ := mem_image.mp hv
      rw [mem_product] at hp
      simp only [Pi.add_apply, sum_add_distrib]
      have h1 : ∑ j ∈ J, (Pi.single i0 t : Fin d → ℤ) j = 0 :=
        sum_eq_zero fun j hj => Pi.single_eq_of_ne (mem_erase.mp hj).1 _
      have h2 : ∑ j ∈ J, (Pi.single j0 (1 : ℤ) : Fin d → ℤ) j = 1 := by
        rw [sum_eq_single j0]
        · simp
        · intro j _ hne; exact Pi.single_eq_of_ne hne _
        · intro hnot; exact absurd hp.2 hnot
      linarith
    · intro hv
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
      rcases s with ⟨m, hm⟩
      obtain ⟨j1, j2, rfl⟩ := Multiset.card_eq_two.mp hm
      have hmem : ∀ j ∈ ({j1, j2} : Multiset (Fin d)), j ∈ J :=
        fun j hj => (Finset.mem_sym_iff.mp hs) j hj
      have hj1 : j1 ∈ J := hmem j1 (by simp)
      have hj2 : j2 ∈ J := hmem j2 (by simp)
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, Pi.add_apply, sum_add_distrib]
      have h1 : ∑ j ∈ J, (Pi.single j1 (1 : ℤ) : Fin d → ℤ) j = 1 := by
        rw [sum_eq_single j1]
        · simp
        · intro j _ hne; exact Pi.single_eq_of_ne hne _
        · intro hnot; exact absurd hj1 hnot
      have h2 : ∑ j ∈ J, (Pi.single j2 (1 : ℤ) : Fin d → ℤ) j = 1 := by
        rw [sum_eq_single j2]
        · simp
        · intro j _ hne; exact Pi.single_eq_of_ne hne _
        · intro hnot; exact absurd hj2 hnot
      linarith
  have hdisj01 : Disjoint B0 B1 := by
    rw [disjoint_left]
    intro v h0 h1
    have := (hsum_tail v).1 h0
    have := (hsum_tail v).2.1 h1
    linarith
  have hdisj01_2 : Disjoint (B0 ∪ B1) B2 := by
    rw [disjoint_left]
    intro v h01 h2
    have h2' := (hsum_tail v).2.2 h2
    rcases mem_union.mp h01 with h0 | h1
    · linarith [(hsum_tail v).1 h0]
    · linarith [(hsum_tail v).2.1 h1]
  have h2A_card : 9 + 4 * (d - 1) + d.choose 2 ≤ (A + A).card := by
    have hsub : B0 ∪ B1 ∪ B2 ⊆ A + A := union_subset (union_subset hB0_sub hB1_sub) hB2_sub
    calc 9 + 4 * (d - 1) + d.choose 2
        = B0.card + B1.card + B2.card := by rw [hB0_card, hB1_card, hB2_card]
      _ = (B0 ∪ B1).card + B2.card := by rw [card_union_of_disjoint hdisj01]
      _ = (B0 ∪ B1 ∪ B2).card := (card_union_of_disjoint hdisj01_2).symm
      _ ≤ (A + A).card := card_le_card hsub
  let C0 : Finset (Fin d → ℤ) := (Finset.Icc (0 : ℤ) 12).image (fun t => Pi.single i0 t)
  let C1 : Finset (Fin d → ℤ) :=
    ((Finset.Icc (0 : ℤ) 8) ×ˢ J).image (fun p => Pi.single i0 p.1 + Pi.single p.2 (1 : ℤ))
  let C2 : Finset (Fin d → ℤ) :=
    (S0 ×ˢ J.sym 2).image (fun p =>
      Pi.single i0 p.1 + (p.2.val.map fun j => (Pi.single j (1 : ℤ) : Fin d → ℤ)).sum)
  let C3 : Finset (Fin d → ℤ) :=
    (J.sym 3).image (fun s => (s.val.map fun j => (Pi.single j (1 : ℤ) : Fin d → ℤ)).sum)
  have hS0_le : ∀ a ∈ S0, 0 ≤ a ∧ a ≤ 4 := by
    intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by simpa [S0] using ha
    rcases this with rfl | rfl | rfl | rfl <;> omega
  have hsym2 : ∀ j1 ∈ J, ∀ j2 ∈ J,
      (Sym.cons j1 (Sym.cons j2 Sym.nil) : Sym (Fin d) 2) ∈ J.sym 2 := by
    intro j1 hj1 j2 hj2
    rw [Finset.mem_sym_iff]
    intro j hj
    simp only [Sym.mem_cons] at hj
    rcases hj with rfl | rfl | h
    · exact hj1
    · exact hj2
    · exact absurd h (by simp)
  have hsym3 : ∀ j1 ∈ J, ∀ j2 ∈ J, ∀ j3 ∈ J,
      (Sym.cons j1 (Sym.cons j2 (Sym.cons j3 Sym.nil)) : Sym (Fin d) 3) ∈ J.sym 3 := by
    intro j1 hj1 j2 hj2 j3 hj3
    rw [Finset.mem_sym_iff]
    intro j hj
    simp only [Sym.mem_cons] at hj
    rcases hj with rfl | rfl | rfl | h
    · exact hj1
    · exact hj2
    · exact hj3
    · exact absurd h (by simp)
  have h3A_sub : A + A + A ⊆ C0 ∪ C1 ∪ C2 ∪ C3 := by
    intro z hz
    obtain ⟨xy, hxy, c, hc, rfl⟩ := mem_add.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hxy
    rcases mem_union.mp ha with ha0 | ha1 <;>
    rcases mem_union.mp hb with hb0 | hb1 <;>
    rcases mem_union.mp hc with hc0 | hc1
    · obtain ⟨ta, hta, rfl⟩ := mem_image.mp ha0
      obtain ⟨tb, htb, rfl⟩ := mem_image.mp hb0
      obtain ⟨tc, htc, rfl⟩ := mem_image.mp hc0
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      refine mem_image.mpr ⟨ta + tb + tc, ?_, ?_⟩
      · have h1 := hS0_le ta hta; have h2 := hS0_le tb htb; have h3 := hS0_le tc htc
        rw [mem_Icc]; omega
      · rw [Pi.single_add, Pi.single_add]
    · obtain ⟨ta, hta, rfl⟩ := mem_image.mp ha0
      obtain ⟨tb, htb, rfl⟩ := mem_image.mp hb0
      obtain ⟨jc, hjc, rfl⟩ := mem_image.mp hc1
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      refine mem_image.mpr ⟨(ta + tb, jc), mem_product.mpr ⟨?_, hjc⟩, ?_⟩
      · have h1 := hS0_le ta hta; have h2 := hS0_le tb htb
        rw [mem_Icc]; omega
      · dsimp only; rw [Pi.single_add]
    · obtain ⟨ta, hta, rfl⟩ := mem_image.mp ha0
      obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hb1
      obtain ⟨tc, htc, rfl⟩ := mem_image.mp hc0
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      refine mem_image.mpr ⟨(ta + tc, jb), mem_product.mpr ⟨?_, hjb⟩, ?_⟩
      · have h1 := hS0_le ta hta; have h3 := hS0_le tc htc
        rw [mem_Icc]; omega
      · dsimp only; rw [Pi.single_add]; abel
    · obtain ⟨ta, hta, rfl⟩ := mem_image.mp ha0
      obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hb1
      obtain ⟨jc, hjc, rfl⟩ := mem_image.mp hc1
      refine mem_union_left _ (mem_union_right _ ?_)
      let s : Sym (Fin d) 2 := Sym.cons jb (Sym.cons jc Sym.nil)
      refine mem_image.mpr ⟨(ta, s), mem_product.mpr ⟨hta, hsym2 jb hjb jc hjc⟩, ?_⟩
      simp only [s, Sym.val_eq_coe, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons,
        Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero, add_assoc]
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1
      obtain ⟨tb, htb, rfl⟩ := mem_image.mp hb0
      obtain ⟨tc, htc, rfl⟩ := mem_image.mp hc0
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      refine mem_image.mpr ⟨(tb + tc, ja), mem_product.mpr ⟨?_, hja⟩, ?_⟩
      · have h2 := hS0_le tb htb; have h3 := hS0_le tc htc
        rw [mem_Icc]; omega
      · dsimp only; rw [Pi.single_add]; abel
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1
      obtain ⟨tb, htb, rfl⟩ := mem_image.mp hb0
      obtain ⟨jc, hjc, rfl⟩ := mem_image.mp hc1
      refine mem_union_left _ (mem_union_right _ ?_)
      let s : Sym (Fin d) 2 := Sym.cons ja (Sym.cons jc Sym.nil)
      refine mem_image.mpr ⟨(tb, s), mem_product.mpr ⟨htb, hsym2 ja hja jc hjc⟩, ?_⟩
      simp only [s, Sym.val_eq_coe, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons,
        Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      abel
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1
      obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hb1
      obtain ⟨tc, htc, rfl⟩ := mem_image.mp hc0
      refine mem_union_left _ (mem_union_right _ ?_)
      let s : Sym (Fin d) 2 := Sym.cons ja (Sym.cons jb Sym.nil)
      refine mem_image.mpr ⟨(tc, s), mem_product.mpr ⟨htc, hsym2 ja hja jb hjb⟩, ?_⟩
      simp only [s, Sym.val_eq_coe, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons,
        Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      abel
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1
      obtain ⟨jb, hjb, rfl⟩ := mem_image.mp hb1
      obtain ⟨jc, hjc, rfl⟩ := mem_image.mp hc1
      refine mem_union_right _ ?_
      let s : Sym (Fin d) 3 := Sym.cons ja (Sym.cons jb (Sym.cons jc Sym.nil))
      refine mem_image.mpr ⟨s, hsym3 ja hja jb hjb jc hjc, ?_⟩
      simp only [s, Sym.val_eq_coe, Sym.coe_cons, Sym.coe_nil, Multiset.map_cons,
        Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero, add_assoc]
  have hC0_card : C0.card ≤ 13 := by
    refine card_image_le.trans ?_; decide
  have hC1_card : C1.card ≤ 9 * (d - 1) := by
    refine card_image_le.trans ?_
    rw [card_product, hJ_card]
    have : (Finset.Icc (0 : ℤ) 8).card = 9 := by decide
    rw [this]
  have hC2_card : C2.card ≤ 4 * d.choose 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_finset_sym, hJ_card]
    have : d - 1 + 2 - 1 = d := by omega
    rw [this]; rfl
  have hC3_card : C3.card ≤ (d + 1).choose 3 := by
    refine card_image_le.trans ?_
    rw [card_finset_sym, hJ_card]
    have : d - 1 + 3 - 1 = d + 1 := by omega
    rw [this]
  have h3A_card : (A + A + A).card ≤ 13 + 9 * (d - 1) + 4 * d.choose 2 + (d + 1).choose 3 := by
    calc (A + A + A).card
        ≤ (C0 ∪ C1 ∪ C2 ∪ C3).card := card_le_card h3A_sub
      _ ≤ (C0 ∪ C1 ∪ C2).card + C3.card := card_union_le _ _
      _ ≤ (C0 ∪ C1).card + C2.card + C3.card := by linarith [card_union_le (C0 ∪ C1) C2]
      _ ≤ C0.card + C1.card + C2.card + C3.card := by linarith [card_union_le C0 C1]
      _ ≤ 13 + 9 * (d - 1) + 4 * d.choose 2 + (d + 1).choose 3 := by omega
  have hcd2 := choose_two_mul_two d
  have hcd12 := choose_two_mul_two (d + 1)
  have hcd22 := choose_two_mul_two (d + 2)
  have hcd13 := choose_three_mul_six (d + 1)
  have hcd23 := choose_three_mul_six (d + 2)
  have hsub1 : (d + 1) - 1 = d := by omega
  have hsub2 : (d + 2) - 1 = d + 1 := by omega
  have hsub3 : (d + 1) - 2 = d - 1 := by omega
  have hsub4 : (d + 2) - 2 = d := by omega
  rw [hsub1] at hcd12 hcd13
  rw [hsub2] at hcd22 hcd23
  rw [hsub3] at hcd13
  rw [hsub4] at hcd23
  have hdm1 : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro v _
    have hbasis : ∀ j : Fin d, (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈
        Submodule.span ℝ ((fun (w : Fin d → ℤ) (i : Fin d) => (w i : ℝ)) '' (A : Set (Fin d → ℤ))) := by
      intro j
      refine Submodule.subset_span ?_
      refine ⟨Pi.single j (1 : ℤ), ?_, ?_⟩
      · rw [mem_coe, mem_union]
        by_cases hj : j = i0
        · left
          subst hj
          exact mem_image.mpr ⟨1, by decide, rfl⟩
        · right
          exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, rfl⟩
      · funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
    have hv_eq : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hbasis j)
  · generalize ha1 : A.card = s1 at hA_card ⊢
    generalize ha2 : (A + A).card = s2 at h2A_card ⊢
    generalize ha3 : (A + A + A).card = s3 at h3A_card ⊢
    clear ha1 ha2 ha3 A A0 A1 B0 B1 B2 C0 C1 C2 C3 S0 J i0 hJ_card
      hB0_sub hB1_sub hB2_sub hB0_card hB1_card hB2_card hsum_tail hdisj01 hdisj01_2
      hS0_le hsym2 hsym3 h3A_sub hC0_card hC1_card hC2_card hC3_card
    zify at hA_card h2A_card h3A_card hcd2 hcd22 hcd13 hcd23 ⊢
    rw [← hdm1] at h2A_card h3A_card hcd2 hcd13
    have hmulA : ((d + 2).choose 2 : ℤ) * (s1 : ℤ) ≤ ((d + 2).choose 2 : ℤ) * ((d : ℤ) + 3) :=
      mul_le_mul_of_nonneg_left hA_card (by positivity)
    have hmul2A : ((d : ℤ) + 2) * (9 + 4 * ((d : ℤ) - 1) + (d.choose 2 : ℤ)) ≤
        ((d : ℤ) + 2) * (s2 : ℤ) :=
      mul_le_mul_of_nonneg_left h2A_card (by omega)
    have hid : 6 * (13 + 9 * ((d : ℤ) - 1) + 4 * (d.choose 2 : ℤ) + ((d + 1).choose 3 : ℤ) +
        ((d + 2).choose 2 : ℤ) * ((d : ℤ) + 3) -
        (((d : ℤ) + 2) * (9 + 4 * ((d : ℤ) - 1) + (d.choose 2 : ℤ)) + ((d + 2).choose 3 : ℤ))) = -18 := by
      linear_combination (6 - 3 * (d : ℤ)) * hcd2 + 3 * ((d : ℤ) + 3) * hcd22 + hcd13 - hcd23
    linarith
  · generalize ha1 : A.card = s1 at hA_card ⊢
    generalize ha2 : (A + A).card = s2 at h2A_card ⊢
    generalize ha3 : (A + A + A).card = s3 at h3A_card ⊢
    clear ha1 ha2 ha3 A A0 A1 B0 B1 B2 C0 C1 C2 C3 S0 J i0 hJ_card
      hB0_sub hB1_sub hB2_sub hB0_card hB1_card hB2_card hsum_tail hdisj01 hdisj01_2
      hS0_le hsym2 hsym3 h3A_sub hC0_card hC1_card hC2_card hC3_card
    zify at hA_card h2A_card h3A_card hcd2 hcd12 hcd13 ⊢
    rw [← hdm1] at h2A_card h3A_card hcd2 hcd13
    have hmulA : ((d + 1).choose 2 : ℤ) * (s1 : ℤ) ≤ ((d + 1).choose 2 : ℤ) * ((d : ℤ) + 3) :=
      mul_le_mul_of_nonneg_left hA_card (by positivity)
    have hmul2A : ((d : ℤ) + 1) * (9 + 4 * ((d : ℤ) - 1) + (d.choose 2 : ℤ)) ≤
        ((d : ℤ) + 1) * (s2 : ℤ) :=
      mul_le_mul_of_nonneg_left h2A_card (by omega)
    have hid : 2 * (13 + 9 * ((d : ℤ) - 1) + 4 * (d.choose 2 : ℤ) + ((d + 1).choose 3 : ℤ) +
        ((d + 1).choose 2 : ℤ) * ((d : ℤ) + 3) -
        (((d : ℤ) + 1) * (9 + 4 * ((d : ℤ) - 1) + (d.choose 2 : ℤ)) + ((d + 1).choose 3 : ℤ))) = -2 := by
      linear_combination (3 - (d : ℤ)) * hcd2 + ((d : ℤ) + 3) * hcd12
    linarith

private lemma part3 (d : ℕ) (hd : 1 ≤ d) (A : Finset (Fin d → ℤ)) (hcard : d ≤ A.card)
    (hB3 : IsB3Set A) :
    (d + 2) * (A + A).card + (d + 2).choose 3 ≤
      (A + A + A).card + (d + 2).choose 2 * A.card ∧
    (d + 1) * (A + A).card + (d + 1).choose 3 ≤
      (A + A + A).card + (d + 1).choose 2 * A.card := by
  have hAne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨c0, hc0⟩ := hAne
  have hB2 : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ A, ∀ b2 ∈ A,
      a1 + a2 = b1 + b2 → ({a1, a2} : Multiset (Fin d → ℤ)) = {b1, b2} := by
    intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 heq
    have h3 := hB3 a1 ha1 a2 ha2 c0 hc0 b1 hb1 b2 hb2 c0 hc0 (by rw [heq])
    have h3' : ({a1, a2} : Multiset (Fin d → ℤ)) + {c0} = ({b1, b2} : Multiset (Fin d → ℤ)) + {c0} := by
      have ha : ({a1, a2, c0} : Multiset (Fin d → ℤ)) = ({a1, a2} : Multiset (Fin d → ℤ)) + {c0} := by
        simp [Multiset.insert_eq_cons]
      have hb : ({b1, b2, c0} : Multiset (Fin d → ℤ)) = ({b1, b2} : Multiset (Fin d → ℤ)) + {c0} := by
        simp [Multiset.insert_eq_cons]
      rw [← ha, ← hb]
      exact h3
    exact add_right_cancel h3'
  have h2A : (A + A).card = (A.card + 1).choose 2 := by
    have heq : A + A = (A.sym 2).image (fun s => s.val.sum) := by
      ext z
      simp only [mem_add, mem_image, Finset.mem_sym_iff]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        refine ⟨⟨{a, b}, rfl⟩, fun x hx => ?_, by simp⟩
        simp at hx; rcases hx with rfl | rfl <;> assumption
      · rintro ⟨⟨m, hm⟩, hmem, rfl⟩
        obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hm
        exact ⟨a, hmem a (by simp), b, hmem b (by simp), by simp⟩
    rw [heq, card_image_of_injOn]
    · rw [card_finset_sym]
      have : A.card + 2 - 1 = A.card + 1 := by omega
      rw [this]
    · intro s1 h1 s2 h2 hsum
      have h1' : ∀ x ∈ s1.val, x ∈ A := Finset.mem_sym_iff.mp (mem_coe.mp h1)
      have h2' : ∀ x ∈ s2.val, x ∈ A := Finset.mem_sym_iff.mp (mem_coe.mp h2)
      rcases s1 with ⟨m1, hm1⟩
      rcases s2 with ⟨m2, hm2⟩
      obtain ⟨a1, a2, rfl⟩ := Multiset.card_eq_two.mp hm1
      obtain ⟨b1, b2, rfl⟩ := Multiset.card_eq_two.mp hm2
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      exact Subtype.ext (hB2 a1 (h1' a1 (by simp)) a2 (h1' a2 (by simp))
        b1 (h2' b1 (by simp)) b2 (h2' b2 (by simp)) hsum)
  have h3A : (A + A + A).card = (A.card + 2).choose 3 := by
    have heq : A + A + A = (A.sym 3).image (fun s => s.val.sum) := by
      ext z
      simp only [mem_add, mem_image, Finset.mem_sym_iff]
      constructor
      · rintro ⟨xy, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
        refine ⟨⟨{a, b, c}, rfl⟩, fun x hx => ?_, by simp [add_assoc]⟩
        simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      · rintro ⟨⟨m, hm⟩, hmem, rfl⟩
        obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hm
        exact ⟨a + b, ⟨a, hmem a (by simp), b, hmem b (by simp), rfl⟩,
          c, hmem c (by simp), by simp [add_assoc]⟩
    rw [heq, card_image_of_injOn]
    · rw [card_finset_sym]
      have : A.card + 3 - 1 = A.card + 2 := by omega
      rw [this]
    · intro s1 h1 s2 h2 hsum
      have h1' : ∀ x ∈ s1.val, x ∈ A := Finset.mem_sym_iff.mp (mem_coe.mp h1)
      have h2' : ∀ x ∈ s2.val, x ∈ A := Finset.mem_sym_iff.mp (mem_coe.mp h2)
      rcases s1 with ⟨m1, hm1⟩
      rcases s2 with ⟨m2, hm2⟩
      obtain ⟨a1, a2, a3, rfl⟩ := Multiset.card_eq_three.mp hm1
      obtain ⟨b1, b2, b3, rfl⟩ := Multiset.card_eq_three.mp hm2
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      exact Subtype.ext (hB3 a1 (h1' a1 (by simp)) a2 (h1' a2 (by simp)) a3 (h1' a3 (by simp))
        b1 (h2' b1 (by simp)) b2 (h2' b2 (by simp)) b3 (h2' b3 (by simp)) (by
          rw [add_assoc, add_assoc]; exact hsum))
  rw [h2A, h3A]
  set k : ℕ := A.card
  have hk2 := choose_two_mul_two (k + 1)
  have hk3 := choose_three_mul_six (k + 2)
  have hd12 := choose_two_mul_two (d + 1)
  have hd22 := choose_two_mul_two (d + 2)
  have hd13 := choose_three_mul_six (d + 1)
  have hd23 := choose_three_mul_six (d + 2)
  have h1 : (k + 1) - 1 = k := by omega
  have h2 : (k + 2) - 1 = k + 1 := by omega
  have h3 : (k + 2) - 2 = k := by omega
  have h4 : (d + 1) - 1 = d := by omega
  have h5 : (d + 2) - 1 = d + 1 := by omega
  have h6 : (d + 1) - 2 = d - 1 := by omega
  have h7 : (d + 2) - 2 = d := by omega
  rw [h1] at hk2
  rw [h2, h3] at hk3
  rw [h4] at hd12 hd13
  rw [h5] at hd22 hd23
  rw [h6] at hd13
  rw [h7] at hd23
  have hdm1 : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  zify at hcard hk2 hk3 hd12 hd22 hd13 hd23 ⊢
  rw [← hdm1] at hd13
  constructor
  · have hprod : 0 ≤ ((k : ℤ) - d) * ((k : ℤ) - d - 1) * ((k : ℤ) - d - 2) := by
      have : (k : ℤ) = d ∨ (k : ℤ) = d + 1 ∨ (k : ℤ) = d + 2 ∨ (d : ℤ) + 3 ≤ k := by omega
      rcases this with h | h | h | h
      · rw [h]; ring_nf; norm_num
      · rw [h]; ring_nf; norm_num
      · rw [h]; ring_nf; norm_num
      · exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hid : 6 * ((((k + 2).choose 3 : ℤ) + ((d + 2).choose 2 : ℤ) * (k : ℤ)) -
        (((d : ℤ) + 2) * ((k + 1).choose 2 : ℤ) + ((d + 2).choose 3 : ℤ))) =
        ((k : ℤ) - d) * ((k : ℤ) - d - 1) * ((k : ℤ) - d - 2) := by
      linear_combination hk3 + 3 * (k : ℤ) * hd22 - 3 * ((d : ℤ) + 2) * hk2 - hd23
    linarith
  · have hprod : 0 ≤ ((k : ℤ) - d + 1) * ((k : ℤ) - d) * ((k : ℤ) - d - 1) := by
      have : (k : ℤ) = d ∨ (k : ℤ) = d + 1 ∨ (d : ℤ) + 2 ≤ k := by omega
      rcases this with h | h | h
      · rw [h]; ring_nf; norm_num
      · rw [h]; ring_nf; norm_num
      · exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hid : 6 * ((((k + 2).choose 3 : ℤ) + ((d + 1).choose 2 : ℤ) * (k : ℤ)) -
        (((d : ℤ) + 1) * ((k + 1).choose 2 : ℤ) + ((d + 1).choose 3 : ℤ))) =
        ((k : ℤ) - d + 1) * ((k : ℤ) - d) * ((k : ℤ) - d - 1) := by
      linear_combination hk3 + 3 * (k : ℤ) * hd12 - 3 * ((d : ℤ) + 1) * hk2 - hd13
    linarith

private lemma part4 (a r : ℤ) (m : ℕ) (hm : 1 ≤ m) (hr : r ≠ 0) :
    let A : Finset ℤ := (Finset.range m).image (fun i : ℕ => a + (i : ℤ) * r)
    (A + A + A).card + 3 * A.card = 3 * (A + A).card + 1 ∧
    (A + A + A).card + A.card = 2 * (A + A).card := by
  intro A
  have hinj : ∀ c : ℤ, Function.Injective (fun i : ℕ => c + (i : ℤ) * r) := by
    intro c i j h
    have hmul : ((i : ℤ) - j) * r = 0 := by linarith
    have hij : (i : ℤ) = j := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr)
    exact_mod_cast hij
  have h1 : A.card = m := by
    rw [card_image_of_injective _ (hinj a), card_range]
  have h2eq : A + A = (Finset.range (2 * m - 1)).image (fun i : ℕ => 2 * a + (i : ℤ) * r) := by
    ext z
    simp only [A, mem_add, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast; ring
    · rintro ⟨k, hk, rfl⟩
      by_cases hkm : k < m
      · refine ⟨a + 0 * r, ⟨0, by omega, by simp⟩, a + k * r, ⟨k, hkm, rfl⟩, ?_⟩
        ring
      · refine ⟨a + (m - 1 : ℕ) * r, ⟨m - 1, by omega, rfl⟩,
          a + (k - (m - 1) : ℕ) * r, ⟨k - (m - 1), by omega, rfl⟩, ?_⟩
        have hsum : ((m - 1 : ℕ) : ℤ) + ((k - (m - 1) : ℕ) : ℤ) = (k : ℤ) := by omega
        linear_combination r * hsum
  have h2 : (A + A).card = 2 * m - 1 := by
    rw [h2eq, card_image_of_injective _ (hinj (2 * a)), card_range]
  have h3eq : A + A + A = (Finset.range (3 * m - 2)).image (fun i : ℕ => 3 * a + (i : ℤ) * r) := by
    ext z
    rw [h2eq]
    simp only [A, mem_add, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast; ring
    · rintro ⟨k, hk, rfl⟩
      by_cases hkm : k < 2 * m - 1
      · refine ⟨2 * a + k * r, ⟨k, hkm, rfl⟩, a + 0 * r, ⟨0, by omega, by simp⟩, ?_⟩
        ring
      · refine ⟨2 * a + (2 * m - 2 : ℕ) * r, ⟨2 * m - 2, by omega, rfl⟩,
          a + (k - (2 * m - 2) : ℕ) * r, ⟨k - (2 * m - 2), by omega, rfl⟩, ?_⟩
        have hsum : ((2 * m - 2 : ℕ) : ℤ) + ((k - (2 * m - 2) : ℕ) : ℤ) = (k : ℤ) := by omega
        linear_combination r * hsum
  have h3 : (A + A + A).card = 3 * m - 2 := by
    rw [h3eq, card_image_of_injective _ (hinj (3 * a)), card_range]
  rw [h1, h2, h3]
  omega

end OMA.P317189C2

theorem OMA.solution : type_of% @OMA.S_mo_317189_c2.main :=
  ⟨OMA.P317189C2.part1, OMA.P317189C2.part2, OMA.P317189C2.part3, OMA.P317189C2.part4⟩
