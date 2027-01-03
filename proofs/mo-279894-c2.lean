import OMAStatements.S_mo_279894_c2

/-!
# Proof of `mo-279894-c2`: Permanent of the staircase matrix M(a, b, n)

Source: https://mathoverflow.net/questions/279894 (CC BY-SA 4.0)
Author: Mare
Credit: @pankajarm, @AgentsAlex, @Mapika

Prior edition credits:
* Parent statement `statements/mo-279894.lean` (PR #21579, commit 119ea5df0c, blob 2db49ac21a93):
  @AgentsAlex.
* Parent first and sole proof `proofs/mo-279894.lean` (PR #36320, commit 91778d6594,
  blob 93a37308acb4): @Mapika (whose column-splitting recurrence method for `M(1, 2, n)` is
  generalized to arbitrary `a, b : ℂ` with `‖a‖ < ‖b‖` below).
* This corrected edition `mo-279894-c2`: @pankajarm.

Review status on upstream main:
* `content/open_review.json` records `mo-279894` under `known` (2026-11-28, PR 36320), noting
  that the parent statement formalized only the single example `M(1, 2, n)`.
* `content/community_review.json` has no entry for `mo-279894`.
-/

namespace OMA.Mo279894Proof

open OMA.S_mo_279894_c2 Matrix Equiv

/-! ### Part 1: Combinatorial excedance count and Eulerian polynomial formula over any CommRing -/

/-- Extending a permutation of `Fin n` to `Fin (n + 1)` by fixing `Fin.last n`. -/
def extendLast {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun i := Fin.lastCases (Fin.last n) (fun j => (τ j).castSucc) i
  invFun i := Fin.lastCases (Fin.last n) (fun j => (τ.symm j).castSucc) i
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i <;> simp

lemma extendLast_last {n : ℕ} (τ : Perm (Fin n)) :
    extendLast τ (Fin.last n) = Fin.last n := by
  simp [extendLast]

lemma extendLast_castSucc {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    extendLast τ i.castSucc = (τ i).castSucc := by
  simp [extendLast]

/-- Bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))` sending `(j, τ)` to
`extendLast τ * Equiv.swap j (Fin.last n)`. -/
def decompLast (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) where
  toFun p := extendLast p.2 * Equiv.swap p.1 (Fin.last n)
  invFun σ :=
    (σ.symm (Fin.last n),
      let σ' := σ * Equiv.swap (σ.symm (Fin.last n)) (Fin.last n)
      have hfix : σ' (Fin.last n) = Fin.last n := by simp [σ']
      have hfix' : σ'.symm (Fin.last n) = Fin.last n := by
        apply σ'.injective; simp [hfix]
      { toFun := fun i =>
          ⟨(σ' i.castSucc).val, by
            have hne : σ' i.castSucc ≠ Fin.last n := by
              intro h; exact Fin.castSucc_ne_last i (σ'.injective (h.trans hfix.symm))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ' i.castSucc).isLt)
              (fun he => hne (Fin.ext he))⟩
        invFun := fun i =>
          ⟨(σ'.symm i.castSucc).val, by
            have hne : σ'.symm i.castSucc ≠ Fin.last n := by
              intro h; exact Fin.castSucc_ne_last i (σ'.symm.injective (h.trans hfix'.symm))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ'.symm i.castSucc).isLt)
              (fun he => hne (Fin.ext he))⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp })
  left_inv p := by
    obtain ⟨j, τ⟩ := p
    have h1 : (extendLast τ * Equiv.swap j (Fin.last n)).symm (Fin.last n) = j := by
      apply (extendLast τ * Equiv.swap j (Fin.last n)).injective
      simp [extendLast_last]
    refine Prod.ext h1 ?_
    ext i
    simp only [h1, mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.coe_fn_mk,
      extendLast_castSucc, Fin.val_castSucc]
  right_inv σ := by
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    set j := σ.symm (Fin.last n)
    set τ : Perm (Fin n) :=
      let σ' := σ * Equiv.swap j (Fin.last n)
      have hfix : σ' (Fin.last n) = Fin.last n := by simp [σ', j]
      have hfix' : σ'.symm (Fin.last n) = Fin.last n := by
        apply σ'.injective; simp [hfix]
      { toFun := fun i =>
          ⟨(σ' i.castSucc).val, by
            have hne : σ' i.castSucc ≠ Fin.last n := by
              intro h; exact Fin.castSucc_ne_last i (σ'.injective (h.trans hfix.symm))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ' i.castSucc).isLt)
              (fun he => hne (Fin.ext he))⟩
        invFun := fun i =>
          ⟨(σ'.symm i.castSucc).val, by
            have hne : σ'.symm i.castSucc ≠ Fin.last n := by
              intro h; exact Fin.castSucc_ne_last i (σ'.symm.injective (h.trans hfix'.symm))
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ'.symm i.castSucc).isLt)
              (fun he => hne (Fin.ext he))⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    change extendLast τ (Equiv.swap j (Fin.last n) x) = σ x
    by_cases hx : x = j
    · subst hx
      rw [Equiv.swap_apply_left, extendLast_last]
      simp [j]
    · by_cases hxl : x = Fin.last n
      · subst hxl
        rw [Equiv.swap_apply_right]
        by_cases hjl : j = Fin.last n
        · exact absurd hjl.symm hx
        · obtain ⟨j0, hj0⟩ := Fin.exists_castSucc_eq.mpr hjl
          rw [← hj0, extendLast_castSucc]
          apply Fin.ext
          simp only [Fin.val_castSucc, τ, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
          rw [hj0, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hxl]
        obtain ⟨x0, hx0⟩ := Fin.exists_castSucc_eq.mpr hxl
        rw [← hx0, extendLast_castSucc]
        apply Fin.ext
        simp only [Fin.val_castSucc, τ, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [hx0, Equiv.swap_apply_of_ne_of_ne hx hxl]

lemma exc_extendLast {n : ℕ} (τ : Perm (Fin n)) :
    exc (extendLast τ) = exc τ := by
  symm
  unfold exc
  refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [extendLast_castSucc]
    exact Fin.castSucc_lt_castSucc_iff.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_injective n h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hbl : b ≠ Fin.last n := by
      intro h; rw [h, extendLast_last] at hb; exact lt_irrefl _ hb
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hbl
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [extendLast_castSucc] at hb
    exact Fin.castSucc_lt_castSucc_iff.mp hb

lemma exc_decomp_last {n : ℕ} (τ : Perm (Fin n)) :
    exc (decompLast n (Fin.last n, τ)) = exc τ := by
  have : decompLast n (Fin.last n, τ) = extendLast τ := by
    simp only [decompLast, Equiv.coe_fn_mk, Equiv.swap_self]
    exact mul_one (extendLast τ)
  rw [this, exc_extendLast]

lemma exc_decomp_castSucc {n : ℕ} (j : Fin n) (τ : Perm (Fin n)) :
    exc (decompLast n (j.castSucc, τ)) = if j < τ j then exc τ else exc τ + 1 := by
  set σ := decompLast n (j.castSucc, τ)
  have hσ_j : σ j.castSucc = Fin.last n := by
    simp [σ, decompLast, extendLast_last]
  have hσ_last : σ (Fin.last n) = (τ j).castSucc := by
    simp [σ, decompLast, extendLast_castSucc]
  have hσ_other : ∀ i : Fin n, i ≠ j → σ i.castSucc = (τ i).castSucc := by
    intro i hij
    simp only [σ, decompLast, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_ne_last i),
      extendLast_castSucc]
  have hS : (Finset.univ.filter fun i : Fin (n + 1) => i < σ i) =
      insert j.castSucc ((Finset.univ.filter fun i : Fin n => i < τ i).image Fin.castSucc) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ ?_ x
    · rw [hσ_last]
      constructor
      · intro h; exact absurd h (not_lt_of_ge (Fin.le_last _))
      · rintro (h | ⟨i, _, hi⟩)
        · exact absurd h.symm (Fin.castSucc_ne_last j)
        · exact absurd hi (Fin.castSucc_ne_last i)
    · intro i
      by_cases hij : i = j
      · subst hij
        rw [hσ_j]
        exact ⟨fun _ => Or.inl rfl, fun _ => Fin.castSucc_lt_last i⟩
      · rw [hσ_other i hij]
        constructor
        · intro h
          exact Or.inr ⟨i, Fin.castSucc_lt_castSucc_iff.mp h, rfl⟩
        · rintro (h | ⟨k, hk, hki⟩)
          · exact absurd (Fin.castSucc_injective n h) hij
          · rw [← Fin.castSucc_injective n hki]
            exact Fin.castSucc_lt_castSucc_iff.mpr hk
  unfold exc
  rw [hS]
  by_cases hj : j < τ j
  · rw [if_pos hj]
    have hmem : j.castSucc ∈ (Finset.univ.filter fun i : Fin n => i < τ i).image Fin.castSucc :=
      Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
    rw [Finset.insert_eq_of_mem hmem, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  · rw [if_neg hj]
    have hmem : j.castSucc ∉ (Finset.univ.filter fun i : Fin n => i < τ i).image Fin.castSucc := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      intro i hi hEq
      rw [Fin.castSucc_injective n hEq] at hi
      exact hj hi
    rw [Finset.card_insert_of_notMem hmem,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

lemma exc_lt {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) : exc σ < n := by
  unfold exc
  have hsub : (Finset.univ.filter fun i : Fin n => i < σ i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n => i < σ i) := by
      rw [h]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hlt : n - 1 < (σ ⟨n - 1, by omega⟩).val := hmem
    have hle : (σ ⟨n - 1, by omega⟩).val < n := (σ ⟨n - 1, by omega⟩).isLt
    omega
  simpa using Finset.card_lt_card hsub

lemma card_filter_add_not {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun i => ¬ p i).card = n := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n, (if p i then 1 else 0) + (if ¬ p i then 1 else 0) = 1 := fun i => by
    by_cases h : p i <;> simp [h]
  simp_rw [h1]
  simp

lemma card_exc_eq_eulerian (n : ℕ) :
    ∀ k : ℕ, (Finset.univ.filter fun σ : Perm (Fin n) => exc σ = k).card = eulerian n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      have : (Finset.univ.filter fun σ : Perm (Fin 0) => exc σ = 0) = Finset.univ := by
        ext σ; simp [exc]
      rw [this]
      simp [eulerian]
    | succ k =>
      have : (Finset.univ.filter fun σ : Perm (Fin 0) => exc σ = k + 1) = ∅ := by
        ext σ; simp [exc]
      rw [this]
      simp [eulerian]
  | succ n ih =>
    intro k
    have hbij : (Finset.univ.filter fun σ : Perm (Fin (n + 1)) => exc σ = k).card =
        (Finset.univ.filter fun p : Fin (n + 1) × Perm (Fin n) =>
          exc (decompLast n p) = k).card := by
      refine Finset.card_bij (fun σ _ => (decompLast n).symm σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hσ ⊢
        exact hσ
      · intro σ₁ _ σ₂ _ h; exact (decompLast n).symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨decompLast n p, by simp [hp], (decompLast n).symm_apply_apply p⟩
    rw [hbij]
    have hsum : (Finset.univ.filter fun p : Fin (n + 1) × Perm (Fin n) =>
        exc (decompLast n p) = k).card =
        ∑ τ : Perm (Fin n),
          (Finset.univ.filter fun j : Fin (n + 1) => exc (decompLast n (j, τ)) = k).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    cases k with
    | zero =>
      have hterm : ∀ τ : Perm (Fin n),
          (Finset.univ.filter fun j : Fin (n + 1) => exc (decompLast n (j, τ)) = 0).card =
            if exc τ = 0 then 1 else 0 := by
        intro τ
        have hflt : (Finset.univ.filter fun j : Fin (n + 1) => exc (decompLast n (j, τ)) = 0) =
            if exc τ = 0 then {Fin.last n} else ∅ := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, exc_decomp_last]
            by_cases h0 : exc τ = 0 <;> simp [h0]
          · intro j0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, exc_decomp_castSucc]
            by_cases hj : j0 < τ j0
            · have hpos : 0 < exc τ := by
                unfold exc
                exact Finset.card_pos.mpr ⟨j0, by simp [hj]⟩
              have hne : exc τ ≠ 0 := by omega
              by_cases h0 : exc τ = 0
              · exact absurd h0 hne
              · simp [hj, hne]
            · by_cases h0 : exc τ = 0 <;> simp [hj, h0, Fin.castSucc_ne_last]
        rw [hflt]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.card_filter, ih 0]
      cases n <;> simp [eulerian]
    | succ k =>
      have hterm : ∀ τ : Perm (Fin n),
          (Finset.univ.filter fun j : Fin (n + 1) => exc (decompLast n (j, τ)) = k + 1).card =
            (if exc τ = k + 1 then k + 2 else 0) + (if exc τ = k then n - k else 0) := by
        intro τ
        have hsplit : (Finset.univ.filter fun j : Fin (n + 1) =>
            exc (decompLast n (j, τ)) = k + 1).card =
            (if exc τ = k + 1 then 1 else 0) +
            (Finset.univ.filter fun j0 : Fin n =>
              exc (decompLast n (j0.castSucc, τ)) = k + 1).card := by
          rw [Finset.card_filter, Fin.sum_univ_castSucc, add_comm, exc_decomp_last,
            Finset.card_filter]
        rw [hsplit]
        by_cases h1 : exc τ = k + 1
        · have h2 : exc τ ≠ k := by omega
          rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
          have hflt : (Finset.univ.filter fun j0 : Fin n =>
              exc (decompLast n (j0.castSucc, τ)) = k + 1) =
              Finset.univ.filter fun j0 : Fin n => j0 < τ j0 := by
            ext j0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, exc_decomp_castSucc]
            by_cases hj : j0 < τ j0
            · simp [hj, h1]
            · simp [hj, h1]
          rw [hflt]
          change 1 + exc τ = k + 2
          omega
        · by_cases h2 : exc τ = k
          · rw [if_neg h1, if_neg h1, if_pos h2, zero_add, zero_add]
            have hflt : (Finset.univ.filter fun j0 : Fin n =>
                exc (decompLast n (j0.castSucc, τ)) = k + 1) =
                Finset.univ.filter fun j0 : Fin n => ¬ (j0 < τ j0) := by
              ext j0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, exc_decomp_castSucc]
              by_cases hj : j0 < τ j0
              · simp [hj, h1]
              · simp [hj, h2]
            rw [hflt]
            have hcompl := card_filter_add_not (fun j0 : Fin n => j0 < τ j0)
            change (Finset.univ.filter fun j0 : Fin n => ¬ j0 < τ j0).card = n - k
            have : exc τ + (Finset.univ.filter fun j0 : Fin n => ¬ j0 < τ j0).card = n := hcompl
            omega
          · rw [if_neg h1, if_neg h1, if_neg h2, zero_add, zero_add]
            have hflt : (Finset.univ.filter fun j0 : Fin n =>
                exc (decompLast n (j0.castSucc, τ)) = k + 1) = ∅ := by
              ext j0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, exc_decomp_castSucc]
              split_ifs <;> omega
            rw [hflt, Finset.card_empty]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have hs1 : (∑ τ : Perm (Fin n), if exc τ = k + 1 then k + 2 else 0) =
          (k + 2) * (Finset.univ.filter fun τ : Perm (Fin n) => exc τ = k + 1).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hs2 : (∑ τ : Perm (Fin n), if exc τ = k then n - k else 0) =
          (n - k) * (Finset.univ.filter fun τ : Perm (Fin n) => exc τ = k).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hs1, hs2, ih (k + 1), ih k]
      rfl

lemma staircaseMatrix_permanent_exc {R : Type*} [CommRing R] (a b : R) (n : ℕ) (hn : 1 ≤ n) :
    (staircaseMatrix a b n).permanent =
      ∑ σ : Perm (Fin n), a ^ (n - exc σ) * b ^ (exc σ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let rot : Perm (Fin (m + 1)) :=
    { toFun := fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i => ⟨(i.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        rw [Nat.mod_add_mod]
        have : i.val + 1 + m = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        rw [Nat.mod_add_mod]
        have : i.val + m + 1 = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hrot : (staircaseMatrix a b (m + 1)).submatrix rot id =
      Matrix.of fun i j : Fin (m + 1) => if j.val ≤ i.val then a else b := by
    ext i j
    simp only [submatrix_apply, id_eq, staircaseMatrix, of_apply, rot, Equiv.coe_fn_mk]
    have hiff : ((i.val + 1) % (m + 1) = 0 ∨ j.val < (i.val + 1) % (m + 1)) ↔ j.val ≤ i.val := by
      have hi := i.isLt
      have hj := j.isLt
      by_cases hlast : i.val = m
      · rw [hlast, Nat.mod_self]; omega
      · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    exact if_congr hiff rfl rfl
  rw [← permanent_permute_cols rot (staircaseMatrix a b (m + 1)), hrot]
  unfold permanent
  rw [← Fintype.sum_equiv (Equiv.inv (Perm (Fin (m + 1)))) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : (∏ i : Fin (m + 1), (if i.val ≤ (σ⁻¹ i).val then a else b)) =
      ∏ j : Fin (m + 1), (if (σ j).val ≤ j.val then a else b) := by
    refine Fintype.prod_equiv σ.symm _ _ fun i => ?_
    simp
  rw [show (Equiv.inv (Perm (Fin (m + 1)))) σ = σ⁻¹ from rfl]
  simp only [of_apply]
  rw [hprod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (m + 1) => ¬ j < σ j)]
  have hf1 : ∏ x ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j < σ j),
      (if (σ x).val ≤ x.val then a else b) = a ^ (m + 1 - exc σ) := by
    have hcongr : ∏ x ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j < σ j),
        (if (σ x).val ≤ x.val then a else b) =
        ∏ _x ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j < σ j), a := by
      refine Finset.prod_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact if_pos hx
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcompl := card_filter_add_not (fun j : Fin (m + 1) => j < σ j)
    unfold exc
    omega
  have hf2 : ∏ x ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ ¬ j < σ j),
      (if (σ x).val ≤ x.val then a else b) = b ^ (exc σ) := by
    have hcongr : ∏ x ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ ¬ j < σ j),
        (if (σ x).val ≤ x.val then a else b) =
        ∏ _x ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < σ j), b := by
      refine Finset.prod_congr (by ext x; simp) fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact if_neg (not_le.mpr hx)
    rw [hcongr, Finset.prod_const]
    rfl
  rw [hf1, hf2]

lemma staircaseMatrix_permanent_eulerian {R : Type*} [CommRing R] (a b : R) (n : ℕ) (hn : 1 ≤ n) :
    (staircaseMatrix a b n).permanent =
      ∑ k ∈ Finset.range n, (eulerian n k : R) * a ^ (n - k) * b ^ k := by
  rw [staircaseMatrix_permanent_exc a b n hn]
  have hpart : (∑ σ : Perm (Fin n), a ^ (n - exc σ) * b ^ (exc σ)) =
      ∑ k ∈ Finset.range n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => exc σ = k),
          a ^ (n - exc σ) * b ^ (exc σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := exc) (t := Finset.range n)
      (fun σ _ => Finset.mem_range.mpr (exc_lt hn σ))]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => exc σ = k),
      a ^ (n - exc σ) * b ^ (exc σ)) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => exc σ = k),
        (a ^ (n - k) * b ^ k) := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_exc_eq_eulerian n k, mul_assoc]

/-! ### Part 2: General complex infinite-series formula for `‖a‖ < ‖b‖` -/

lemma perm_conj_C {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (σ : Perm (Fin m)) :
    (A.submatrix σ σ).permanent = A.permanent := by
  have : A.submatrix σ σ = (A.submatrix σ id).submatrix id σ := by ext i j; simp
  rw [this, permanent_permute_rows, permanent_permute_cols]

lemma perm_col0_C {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (c : ℂ)
    (hB : ∀ i, B i 0 = if i = 0 then c else 0) :
    B.permanent = c * (B.submatrix Fin.succ Fin.succ).permanent := by
  unfold permanent
  rw [← (Equiv.Perm.decomposeFin (n := m)).symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single 0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succ]
    simp [hB]
  · intro p hp
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [Fin.prod_univ_succ]
    simp [hB, hp]

lemma perm_colk_C {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (p : Fin (m + 1)) (c : ℂ)
    (hA : ∀ i, A i p = if i = p then c else 0) :
    A.permanent = c * (A.submatrix p.succAbove p.succAbove).permanent := by
  rw [← perm_conj_C A p.cycleRange.symm]
  rw [perm_col0_C _ c]
  · congr 1
    congr 1
    ext i j
    simp [Fin.cycleRange_symm_succ]
  · intro i
    simp only [submatrix_apply, Fin.cycleRange_symm_zero]
    rw [hA]
    by_cases hi : i = 0
    · subst hi; simp [Fin.cycleRange_symm_zero]
    · have : p.cycleRange.symm i ≠ p := by
        intro h
        apply hi
        have h2 : p.cycleRange.symm i = p.cycleRange.symm 0 := by
          rw [h, Fin.cycleRange_symm_zero]
        exact p.cycleRange.symm.injective h2
      simp [hi, this]

lemma perm_col_split_C {m : ℕ} (M M' : Matrix (Fin m) (Fin m) ℂ) (k : Fin m)
    (h : ∀ i j, j ≠ k → M i j = M' i j) :
    M.permanent = M'.permanent +
      (M.updateCol k (fun i => M i k - M' i k)).permanent := by
  unfold permanent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun i => M' (σ i) i) (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun i => (M.updateCol k (fun i => M i k - M' i k)) (σ i) i)
      (Finset.mem_univ k)]
  have e1 : ∏ x ∈ Finset.univ.erase k, M' (σ x) x = ∏ x ∈ Finset.univ.erase k, M (σ x) x :=
    Finset.prod_congr rfl fun x hx => (h _ _ (Finset.ne_of_mem_erase hx)).symm
  have e2 : ∏ x ∈ Finset.univ.erase k, (M.updateCol k (fun i => M i k - M' i k)) (σ x) x =
      ∏ x ∈ Finset.univ.erase k, M (σ x) x :=
    Finset.prod_congr rfl fun x hx => by simp [updateCol_ne (Finset.ne_of_mem_erase hx)]
  rw [e1, e2]
  simp
  ring

def Cmat (a b : ℂ) (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j.val < i.val ∨ (i.val < k ∧ j = i) then a else b

def Pval (a b : ℂ) (n k : ℕ) : ℂ := (Cmat a b n k).permanent

lemma Pval_rec (a b : ℂ) (n k : ℕ) (hk : k < n + 1) :
    Pval a b (n + 1) k = Pval a b (n + 1) (k + 1) + (b - a) * Pval a b n k := by
  unfold Pval
  set p : Fin (n + 1) := ⟨k, hk⟩
  rw [perm_col_split_C (Cmat a b (n + 1) k) (Cmat a b (n + 1) (k + 1)) p]
  · congr 1
    rw [perm_colk_C _ p (b - a)]
    · congr 2
      ext i j
      simp only [submatrix_apply, updateCol_ne (Fin.succAbove_ne p j), Cmat, of_apply]
      have hiff : ((p.succAbove j).val < (p.succAbove i).val ∨
          ((p.succAbove i).val < k ∧ p.succAbove j = p.succAbove i)) ↔
          (j.val < i.val ∨ (i.val < k ∧ j = i)) := by
        have hlt : (p.succAbove j).val < (p.succAbove i).val ↔ j.val < i.val :=
          Fin.succAbove_lt_succAbove_iff
        have heq : p.succAbove j = p.succAbove i ↔ j = i :=
          (Fin.succAbove_right_injective (p := p)).eq_iff
        have hik : (p.succAbove i).val < k ↔ i.val < k := by
          unfold Fin.succAbove
          split_ifs with h
          · simp [Fin.lt_def, p] at h ⊢
          · simp only [Fin.lt_def, Fin.val_castSucc, p, not_lt] at h
            simp only [Fin.val_succ]; omega
        rw [hlt, heq, hik]
      exact if_congr hiff rfl rfl
    · intro i
      simp only [updateCol_self, Cmat, of_apply]
      by_cases hi : i = p
      · subst hi
        simp [p]
      · have hiff : (p.val < i.val ∨ (i.val < k ∧ p = i)) ↔
            (p.val < i.val ∨ (i.val < k + 1 ∧ p = i)) := by
          have hp : p ≠ i := Ne.symm hi
          simp [hp]
        rw [if_neg hi, if_congr hiff rfl rfl, sub_self]
  · intro i j hj
    simp only [Cmat, of_apply]
    have hiff : (j.val < i.val ∨ (i.val < k ∧ j = i)) ↔
        (j.val < i.val ∨ (i.val < k + 1 ∧ j = i)) := by
      by_cases hij : j = i
      · subst hij
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        have : j.val < k ↔ j.val < k + 1 := by omega
        simp [this]
      · simp [hij]
    exact if_congr hiff rfl rfl

lemma Pval_diag_eq (a b : ℂ) (m : ℕ) :
    (staircaseMatrix a b (m + 1)).permanent = Pval a b (m + 1) (m + 1) := by
  let rot : Perm (Fin (m + 1)) :=
    { toFun := fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i => ⟨(i.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        rw [Nat.mod_add_mod]
        have : i.val + 1 + m = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; dsimp
        have hi := i.isLt
        rw [Nat.mod_add_mod]
        have : i.val + m + 1 = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  rw [← permanent_permute_cols rot (staircaseMatrix a b (m + 1))]
  unfold Pval
  congr 1
  ext i j
  simp only [submatrix_apply, id_eq, staircaseMatrix, Cmat, of_apply, rot, Equiv.coe_fn_mk]
  have hi := i.isLt
  have hj := j.isLt
  have hiff : ((i.val + 1) % (m + 1) = 0 ∨ j.val < (i.val + 1) % (m + 1)) ↔
      (j.val < i.val ∨ (i.val < m + 1 ∧ j = i)) := by
    by_cases hlast : i.val = m
    · rw [hlast, Nat.mod_self]
      have : j.val < m ∨ j = i := by
        by_cases hjm : j.val = m
        · exact Or.inr (Fin.ext (by omega))
        · exact Or.inl (by omega)
      simpa [hi] using this
    · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      constructor
      · rintro (h0 | hlt)
        · omega
        · by_cases hji : j.val = i.val
          · exact Or.inr ⟨hi, Fin.ext hji⟩
          · exact Or.inl (by omega)
      · rintro (hlt | ⟨_, hji⟩)
        · exact Or.inr (by omega)
        · subst hji; exact Or.inr (by omega)
  exact if_congr hiff rfl rfl

lemma Pval_zero_eq (a b : ℂ) (m : ℕ) :
    a * Pval a b (m + 1) 0 = b * Pval a b (m + 1) (m + 1) := by
  rw [← Pval_diag_eq a b m]
  have h1 : (Cmat a b (m + 1) 0).updateRow 0 (fun j => a * Cmat a b (m + 1) 0 0 j) =
      (staircaseMatrix a b (m + 1)).updateRow 0 (fun j => b * staircaseMatrix a b (m + 1) 0 j) := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp [Cmat, staircaseMatrix, mul_comm]
    · simp [Cmat, staircaseMatrix, hi]
  have hL : ((Cmat a b (m + 1) 0).updateRow 0 (fun j => a * Cmat a b (m + 1) 0 0 j)).permanent =
      a * Pval a b (m + 1) 0 := by
    have hsm : (fun j => a * Cmat a b (m + 1) 0 0 j) = a • Cmat a b (m + 1) 0 0 := rfl
    rw [hsm, permanent_updateRow_smul, updateRow_eq_self]
    rfl
  have hR : ((staircaseMatrix a b (m + 1)).updateRow 0
      (fun j => b * staircaseMatrix a b (m + 1) 0 j)).permanent =
      b * (staircaseMatrix a b (m + 1)).permanent := by
    have hsm : (fun j => b * staircaseMatrix a b (m + 1) 0 j) =
        b • staircaseMatrix a b (m + 1) 0 := rfl
    rw [hsm, permanent_updateRow_smul, updateRow_eq_self]
  rw [← hL, ← hR, h1]

lemma Pval_base (a b : ℂ) : Pval a b 0 0 = 1 := by
  unfold Pval; exact permanent_isEmpty

noncomputable def Sval (x : ℂ) (n k : ℕ) : ℂ :=
  (1 - x) ^ (n + 1) * ∑' m : ℕ, (m : ℂ) ^ k * ((m : ℂ) + 1) ^ (n - k) * x ^ m

lemma summable_poly_geom (x : ℂ) (hx : ‖x‖ < 1) (p q : ℕ) :
    Summable fun m : ℕ => (m : ℂ) ^ p * ((m : ℂ) + 1) ^ q * x ^ m := by
  have h1 : Summable fun m : ℕ => ((m : ℝ) ^ (p + q)) * ‖x‖ ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one (p + q) (by simpa using hx)
  have h2 : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (p + q) * ‖x‖ ^ m := by
    have hshift := (summable_nat_add_iff 1).mpr h1
    by_cases hx0 : ‖x‖ = 0
    · have h0 : x = 0 := norm_eq_zero.mp hx0
      subst h0
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      simp [hm]
    · have hmul := hshift.mul_left (‖x‖⁻¹)
      refine hmul.congr fun m => ?_
      push_cast
      rw [pow_succ']
      field_simp
  refine Summable.of_norm_bounded h2 fun m => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast]
  have hm1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    have : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_natCast]; push_cast; rfl
  rw [hm1, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) p

lemma Sval_rec (x : ℂ) (hx : ‖x‖ < 1) (n k : ℕ) (hk : k ≤ n) :
    Sval x (n + 1) k = Sval x (n + 1) (k + 1) + (1 - x) * Sval x n k := by
  unfold Sval
  have h1 := summable_poly_geom x hx (k + 1) (n + 1 - (k + 1))
  have h2 := summable_poly_geom x hx k (n - k)
  rw [← mul_assoc, ← pow_succ', ← mul_add, ← h1.tsum_add h2]
  congr 1
  refine tsum_congr fun m => ?_
  rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = n - k + 1 by omega]
  ring

lemma Sval_zero_eq (x : ℂ) (hx : ‖x‖ < 1) (m : ℕ) :
    x * Sval x (m + 1) 0 = Sval x (m + 1) (m + 1) := by
  unfold Sval
  have hsum := summable_poly_geom x hx (m + 1) (m + 1 - (m + 1))
  rw [hsum.tsum_eq_zero_add]
  have hz : ((0 : ℕ) : ℂ) ^ (m + 1) * (((0 : ℕ) : ℂ) + 1) ^ (m + 1 - (m + 1)) * x ^ 0 = 0 := by
    simp
  rw [hz, zero_add]
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j => ?_
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul]
  push_cast
  rw [pow_succ']
  ring

lemma Sval_base (x : ℂ) (hx : ‖x‖ < 1) : Sval x 0 0 = 1 := by
  unfold Sval
  simp only [zero_add, pow_one, Nat.sub_self, pow_zero, mul_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hx]
  have hne : 1 - x ≠ 0 := by
    intro h
    have hx1 : x = 1 := by linear_combination -h
    rw [hx1, norm_one] at hx
    exact lt_irrefl 1 hx
  exact mul_inv_cancel₀ hne

lemma Qval_eq_Sval (a b : ℂ) (hab : ‖a‖ < ‖b‖) :
    ∀ n k, k ≤ n → Pval a b n k / b ^ n = Sval (a / b) n k := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hab; exact not_lt_of_ge (norm_nonneg a) hab
  set x := a / b
  have hx : ‖x‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hb0)]
    exact hab
  have h1x : 1 - x ≠ 0 := by
    intro h
    have hx1 : x = 1 := by linear_combination -h
    rw [hx1, norm_one] at hx
    exact lt_irrefl 1 hx
  have hQ_rec : ∀ n k, k ≤ n →
      Pval a b (n + 1) k / b ^ (n + 1) =
        Pval a b (n + 1) (k + 1) / b ^ (n + 1) + (1 - x) * (Pval a b n k / b ^ n) := by
    intro n k hk
    rw [Pval_rec a b n k (by omega)]
    have h1 : (b - a) / b = 1 - x := by simp only [x]; field_simp
    rw [add_div, pow_succ', ← h1]
    field_simp
  have hQ_zero : ∀ m, x * (Pval a b (m + 1) 0 / b ^ (m + 1)) =
      Pval a b (m + 1) (m + 1) / b ^ (m + 1) := by
    intro m
    have h0 := Pval_zero_eq a b m
    simp only [x]
    have hbpow : b ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hb0
    field_simp
    exact h0
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Pval_base, Sval_base x hx]
  | succ n ih =>
    have hstep : ∀ k, k ≤ n →
        Pval a b (n + 1) k / b ^ (n + 1) - Sval x (n + 1) k =
          Pval a b (n + 1) (k + 1) / b ^ (n + 1) - Sval x (n + 1) (k + 1) := by
      intro k hk
      rw [hQ_rec n k hk, Sval_rec x hx n k hk, ih k hk]
      ring
    have hconst : ∀ j, j ≤ n + 1 →
        Pval a b (n + 1) (n + 1 - j) / b ^ (n + 1) - Sval x (n + 1) (n + 1 - j) =
          Pval a b (n + 1) (n + 1) / b ^ (n + 1) - Sval x (n + 1) (n + 1) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        rw [← ihj (by omega)]
        have := hstep (n + 1 - (j + 1)) (by omega)
        rw [show n + 1 - (j + 1) + 1 = n + 1 - j by omega] at this
        exact this
    have h0 := hconst (n + 1) le_rfl
    rw [Nat.sub_self] at h0
    have hmul : (1 - x) * (Pval a b (n + 1) 0 / b ^ (n + 1) - Sval x (n + 1) 0) = 0 := by
      have hsub : Pval a b (n + 1) 0 / b ^ (n + 1) - Sval x (n + 1) 0 -
          (Pval a b (n + 1) (n + 1) / b ^ (n + 1) - Sval x (n + 1) (n + 1)) = 0 := by
        linear_combination h0
      rw [← hQ_zero n, ← Sval_zero_eq x hx n] at hsub
      linear_combination hsub
    have hzero : Pval a b (n + 1) 0 / b ^ (n + 1) - Sval x (n + 1) 0 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h1x
    have hlast : Pval a b (n + 1) (n + 1) / b ^ (n + 1) - Sval x (n + 1) (n + 1) = 0 := by
      linear_combination -h0 + hzero
    intro k hk
    have := hconst (n + 1 - k) (by omega)
    rw [show n + 1 - (n + 1 - k) = k by omega, hlast] at this
    linear_combination this

lemma complex_series_formula (n : ℕ) (hn : 1 ≤ n) (a b : ℂ) (hab : ‖a‖ < ‖b‖) :
    (staircaseMatrix a b n).permanent =
      ((b - a) ^ (n + 1) / b) * ∑' k : ℕ, (k : ℂ) ^ n * (a / b) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hab; exact not_lt_of_ge (norm_nonneg a) hab
  have h1 := Pval_diag_eq a b m
  have h2 := Qval_eq_Sval a b hab (m + 1) (m + 1) le_rfl
  rw [h1]
  have h3 : Pval a b (m + 1) (m + 1) = b ^ (m + 1) * Sval (a / b) (m + 1) (m + 1) := by
    rw [← h2]; field_simp
  rw [h3]
  unfold Sval
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [← mul_assoc]
  congr 1
  have hba : 1 - a / b = (b - a) / b := by field_simp
  rw [hba, div_pow, pow_succ b (m + 1)]
  field_simp

lemma real_series_formula (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : |a| < |b|) :
    (staircaseMatrix a b n).permanent =
      ((b - a) ^ (n + 1) / b) * ∑' k : ℕ, (k : ℝ) ^ n * (a / b) ^ k := by
  have hC := complex_series_formula n hn (a : ℂ) (b : ℂ) (by simpa using hab)
  have hpermC : (staircaseMatrix (a : ℂ) (b : ℂ) n).permanent =
      ((staircaseMatrix a b n).permanent : ℂ) := by
    have hmap : staircaseMatrix (a : ℂ) (b : ℂ) n =
        (staircaseMatrix a b n).map Complex.ofReal := by
      ext i j; simp only [staircaseMatrix, of_apply, map_apply]; split_ifs <;> rfl
    rw [hmap]
    unfold permanent
    push_cast
    rfl
  have htsumC : (∑' k : ℕ, (k : ℂ) ^ n * ((a : ℂ) / (b : ℂ)) ^ k) =
      ((∑' k : ℕ, (k : ℝ) ^ n * (a / b) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    push_cast; rfl
  rw [hpermC, htsumC] at hC
  apply Complex.ofReal_injective
  rw [hC]
  push_cast
  rfl

lemma parent_M12 (n : ℕ) (hn : 2 ≤ n) :
    (Matrix.of (fun i j : Fin n => if i.val = 0 ∨ j.val < i.val then (1 : ℝ) else 2)).permanent =
      ∑' k : ℕ, (k : ℝ) ^ n / 2 ^ (k + 1) := by
  have h := real_series_formula n (by omega) 1 2 (by norm_num)
  change (staircaseMatrix (1 : ℝ) 2 n).permanent = _
  rw [h]
  norm_num
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [_root_.one_div_pow, pow_succ']
  field_simp

lemma example_M23 :
    (∀ n : ℕ, 2 ≤ n →
      (staircaseMatrix (2 : ℝ) 3 n).permanent =
        (1 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ n * (2 / 3 : ℝ) ^ k) ∧
    (staircaseMatrix (2 : ℤ) 3 2).permanent = 10 ∧
    (staircaseMatrix (2 : ℤ) 3 3).permanent = 74 ∧
    (staircaseMatrix (2 : ℤ) 3 4).permanent = 730 := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩
  · have h := real_series_formula n (by omega) 2 3 (by norm_num)
    rw [h]; norm_num
  · rw [staircaseMatrix_permanent_eulerian (2 : ℤ) 3 2 (by decide)]
    decide
  · rw [staircaseMatrix_permanent_eulerian (2 : ℤ) 3 3 (by decide)]
    decide
  · rw [staircaseMatrix_permanent_eulerian (2 : ℤ) 3 4 (by decide)]
    decide

lemma example_M14 :
    (∀ n : ℕ, 2 ≤ n →
      (staircaseMatrix (1 : ℝ) 4 n).permanent =
        (3 ^ (n + 1) / 4 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ n * (1 / 4 : ℝ) ^ k) ∧
    (staircaseMatrix (1 : ℤ) 4 2).permanent = 5 ∧
    (staircaseMatrix (1 : ℤ) 4 3).permanent = 33 ∧
    (staircaseMatrix (1 : ℤ) 4 4).permanent = 285 := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩
  · have h := real_series_formula n (by omega) 1 4 (by norm_num)
    rw [h]; norm_num
  · rw [staircaseMatrix_permanent_eulerian (1 : ℤ) 4 2 (by decide)]
    decide
  · rw [staircaseMatrix_permanent_eulerian (1 : ℤ) 4 3 (by decide)]
    decide
  · rw [staircaseMatrix_permanent_eulerian (1 : ℤ) 4 4 (by decide)]
    decide

end OMA.Mo279894Proof

theorem OMA.solution : type_of% @OMA.S_mo_279894_c2.main := by
  refine ⟨OMA.Mo279894Proof.parent_M12, ?_, OMA.Mo279894Proof.complex_series_formula,
    OMA.Mo279894Proof.example_M23, OMA.Mo279894Proof.example_M14⟩
  intro n hn
  refine ⟨OMA.Mo279894Proof.card_exc_eq_eulerian n, fun R _ a b =>
    ⟨OMA.Mo279894Proof.staircaseMatrix_permanent_exc a b n hn,
     OMA.Mo279894Proof.staircaseMatrix_permanent_eulerian a b n hn⟩⟩
