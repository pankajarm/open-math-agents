import OMAStatements.S_mo_72976
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.CardEmbedding

namespace OMA.S_mo_72976_Proof

open scoped Matrix
open OMA.S_mo_72976

/-! ### Part 1: Schur–Weyl commutation and representation properties -/

private lemma permAction_one (k n : ℕ) : permAction k n 1 = 1 := by
  ext I J
  simp [permAction, Matrix.one_apply, eq_comm]

private lemma permAction_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAction k n (σ * τ) = permAction k n σ * permAction k n τ := by
  ext I J
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun m => I (σ m))]
  · simp only [permAction, Matrix.of_apply, ↓reduceIte, one_mul]
    congr 1
  · intro K _ hK
    have h1 : permAction k n σ I K = 0 := by
      simp [permAction, hK]
    rw [h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permAction_transpose (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ = permAction k n σ⁻¹ := by
  ext I J
  simp only [Matrix.transpose_apply, permAction, Matrix.of_apply]
  have hiff : (I = fun m => J (σ m)) ↔ (J = fun m => I (σ⁻¹ m)) := by
    constructor
    · intro h; funext m; rw [h]; simp
    · intro h; funext m; rw [h]; simp
  simp [hiff]

private lemma permAction_orth (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ * permAction k n σ = 1 := by
  rw [permAction_transpose, ← permAction_mul, inv_mul_cancel, permAction_one]

private lemma diagAction_one (k n : ℕ) : diagAction k n 1 = 1 := by
  ext I J
  simp only [diagAction, Matrix.of_apply, Matrix.one_apply]
  by_cases h : I = J
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ m : Fin n, I m ≠ J m := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨m, hm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

private lemma diagAction_mul (k n : ℕ) (g h : Matrix (Fin k) (Fin k) ℝ) :
    diagAction k n (g * h) = diagAction k n g * diagAction k n h := by
  ext I J
  simp only [diagAction, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [← Finset.prod_mul_distrib]

private lemma diagAction_comm_permAction (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    diagAction k n g * permAction k n σ = permAction k n σ * diagAction k n g := by
  ext I J
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun m => J (σ⁻¹ m))]
  · rw [Finset.sum_eq_single (fun m => I (σ m))]
    · simp only [permAction, diagAction, Matrix.of_apply]
      have h1 : J = fun m => J (σ⁻¹ (σ m)) := by funext m; simp
      rw [if_pos h1]
      simp only [↓reduceIte, mul_one, one_mul]
      exact Fintype.prod_equiv σ⁻¹ _ _ (fun m => by simp)
    · intro K _ hK
      simp [permAction, hK]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro K _ hK
    have hne : J ≠ fun m => K (σ m) := by
      intro heq
      apply hK
      funext m
      rw [heq]
      simp
    simp [permAction, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: Jucys–Murphy elements -/

private lemma jucysMurphy_transpose (k n : ℕ) (a : Fin n) :
    (jucysMurphy k n a)ᵀ = jucysMurphy k n a := by
  rw [jucysMurphy, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [permAction_transpose, Equiv.swap_inv]

private lemma jucysMurphy_comm_diagAction (k n : ℕ) (a : Fin n) (g : Matrix (Fin k) (Fin k) ℝ) :
    jucysMurphy k n a * diagAction k n g = diagAction k n g * jucysMurphy k n a := by
  rw [jucysMurphy, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (diagAction_comm_permAction k n g (Equiv.swap j a)).symm

set_option maxHeartbeats 800000 in
private lemma jucysMurphy_comm (k n : ℕ) (a b : Fin n) :
    jucysMurphy k n a * jucysMurphy k n b = jucysMurphy k n b * jucysMurphy k n a := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  rw [jucysMurphy, jucysMurphy, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  -- Split the sum over j < b into j = a, j < a, and a < j < b
  have hsplit : ∀ (f : Fin n → Fin n → Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ),
      (∑ i ∈ Finset.univ.filter (· < a), ∑ j ∈ Finset.univ.filter (· < b), f i j) =
        (∑ i ∈ Finset.univ.filter (· < a), f i a) +
        (∑ i ∈ Finset.univ.filter (· < a), ∑ j ∈ Finset.univ.filter (· < a), f i j) +
        (∑ i ∈ Finset.univ.filter (· < a),
          ∑ j ∈ Finset.univ.filter (fun j => a < j ∧ j < b), f i j) := by
    intro f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hdisj1 : Disjoint ({a} : Finset (Fin n)) (Finset.univ.filter (· < a)) := by
      simp
    have hdisj2 : Disjoint ({a} ∪ Finset.univ.filter (· < a))
        (Finset.univ.filter (fun j => a < j ∧ j < b)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx1 hx2
      rcases hx1 with rfl | hx1
      · exact lt_irrefl _ hx2.1
      · exact lt_asymm hx2.1 hx1
    have hunion : Finset.univ.filter (· < b) =
        ({a} ∪ Finset.univ.filter (· < a)) ∪ Finset.univ.filter (fun j => a < j ∧ j < b) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · intro hxb
        rcases lt_trichotomy x a with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨h, hxb⟩
      · rintro ((rfl | hxa) | ⟨_, hxb⟩)
        · exact hlt
        · exact lt_trans hxa hlt
        · exact hxb
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  rw [hsplit (fun i j => permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap j b))]
  rw [Finset.sum_comm]
  rw [hsplit (fun i j => permAction k n (Equiv.swap j b) * permAction k n (Equiv.swap i a))]
  have h1 : (∑ i ∈ Finset.univ.filter (· < a),
      permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap a b)) +
      (∑ i ∈ Finset.univ.filter (· < a), ∑ j ∈ Finset.univ.filter (· < a),
        permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap j b)) =
      (∑ i ∈ Finset.univ.filter (· < a),
        permAction k n (Equiv.swap a b) * permAction k n (Equiv.swap i a)) +
      (∑ i ∈ Finset.univ.filter (· < a), ∑ j ∈ Finset.univ.filter (· < a),
        permAction k n (Equiv.swap j b) * permAction k n (Equiv.swap i a)) := by
    have hdiag : ∀ i ∈ Finset.univ.filter (· < a),
        permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap a b) +
        permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap i b) =
        permAction k n (Equiv.swap a b) * permAction k n (Equiv.swap i a) +
        permAction k n (Equiv.swap i b) * permAction k n (Equiv.swap i a) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hia : i ≠ a := ne_of_lt hi
      have hib : i ≠ b := ne_of_lt (lt_trans hi hlt)
      have hab' : a ≠ b := ne_of_lt hlt
      rw [← permAction_mul, ← permAction_mul, ← permAction_mul, ← permAction_mul]
      have heq1 : Equiv.swap i a * Equiv.swap a b = Equiv.swap i b * Equiv.swap i a :=
        Equiv.ext fun x => by simp [Equiv.Perm.coe_mul, Equiv.swap_apply_def]; split_ifs <;> simp_all
      have heq2 : Equiv.swap i a * Equiv.swap i b = Equiv.swap a b * Equiv.swap i a :=
        Equiv.ext fun x => by simp [Equiv.Perm.coe_mul, Equiv.swap_apply_def]; split_ifs <;> simp_all
      rw [heq1, heq2, add_comm]
    have hoff : ∀ i ∈ Finset.univ.filter (· < a), ∀ j ∈ Finset.univ.filter (· < a), i ≠ j →
        permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap j b) =
        permAction k n (Equiv.swap j b) * permAction k n (Equiv.swap i a) := by
      intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [← permAction_mul, ← permAction_mul]
      congr 1
      exact Equiv.Perm.Disjoint.commute (by
        intro x
        by_cases h1 : x = i ∨ x = a
        · right
          rcases h1 with rfl | rfl
          · exact Equiv.swap_apply_of_ne_of_ne hij (ne_of_lt (lt_trans hi hlt))
          · exact Equiv.swap_apply_of_ne_of_ne (ne_of_gt hj) (ne_of_lt hlt)
        · left
          push Not at h1
          exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2)
    have hsum_split : ∀ (f : Fin n → Fin n → Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ),
        (∑ i ∈ Finset.univ.filter (· < a), ∑ j ∈ Finset.univ.filter (· < a), f i j) =
          (∑ i ∈ Finset.univ.filter (· < a), f i i) +
          (∑ i ∈ Finset.univ.filter (· < a),
            ∑ j ∈ (Finset.univ.filter (· < a)).erase i, f i j) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.add_sum_erase _ _ hi]
    rw [hsum_split, hsum_split, ← add_assoc, ← add_assoc]
    congr 1
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hdiag
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hoff i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have h2 : (∑ i ∈ Finset.univ.filter (· < a),
        ∑ j ∈ Finset.univ.filter (fun j => a < j ∧ j < b),
          permAction k n (Equiv.swap i a) * permAction k n (Equiv.swap j b)) =
      (∑ i ∈ Finset.univ.filter (· < a),
        ∑ j ∈ Finset.univ.filter (fun j => a < j ∧ j < b),
          permAction k n (Equiv.swap j b) * permAction k n (Equiv.swap i a)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [← permAction_mul, ← permAction_mul]
    congr 1
    exact Equiv.Perm.Disjoint.commute (by
      intro x
      by_cases h1 : x = i ∨ x = a
      · right
        rcases h1 with rfl | rfl
        · exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_trans hi hj.1)) (ne_of_lt (lt_trans hi hlt))
        · exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj.1) (ne_of_lt hlt)
      · left
        push Not at h1
        exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2)
  rw [h2]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ.filter (· < a)) (t := Finset.univ.filter (· < a))]
  exact h1

/-! ### Part 3: Explicit orthogonal Schur–Weyl basis for `n = 2` -/

set_option maxHeartbeats 800000 in
private lemma part3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : Matrix (Fin 2 → Fin k) (Fin (k * k)) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ i j : Fin (k * k),
        (Uᵀ * permAction k 2 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * U) i j =
          if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0) ∧
      (∀ (g : Matrix (Fin k) (Fin k) ℝ) (i j : Fin (k * k)),
        (i.val < k * (k + 1) / 2 ∧ k * (k + 1) / 2 ≤ j.val) ∨
        (k * (k + 1) / 2 ≤ i.val ∧ j.val < k * (k + 1) / 2) →
        (Uᵀ * diagAction k 2 g * U) i j = 0) := by
  classical
  let s : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)
  let t : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)
  have hs_card : s.card = k * (k + 1) / 2 := by
    have h1 : s.card = ∑ j : Fin k, (j.1 + 1) := by
      have hbi : s = Finset.univ.biUnion (fun j : Fin k =>
          (Finset.univ.filter (fun i : Fin k => i ≤ j)).map
            ⟨fun i => (i, j), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext ⟨i, j⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h; exact ⟨j, i, h, rfl⟩
        · rintro ⟨a, a₁, h, h'⟩; cases h'; exact h
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_map]
        have hfilt : (Finset.univ.filter (fun i : Fin k => i ≤ j)).card = j.1 + 1 := by
          have hinj : (Finset.univ.filter (fun i : Fin k => i ≤ j)).image Fin.val =
              Finset.range (j.1 + 1) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact Nat.lt_succ_of_le hi
            · intro hx; exact ⟨⟨x, by omega⟩, Nat.le_of_lt_succ hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        exact hfilt
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).2.symm
    rw [h1]
    have hsum : (∑ j : Fin k, (j.1 + 1)) = ∑ j ∈ Finset.range k, (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) k]
    rw [hsum]
    have htri : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have := htri k
    omega
  have ht_card : t.card = k * k - k * (k + 1) / 2 := by
    have hdisj : Disjoint s t := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact not_lt_of_ge hp1 hp2
    have hunion : s ∪ t = Finset.univ := by
      ext p
      simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt p.1 p.2
    have htot : s.card + t.card = k * k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    omega
  have hle : k * (k + 1) / 2 ≤ k * k := by
    rw [← hs_card]
    have h := Finset.card_le_univ s
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  let es : Fin (k * (k + 1) / 2) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let et : Fin (k * k - k * (k + 1) / 2) ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
  let colVec : Fin (k * k) → (Fin 2 → Fin k) → ℝ := fun c I =>
    let a := I ⟨0, by omega⟩
    let b := I ⟨1, by omega⟩
    if hc : c.1 < k * (k + 1) / 2 then
      let p := (es ⟨c.1, hc⟩).1
      if p.1 = p.2 then
        if a = p.1 ∧ b = p.2 then 1 else 0
      else
        if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then 1 / Real.sqrt 2 else 0
    else
      let p := (et ⟨c.1 - k * (k + 1) / 2, by omega⟩).1
      if a = p.1 ∧ b = p.2 then 1 / Real.sqrt 2
      else if a = p.2 ∧ b = p.1 then -1 / Real.sqrt 2
      else 0
  let U : Matrix (Fin 2 → Fin k) (Fin (k * k)) ℝ := Matrix.of fun I c => colVec c I
  have hswap : ∀ c : Fin (k * k), ∀ I : Fin 2 → Fin k,
      colVec c (fun m => I (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ m)) =
        (if c.1 < k * (k + 1) / 2 then 1 else -1) * colVec c I := by
    intro c I
    dsimp only [colVec]
    have h0 : Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_left _ _
    have h1 : Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_right _ _
    simp only [h0, h1]
    by_cases hc : c.1 < k * (k + 1) / 2
    · rw [dif_pos hc, dif_pos hc, if_pos hc, one_mul]
      split_ifs with h1' h2' h3' <;> first | rfl | tauto | (exfalso; simp_all)
    · rw [dif_neg hc, dif_neg hc, if_neg hc]
      let p := (et ⟨c.1 - k * (k + 1) / 2, by omega⟩).1
      have hpne : p.1 ≠ p.2 := ne_of_gt (Finset.mem_filter.mp (et ⟨c.1 - k * (k + 1) / 2, by omega⟩).2).2
      by_cases ha : I ⟨1, by omega⟩ = p.1 ∧ I ⟨0, by omega⟩ = p.2
      · have hna : ¬(I ⟨0, by omega⟩ = p.1 ∧ I ⟨1, by omega⟩ = p.2) :=
          fun h => hpne (h.1.symm.trans ha.2)
        rw [if_pos ha, if_neg hna, if_pos ⟨ha.2, ha.1⟩]; ring
      · by_cases hb : I ⟨1, by omega⟩ = p.2 ∧ I ⟨0, by omega⟩ = p.1
        · rw [if_neg ha, if_pos hb, if_pos ⟨hb.2, hb.1⟩]; ring
        · rw [if_neg ha, if_neg hb, if_neg (fun h => hb ⟨h.2, h.1⟩),
            if_neg (fun h => ha ⟨h.2, h.1⟩)]; ring
  have hUTU : Uᵀ * U = 1 := by
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hpair : ∀ f : (Fin 2 → Fin k) → ℝ,
        (∑ I : Fin 2 → Fin k, f I) = ∑ p : Fin k × Fin k, f ![p.1, p.2] := by
      intro f
      let e : Fin k × Fin k ≃ (Fin 2 → Fin k) :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun I => (I ⟨0, by omega⟩, I ⟨1, by omega⟩)
          left_inv := fun ⟨a, b⟩ => rfl
          right_inv := fun I => by funext m; fin_cases m <;> rfl }
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    change (∑ I : Fin 2 → Fin k, colVec c₁ I * colVec c₂ I) = if c₁ = c₂ then 1 else 0
    rw [hpair]
    by_cases h1 : c₁.1 < k * (k + 1) / 2
    · by_cases h2 : c₂.1 < k * (k + 1) / 2
      · let p₁ := es ⟨c₁.1, h1⟩
        let p₂ := es ⟨c₂.1, h2⟩
        by_cases heq : c₁ = c₂
        · subst heq
          rw [if_pos rfl]
          by_cases hdiag : p₁.1.1 = p₁.1.2
          · rw [Finset.sum_eq_single p₁.1]
            · simp [colVec, h1, p₁, hdiag]
            · intro q _ hq
              have hne : ¬(q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) := fun h => hq (Prod.ext h.1 h.2)
              have h0 : colVec c₁ ![q.1, q.2] = 0 := by
                simp only [colVec, h1, ↓reduceDIte]
                rw [if_pos hdiag, if_neg (by simpa [p₁] using hne)]
              rw [h0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [← Finset.sum_subset (s₁ := {p₁.1, (p₁.1.2, p₁.1.1)}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (fun h => hdiag (Prod.mk.inj h).1)]
              simp [colVec, h1, p₁, hdiag]
              ring_nf
              rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            · intro q _ hq
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              have hne : ¬((q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) ∨ (q.1 = p₁.1.2 ∧ q.2 = p₁.1.1)) := by
                rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
                · exact hq.1 (Prod.ext h1' h2')
                · exact hq.2 (Prod.ext h1' h2')
              simp [colVec, h1, p₁, hdiag, hne]
        · rw [if_neg heq]
          have hpne : p₁.1 ≠ p₂.1 := by
            intro h
            apply heq
            have h' : (⟨c₁.1, h1⟩ : Fin (k * (k + 1) / 2)) = ⟨c₂.1, h2⟩ :=
              es.injective (Subtype.ext h)
            exact Fin.ext (by have := congrArg Fin.val h'; exact this)
          have hp1le : p₁.1.1 ≤ p₁.1.2 := (Finset.mem_filter.mp p₁.2).2
          have hp2le : p₂.1.1 ≤ p₂.1.2 := (Finset.mem_filter.mp p₂.2).2
          apply Finset.sum_eq_zero
          intro q _
          by_cases hq1 : (q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) ∨ (q.1 = p₁.1.2 ∧ q.2 = p₁.1.1)
          · have hq2 : ¬((q.1 = p₂.1.1 ∧ q.2 = p₂.1.2) ∨ (q.1 = p₂.1.2 ∧ q.2 = p₂.1.1)) := by
              rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases hq1 with ⟨c, d⟩ | ⟨c, d⟩ <;>
                (have h1' := congrArg Fin.val (c.symm.trans a);
                 have h2' := congrArg Fin.val (d.symm.trans b);
                 have hle1 : p₁.1.1.val ≤ p₁.1.2.val := hp1le;
                 have hle2 : p₂.1.1.val ≤ p₂.1.2.val := hp2le;
                 exact hpne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
            have h0 : colVec c₂ ![q.1, q.2] = 0 := by
              simp [colVec, h2]
              split_ifs <;> first | rfl | (exfalso; exact hq2 ‹_›) | (exfalso; exact hq2 (Or.inl ‹_›))
            rw [h0, mul_zero]
          · have h0 : colVec c₁ ![q.1, q.2] = 0 := by
              simp [colVec, h1]
              split_ifs <;> first | rfl | (exfalso; exact hq1 ‹_›) | (exfalso; exact hq1 (Or.inl ‹_›))
            rw [h0, zero_mul]
      · have hne : c₁ ≠ c₂ := fun h => h2 (h ▸ h1)
        rw [if_neg hne]
        let p₁ := es ⟨c₁.1, h1⟩
        let p₂ := et ⟨c₂.1 - k * (k + 1) / 2, by omega⟩
        have hp2lt : p₂.1.2 < p₂.1.1 := (Finset.mem_filter.mp p₂.2).2
        rw [← Finset.sum_subset (s₁ := {p₂.1, (p₂.1.2, p₂.1.1)}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (fun h => ne_of_gt hp2lt (Prod.mk.inj h).1)]
          have hsym : colVec c₁ ![p₂.1.2, p₂.1.1] = colVec c₁ ![p₂.1.1, p₂.1.2] := by
            have hs' := hswap c₁ ![p₂.1.1, p₂.1.2]
            rw [if_pos h1, one_mul] at hs'
            rw [← hs']
            congr 1
          have h2a : colVec c₂ ![p₂.1.1, p₂.1.2] = 1 / Real.sqrt 2 := by
            simp [colVec, h2, p₂]
          have h2b : colVec c₂ ![p₂.1.2, p₂.1.1] = -1 / Real.sqrt 2 := by
            simp [colVec, h2, p₂, ne_of_lt hp2lt]
          rw [hsym, h2a, h2b]
          ring
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          have hq1 : ¬(q.1 = p₂.1.1 ∧ q.2 = p₂.1.2) := fun h => hq.1 (Prod.ext h.1 h.2)
          have hq2 : ¬(q.1 = p₂.1.2 ∧ q.2 = p₂.1.1) := fun h => hq.2 (Prod.ext h.1 h.2)
          simp [colVec, h2, p₂, hq1, hq2]
    · by_cases h2 : c₂.1 < k * (k + 1) / 2
      · have hne : c₁ ≠ c₂ := fun h => h1 (h ▸ h2)
        rw [if_neg hne]
        let p₁ := et ⟨c₁.1 - k * (k + 1) / 2, by omega⟩
        have hp1lt : p₁.1.2 < p₁.1.1 := (Finset.mem_filter.mp p₁.2).2
        rw [← Finset.sum_subset (s₁ := {p₁.1, (p₁.1.2, p₁.1.1)}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (fun h => ne_of_gt hp1lt (Prod.mk.inj h).1)]
          have hsym : colVec c₂ ![p₁.1.2, p₁.1.1] = colVec c₂ ![p₁.1.1, p₁.1.2] := by
            have hs' := hswap c₂ ![p₁.1.1, p₁.1.2]
            rw [if_pos h2, one_mul] at hs'
            rw [← hs']
            congr 1
          have h1a : colVec c₁ ![p₁.1.1, p₁.1.2] = 1 / Real.sqrt 2 := by
            simp [colVec, h1, p₁]
          have h1b : colVec c₁ ![p₁.1.2, p₁.1.1] = -1 / Real.sqrt 2 := by
            simp [colVec, h1, p₁, ne_of_lt hp1lt]
          rw [hsym, h1a, h1b]
          ring
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          have hq1 : ¬(q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) := fun h => hq.1 (Prod.ext h.1 h.2)
          have hq2 : ¬(q.1 = p₁.1.2 ∧ q.2 = p₁.1.1) := fun h => hq.2 (Prod.ext h.1 h.2)
          simp [colVec, h1, p₁, hq1, hq2]
      · let p₁ := et ⟨c₁.1 - k * (k + 1) / 2, by omega⟩
        let p₂ := et ⟨c₂.1 - k * (k + 1) / 2, by omega⟩
        have hp1lt : p₁.1.2 < p₁.1.1 := (Finset.mem_filter.mp p₁.2).2
        have hp2lt : p₂.1.2 < p₂.1.1 := (Finset.mem_filter.mp p₂.2).2
        by_cases heq : c₁ = c₂
        · subst heq
          rw [if_pos rfl]
          rw [← Finset.sum_subset (s₁ := {p₁.1, (p₁.1.2, p₁.1.1)}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (fun h => ne_of_gt hp1lt (Prod.mk.inj h).1)]
            simp [colVec, h1, p₁, ne_of_lt hp1lt]
            ring_nf
            rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          · intro q _ hq
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            have hq1 : ¬(q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) := fun h => hq.1 (Prod.ext h.1 h.2)
            have hq2 : ¬(q.1 = p₁.1.2 ∧ q.2 = p₁.1.1) := fun h => hq.2 (Prod.ext h.1 h.2)
            simp [colVec, h1, p₁, hq1, hq2]
        · rw [if_neg heq]
          have hpne : p₁.1 ≠ p₂.1 := by
            intro h
            apply heq
            have h' : (⟨c₁.1 - k * (k + 1) / 2, by omega⟩ : Fin (k * k - k * (k + 1) / 2)) =
                ⟨c₂.1 - k * (k + 1) / 2, by omega⟩ :=
              et.injective (Subtype.ext h)
            exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
          apply Finset.sum_eq_zero
          intro q _
          by_cases hq1 : (q.1 = p₁.1.1 ∧ q.2 = p₁.1.2) ∨ (q.1 = p₁.1.2 ∧ q.2 = p₁.1.1)
          · have hq2 : ¬((q.1 = p₂.1.1 ∧ q.2 = p₂.1.2) ∨ (q.1 = p₂.1.2 ∧ q.2 = p₂.1.1)) := by
              rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rcases hq1 with ⟨c, d⟩ | ⟨c, d⟩
              · exact hpne (Prod.ext (c.symm.trans a) (d.symm.trans b))
              · exact not_lt_of_gt hp2lt (by rw [← a, ← b, d, c]; exact hp1lt)
              · exact not_lt_of_gt hp1lt (by rw [← c, ← d, b, a]; exact hp2lt)
              · exact hpne (Prod.ext (d.symm.trans b) (c.symm.trans a))
            have h0 : colVec c₂ ![q.1, q.2] = 0 := by
              simp [colVec, h2]; split_ifs <;> first | rfl | (exfalso; exact hq2 (Or.inl ‹_›)) | (exfalso; exact hq2 (Or.inr ‹_›))
            rw [h0, mul_zero]
          · have h0 : colVec c₁ ![q.1, q.2] = 0 := by
              simp [colVec, h1]; split_ifs <;> first | rfl | (exfalso; exact hq1 (Or.inl ‹_›)) | (exfalso; exact hq1 (Or.inr ‹_›))
            rw [h0, zero_mul]
  have hUUT : U * Uᵀ = 1 := by
    let e : (Fin 2 → Fin k) ≃ Fin (k * k) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_pi, sq])
    let U' : Matrix (Fin (k * k)) (Fin (k * k)) ℝ := U.submatrix e.symm id
    have hU' : U'ᵀ * U' = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hsum : ∑ l : Fin (k * k), U'ᵀ i l * U' l j =
          ∑ I : Fin 2 → Fin k, Uᵀ i I * U I j :=
        Fintype.sum_equiv e.symm _ _ (fun l => by simp [U'])
      rw [hsum]
      exact congrFun (congrFun hUTU i) j
    have hU'2 : U' * U'ᵀ = 1 := mul_eq_one_comm.mp hU'
    ext I J
    have h := congrFun (congrFun hU'2 (e I)) (e J)
    simpa [U', Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  have hdiagS2 : ∀ i j : Fin (k * k),
      (Uᵀ * permAction k 2 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * U) i j =
        if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0 := by
    intro i j
    have hPU : permAction k 2 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * U =
        Matrix.of fun I c => (if c.1 < k * (k + 1) / 2 then 1 else -1) * colVec c I := by
      ext I c
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (fun m => I (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ m))]
      · simp only [permAction, Matrix.of_apply, ↓reduceIte, one_mul, U]
        exact hswap c I
      · intro K _ hK
        simp only [permAction, Matrix.of_apply, if_neg hK, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_assoc, hPU, Matrix.mul_apply]
    have hUTUij := congrFun (congrFun hUTU i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hUTUij
    calc
      (∑ I : Fin 2 → Fin k, Uᵀ i I * ((if j.1 < k * (k + 1) / 2 then 1 else -1) * colVec j I))
          = (if j.1 < k * (k + 1) / 2 then 1 else -1) *
              ∑ I : Fin 2 → Fin k, Uᵀ i I * U I j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        dsimp only [U, Matrix.of_apply]
        ring
      _ = (if j.1 < k * (k + 1) / 2 then 1 else -1) * (if i = j then 1 else 0) := by rw [hUTUij]
      _ = if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
  have hblock : ∀ (g : Matrix (Fin k) (Fin k) ℝ) (i j : Fin (k * k)),
      (i.val < k * (k + 1) / 2 ∧ k * (k + 1) / 2 ≤ j.val) ∨
      (k * (k + 1) / 2 ≤ i.val ∧ j.val < k * (k + 1) / 2) →
      (Uᵀ * diagAction k 2 g * U) i j = 0 := by
    intro g i j hcond
    let σ := Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩
    let D := Uᵀ * permAction k 2 σ * U
    let M := Uᵀ * diagAction k 2 g * U
    have hcomm : D * M = M * D := by
      dsimp only [D, M]
      calc
        Uᵀ * permAction k 2 σ * U * (Uᵀ * diagAction k 2 g * U)
            = Uᵀ * permAction k 2 σ * (U * Uᵀ) * diagAction k 2 g * U := by
          simp only [Matrix.mul_assoc]
        _ = Uᵀ * (permAction k 2 σ * diagAction k 2 g) * U := by
          rw [hUUT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * (diagAction k 2 g * permAction k 2 σ) * U := by
          rw [diagAction_comm_permAction]
        _ = Uᵀ * diagAction k 2 g * (U * Uᵀ) * permAction k 2 σ * U := by
          rw [hUUT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * diagAction k 2 g * U * (Uᵀ * permAction k 2 σ * U) := by
          simp only [Matrix.mul_assoc]
    have hij := congrFun (congrFun hcomm i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    have hL : (∑ l, D i l * M l j) = (if i.1 < k * (k + 1) / 2 then 1 else -1) * M i j := by
      rw [Finset.sum_eq_single i]
      · dsimp only [D, σ]; rw [hdiagS2 i i, if_pos rfl]
      · intro l _ hl
        dsimp only [D, σ]; rw [hdiagS2 i l, if_neg hl.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ l, M i l * D l j) = M i j * (if j.1 < k * (k + 1) / 2 then 1 else -1) := by
      rw [Finset.sum_eq_single j]
      · dsimp only [D, σ]; rw [hdiagS2 j j, if_pos rfl]
      · intro l _ hl
        dsimp only [D, σ]; rw [hdiagS2 l j, if_neg hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hij
    rcases hcond with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [if_pos hi, if_neg (not_lt_of_ge hj)] at hij
      linarith
    · rw [if_neg (not_lt_of_ge hi), if_pos hj] at hij
      linarith
  exact ⟨U, hUTU, hUUT, hdiagS2, hblock⟩

/-! ### Parts 4 & 5: Explicit `8 × 8` `schurWeylMatrix32` -/

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ I : Fin 3 → Fin 2, f I) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun I => (I 0, I 1, I 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun I => by funext m; fin_cases m <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk]
  ring

set_option maxHeartbeats 800000 in
private lemma part4_orth1 : schurWeylMatrix32ᵀ * schurWeylMatrix32 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin3_fin2]
  fin_cases i <;> fin_cases j <;>
    simp [schurWeylMatrix32] <;>
    ((try ring_nf); (try simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]);
      (try ring_nf); try norm_num)

private lemma part4_orth2 : schurWeylMatrix32 * schurWeylMatrix32ᵀ = 1 := by
  let e : (Fin 3 → Fin 2) ≃ Fin 8 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_pi])
  let U' : Matrix (Fin 8) (Fin 8) ℝ := schurWeylMatrix32.submatrix e.symm id
  have hU' : U'ᵀ * U' = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin 8, U'ᵀ i k * U' k j =
        ∑ I : Fin 3 → Fin 2, schurWeylMatrix32ᵀ i I * schurWeylMatrix32 I j :=
      Fintype.sum_equiv e.symm _ _ (fun k => by simp [U'])
    rw [hsum]
    exact congrFun (congrFun part4_orth1 i) j
  have hU'2 : U' * U'ᵀ = 1 := mul_eq_one_comm.mp hU'
  ext I J
  have h := congrFun (congrFun hU'2 (e I)) (e J)
  simpa [U', Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h

set_option maxHeartbeats 800000 in
private lemma part4_s01 (i j : Fin 8) :
    (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
        schurWeylMatrix32) i j =
      if i = j then (if i.val = 5 ∨ i.val = 7 then -1 else 1) else 0 := by
  have hP : ∀ I : Fin 3 → Fin 2, ∀ c : Fin 8,
      (permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32) I c =
        schurWeylMatrix32 (fun m => I (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ m)) c := by
    intro I c
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun m => I (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ m))]
    · simp [permAction]
    · intro K _ hK; simp only [permAction, Matrix.of_apply, if_neg hK, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hP]
  rw [sum_fin3_fin2]
  fin_cases i <;> fin_cases j <;>
    simp [schurWeylMatrix32, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] <;>
    ((try ring_nf); (try simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]);
      (try ring_nf); try norm_num)

set_option maxHeartbeats 800000 in
private lemma part4_s12 (i j : Fin 8) :
    (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
        schurWeylMatrix32) i j =
      if i = j then
        (if i.val < 4 then 1 else if i.val = 4 ∨ i.val = 6 then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
      else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
              (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then
        Real.sqrt 3 / 2
      else 0 := by
  have hP : ∀ I : Fin 3 → Fin 2, ∀ c : Fin 8,
      (permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) * schurWeylMatrix32) I c =
        schurWeylMatrix32 (fun m => I (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ m)) c := by
    intro I c
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun m => I (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ m))]
    · simp [permAction]
    · intro K _ hK; simp only [permAction, Matrix.of_apply, if_neg hK, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hP]
  rw [sum_fin3_fin2]
  have h26 : (Real.sqrt 2 * Real.sqrt 6)⁻¹ = Real.sqrt 3 / 6 := by
    have hmul : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hmul]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h62 : (Real.sqrt 6)⁻¹ * (Real.sqrt 2)⁻¹ = Real.sqrt 3 / 6 := by
    rw [mul_comm, ← mul_inv, h26]
  fin_cases i <;> fin_cases j <;>
    simp [schurWeylMatrix32, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] <;>
    ((try ring_nf); (try simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      ← mul_inv, h26, h62]);
      (try ring_nf); try norm_num)

private lemma part4_jm2 (i j : Fin 8) :
    (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) i j =
      if i = j then
        (if i.val < 4 then 2 else if i.val = 4 ∨ i.val = 6 then -1 else 1)
      else 0 := by
  have hjm : jucysMurphy 2 3 ⟨2, by omega⟩ =
      permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) +
      permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) := by
    rw [jucysMurphy]
    have hfilt : Finset.univ.filter (fun j : Fin 3 => j < ⟨2, by omega⟩) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by decide
    rw [hfilt, Finset.sum_pair (by decide)]
  have hs02 : Equiv.swap (⟨0, by omega⟩ : Fin 3) ⟨2, by omega⟩ =
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ *
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide
  rw [hjm, Matrix.mul_add, Matrix.add_mul, hs02, permAction_mul, permAction_mul]
  let A := schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32
  let B := schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) * schurWeylMatrix32
  have hconj : schurWeylMatrix32ᵀ *
      (permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
        permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
        permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) * schurWeylMatrix32 =
      A * B * A := by
    dsimp only [A, B]
    calc
      schurWeylMatrix32ᵀ *
          (permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
            permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
            permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) * schurWeylMatrix32
          = schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
            (schurWeylMatrix32 * schurWeylMatrix32ᵀ) *
            permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
            (schurWeylMatrix32 * schurWeylMatrix32ᵀ) *
            permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 := by
        rw [part4_orth2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = A * B * A := by simp only [A, B, Matrix.mul_assoc]
  rw [hconj, Matrix.add_apply]
  have hAB : (A * B * A) i j = A i i * B i j * A j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hk; dsimp only [A]; rw [part4_s01 i k, if_neg hk.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; dsimp only [A]; rw [part4_s01 k j, if_neg hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hAB]
  dsimp only [A, B]
  rw [part4_s01 i i, part4_s01 j j, part4_s12 i j]
  fin_cases i <;> fin_cases j <;> simp <;> ring

set_option maxHeartbeats 800000 in
private lemma part5 (g : Matrix (Fin 2) (Fin 2) ℝ) :
    let M := schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32
    (∀ i j : Fin 8,
      ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) ∨
       ((i.val = 4 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 7)) ∨
       ((i.val = 5 ∨ i.val = 7) ∧ (j.val = 4 ∨ j.val = 6))) →
      M i j = 0) ∧
    M ⟨4, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
    M ⟨4, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    M ⟨6, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
    M ⟨6, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩ ∧
    M ⟨5, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
    M ⟨5, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    M ⟨7, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
    M ⟨7, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  dsimp only
  let M := schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32
  have hcomm_jm : (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) * M =
      M * (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) := by
    dsimp only [M]
    calc
      schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32 *
          (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32)
          = schurWeylMatrix32ᵀ * (jucysMurphy 2 3 ⟨2, by omega⟩ * diagAction 2 3 g) *
            schurWeylMatrix32 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc schurWeylMatrix32, part4_orth2, Matrix.one_mul]
      _ = schurWeylMatrix32ᵀ * (diagAction 2 3 g * jucysMurphy 2 3 ⟨2, by omega⟩) *
            schurWeylMatrix32 := by rw [jucysMurphy_comm_diagAction]
      _ = (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) *
          (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc schurWeylMatrix32, part4_orth2, Matrix.one_mul]
  have hblock : ∀ i j : Fin 8,
      ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) ∨
       ((i.val = 4 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 7)) ∨
       ((i.val = 5 ∨ i.val = 7) ∧ (j.val = 4 ∨ j.val = 6))) →
      M i j = 0 := by
    intro i j hcond
    have hij := congrFun (congrFun hcomm_jm i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    have hL : (∑ k, (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) i k * M k j) =
        (if i.val < 4 then 2 else if i.val = 4 ∨ i.val = 6 then -1 else 1) * M i j := by
      rw [Finset.sum_eq_single i]
      · rw [part4_jm2 i i, if_pos rfl]
      · intro k _ hk; rw [part4_jm2 i k, if_neg hk.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ k, M i k * (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) k j) =
        M i j * (if j.val < 4 then 2 else if j.val = 4 ∨ j.val = 6 then -1 else 1) := by
      rw [Finset.sum_eq_single j]
      · rw [part4_jm2 j j, if_pos rfl]
      · intro k _ hk; rw [part4_jm2 k j, if_neg hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hij
    fin_cases i <;> fin_cases j <;> simp at hcond hij ⊢ <;> linarith
  have hMentry : ∀ i j : Fin 8,
      M i j = ∑ I : Fin 3 → Fin 2, ∑ J : Fin 3 → Fin 2,
        schurWeylMatrix32 I i * (g (I 0) (J 0) * g (I 1) (J 1) * g (I 2) (J 2)) *
          schurWeylMatrix32 J j := by
    intro i j
    dsimp only [M]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    simp only [Matrix.transpose_apply, diagAction, Matrix.of_apply, Fin.prod_univ_three]
  have hdet : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  refine ⟨hblock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [show schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32 = M from rfl, hMentry, hdet, sum_fin3_fin2]; simp_rw [sum_fin3_fin2];
      simp [schurWeylMatrix32];
      ring_nf;
      (try simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]);
      ring)

/-! ### Parts 6 & 7: Symmetrizer, antisymmetrizer, `proj21`, and dimension traces -/

private lemma symProjector_transpose (k n : ℕ) : (symProjector k n)ᵀ = symProjector k n := by
  rw [symProjector, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  simp_rw [permAction_transpose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)

private lemma symProjector_mul_self (k n : ℕ) :
    symProjector k n * symProjector k n = symProjector k n := by
  rw [symProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      permAction k n σ * ∑ τ : Equiv.Perm (Fin n), permAction k n τ =
        ∑ τ : Equiv.Perm (Fin n), permAction k n τ := by
    intro σ
    rw [Finset.mul_sum]
    simp_rw [← permAction_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma symProjector_comm_diag (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    symProjector k n * diagAction k n g = diagAction k n g * symProjector k n := by
  rw [symProjector, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact (diagAction_comm_permAction k n g σ).symm

private lemma altProjector_transpose (k n : ℕ) : (altProjector k n)ᵀ = altProjector k n := by
  rw [altProjector, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  simp_rw [Matrix.transpose_smul, permAction_transpose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun σ => by
    simp [Equiv.Perm.sign_inv])

private lemma altProjector_mul_self (k n : ℕ) :
    altProjector k n * altProjector k n = altProjector k n := by
  rw [altProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ) *
        (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
        ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ := by
    intro σ
    rw [Finset.mul_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ) *
          (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
        ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ) := by
      intro τ
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← permAction_mul, map_mul,
        Units.val_mul, Int.cast_mul]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma altProjector_comm_diag (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    altProjector k n * diagAction k n g = diagAction k n g * altProjector k n := by
  rw [altProjector, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Matrix.smul_mul, Matrix.mul_smul, diagAction_comm_permAction]

private lemma symProjector_mul_altProjector (k n : ℕ) (hn : 2 ≤ n) :
    symProjector k n * altProjector k n = 0 := by
  rw [symProjector, altProjector, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
  have hsum0 : (∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign τ : ℤ) : ℝ)) = 0 := by
    let t : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have ht : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap (by simp)
    have hshift : (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ)) =
        ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (t * τ) : ℤ) : ℝ) :=
      (Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)).symm
    have hneg : (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (t * τ) : ℤ) : ℝ)) =
        -(∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      rw [map_mul, ht, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, Int.cast_neg]
    linarith
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      permAction k n σ *
        (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ := by
    intro σ
    rw [Finset.mul_sum, Finset.smul_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        permAction k n σ * (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            (((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ)) := by
      intro τ
      rw [Matrix.mul_smul, ← permAction_mul, smul_smul, map_mul, Units.val_mul, Int.cast_mul,
        ← mul_assoc]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsq, one_mul]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  simp_rw [hinner, ← Finset.sum_smul, hsum0, zero_smul, smul_zero]

private lemma altProjector_mul_symProjector (k n : ℕ) (hn : 2 ≤ n) :
    altProjector k n * symProjector k n = 0 := by
  have h := congrArg Matrix.transpose (symProjector_mul_altProjector k n hn)
  rw [Matrix.transpose_mul, symProjector_transpose, altProjector_transpose, Matrix.transpose_zero] at h
  exact h

private lemma trace_symProjector (k n : ℕ) (hk : 1 ≤ k) :
    Matrix.trace (symProjector k n) = (Nat.choose (k + n - 1) n : ℝ) := by
  classical
  letI : MulAction (Equiv.Perm (Fin n)) (Fin n → Fin k) :=
    { smul := fun σ I => fun m => I (σ⁻¹ m)
      one_smul := fun I => rfl
      mul_smul := fun _ _ _ => rfl }
  have htr : Matrix.trace (symProjector k n) =
      ((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), (Fintype.card (MulAction.fixedBy (Fin n → Fin k) σ) : ℝ) := by
    rw [symProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, permAction, Matrix.of_apply]
    rw [Finset.sum_boole]
    congr 1
    rw [Fintype.card_subtype]
    congr 1
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hI
      change (fun m => I (σ⁻¹ m)) = I
      funext m
      have := congrFun hI (σ⁻¹ m)
      simpa using this
    · intro hI
      funext m
      have := congrFun hI (σ m)
      change I (σ⁻¹ (σ m)) = I (σ m) at this
      simpa using this
  rw [htr]
  have hburn : (∑ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Fin n → Fin k) σ)) =
      Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin n → Fin k)) *
        Fintype.card (Equiv.Perm (Fin n)) :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Fin n → Fin k)
  have hburnR : (∑ σ : Equiv.Perm (Fin n), (Fintype.card (MulAction.fixedBy (Fin n → Fin k) σ) : ℝ)) =
      (Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin n → Fin k)) : ℝ) *
        (Nat.factorial n : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hburn
    simpa [Fintype.card_perm, Fintype.card_fin] using h
  rw [hburnR]
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_comm (Fintype.card _ : ℝ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  congr 1
  -- Bijection between orbits of S_n on (Fin n → Fin k) and Sym (Fin k) n
  have horb_card : Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin n → Fin k)) =
      Fintype.card (Sym (Fin k) n) := by
    let toSym : (Fin n → Fin k) → Sym (Fin k) n :=
      fun I => ⟨Finset.univ.val.map I, by simp⟩
    have hinv : ∀ (I J : Fin n → Fin k),
        MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → Fin k) I J ↔ toSym I = toSym J := by
      intro I J
      constructor
      · rintro ⟨σ, rfl⟩
        apply Subtype.ext
        change Finset.univ.val.map (fun m => J (σ⁻¹ m)) = Finset.univ.val.map J
        rw [← Function.comp_def, ← Multiset.map_map]
        congr 1
        exact congrArg Finset.val (Finset.map_univ_equiv σ⁻¹)
      · intro h
        have hcnt : ∀ c : Fin k, (Finset.univ.filter (fun m => I m = c)).card =
            (Finset.univ.filter (fun m => J m = c)).card := by
          intro c
          have hc := congrArg (fun s : Sym (Fin k) n => Multiset.count c s.1) h
          simp only [toSym, Multiset.count_map] at hc
          change (Multiset.filter (fun a => I a = c) Finset.univ.val).card =
            (Multiset.filter (fun a => J a = c) Finset.univ.val).card
          simpa [eq_comm] using hc
        have hfib : ∀ c : Fin k, Nonempty ({m : Fin n // I m = c} ≃ {m : Fin n // J m = c}) := by
          intro c
          exact Fintype.card_eq.mp (by simpa [Fintype.card_subtype] using hcnt c)
        let e : ∀ c : Fin k, {m : Fin n // I m = c} ≃ {m : Fin n // J m = c} :=
          fun c => Classical.choice (hfib c)
        let σ : Equiv.Perm (Fin n) :=
          (Equiv.sigmaFiberEquiv I).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv J))
        refine ⟨σ⁻¹, ?_⟩
        funext m
        change J (σ m) = I m
        have hmem := (e (I m) ⟨m, rfl⟩).2
        simpa [σ, Equiv.sigmaFiberEquiv] using hmem
    have hsurj : Function.Surjective toSym := by
      intro ⟨s, hs⟩
      obtain ⟨l, rfl⟩ := Quotient.exists_rep s
      have hlen : l.length = n := by simpa using hs
      refine ⟨fun m => l[m.1]'(by omega), ?_⟩
      apply Subtype.ext
      change Finset.univ.val.map (fun m : Fin n => l[m.1]'(by omega)) = Multiset.ofList l
      have hfin : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := rfl
      rw [hfin, Multiset.map_coe]
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp
    let qEquiv : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin n → Fin k) ≃ Sym (Fin k) n :=
      Equiv.ofBijective
        (Quotient.lift toSym (fun I J h => (hinv I J).mp h))
        ⟨by
          intro a b hab
          obtain ⟨I, rfl⟩ := Quotient.exists_rep a
          obtain ⟨J, rfl⟩ := Quotient.exists_rep b
          exact Quotient.sound ((hinv I J).mpr hab),
         by
          intro s
          rcases hsurj s with ⟨I, rfl⟩
          exact ⟨Quotient.mk _ I, rfl⟩⟩
    exact Fintype.card_congr qEquiv
  rw [horb_card, Sym.card_sym_eq_choose, Fintype.card_fin]

private lemma trace_altProjector (k n : ℕ) :
    Matrix.trace (altProjector k n) = (Nat.choose k n : ℝ) := by
  classical
  rw [altProjector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ I : Fin n → Fin k,
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * permAction k n σ I I) =
        if Function.Injective I then 1 else 0 := by
    intro I
    by_cases hinj : Function.Injective I
    · rw [if_pos hinj, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp [permAction]
      · intro σ _ hσ
        have hne : I ≠ fun m => I (σ m) := by
          intro h
          apply hσ
          exact Equiv.ext fun m => (hinj (congrFun h m)).symm
        simp [permAction, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hinj]
      have hex : ∃ a b : Fin n, a ≠ b ∧ I a = I b := by
        by_contra hall
        push Not at hall
        apply hinj
        intro a b hab
        by_contra hne
        exact hall a b hne hab
      rcases hex with ⟨a, b, hab, hIab⟩
      let t : Equiv.Perm (Fin n) := Equiv.swap a b
      have ht : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap hab
      have hIt : ∀ m, I (t m) = I m := by
        intro m
        by_cases hma : m = a
        · subst hma; simp [t, hIab]
        · by_cases hmb : m = b
          · subst hmb; simp [t, hIab]
          · simp [t, Equiv.swap_apply_of_ne_of_ne hma hmb]
      have hshift :
          (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * permAction k n σ I I) =
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (t * σ) : ℤ) : ℝ) * permAction k n (t * σ) I I :=
        (Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)).symm
      have hneg :
          (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (t * σ) : ℤ) : ℝ) * permAction k n (t * σ) I I) =
          -(∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * permAction k n σ I I) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro σ _
        have hp : permAction k n (t * σ) I I = permAction k n σ I I := by
          simp only [permAction, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply, hIt]
        rw [hp, map_mul, ht, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, Int.cast_neg,
          neg_mul]
      linarith
  have hsum_inner : (∑ I : Fin n → Fin k, ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * permAction k n σ I I) =
      ∑ I : Fin n → Fin k, if Function.Injective I then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun I _ => hinner I
  simp_rw [← Finset.mul_sum]
  rw [hsum_inner, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun I : Fin n → Fin k => Function.Injective I)).card =
      Nat.descFactorial k n := by
    rw [← Fintype.card_subtype]
    have heq : Fintype.card {I : Fin n → Fin k // Function.Injective I} =
        Fintype.card (Fin n ↪ Fin k) :=
      Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩
          invFun := fun f => ⟨f, f.injective⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  have hchoose : (Nat.descFactorial k n : ℝ) = (Nat.factorial n : ℝ) * (Nat.choose k n : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k n
    exact_mod_cast h
  rw [hchoose, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

private lemma part6 (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    (proj21 k)ᵀ = proj21 k ∧
    proj21 k * proj21 k = proj21 k ∧
    proj21 k * symProjector k 3 = 0 ∧
    proj21 k * altProjector k 3 = 0 ∧
    proj21 k * diagAction k 3 g = diagAction k 3 g * proj21 k ∧
    6 * Matrix.trace (symProjector k 3) = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) ∧
    3 * Matrix.trace (proj21 k) = 2 * (k : ℝ) * ((k : ℝ) ^ 2 - 1) ∧
    6 * Matrix.trace (altProjector k 3) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  have hsT := symProjector_transpose k 3
  have haT := altProjector_transpose k 3
  have hss := symProjector_mul_self k 3
  have haa := altProjector_mul_self k 3
  have hsa := symProjector_mul_altProjector k 3 (by omega)
  have has := altProjector_mul_symProjector k 3 (by omega)
  have hsd := symProjector_comm_diag k 3 g
  have had := altProjector_comm_diag k 3 g
  have htr_sym : 6 * Matrix.trace (symProjector k 3) = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [symProjector, Matrix.trace]
    · rw [trace_symProjector k 3 hk]
      have hch : 6 * Nat.choose (k + 3 - 1) 3 = k * (k + 1) * (k + 2) := by
        have h1 : k + 3 - 1 = k + 2 := by omega
        rw [h1]
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
        simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.descFactorial_succ,
          Nat.descFactorial_zero, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega,
          Nat.sub_zero] at h2
        linarith
      exact_mod_cast hch
  have htr_alt : 6 * Matrix.trace (altProjector k 3) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rw [trace_altProjector k 3]
    match k with
    | 0 => norm_num
    | 1 => norm_num [Nat.choose]
    | 2 => norm_num [Nat.choose]
    | k + 3 =>
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
      simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.descFactorial_succ,
        Nat.descFactorial_zero, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
        Nat.sub_zero] at h2
      have h2R : ((k + 3) * (k + 2) * (k + 1) : ℝ) = 6 * (Nat.choose (k + 3) 3 : ℝ) := by
        exact_mod_cast (by linarith : (k + 3) * (k + 2) * (k + 1) = 6 * Nat.choose (k + 3) 3)
      push_cast
      linarith
  have htr_1 : Matrix.trace (1 : Matrix (Fin 3 → Fin k) (Fin 3 → Fin k) ℝ) = (k : ℝ) ^ 3 := by
    simp [Matrix.trace, Fintype.card_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_, htr_sym, ?_, htr_alt⟩
  · simp [proj21, hsT, haT]
  · simp only [proj21, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hss, haa, hsa, has, sub_zero]
    abel
  · simp only [proj21, Matrix.sub_mul, Matrix.one_mul, hss, has, sub_self]
  · simp only [proj21, Matrix.sub_mul, Matrix.one_mul, haa, hsa, sub_zero, sub_self]
  · simp only [proj21, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsd, had]
  · dsimp only [proj21]
    rw [Matrix.trace_sub, Matrix.trace_sub, htr_1]
    linarith

/-! ### Part 8: `k = 2` Schur–Weyl dimension identity and Clebsch–Gordan `sl_2` intertwiner -/

private lemma part8a (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1),
      (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) = 2 ^ n := by
  have hZ : (∑ j ∈ Finset.range (n / 2 + 1),
      ((n - 2 * j + 1 : ℕ) : ℤ) *
        ((Nat.choose n j : ℤ) - if j = 0 then 0 else (Nat.choose n (j - 1) : ℤ))) =
      ((2 ^ n : ℕ) : ℤ) := by
    have htele : ∀ m : ℕ, m ≤ n / 2 →
        (∑ j ∈ Finset.range (m + 1),
          ((n - 2 * j + 1 : ℕ) : ℤ) *
            ((Nat.choose n j : ℤ) - if j = 0 then 0 else (Nat.choose n (j - 1) : ℤ))) =
        2 * (∑ j ∈ Finset.range m, (Nat.choose n j : ℤ)) +
          ((n - 2 * m + 1 : ℕ) : ℤ) * (Nat.choose n m : ℤ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : ((n - 2 * m + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * (m : ℤ) + 1 := by omega
        have h2 : ((n - 2 * (m + 1) + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * ((m : ℤ) + 1) + 1 := by omega
        rw [h1, h2]
        ring
    rw [htele (n / 2) le_rfl]
    have hsum_all : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ)) = ((2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← hsum_all]
    have hsym : ∀ m : ℕ, m ≤ n →
        (∑ j ∈ Finset.range m, (Nat.choose n (n - j) : ℤ)) =
          ∑ j ∈ Finset.range m, (Nat.choose n j : ℤ) := by
      intro m hm
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.choose_symm (by have := Finset.mem_range.mp hj; omega)]
    have hsplit : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ)) =
        (∑ j ∈ Finset.range (n / 2), (Nat.choose n j : ℤ)) +
        (∑ j ∈ Finset.range (n + 1 - n / 2), (Nat.choose n (n / 2 + j) : ℤ)) := by
      rw [← Finset.sum_range_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit]
    by_cases heven : n % 2 = 0
    · have hhalf : n - 2 * (n / 2) + 1 = 1 := by omega
      have hlen : n + 1 - n / 2 = n / 2 + 1 := by omega
      rw [hhalf, hlen, Finset.sum_range_succ', add_zero]
      have hrev : (∑ j ∈ Finset.range (n / 2), (Nat.choose n (n / 2 + (j + 1)) : ℤ)) =
          ∑ j ∈ Finset.range (n / 2), (Nat.choose n j : ℤ) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have heq : n / 2 + (n / 2 - 1 - j + 1) = n - j := by omega
        rw [heq, Nat.choose_symm (by omega)]
      rw [hrev]
      push_cast
      ring
    · have hhalf : n - 2 * (n / 2) + 1 = 2 := by omega
      have hlen : n + 1 - n / 2 = n / 2 + 2 := by omega
      rw [hhalf, hlen, Finset.sum_range_succ', Finset.sum_range_succ', add_zero]
      have hmid : Nat.choose n (n / 2 + 1) = Nat.choose n (n / 2) := by
        rw [← Nat.choose_symm (by omega : n / 2 ≤ n)]
        congr 1; omega
      have hrev_odd : (∑ j ∈ Finset.range (n / 2), (Nat.choose n (n / 2 + (j + 1 + 1)) : ℤ)) =
          ∑ j ∈ Finset.range (n / 2), (Nat.choose n j : ℤ) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have heq : n / 2 + (n / 2 - 1 - j + 1 + 1) = n - j := by omega
        rw [heq, Nat.choose_symm (by omega)]
      rw [hmid, hrev_odd]
      push_cast
      ring
  have hcast : ((∑ j ∈ Finset.range (n / 2 + 1),
      (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        ((n - 2 * j + 1 : ℕ) : ℤ) *
          ((Nat.choose n j : ℤ) - if j = 0 then 0 else (Nat.choose n (j - 1) : ℤ)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs with h0
    · simp
    · have hle : Nat.choose n (j - 1) ≤ Nat.choose n j := by
        have hrec := Nat.choose_succ_right_eq n (j - 1)
        rw [show j - 1 + 1 = j by omega] at hrec
        have hjle : j ≤ n - (j - 1) := by omega
        have hjpos : 0 < j := by omega
        nlinarith
      rw [Nat.cast_sub hle]
  exact_mod_cast (hcast.trans hZ)

set_option maxHeartbeats 800000 in
private lemma part8b (d : ℕ) :
    ∃ C : Matrix (Fin (d + 2) × Fin 2) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ,
      Cᵀ * C = 1 ∧ C * Cᵀ = 1 ∧
      Cᵀ * tensorAdd (sl2H (d + 1)) (sl2H 1) * C =
        directSumMat (sl2H (d + 2)) (sl2H d) ∧
      Cᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * C =
        directSumMat (sl2E (d + 2)) (sl2E d) ∧
      Cᵀ * tensorAdd (sl2F (d + 1)) (sl2F 1) * C =
        directSumMat (sl2F (d + 2)) (sl2F d) := by
  let D : ℝ := (d + 2 : ℕ)
  have hDpos : 0 < D := by positivity
  let C : Matrix (Fin (d + 2) × Fin 2) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ :=
    Matrix.of fun p q =>
      match q with
      | Sum.inl m =>
        if p.2 = 0 ∧ p.1.1 = m.1 then Real.sqrt (((d + 2 - m.1 : ℕ) : ℝ) / D)
        else if p.2 = 1 ∧ p.1.1 + 1 = m.1 then Real.sqrt ((m.1 : ℝ) / D)
        else 0
      | Sum.inr m =>
        if p.2 = 0 ∧ p.1.1 = m.1 + 1 then -Real.sqrt (((m.1 + 1 : ℕ) : ℝ) / D)
        else if p.2 = 1 ∧ p.1.1 = m.1 then Real.sqrt (((d + 1 - m.1 : ℕ) : ℝ) / D)
        else 0
  have hCTC : Cᵀ * C = 1 := by
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    cases q₁ with
    | inl m₁ =>
      cases q₂ with
      | inl m₂ =>
        simp only [Sum.inl.injEq]
        by_cases hm : m₁ = m₂
        · subst hm
          rw [if_pos rfl]
          have hsum0 : (∑ i : Fin (d + 2), C (i, 0) (Sum.inl m₁) * C (i, 0) (Sum.inl m₁)) =
              ((d + 2 - m₁.1 : ℕ) : ℝ) / D := by
            by_cases hlt : m₁.1 < d + 2
            · rw [Finset.sum_eq_single (⟨m₁.1, hlt⟩ : Fin (d + 2))]
              · simp only [C, Matrix.of_apply, ↓reduceIte, and_self]
                exact Real.mul_self_sqrt (by positivity)
              · intro i _ hi
                have hne : i.1 ≠ m₁.1 := fun h => hi (Fin.ext h)
                simp [C, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have heq : m₁.1 = d + 2 := by omega
              rw [Finset.sum_eq_zero]
              · simp [heq]
              · intro i _
                have hne : i.1 ≠ m₁.1 := by omega
                simp [C, hne]
          have hsum1 : (∑ i : Fin (d + 2), C (i, 1) (Sum.inl m₁) * C (i, 1) (Sum.inl m₁)) =
              (m₁.1 : ℝ) / D := by
            by_cases h0 : m₁.1 = 0
            · rw [Finset.sum_eq_zero]
              · simp [h0]
              · intro i _
                have hne : i.1 + 1 ≠ m₁.1 := by omega
                simp [C, hne]
            · rw [Finset.sum_eq_single (⟨m₁.1 - 1, by omega⟩ : Fin (d + 2))]
              · simp only [C, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, false_and,
                  ↓reduceIte, true_and, show m₁.1 - 1 + 1 = m₁.1 by omega]
                exact Real.mul_self_sqrt (by positivity)
              · intro i _ hi
                have hne : i.1 + 1 ≠ m₁.1 := fun h => hi (Fin.ext (by dsimp; omega))
                simp [C, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [Fin.sum_univ_two, Matrix.transpose_apply]
          rw [Finset.sum_add_distrib, hsum0, hsum1, ← add_div]
          have hnum : ((d + 2 - m₁.1 : ℕ) : ℝ) + (m₁.1 : ℝ) = D := by
            dsimp only [D]; norm_cast; omega
          rw [hnum, div_self (ne_of_gt hDpos)]
        · rw [if_neg hm]
          have hne : m₁.1 ≠ m₂.1 := fun h => hm (Fin.ext h)
          apply Finset.sum_eq_zero
          intro i _
          rw [Fin.sum_univ_two]
          simp only [Matrix.transpose_apply, C, Matrix.of_apply,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
            true_and, false_and, ↓reduceIte]
          split_ifs <;> first | (exfalso; omega) | ring
      | inr m₂ =>
        rw [if_neg (by simp)]
        simp_rw [Fin.sum_univ_two, Matrix.transpose_apply]
        by_cases heq : m₁.1 = m₂.1 + 1
        · rw [Finset.sum_add_distrib]
          have h0 : (∑ i : Fin (d + 2), C (i, 0) (Sum.inl m₁) * C (i, 0) (Sum.inr m₂)) =
              -Real.sqrt (((d + 1 - m₂.1 : ℕ) : ℝ) / D) * Real.sqrt (((m₂.1 + 1 : ℕ) : ℝ) / D) := by
            rw [Finset.sum_eq_single (⟨m₂.1 + 1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, ↓reduceIte, and_self, heq,
                show d + 2 - (m₂.1 + 1) = d + 1 - m₂.1 by omega]
              ring
            · intro i _ hi
              have hne : i.1 ≠ m₂.1 + 1 := fun h => hi (Fin.ext h)
              simp [C, heq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : (∑ i : Fin (d + 2), C (i, 1) (Sum.inl m₁) * C (i, 1) (Sum.inr m₂)) =
              Real.sqrt (((m₂.1 + 1 : ℕ) : ℝ) / D) * Real.sqrt (((d + 1 - m₂.1 : ℕ) : ℝ) / D) := by
            rw [Finset.sum_eq_single (⟨m₂.1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, false_and,
                ↓reduceIte, true_and, heq]
            · intro i _ hi
              have hne : i.1 ≠ m₂.1 := fun h => hi (Fin.ext h)
              simp [C, heq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [h0, h1]; ring
        · apply Finset.sum_eq_zero
          intro i _
          simp only [C, Matrix.of_apply]
          split_ifs <;> first | (exfalso; omega) | ring
    | inr m₁ =>
      cases q₂ with
      | inl m₂ =>
        rw [if_neg (by simp)]
        simp_rw [Fin.sum_univ_two, Matrix.transpose_apply]
        by_cases heq : m₂.1 = m₁.1 + 1
        · rw [Finset.sum_add_distrib]
          have h0 : (∑ i : Fin (d + 2), C (i, 0) (Sum.inr m₁) * C (i, 0) (Sum.inl m₂)) =
              -Real.sqrt (((m₁.1 + 1 : ℕ) : ℝ) / D) * Real.sqrt (((d + 1 - m₁.1 : ℕ) : ℝ) / D) := by
            rw [Finset.sum_eq_single (⟨m₁.1 + 1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, ↓reduceIte, and_self, heq,
                show d + 2 - (m₁.1 + 1) = d + 1 - m₁.1 by omega]
            · intro i _ hi
              have hne : i.1 ≠ m₁.1 + 1 := fun h => hi (Fin.ext h)
              simp [C, heq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : (∑ i : Fin (d + 2), C (i, 1) (Sum.inr m₁) * C (i, 1) (Sum.inl m₂)) =
              Real.sqrt (((d + 1 - m₁.1 : ℕ) : ℝ) / D) * Real.sqrt (((m₁.1 + 1 : ℕ) : ℝ) / D) := by
            rw [Finset.sum_eq_single (⟨m₁.1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, false_and,
                ↓reduceIte, true_and, heq]
            · intro i _ hi
              have hne : i.1 ≠ m₁.1 := fun h => hi (Fin.ext h)
              simp [C, heq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [h0, h1]; ring
        · apply Finset.sum_eq_zero
          intro i _
          simp only [C, Matrix.of_apply]
          split_ifs <;> first | (exfalso; omega) | ring
      | inr m₂ =>
        simp only [Sum.inr.injEq]
        by_cases hm : m₁ = m₂
        · subst hm
          rw [if_pos rfl]
          simp_rw [Fin.sum_univ_two, Matrix.transpose_apply]
          rw [Finset.sum_add_distrib]
          have h0 : (∑ i : Fin (d + 2), C (i, 0) (Sum.inr m₁) * C (i, 0) (Sum.inr m₁)) =
              ((m₁.1 + 1 : ℕ) : ℝ) / D := by
            rw [Finset.sum_eq_single (⟨m₁.1 + 1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, ↓reduceIte, and_self, neg_mul_neg]
              exact Real.mul_self_sqrt (by positivity)
            · intro i _ hi
              have hne : i.1 ≠ m₁.1 + 1 := fun h => hi (Fin.ext h)
              simp [C, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : (∑ i : Fin (d + 2), C (i, 1) (Sum.inr m₁) * C (i, 1) (Sum.inr m₁)) =
              ((d + 1 - m₁.1 : ℕ) : ℝ) / D := by
            rw [Finset.sum_eq_single (⟨m₁.1, by omega⟩ : Fin (d + 2))]
            · simp only [C, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, false_and,
                ↓reduceIte, true_and]
              exact Real.mul_self_sqrt (by positivity)
            · intro i _ hi
              have hne : i.1 ≠ m₁.1 := fun h => hi (Fin.ext h)
              simp [C, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0, h1, ← add_div]
          have hnum : ((m₁.1 + 1 : ℕ) : ℝ) + ((d + 1 - m₁.1 : ℕ) : ℝ) = D := by
            dsimp only [D]; norm_cast; omega
          rw [hnum, div_self (ne_of_gt hDpos)]
        · rw [if_neg hm]
          have hne : m₁.1 ≠ m₂.1 := fun h => hm (Fin.ext h)
          apply Finset.sum_eq_zero
          intro i _
          rw [Fin.sum_univ_two]
          simp only [Matrix.transpose_apply, C, Matrix.of_apply,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
            true_and, false_and, ↓reduceIte]
          split_ifs <;> first | (exfalso; omega) | ring
  have hCCT : C * Cᵀ = 1 := by
    let e : (Fin (d + 2) × Fin 2) ≃ (Fin (d + 3) ⊕ Fin (d + 1)) :=
      Fintype.equivOfCardEq (by simp; omega)
    let C' : Matrix (Fin (d + 3) ⊕ Fin (d + 1)) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ :=
      C.submatrix e.symm id
    have hC' : C'ᵀ * C' = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hsum : ∑ k : Fin (d + 3) ⊕ Fin (d + 1), C'ᵀ i k * C' k j =
          ∑ p : Fin (d + 2) × Fin 2, Cᵀ i p * C p j := by
        exact Fintype.sum_equiv e.symm _ _ (fun k => by simp [C'])
      rw [hsum]
      exact congrFun (congrFun hCTC i) j
    have hC'2 : C' * C'ᵀ = 1 := mul_eq_one_comm.mp hC'
    ext p q
    have h := congrFun (congrFun hC'2 (e p)) (e q)
    simpa [C', Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  have hH : Cᵀ * tensorAdd (sl2H (d + 1)) (sl2H 1) * C = directSumMat (sl2H (d + 2)) (sl2H d) := by
    have hHC : tensorAdd (sl2H (d + 1)) (sl2H 1) * C = C * directSumMat (sl2H (d + 2)) (sl2H d) := by
      ext p q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · cases q with
          | inl m =>
            simp only [tensorAdd, sl2H, directSumMat, C, Matrix.of_apply, ↓reduceIte]
            split_ifs with h1 h2 <;> try ring
            · rcases h1 with ⟨hp2, hp1⟩
              rw [hp2, hp1]; simp only [Fin.val_zero, Nat.cast_zero]; push_cast; ring
            · rcases h2 with ⟨hp2, hp1⟩
              rw [hp2]; simp only [Fin.val_one, Nat.cast_one]
              have hm_eq : (p.1.1 : ℝ) + 1 = (m.1 : ℝ) := by exact_mod_cast hp1
              push_cast
              have hfac : (1 + (d : ℝ)) - (p.1.1 : ℝ) * 2 - 1 * 2 + 1 = -(m.1 : ℝ) * 2 + (2 + (d : ℝ)) := by linarith
              calc _ = ((1 + (d : ℝ)) - (p.1.1 : ℝ) * 2 - 1 * 2 + 1) * Real.sqrt ((m.1 : ℝ) * D⁻¹) := by ring
                _ = (-(m.1 : ℝ) * 2 + (2 + (d : ℝ))) * Real.sqrt ((m.1 : ℝ) * D⁻¹) := by rw [hfac]
                _ = _ := by ring
          | inr m =>
            simp only [tensorAdd, sl2H, directSumMat, C, Matrix.of_apply, ↓reduceIte]
            split_ifs with h1 h2 <;> try ring
            · rcases h1 with ⟨hp2, hp1⟩
              rw [hp2, hp1]; simp only [Fin.val_zero, Nat.cast_zero]; push_cast; ring
            · rcases h2 with ⟨hp2, hp1⟩
              rw [hp2, hp1]; simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
        · intro q' _ hq'
          have h0 : directSumMat (sl2H (d + 2)) (sl2H d) q' q = 0 := by
            cases q <;> cases q' <;> simp [directSumMat, sl2H]
            · exact fun h => absurd (congrArg Sum.inl h) hq'
            · exact fun h => absurd (congrArg Sum.inr h) hq'
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p' _ hp'
        have h0 : tensorAdd (sl2H (d + 1)) (sl2H 1) p p' = 0 := by
          simp only [tensorAdd, sl2H, Matrix.of_apply]
          by_cases h1 : p.1 = p'.1
          · have h2 : p.2 ≠ p'.2 := fun h => hp' (Prod.ext h1 h).symm
            simp [h1, h2]
          · simp [h1]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_assoc, hHC, ← Matrix.mul_assoc, hCTC, Matrix.one_mul]
  have hE : Cᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * C = directSumMat (sl2E (d + 2)) (sl2E d) := by
    have hEC : tensorAdd (sl2E (d + 1)) (sl2E 1) * C = C * directSumMat (sl2E (d + 2)) (sl2E d) := by
      ext ⟨i, s⟩ q
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hLHS : (∑ p' : Fin (d + 2) × Fin 2, tensorAdd (sl2E (d + 1)) (sl2E 1) (i, s) p' * C p' q) =
          (if h : i.1 + 1 < d + 2 then
            Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((d + 1 - i.1 : ℕ) : ℝ)) * C (⟨i.1 + 1, h⟩, s) q
          else 0) +
          (if s = 0 then C (i, 1) q else 0) := by
        rw [Fintype.sum_prod_type]
        have h1 : (∑ i' : Fin (d + 2), ∑ s' : Fin 2,
            tensorAdd (sl2E (d + 1)) (sl2E 1) (i, s) (i', s') * C (i', s') q) =
            (∑ i' : Fin (d + 2), sl2E (d + 1) i i' * C (i', s) q) +
            (∑ s' : Fin 2, sl2E 1 s s' * C (i, s') q) := by
          simp only [tensorAdd, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl
            intro i' _
            rw [Finset.sum_eq_single s]
            · simp
            · intro s' _ hs'; simp [hs'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'; simp [hi'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        congr 1
        · by_cases hlt : i.1 + 1 < d + 2
          · rw [dif_pos hlt, Finset.sum_eq_single (⟨i.1 + 1, hlt⟩ : Fin (d + 2))]
            · simp only [sl2E, Matrix.of_apply, ↓reduceIte]
              congr 2
              rw [show d + 1 + 1 - (i.1 + 1) = d + 1 - i.1 by omega]
            · intro i' _ hi'
              have hne : i.1 + 1 ≠ i'.1 := fun h => hi' (Fin.ext h.symm)
              simp [sl2E, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg hlt, Finset.sum_eq_zero]
            intro i' _
            have hne : i.1 + 1 ≠ i'.1 := by omega
            simp [sl2E, hne]
        · fin_cases s
          · simp [sl2E, Fin.sum_univ_two]; norm_num
          · simp [sl2E, Fin.sum_univ_two]
      rw [hLHS]
      cases q with
      | inl m =>
        have hRHS : (∑ q' : Fin (d + 3) ⊕ Fin (d + 1), C (i, s) q' * directSumMat (sl2E (d + 2)) (sl2E d) q' (Sum.inl m)) =
            if h : 0 < m.1 then
              C (i, s) (Sum.inl ⟨m.1 - 1, by omega⟩) *
                Real.sqrt ((m.1 : ℝ) * ((d + 3 - m.1 : ℕ) : ℝ))
            else 0 := by
          rw [Fintype.sum_sum_type]
          have h2 : (∑ x : Fin (d + 1), C (i, s) (Sum.inr x) *
              directSumMat (sl2E (d + 2)) (sl2E d) (Sum.inr x) (Sum.inl m)) = 0 := by
            simp [directSumMat]
          rw [h2, add_zero]
          by_cases h0 : 0 < m.1
          · rw [dif_pos h0, Finset.sum_eq_single (⟨m.1 - 1, by omega⟩ : Fin (d + 3))]
            · simp only [directSumMat, sl2E, Matrix.of_apply, show m.1 - 1 + 1 = m.1 by omega, ↓reduceIte]
            · intro x _ hx
              have hne : x.1 + 1 ≠ m.1 := fun h => hx (Fin.ext (by dsimp; omega))
              simp [directSumMat, sl2E, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg h0, Finset.sum_eq_zero]
            intro x _
            have hne : x.1 + 1 ≠ m.1 := by omega
            simp [directSumMat, sl2E, hne]
        rw [hRHS]
        have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
        rcases hs with rfl | rfl
        · by_cases hm : m.1 = i.1 + 1
          · have h0 : 0 < m.1 := by omega
            have hlt : i.1 + 1 < d + 2 ∨ i.1 + 1 = d + 2 := by omega
            rcases hlt with hlt | heq
            · rw [dif_pos hlt, dif_pos h0]
              simp only [C, Matrix.of_apply, hm, ↓reduceIte, and_self,
                show (1 : Fin 2) ≠ 0 by decide, false_and, true_and,
                show i.1 + 1 - 1 = i.1 by omega,
                show d + 2 - (i.1 + 1) = d + 1 - i.1 by omega,
                show d + 3 - (i.1 + 1) = d + 2 - i.1 by omega]
              have hmul1 : Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((d + 1 - i.1 : ℕ) : ℝ)) *
                  Real.sqrt (((d + 1 - i.1 : ℕ) : ℝ) / D) =
                  ((d + 1 - i.1 : ℕ) : ℝ) * Real.sqrt (((i.1 + 1 : ℕ) : ℝ) / D) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                have hsq : Real.sqrt ((d + 1 - i.1 : ℕ) : ℝ) * Real.sqrt ((d + 1 - i.1 : ℕ) : ℝ) =
                    ((d + 1 - i.1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
                ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
              have hmul2 : Real.sqrt (((d + 2 - i.1 : ℕ) : ℝ) / D) *
                  Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((d + 2 - i.1 : ℕ) : ℝ)) =
                  ((d + 2 - i.1 : ℕ) : ℝ) * Real.sqrt (((i.1 + 1 : ℕ) : ℝ) / D) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
              rw [hmul1, hmul2]
              have hnat : ((d + 1 - i.1 : ℕ) : ℝ) + 1 = ((d + 2 - i.1 : ℕ) : ℝ) := by
                norm_cast; omega
              rw [← hnat]; ring
            · rw [dif_neg (by omega), dif_pos h0]
              simp only [C, Matrix.of_apply, hm, heq, ↓reduceIte, and_self,
                show (1 : Fin 2) ≠ 0 by decide, false_and, true_and,
                show d + 2 - 1 = d + 1 by omega, show d + 3 - (d + 2) = 1 by omega,
                Nat.cast_one, mul_one, zero_add]
              rw [show i.1 = d + 1 by omega]
              simp only [show d + 2 - (d + 1) = 1 by omega, Nat.cast_one, one_div, Real.sqrt_inv, ↓reduceIte]
              rw [Real.sqrt_div (by positivity), div_eq_inv_mul]
          · have h1 : ∀ h : i.1 + 1 < d + 2, C (⟨i.1 + 1, h⟩, 0) (Sum.inl m) = 0 := fun h => by
              simp [C, show i.1 + 1 ≠ m.1 by omega]
            have h2 : C (i, 1) (Sum.inl m) = 0 := by
              simp [C, show i.1 + 1 ≠ m.1 by omega]
            have h3 : ∀ h : 0 < m.1, C (i, 0) (Sum.inl ⟨m.1 - 1, by omega⟩) = 0 := fun h => by
              simp [C, show i.1 ≠ m.1 - 1 by omega]
            by_cases hlt : i.1 + 1 < d + 2 <;> by_cases h0 : 0 < m.1 <;>
              simp [hlt, h0, h1, h2, h3]
        · by_cases hm : m.1 = i.1 + 2
          · have hlt : i.1 + 1 < d + 2 := by omega
            have h0 : 0 < m.1 := by omega
            rw [dif_pos hlt, dif_pos h0]
            simp only [C, Matrix.of_apply, hm, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              false_and, true_and, show i.1 + 2 - 1 = i.1 + 1 by omega,
              show d + 3 - (i.1 + 2) = d + 1 - i.1 by omega, add_zero]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
            ring
          · have h1 : ∀ h : i.1 + 1 < d + 2, C (⟨i.1 + 1, h⟩, 1) (Sum.inl m) = 0 := fun h => by
              simp [C, show i.1 + 1 + 1 ≠ m.1 by omega]
            have h3 : ∀ h : 0 < m.1, C (i, 1) (Sum.inl ⟨m.1 - 1, by omega⟩) = 0 := fun h => by
              simp [C, show i.1 + 1 ≠ m.1 - 1 by omega]
            by_cases hlt : i.1 + 1 < d + 2 <;> by_cases h0 : 0 < m.1 <;>
              simp [hlt, h0, h1, h3]
      | inr m =>
        have hRHS : (∑ q' : Fin (d + 3) ⊕ Fin (d + 1), C (i, s) q' * directSumMat (sl2E (d + 2)) (sl2E d) q' (Sum.inr m)) =
            if h : 0 < m.1 then
              C (i, s) (Sum.inr ⟨m.1 - 1, by omega⟩) *
                Real.sqrt ((m.1 : ℝ) * ((d + 1 - m.1 : ℕ) : ℝ))
            else 0 := by
          rw [Fintype.sum_sum_type]
          have h1 : (∑ x : Fin (d + 3), C (i, s) (Sum.inl x) *
              directSumMat (sl2E (d + 2)) (sl2E d) (Sum.inl x) (Sum.inr m)) = 0 := by
            simp [directSumMat]
          rw [h1, zero_add]
          by_cases h0 : 0 < m.1
          · rw [dif_pos h0, Finset.sum_eq_single (⟨m.1 - 1, by omega⟩ : Fin (d + 1))]
            · simp only [directSumMat, sl2E, Matrix.of_apply, show m.1 - 1 + 1 = m.1 by omega, ↓reduceIte]
            · intro x _ hx
              have hne : x.1 + 1 ≠ m.1 := fun h => hx (Fin.ext (by dsimp; omega))
              simp [directSumMat, sl2E, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg h0, Finset.sum_eq_zero]
            intro x _
            have hne : x.1 + 1 ≠ m.1 := by omega
            simp [directSumMat, sl2E, hne]
        rw [hRHS]
        have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
        rcases hs with rfl | rfl
        · by_cases hm : m.1 = i.1
          · have hlt : i.1 + 1 < d + 2 := by omega
            rw [dif_pos hlt]
            by_cases h0 : 0 < m.1
            · rw [dif_pos h0]
              simp only [C, Matrix.of_apply, hm, ↓reduceIte, and_self,
                show (1 : Fin 2) ≠ 0 by decide, false_and, true_and,
                show i.1 - 1 + 1 = i.1 by omega]
              have hmul1 : Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((d + 1 - i.1 : ℕ) : ℝ)) *
                  (-Real.sqrt (((i.1 + 1 : ℕ) : ℝ) / D)) =
                  -((i.1 + 1 : ℕ) : ℝ) * Real.sqrt (((d + 1 - i.1 : ℕ) : ℝ) / D) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
              have hmul2 : (-Real.sqrt ((i.1 : ℝ) / D)) *
                  Real.sqrt ((i.1 : ℝ) * ((d + 1 - i.1 : ℕ) : ℝ)) =
                  -(i.1 : ℝ) * Real.sqrt (((d + 1 - i.1 : ℕ) : ℝ) / D) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
              rw [hmul1, hmul2]
              push_cast; ring
            · rw [dif_neg h0]
              have hi0 : i.1 = 0 := by omega
              simp only [C, Matrix.of_apply, hm, hi0, ↓reduceIte, and_self,
                show (1 : Fin 2) ≠ 0 by decide, false_and, true_and, Nat.zero_add, Nat.sub_zero,
                Nat.cast_one, one_mul]
              rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one]
              ring
          · have h1 : ∀ h : i.1 + 1 < d + 2, C (⟨i.1 + 1, h⟩, 0) (Sum.inr m) = 0 := fun h => by
              simp [C, show i.1 ≠ m.1 by omega]
            have h2 : C (i, 1) (Sum.inr m) = 0 := by
              simp [C, show i.1 ≠ m.1 by omega]
            have h3 : ∀ h : 0 < m.1, C (i, 0) (Sum.inr ⟨m.1 - 1, by omega⟩) = 0 := fun h => by
              simp [C, show i.1 ≠ m.1 - 1 + 1 by omega]
            by_cases hlt : i.1 + 1 < d + 2 <;> by_cases h0 : 0 < m.1 <;>
              simp [hlt, h0, h1, h2, h3]
        · by_cases hm : m.1 = i.1 + 1
          · have hlt : i.1 + 1 < d + 2 := by omega
            have h0 : 0 < m.1 := by omega
            rw [dif_pos hlt, dif_pos h0]
            simp only [C, Matrix.of_apply, hm, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              false_and, true_and, show i.1 + 1 - 1 = i.1 by omega, add_zero]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
            ring
          · have h1 : ∀ h : i.1 + 1 < d + 2, C (⟨i.1 + 1, h⟩, 1) (Sum.inr m) = 0 := fun h => by
              simp [C, show i.1 + 1 ≠ m.1 by omega]
            have h3 : ∀ h : 0 < m.1, C (i, 1) (Sum.inr ⟨m.1 - 1, by omega⟩) = 0 := fun h => by
              simp [C, show i.1 ≠ m.1 - 1 by omega]
            by_cases hlt : i.1 + 1 < d + 2 <;> by_cases h0 : 0 < m.1 <;>
              simp [hlt, h0, h1, h3]
    rw [Matrix.mul_assoc, hEC, ← Matrix.mul_assoc, hCTC, Matrix.one_mul]
  have hF : Cᵀ * tensorAdd (sl2F (d + 1)) (sl2F 1) * C = directSumMat (sl2F (d + 2)) (sl2F d) := by
    have h1 := congrArg Matrix.transpose hE
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    have htA : (tensorAdd (sl2E (d + 1)) (sl2E 1))ᵀ = tensorAdd (sl2F (d + 1)) (sl2F 1) := by
      ext p q
      simp only [Matrix.transpose_apply, tensorAdd, sl2F, Matrix.of_apply, eq_comm]
    have htD : (directSumMat (sl2E (d + 2)) (sl2E d))ᵀ = directSumMat (sl2F (d + 2)) (sl2F d) := by
      ext x y
      cases x <;> cases y <;> simp [directSumMat, sl2F]
    rw [htA, htD, ← Matrix.mul_assoc] at h1
    exact h1
  exact ⟨C, hCTC, hCCT, hH, hE, hF⟩

end OMA.S_mo_72976_Proof

theorem OMA.solution : type_of% @OMA.S_mo_72976.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro k n
    exact ⟨OMA.S_mo_72976_Proof.permAction_one k n,
      OMA.S_mo_72976_Proof.permAction_mul k n,
      OMA.S_mo_72976_Proof.permAction_orth k n,
      OMA.S_mo_72976_Proof.diagAction_one k n,
      OMA.S_mo_72976_Proof.diagAction_mul k n,
      OMA.S_mo_72976_Proof.diagAction_comm_permAction k n⟩
  · intro k n a b g
    exact ⟨OMA.S_mo_72976_Proof.jucysMurphy_transpose k n a,
      OMA.S_mo_72976_Proof.jucysMurphy_comm_diagAction k n a g,
      OMA.S_mo_72976_Proof.jucysMurphy_comm k n a b⟩
  · exact OMA.S_mo_72976_Proof.part3
  · exact ⟨OMA.S_mo_72976_Proof.part4_orth1,
      OMA.S_mo_72976_Proof.part4_orth2,
      OMA.S_mo_72976_Proof.part4_s01,
      OMA.S_mo_72976_Proof.part4_s12,
      OMA.S_mo_72976_Proof.part4_jm2⟩
  · exact OMA.S_mo_72976_Proof.part5
  · exact OMA.S_mo_72976_Proof.part6
  · intro k n g
    exact ⟨OMA.S_mo_72976_Proof.symProjector_transpose k n,
      OMA.S_mo_72976_Proof.symProjector_mul_self k n,
      OMA.S_mo_72976_Proof.symProjector_comm_diag k n g,
      OMA.S_mo_72976_Proof.altProjector_transpose k n,
      OMA.S_mo_72976_Proof.altProjector_mul_self k n,
      OMA.S_mo_72976_Proof.altProjector_comm_diag k n g,
      OMA.S_mo_72976_Proof.symProjector_mul_altProjector k n,
      OMA.S_mo_72976_Proof.trace_symProjector k n,
      OMA.S_mo_72976_Proof.trace_altProjector k n⟩
  · exact OMA.S_mo_72976_Proof.part8a
  · exact OMA.S_mo_72976_Proof.part8b
