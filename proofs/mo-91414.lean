import OMAStatements.S_mo_91414
import Mathlib
-- Credit: @pankajarm

namespace X269w2B
open OMA.S_mo_91414 Polynomial


abbrev Inv {n : ℕ} (x : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.2 < x p.1)

theorem len_eq {n : ℕ} (x : Equiv.Perm (Fin n)) : coxeterLen x = (Inv x).card := rfl

theorem card_split {α : Type*} [DecidableEq α] (s : Finset α) (e : α) :
    s.card = (s.erase e).card + (if e ∈ s then 1 else 0) := by
  split_ifs with h
  · rw [Finset.card_erase_add_one h]
  · rw [Finset.erase_eq_of_notMem h]; rfl

theorem swap_lt {n : ℕ} (a b p q : Fin n) (hab : b.val = a.val + 1) (hpq : p < q)
    (hne : (p, q) ≠ (a, b)) : Equiv.swap a b p < Equiv.swap a b q := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  have h1 : ¬ (p = a ∧ q = b) := fun h => hne (by rw [h.1, h.2])
  simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at *
  split_ifs <;> omega

theorem len_mul_swap {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1) :
    coxeterLen (x * Equiv.swap a b) + (if x b < x a then 1 else 0) =
      coxeterLen x + (if x a < x b then 1 else 0) := by
  have hlt : a < b := by rw [Fin.lt_iff_val_lt_val]; omega
  rw [len_eq, len_eq, card_split (Inv (x * Equiv.swap a b)) (a, b), card_split (Inv x) (a, b)]
  have e1 : ((a, b) ∈ Inv (x * Equiv.swap a b)) ↔ x a < x b := by
    simp [hlt]
  have e2 : ((a, b) ∈ Inv x) ↔ x b < x a := by simp [hlt]
  have hc : ((Inv (x * Equiv.swap a b)).erase (a, b)).card = ((Inv x).erase (a, b)).card := by
    apply Finset.card_nbij' (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2))
      (fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2))
    · rintro ⟨p, q⟩ hp
      simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_singleton_iff, Equiv.Perm.mul_apply] at hp ⊢
      refine ⟨⟨swap_lt a b p q hab hp.1.1 hp.2, hp.1.2⟩, ?_⟩
      intro h
      simp only [Prod.mk.injEq] at h
      have h1 : p = b := by
        have := congrArg (Equiv.swap a b) h.1; simpa using this
      have h2 : q = a := by
        have := congrArg (Equiv.swap a b) h.2; simpa using this
      have := hp.1.1; rw [h1, h2] at this; exact absurd hlt (not_lt.mpr this.le)
    · rintro ⟨p, q⟩ hp
      simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_singleton_iff, Equiv.Perm.mul_apply] at hp ⊢
      refine ⟨⟨swap_lt a b p q hab hp.1.1 hp.2, by simpa using hp.1.2⟩, ?_⟩
      intro h
      simp only [Prod.mk.injEq] at h
      have h1 : p = b := by
        have := congrArg (Equiv.swap a b) h.1; simpa using this
      have h2 : q = a := by
        have := congrArg (Equiv.swap a b) h.2; simpa using this
      have := hp.1.1; rw [h1, h2] at this; exact absurd hlt (not_lt.mpr this.le)
    · rintro ⟨p, q⟩ _; simp
    · rintro ⟨p, q⟩ _; simp
  rw [hc]
  by_cases h : x a < x b
  · have h' : ¬ x b < x a := not_lt.mpr h.le
    simp [e1.mpr h, mt e2.mp h', h, h']
  · have hne : x a ≠ x b := fun he => by
      have := x.injective he; rw [this] at hlt; exact lt_irrefl _ hlt
    have h' : x b < x a := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    simp [mt e1.mp h, e2.mpr h', h, h']

theorem len_inv {n : ℕ} (x : Equiv.Perm (Fin n)) : coxeterLen x⁻¹ = coxeterLen x := by
  rw [len_eq, len_eq]
  apply Finset.card_nbij' (fun p => (x⁻¹ p.2, x⁻¹ p.1)) (fun p => (x p.2, x p.1))
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩; simpa using hp.1
  · rintro ⟨p, q⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩; simpa using hp.1
  · rintro ⟨p, q⟩ _; simp
  · rintro ⟨p, q⟩ _; simp

/-- the simple reflection as a swap of explicit Fin elements -/
theorem simpleRefl_eq {n : ℕ} (s : Fin (n - 1)) :
    simpleRefl s = Equiv.swap (⟨s.val, by omega⟩ : Fin n) ⟨s.val + 1, by omega⟩ := rfl

theorem right_desc {n : ℕ} (x : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    (x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩ → coxeterLen (x * simpleRefl s) = coxeterLen x + 1) ∧
    (x ⟨s.val + 1, by omega⟩ < x ⟨s.val, by omega⟩ → coxeterLen x = coxeterLen (x * simpleRefl s) + 1) := by
  have h := len_mul_swap x (⟨s.val, by omega⟩ : Fin n) ⟨s.val + 1, by omega⟩ rfl
  rw [← simpleRefl_eq] at h
  constructor
  · intro hl
    rw [if_pos hl, if_neg (not_lt.mpr hl.le), add_zero] at h; exact h
  · intro hl
    rw [if_neg (not_lt.mpr hl.le), if_pos hl, add_zero] at h; exact h.symm

theorem right_desc_iff {n : ℕ} (x : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    coxeterLen x < coxeterLen (x * simpleRefl s) ↔ x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩ := by
  constructor
  · intro h
    by_contra hc
    have hne : x ⟨s.val, by omega⟩ ≠ x ⟨s.val + 1, by omega⟩ := fun he => by
      have := x.injective he; simp [Fin.ext_iff] at this
    have := (right_desc x s).2 (lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne))
    omega
  · intro h; have := (right_desc x s).1 h; omega

theorem inv_simpleRefl {n : ℕ} (s : Fin (n - 1)) : (simpleRefl s)⁻¹ = simpleRefl s := by
  rw [simpleRefl_eq, Equiv.swap_inv]

theorem len_left {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    coxeterLen (simpleRefl s * y) = coxeterLen (y⁻¹ * simpleRefl s) := by
  rw [← len_inv, mul_inv_rev, inv_simpleRefl]

theorem left_desc {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    (y⁻¹ ⟨s.val, by omega⟩ < y⁻¹ ⟨s.val + 1, by omega⟩ → coxeterLen (simpleRefl s * y) = coxeterLen y + 1) ∧
    (y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ → coxeterLen y = coxeterLen (simpleRefl s * y) + 1) := by
  have h := right_desc y⁻¹ s
  rw [len_inv, ← len_left] at h
  exact h

theorem len_left_ne {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    (coxeterLen (simpleRefl s * y) < coxeterLen y ∧
        y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩) ∨
      (coxeterLen y < coxeterLen (simpleRefl s * y) ∧
        y⁻¹ ⟨s.val, by omega⟩ < y⁻¹ ⟨s.val + 1, by omega⟩) := by
  have hne : y⁻¹ ⟨s.val, by omega⟩ ≠ y⁻¹ ⟨s.val + 1, by omega⟩ := fun he => by
      have := y⁻¹.injective he; simp [Fin.ext_iff] at this
  rcases lt_or_gt_of_ne hne with h | h
  · right; have := (left_desc y s).1 h; exact ⟨by omega, h⟩
  · left; have := (left_desc y s).2 h; exact ⟨by omega, h⟩

theorem minrep_iff {n : ℕ} (J : Finset (Fin (n - 1))) (x : Equiv.Perm (Fin n)) :
    IsMinCosetRep J x ↔ ∀ s ∈ J, x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩ := by
  unfold IsMinCosetRep
  exact forall₂_congr (fun s _ => right_desc_iff x s)

theorem deodhar {n : ℕ} (J : Finset (Fin (n - 1))) (y : Equiv.Perm (Fin n)) (s : Fin (n - 1))
    (hy : IsMinCosetRep J y) (hl : coxeterLen (simpleRefl s * y) < coxeterLen y) :
    IsMinCosetRep J (simpleRefl s * y) := by
  have hd : y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ := by
    rcases len_left_ne y s with h | h
    · exact h.2
    · omega
  rw [minrep_iff] at hy ⊢
  intro t ht
  have h1 := hy t ht
  simp only [Equiv.Perm.mul_apply, simpleRefl_eq]
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  set A := y ⟨t.val, by omega⟩ with hA
  set B := y ⟨t.val + 1, by omega⟩ with hB
  have hyA : y⁻¹ A = ⟨t.val, by omega⟩ := by simp [hA]
  have hyB : y⁻¹ B = ⟨t.val + 1, by omega⟩ := by simp [hB]
  have key : ¬ (A = ⟨s.val, by omega⟩ ∧ B = ⟨s.val + 1, by omega⟩) := by
    rintro ⟨e1, e2⟩
    rw [e1] at hyA; rw [e2] at hyB
    rw [hyA, hyB] at hd
    simp [Fin.lt_def] at hd
  split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at * <;>
    omega


theorem len_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [len_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p, q⟩ _ ⟨h1, h2⟩
  simp at h2; exact lt_asymm h1 h2

theorem len_s {n : ℕ} (s : Fin (n - 1)) : coxeterLen (simpleRefl s) = 1 := by
  have := (right_desc (1 : Equiv.Perm (Fin n)) s).1 (by simp [Fin.lt_def])
  rw [one_mul, len_one] at this; exact this

abbrev NN {n : ℕ} (x : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card

theorem split_le {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (i : Fin n) :
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ P a)).card =
      (Finset.univ.filter (fun a : Fin n => a < i ∧ P a)).card + (if P i then 1 else 0) := by
  rw [card_split _ i]
  congr 1
  · congr 1; ext a; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨lt_of_le_of_ne h2 h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨ne_of_lt h1, h1.le, h3⟩
  · simp

theorem bruhat_antisymm {n : ℕ} (x y : Equiv.Perm (Fin n)) (h : ∀ i j, NN x i j = NN y i j) : x = y := by
  have key : ∀ k : ℕ, ∀ a : Fin n, a.val = k → (∀ b : Fin n, b < a → x b = y b) → x a = y a := by
    intro k a _ hb
    have hset : ∀ j : Fin n, Finset.univ.filter (fun c : Fin n => c < a ∧ x c ≤ j) =
        Finset.univ.filter (fun c : Fin n => c < a ∧ y c ≤ j) := by
      intro j; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hb c h1]; exact h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hb c h1]; exact h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e := h a (x a)
      simp only [NN] at e
      rw [split_le (fun c => x c ≤ x a) a, split_le (fun c => y c ≤ x a) a, hset] at e
      simp [not_le.mpr hlt] at e
    · have e := h a (y a)
      simp only [NN] at e
      rw [split_le (fun c => x c ≤ y a) a, split_le (fun c => y c ≤ y a) a, hset] at e
      simp [not_le.mpr hlt] at e
  have : ∀ k : ℕ, ∀ a : Fin n, a.val = k → x a = y a := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a ha
      exact key k a ha (fun b hb => ih b.val (by rw [← ha]; exact hb) b rfl)
  ext a; rw [this a.val a rfl]

theorem bruhat_part1 {n : ℕ} (x y z : Equiv.Perm (Fin n)) :
    BruhatLe x x ∧ (BruhatLe x y → BruhatLe y z → BruhatLe x z) ∧
      (BruhatLe x y → BruhatLe y x → x = y) := by
  refine ⟨fun i j => le_rfl, fun h1 h2 i j => (h2 i j).trans (h1 i j), fun h1 h2 => ?_⟩
  exact bruhat_antisymm x y (fun i j => le_antisymm (h2 i j) (h1 i j))

noncomputable def MM {n : ℕ} (x : Equiv.Perm (Fin n)) : ℕ := ∑ i : Fin n, ∑ j : Fin n, NN x i j

theorem MM_lt {n : ℕ} {x z : Equiv.Perm (Fin n)} (h : BruhatLe x z) (hne : x ≠ z) : MM z < MM x := by
  have hle : MM z ≤ MM x := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  rcases lt_or_eq_of_le hle with h' | h'
  · exact h'
  · exfalso; apply hne
    apply bruhat_antisymm
    intro i j
    have e1 := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun j _ => h i j)).mp h'
    have e2 := (Finset.sum_eq_sum_iff_of_le (fun j _ => h i j)).mp (e1 i (Finset.mem_univ _))
    exact (e2 j (Finset.mem_univ _)).symm

theorem bruhat_one {n : ℕ} (y : Equiv.Perm (Fin n)) : BruhatLe 1 y := by
  intro i j
  have e1 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ (1 : Equiv.Perm (Fin n)) a ≤ j)) =
      Finset.Iic (min i j) := by
    ext a; rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff]; simp
  rw [e1, Fin.card_Iic]
  have c1 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤ i.val + 1 := by
    calc _ ≤ (Finset.Iic i).card := Finset.card_le_card (by intro a; simp; tauto)
      _ = _ := Fin.card_Iic i
  have c2 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤ j.val + 1 := by
    calc _ ≤ (Finset.Iic j).card := by
          apply Finset.card_le_card_of_injOn y
          · intro a ha; simp at ha ⊢; exact ha.2
          · exact y.injective.injOn
      _ = _ := Fin.card_Iic j
  rcases le_total i j with h | h
  · rw [min_eq_left h]; exact c1
  · rw [min_eq_right h]; exact c2

theorem eq_one_of_adj {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : ∀ i : ℕ, ∀ hi : i + 1 < n, w ⟨i, by omega⟩ < w ⟨i + 1, hi⟩) : w = 1 := by
  have hm : StrictMono w := by
    cases n with
    | zero => intro a; exact a.elim0
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have := h i.val (by omega)
      have e1 : i.castSucc = ⟨i.val, by omega⟩ := rfl
      have e2 : i.succ = ⟨i.val + 1, by omega⟩ := rfl
      rw [e1, e2]; exact this
  ext a
  have := congrFun hm.eq_id a
  simp [this]

theorem exists_left_desc {n : ℕ} (y : Equiv.Perm (Fin n)) (hy : y ≠ 1) :
    ∃ s : Fin (n - 1), coxeterLen (simpleRefl s * y) < coxeterLen y := by
  by_contra hc
  push Not at hc
  apply hy
  have : y⁻¹ = 1 := by
    apply eq_one_of_adj
    intro i hi
    have := hc ⟨i, by omega⟩
    rcases len_left_ne y ⟨i, by omega⟩ with h | h
    · omega
    · exact h.2
  rw [inv_eq_one] at this; exact this

theorem s_mul_s {n : ℕ} (s : Fin (n - 1)) (y : Equiv.Perm (Fin n)) :
    simpleRefl s * (simpleRefl s * y) = y := by
  rw [← mul_assoc, simpleRefl_eq, Equiv.swap_mul_self, one_mul]

theorem len_ne_left {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    coxeterLen (simpleRefl s * y) ≠ coxeterLen y := by
  rcases len_left_ne y s with h | h <;> omega

theorem heckeT_pos {n : ℕ} {J : Finset (Fin (n - 1))} {u : Bool} {s : Fin (n - 1)}
    {v : Equiv.Perm (Fin n) → Polynomial ℤ} {y : Equiv.Perm (Fin n)}
    (hy : IsMinCosetRep J y) (hsy : IsMinCosetRep J (simpleRefl s * y))
    (hl : coxeterLen (simpleRefl s * y) < coxeterLen y) :
    heckeT J u s v y = (Polynomial.X - 1) * v y + v (simpleRefl s * y) := by
  simp only [heckeT]; rw [if_pos hy, if_pos hsy, if_pos hl]

theorem heckeT_up {n : ℕ} {J : Finset (Fin (n - 1))} {u : Bool} {s : Fin (n - 1)}
    {v : Equiv.Perm (Fin n) → Polynomial ℤ} {y : Equiv.Perm (Fin n)}
    (hy : IsMinCosetRep J y) (hsy : IsMinCosetRep J (simpleRefl s * y))
    (hl : ¬ coxeterLen (simpleRefl s * y) < coxeterLen y) :
    heckeT J u s v y = Polynomial.X * v (simpleRefl s * y) := by
  simp only [heckeT]; rw [if_pos hy, if_pos hsy, if_neg hl]

theorem heckeT_out {n : ℕ} {J : Finset (Fin (n - 1))} {u : Bool} {s : Fin (n - 1)}
    {v : Equiv.Perm (Fin n) → Polynomial ℤ} {y : Equiv.Perm (Fin n)}
    (hy : IsMinCosetRep J y) (hsy : ¬ IsMinCosetRep J (simpleRefl s * y)) :
    heckeT J u s v y = (if u then Polynomial.X else -1) * v y := by
  simp only [heckeT]; rw [if_pos hy, if_neg hsy]

theorem heckeT_zero {n : ℕ} {J : Finset (Fin (n - 1))} {u : Bool} {s : Fin (n - 1)}
    {v : Equiv.Perm (Fin n) → Polynomial ℤ} {y : Equiv.Perm (Fin n)}
    (hy : ¬ IsMinCosetRep J y) : heckeT J u s v y = 0 := by
  simp only [heckeT]; rw [if_neg hy]

theorem hecke_inv {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool) (s : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → Polynomial ℤ) (y : Equiv.Perm (Fin n)) (hy : IsMinCosetRep J y) :
    heckeTilde J u s (heckeT J u s v) y = Polynomial.X * v y := by
  simp only [heckeTilde]
  by_cases hsy : IsMinCosetRep J (simpleRefl s * y)
  · have hss := s_mul_s s y
    by_cases hl : coxeterLen (simpleRefl s * y) < coxeterLen y
    · rw [heckeT_pos hy hsy hl, heckeT_up hsy (by rwa [hss]) (by rw [hss]; omega), hss]
      ring
    · have hl' : coxeterLen y < coxeterLen (simpleRefl s * y) := by
        have := len_ne_left y s; omega
      rw [heckeT_up hy hsy hl, heckeT_pos hsy (by rwa [hss]) (by rw [hss]; exact hl'), hss,
        heckeT_up hy hsy hl]
      ring
  · rw [heckeT_out hy hsy, heckeT_out hy hsy]
    cases u <;> simp <;> ring

theorem B_unique {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool)
    (B₁ B₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (h₁ : IsParabolicBarBasis J u B₁) (h₂ : IsParabolicBarBasis J u B₂) :
    ∀ y, IsMinCosetRep J y → ∀ x, B₁ y x = B₂ y x := by
  have key : ∀ k : ℕ, ∀ y, coxeterLen y = k → IsMinCosetRep J y → ∀ x, B₁ y x = B₂ y x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hk hy x
      by_cases h1 : y = 1
      · subst h1; rw [h₁.1, h₂.1]
      obtain ⟨s, hs⟩ := exists_left_desc y h1
      have hsy := deodhar J y s hy hs
      rw [h₁.2.2 y hy s hsy hs x, h₂.2.2 y hy s hsy hs x]
      have : B₁ (simpleRefl s * y) = B₂ (simpleRefl s * y) :=
        funext (ih _ (by omega) _ rfl hsy)
      rw [this]
  exact fun y hy x => key _ y rfl hy x

theorem polyRev_coeff (d : ℕ) (p : Polynomial ℤ) (e : ℕ) :
    (polyRev d p).coeff e = if e ≤ d then p.coeff (d - e) else 0 := by
  unfold polyRev
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with he
  · rw [Finset.sum_eq_single (d - e)]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

theorem polyRev_zero (d : ℕ) : polyRev d 0 = 0 := by
  ext e; rw [polyRev_coeff]; simp

theorem polyRev_sub (d : ℕ) (p q : Polynomial ℤ) :
    polyRev d (p - q) = polyRev d p - polyRev d q := by
  ext e; rw [Polynomial.coeff_sub, polyRev_coeff, polyRev_coeff, polyRev_coeff]
  split_ifs <;> simp

def High (k : ℕ) (F : Polynomial ℤ) : Prop := ∀ e, 2 * e ≤ k → F.coeff e = 0

theorem high_rev {k : ℕ} {D : Polynomial ℤ} (hD : ∀ d, k ≤ 2 * d → D.coeff d = 0) :
    High k (polyRev k D) := by
  intro e he
  rw [polyRev_coeff]
  split_ifs with h
  · exact hD _ (by omega)
  · rfl

theorem high_mul {k : ℕ} {F : Polynomial ℤ} (hF : High k F) (G : Polynomial ℤ) : High k (F * G) := by
  intro e he
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [hF ij.1 (by omega), zero_mul]

theorem high_sum {ι : Type*} {k : ℕ} (S : Finset ι) (F : ι → Polynomial ℤ) (h : ∀ i ∈ S, High k (F i)) :
    High k (∑ i ∈ S, F i) := by
  intro e he
  rw [Polynomial.finset_sum_coeff]
  exact Finset.sum_eq_zero (fun i hi => h i hi e he)

theorem high_zero (k : ℕ) : High k 0 := fun e _ => by simp

theorem low_high_zero {k : ℕ} {D : Polynomial ℤ} (hD : ∀ d, k ≤ 2 * d → D.coeff d = 0)
    (hH : High k D) : D = 0 := by
  ext e
  rcases le_total k (2 * e) with h | h
  · exact hD e h
  · exact hH e h

theorem P_unique {n : ℕ} (J : Finset (Fin (n - 1)))
    (B P₁ P₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBd : ∀ x, IsMinCosetRep J x → B x x = 1)
    (hBt : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → coxeterLen z < coxeterLen x → B z x = 0)
    (h₁ : IsParabolicKL J B P₁) (h₂ : IsParabolicKL J B P₂) :
    ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P₁ x y = P₂ x y := by
  classical
  intro x y hx hy
  obtain ⟨a1, b1, c1, d1⟩ := h₁ y hy
  obtain ⟨a2, b2, c2, d2⟩ := h₂ y hy
  set D : Equiv.Perm (Fin n) → Polynomial ℤ := fun z => P₁ z y - P₂ z y with hDdef
  have F1 : ∀ z, IsMinCosetRep J z → coxeterLen y ≤ coxeterLen z → D z = 0 := by
    intro z hz hle
    by_cases hzy : z = y
    · subst hzy; simp [hDdef, a1, a2]
    · simp [hDdef, b1 z (Or.inr ⟨hzy, hle⟩), b2 z (Or.inr ⟨hzy, hle⟩)]
  have F2 : ∀ z, IsMinCosetRep J z → coxeterLen z < coxeterLen y →
      ∀ d, coxeterLen y - coxeterLen z ≤ 2 * d → (D z).coeff d = 0 := by
    intro z hz hlt d hd
    simp [hDdef, c1 z hz hlt d hd, c2 z hz hlt d hd]
  have F3 : ∀ x, IsMinCosetRep J x →
      ∑ z ∈ Finset.univ.filter (IsMinCosetRep J),
        polyRev (coxeterLen y - coxeterLen z) (D z) * B z x = D x := by
    intro x hx
    have e1 := d1 x hx
    have e2 := d2 x hx
    simp only [hDdef, polyRev_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← e1, ← e2]
  have key : ∀ m : ℕ, ∀ x, IsMinCosetRep J x → coxeterLen y - coxeterLen x = m → D x = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hm
      by_cases hle : coxeterLen y ≤ coxeterLen x
      · exact F1 x hx hle
      push Not at hle
      apply low_high_zero (k := coxeterLen y - coxeterLen x) (F2 x hx hle)
      rw [← F3 x hx]
      apply high_sum
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases lt_trichotomy (coxeterLen z) (coxeterLen x) with h | h | h
      · rw [hBt z x hz.2 hx h, mul_zero]; exact high_zero _
      · rw [h]
        exact high_mul (high_rev (fun d hd => F2 z hz.2 (by omega) d (by omega))) _
      · have : D z = 0 := by
          by_cases hzy : coxeterLen y ≤ coxeterLen z
          · exact F1 z hz.2 hzy
          · exact ih (coxeterLen y - coxeterLen z) (by omega) z hz.2 rfl
        rw [this, polyRev_zero, zero_mul]; exact high_zero _
  have := key _ x hx rfl
  simp only [hDdef] at this
  exact sub_eq_zero.mp this

theorem bruhat_support {n : ℕ} (J : Finset (Fin (n - 1)))
    (B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBd : ∀ x, IsMinCosetRep J x → B x x = 1)
    (hBb : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → B z x ≠ 0 → BruhatLe x z)
    (hP : IsParabolicKL J B P) :
    ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P x y ≠ 0 → BruhatLe x y := by
  classical
  intro x y hx hy
  obtain ⟨a1, b1, c1, d1⟩ := hP y hy
  have key : ∀ m : ℕ, ∀ x, IsMinCosetRep J x → MM x = m → P x y ≠ 0 → BruhatLe x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hm hP0
      by_contra hxy
      have hne : x ≠ y := by rintro rfl; exact hxy (fun i j => le_rfl)
      have hsum := d1 x hx
      rw [Finset.sum_eq_single x] at hsum
      · rw [hBd x hx, mul_one] at hsum
        by_cases hle : coxeterLen y ≤ coxeterLen x
        · exact hP0 (b1 x (Or.inr ⟨hne, hle⟩))
        push Not at hle
        apply hP0
        apply low_high_zero (k := coxeterLen y - coxeterLen x) (fun d hd => c1 x hx hle d hd)
        rw [← hsum]
        exact high_rev (fun d hd => c1 x hx hle d hd)
      · intro z hz hzx
        rw [Finset.mem_filter] at hz
        by_cases hB : B z x = 0
        · rw [hB, mul_zero]
        have hxz := hBb z x hz.2 hx hB
        have hlt := MM_lt hxz (Ne.symm hzx)
        have : P z y = 0 := by
          by_contra hPz
          exact hxy ((bruhat_part1 x z y).2.1 hxz (ih _ (by omega) z hz.2 rfl hPz))
        rw [this, polyRev_zero, zero_mul]
      · intro h; exfalso; apply h; simp [hx]
  exact key _ x hx rfl



noncomputable def tp : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * tp l

def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def smulL (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (smulL a m) (0 :: mulL l m)

def revL (d : ℕ) (l : List ℤ) : List ℤ := (List.range (d + 1)).map (fun i => l.getD (d - i) 0)

def sumL (L : List (List ℤ)) : List ℤ := L.foldr addL []

def eqL (l m : List ℤ) : Bool := (addL l (smulL (-1) m)).all (fun a => a == 0)

theorem tp_add (l m : List ℤ) : tp (addL l m) = tp l + tp m := by
  induction l generalizing m with
  | nil => simp [addL, tp]
  | cons a l ih =>
    cases m with
    | nil => simp [addL, tp]
    | cons b m => simp only [addL, tp, ih, C_add]; ring

theorem tp_smul (c : ℤ) (l : List ℤ) : tp (smulL c l) = C c * tp l := by
  induction l with
  | nil => simp [smulL, tp]
  | cons a l ih =>
    simp only [smulL, List.map_cons, tp] at ih ⊢
    rw [ih, C_mul]; ring

theorem tp_mul (l m : List ℤ) : tp (mulL l m) = tp l * tp m := by
  induction l with
  | nil => simp [mulL, tp]
  | cons a l ih =>
    simp only [mulL, tp_add, tp_smul, tp, ih, C_0]; ring

theorem tp_sum (L : List (List ℤ)) : tp (sumL L) = (L.map tp).sum := by
  induction L with
  | nil => simp [sumL, tp]
  | cons l L ih => simp only [sumL, List.foldr_cons, tp_add, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

theorem coeff_tp (l : List ℤ) (k : ℕ) : (tp l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [tp]
  | cons a l ih =>
    cases k with
    | zero => simp [tp]
    | succ k => simp only [tp, coeff_add, coeff_C, coeff_X_mul, ih]; simp

theorem tp_eq_zero_iff (l : List ℤ) : tp l = 0 ↔ l.all (fun a => a == 0) = true := by
  constructor
  · intro h
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := coeff_tp l k
    rw [h, coeff_zero, List.getD_eq_getElem _ _ hk] at this
    simp [← this]
  · intro h
    ext k
    rw [coeff_tp, coeff_zero]
    rw [List.all_eq_true] at h
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]; have := h _ (List.getElem_mem hk); simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]

theorem tp_eq_of_eqL {l m : List ℤ} (h : eqL l m = true) : tp l = tp m := by
  unfold eqL at h
  rw [← tp_eq_zero_iff, tp_add, tp_smul] at h
  have : tp l - tp m = 0 := by rw [← h]; simp; ring
  exact sub_eq_zero.mp this

theorem polyRev_coeff'' (d : ℕ) (p : Polynomial ℤ) (e : ℕ) :
    (polyRev d p).coeff e = if e ≤ d then p.coeff (d - e) else 0 := by
  unfold polyRev
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with he
  · rw [Finset.sum_eq_single (d - e)]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

theorem tp_rev (d : ℕ) (l : List ℤ) : tp (revL d l) = polyRev d (tp l) := by
  ext e
  rw [coeff_tp, polyRev_coeff'', coeff_tp]
  unfold revL
  split_ifs with he
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem tp_cons0 (l : List ℤ) : tp (0 :: l) = X * tp l := by simp [tp]
theorem tp_xm1 : tp [-1, 1] = X - 1 := by simp [tp]; ring
theorem tp_one : tp [1] = 1 := by simp [tp]
theorem tp_nil : tp [] = 0 := rfl

section frame
variable {n : ℕ}

def hTL (Wl : List (Equiv.Perm (Fin n))) (u : Bool) (s : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → List ℤ) (y : Equiv.Perm (Fin n)) : List ℤ :=
  if y ∈ Wl then
    if simpleRefl s * y ∈ Wl then
      if coxeterLen (simpleRefl s * y) < coxeterLen y then
        addL (mulL [-1, 1] (f y)) (f (simpleRefl s * y))
      else 0 :: f (simpleRefl s * y)
    else (if u then 0 :: f y else smulL (-1) (f y))
  else []

def hTildeL (Wl : List (Equiv.Perm (Fin n))) (u : Bool) (s : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → List ℤ) (y : Equiv.Perm (Fin n)) : List ℤ :=
  addL (hTL Wl u s f y) (smulL (-1) (mulL [-1, 1] (f y)))

theorem tp_hT (J : Finset (Fin (n - 1))) (Wl : List (Equiv.Perm (Fin n)))
    (hW : ∀ x, IsMinCosetRep J x ↔ x ∈ Wl) (u : Bool) (s : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → List ℤ) (y : Equiv.Perm (Fin n)) :
    heckeT J u s (fun z => tp (f z)) y = tp (hTL Wl u s f y) := by
  unfold heckeT hTL
  by_cases h1 : y ∈ Wl
  · rw [if_pos ((hW y).mpr h1), if_pos h1]
    by_cases h2 : simpleRefl s * y ∈ Wl
    · rw [if_pos ((hW _).mpr h2), if_pos h2]
      split_ifs
      · rw [tp_add, tp_mul, tp_xm1]
      · rw [tp_cons0]
    · rw [if_neg (fun h => h2 ((hW _).mp h)), if_neg h2]
      cases u
      · simp [tp_smul]
      · simp [tp_cons0]
  · rw [if_neg (fun h => h1 ((hW y).mp h)), if_neg h1]; rfl

theorem tp_hTilde (J : Finset (Fin (n - 1))) (Wl : List (Equiv.Perm (Fin n)))
    (hW : ∀ x, IsMinCosetRep J x ↔ x ∈ Wl) (u : Bool) (s : Fin (n - 1))
    (f : Equiv.Perm (Fin n) → List ℤ) (y : Equiv.Perm (Fin n)) :
    heckeTilde J u s (fun z => tp (f z)) y = tp (hTildeL Wl u s f y) := by
  unfold heckeTilde hTildeL
  rw [tp_hT J Wl hW, tp_add, tp_smul, tp_mul, tp_xm1]
  simp; ring

noncomputable def Bf (Wl : List (Equiv.Perm (Fin n))) (bt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ)
    (y x : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  tp (if x ∈ Wl then bt y x else [])

noncomputable def Pf (Wl : List (Equiv.Perm (Fin n))) (pt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ)
    (x y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  tp (if x ∈ Wl then pt x y else [])

theorem bar_of_check (J : Finset (Fin (n - 1))) (Wl : List (Equiv.Perm (Fin n)))
    (hW : ∀ x, IsMinCosetRep J x ↔ x ∈ Wl) (u : Bool)
    (bt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ) (h1W : (1 : Equiv.Perm (Fin n)) ∈ Wl)
    (c1 : ∀ x ∈ Wl, eqL (bt 1 x) (if x = 1 then [1] else []) = true)
    (c3 : ∀ y ∈ Wl, ∀ s : Fin (n - 1), simpleRefl s * y ∈ Wl →
      coxeterLen (simpleRefl s * y) < coxeterLen y → ∀ x ∈ Wl,
      eqL (bt y x) (hTildeL Wl u s (fun z => if z ∈ Wl then bt (simpleRefl s * y) z else []) x) = true) :
    IsParabolicBarBasis J u (Bf Wl bt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold Bf
    by_cases hx : x ∈ Wl
    · rw [if_pos hx, tp_eq_of_eqL (c1 x hx)]
      split_ifs <;> simp [tp_one, tp_nil]
    · rw [if_neg hx, if_neg (by rintro rfl; exact hx h1W)]; rfl
  · intro y x hx
    unfold Bf; rw [if_neg (fun h => hx ((hW x).mpr h))]; rfl
  · intro y hy s hsy hl x
    rw [hW] at hy hsy
    have : Bf Wl bt (simpleRefl s * y) =
        fun z => tp (if z ∈ Wl then bt (simpleRefl s * y) z else []) := rfl
    rw [this, tp_hTilde J Wl hW]
    unfold Bf
    by_cases hx : x ∈ Wl
    · rw [if_pos hx]; exact tp_eq_of_eqL (c3 y hy s hsy hl x hx)
    · rw [if_neg hx]
      unfold hTildeL hTL
      rw [if_neg hx]
      simp only [if_neg hx]
      simp [addL, smulL, mulL, tp]

theorem kl_of_check (J : Finset (Fin (n - 1))) (Wl : List (Equiv.Perm (Fin n)))
    (hW : ∀ x, IsMinCosetRep J x ↔ x ∈ Wl) (hnd : Wl.Nodup)
    (bt pt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ)
    (k1 : ∀ y ∈ Wl, eqL (pt y y) [1] = true)
    (k2 : ∀ y ∈ Wl, ∀ x ∈ Wl, x ≠ y → coxeterLen y ≤ coxeterLen x → eqL (pt x y) [] = true)
    (k3 : ∀ y ∈ Wl, ∀ x ∈ Wl, coxeterLen x < coxeterLen y → ∀ d < (pt x y).length,
      coxeterLen y - coxeterLen x ≤ 2 * d → (pt x y).getD d 0 = 0)
    (k4 : ∀ y ∈ Wl, ∀ x ∈ Wl, eqL (sumL (Wl.map fun z =>
      mulL (revL (coxeterLen y - coxeterLen z) (pt z y)) (bt z x))) (pt x y) = true) :
    IsParabolicKL J (Bf Wl bt) (Pf Wl pt) := by
  classical
  intro y hy
  rw [hW] at hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Pf; rw [if_pos hy, tp_eq_of_eqL (k1 y hy), tp_one]
  · intro x hx
    unfold Pf
    by_cases hxW : x ∈ Wl
    · rw [if_pos hxW]
      rcases hx with hx | hx
      · exact absurd ((hW x).mpr hxW) hx
      · rw [tp_eq_of_eqL (k2 y hy x hxW hx.1 hx.2)]; rfl
    · rw [if_neg hxW]; rfl
  · intro x hx hl d hd
    unfold Pf
    rw [hW] at hx
    rw [if_pos hx, coeff_tp]
    by_cases hdl : d < (pt x y).length
    · exact k3 y hy x hx hl d hdl hd
    · rw [List.getD_eq_default _ _ (by omega)]
  · intro x hx
    rw [hW] at hx
    have hfs : (Finset.univ.filter (IsMinCosetRep J)) = Wl.toFinset := by
      ext z; rw [Finset.mem_filter, List.mem_toFinset, hW]; simp
    rw [hfs, List.sum_toFinset _ hnd]
    have : ∀ z ∈ Wl, polyRev (coxeterLen y - coxeterLen z) (Pf Wl pt z y) * Bf Wl bt z x =
        tp (mulL (revL (coxeterLen y - coxeterLen z) (pt z y)) (bt z x)) := by
      intro z hz
      unfold Pf Bf
      rw [if_pos hz, if_pos hx, tp_mul, tp_rev]
    rw [List.map_congr_left this]
    have hm := tp_sum (Wl.map fun z => mulL (revL (coxeterLen y - coxeterLen z) (pt z y)) (bt z x))
    rw [List.map_map] at hm
    rw [show (fun a => tp (mulL (revL (coxeterLen y - coxeterLen a) (pt a y)) (bt a x))) =
      tp ∘ (fun z => mulL (revL (coxeterLen y - coxeterLen z) (pt z y)) (bt z x)) from rfl,
      ← hm, tp_eq_of_eqL (k4 y hy x hx)]
    unfold Pf; rw [if_pos hx]

end frame


def mkP4 (f g : Fin 4 → Fin 4) (h1 : ∀ i, g (f i) = i := by decide)
    (h2 : ∀ i, f (g i) = i := by decide) : Equiv.Perm (Fin 4) := ⟨f, g, h1, h2⟩
def mkP3 (f g : Fin 3 → Fin 3) (h1 : ∀ i, g (f i) = i := by decide)
    (h2 : ∀ i, f (g i) = i := by decide) : Equiv.Perm (Fin 3) := ⟨f, g, h1, h2⟩

def tabF {n : ℕ} (Wl : List (Equiv.Perm (Fin n))) (T : List (List (List ℤ)))
    (a b : Equiv.Perm (Fin n)) : List ℤ :=
  (T.getD (Wl.idxOf a) []).getD (Wl.idxOf b) []

def WG : List (Equiv.Perm (Fin 4)) :=
  [mkP4 ![0,1,2,3] ![0,1,2,3],
   mkP4 ![0,2,1,3] ![0,2,1,3],
   mkP4 ![0,3,1,2] ![0,2,3,1],
   mkP4 ![1,2,0,3] ![2,0,1,3],
   mkP4 ![1,3,0,2] ![2,0,3,1],
   mkP4 ![2,3,0,1] ![2,3,0,1]]

def BGmtab : List (List (List ℤ)) :=
  [[[1], [], [], [], [], []],
  [[1, -1], [1], [], [], [], []],
  [[0, -1, 1], [1, -1], [1], [], [], []],
  [[0, -1, 1], [1, -1], [], [1], [], []],
  [[0, 0, 1, -1], [1, -2, 1], [1, -1], [1, -1], [1], []],
  [[0, 1, -1, -1, 1], [0, 0, 1, -1], [0, -1, 1], [0, -1, 1], [1, -1], [1]]]

def PGmtab : List (List (List ℤ)) :=
  [[[1], [1], [], [], [], [0, 1]],
  [[], [1], [1], [1], [1], [0, 1]],
  [[], [], [1], [], [1], []],
  [[], [], [], [1], [1], []],
  [[], [], [], [], [1], [1]],
  [[], [], [], [], [], [1]]]

def BGqtab : List (List (List ℤ)) :=
  [[[1], [], [], [], [], []],
  [[1, -1], [1], [], [], [], []],
  [[1, -1], [1, -1], [1], [], [], []],
  [[1, -1], [1, -1], [], [1], [], []],
  [[1, -1], [1, -2, 1], [1, -1], [1, -1], [1], []],
  [[1, -1, -1, 1], [1, -1], [1, -1], [1, -1], [1, -1], [1]]]

def PGqtab : List (List (List ℤ)) :=
  [[[1], [1], [1], [1], [1, 1], [1]],
  [[], [1], [1], [1], [1], [1]],
  [[], [], [1], [], [1], [1]],
  [[], [], [], [1], [1], [1]],
  [[], [], [], [], [1], [1]],
  [[], [], [], [], [], [1]]]

def WE : List (Equiv.Perm (Fin 3)) :=
  [mkP3 ![0,1,2] ![0,1,2],
   mkP3 ![0,2,1] ![0,2,1],
   mkP3 ![1,0,2] ![1,0,2],
   mkP3 ![1,2,0] ![2,0,1],
   mkP3 ![2,0,1] ![1,2,0],
   mkP3 ![2,1,0] ![2,1,0]]

def BEmtab : List (List (List ℤ)) :=
  [[[1], [], [], [], [], []],
  [[1, -1], [1], [], [], [], []],
  [[1, -1], [], [1], [], [], []],
  [[1, -2, 1], [1, -1], [1, -1], [1], [], []],
  [[1, -2, 1], [1, -1], [1, -1], [], [1], []],
  [[1, -2, 2, -1], [1, -2, 1], [1, -2, 1], [1, -1], [1, -1], [1]]]

def PEmtab : List (List (List ℤ)) :=
  [[[1], [1], [1], [1], [1], [1]],
  [[], [1], [], [1], [1], [1]],
  [[], [], [1], [1], [1], [1]],
  [[], [], [], [1], [], [1]],
  [[], [], [], [], [1], [1]],
  [[], [], [], [], [], [1]]]

def WS : List (Equiv.Perm (Fin 3)) :=
  [mkP3 ![0,1,2] ![0,1,2],
   mkP3 ![0,2,1] ![0,2,1],
   mkP3 ![1,2,0] ![2,0,1]]

def BSmtab : List (List (List ℤ)) :=
  [[[1], [], []],
  [[1, -1], [1], []],
  [[0, -1, 1], [1, -1], [1]]]

def PSmtab : List (List (List ℤ)) :=
  [[[1], [1], []],
  [[], [1], [1]],
  [[], [], [1]]]


theorem hWG : ∀ x, IsMinCosetRep gr24Parabolic x ↔ x ∈ WG := by
  intro x; rw [minrep_iff]; revert x; decide

theorem barGm : IsParabolicBarBasis gr24Parabolic false (Bf WG (tabF WG BGmtab)) :=
  bar_of_check _ WG hWG false _ (by decide) (by decide) (by decide)

theorem klGm : IsParabolicKL gr24Parabolic (Bf WG (tabF WG BGmtab)) (Pf WG (tabF WG PGmtab)) :=
  kl_of_check _ WG hWG (by decide) _ _ (by decide) (by decide) (by decide) (by decide)

def bruhatB {n : ℕ} (x y : Equiv.Perm (Fin n)) : Bool :=
  decide (∀ i j : Fin n,
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card)

theorem bruhatB_iff {n : ℕ} (x y : Equiv.Perm (Fin n)) : bruhatB x y = true ↔ BruhatLe x y := by
  unfold bruhatB BruhatLe; simp

theorem tp_ne_zero_iff (l : List ℤ) : tp l ≠ 0 ↔ ¬ (l.all (fun a => a == 0) = true) := by
  rw [Ne, tp_eq_zero_iff]

theorem tp_01 : tp [0, 1] = X := by simp [tp]
theorem tp_11 : tp [1, 1] = X + 1 := by simp [tp]; ring

theorem part5 : ∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic false B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔
          BruhatLe x y ∧
          ¬ (coxeterLen x = 0 ∧ (coxeterLen y = 2 ∨ coxeterLen y = 3)) ∧
          ¬ (coxeterLen x = 2 ∧ coxeterLen y = 4))) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        BruhatLe 1 y ∧ P 1 y = 0) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 4 ∧
        P 1 y = Polynomial.X ∧ P 1 y ≠ 0 ∧ (P 1 y).coeff 0 = 0) := by
  refine ⟨_, _, barGm, klGm, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [hWG] at hx hy
    have key : ∀ x ∈ WG, ∀ y ∈ WG, (¬ ((tabF WG PGmtab x y).all (fun a => a == 0) = true) ↔
        (bruhatB x y = true ∧ ¬ (coxeterLen x = 0 ∧ (coxeterLen y = 2 ∨ coxeterLen y = 3)) ∧
          ¬ (coxeterLen x = 2 ∧ coxeterLen y = 4))) := by decide
    unfold Pf
    rw [if_pos hx, tp_ne_zero_iff, key x hx y hy, bruhatB_iff]
  · refine ⟨mkP4 ![1,3,0,2] ![2,0,3,1], by rw [hWG]; decide, by decide, bruhat_one _, ?_⟩
    have : (if (1 : Equiv.Perm (Fin 4)) ∈ WG then tabF WG PGmtab 1 (mkP4 ![1,3,0,2] ![2,0,3,1])
      else []) = [] := by decide
    unfold Pf; rw [this]; rfl
  · refine ⟨mkP4 ![2,3,0,1] ![2,3,0,1], by rw [hWG]; decide, by decide, ?_⟩
    have : (if (1 : Equiv.Perm (Fin 4)) ∈ WG then tabF WG PGmtab 1 (mkP4 ![2,3,0,1] ![2,3,0,1])
      else []) = [0, 1] := by decide
    unfold Pf; rw [this, tp_01]
    exact ⟨rfl, X_ne_zero, coeff_X_zero⟩

theorem barGq : IsParabolicBarBasis gr24Parabolic true (Bf WG (tabF WG BGqtab)) :=
  bar_of_check _ WG hWG true _ (by decide) (by decide) (by decide)

theorem klGq : IsParabolicKL gr24Parabolic (Bf WG (tabF WG BGqtab)) (Pf WG (tabF WG PGqtab)) :=
  kl_of_check _ WG hWG (by decide) _ _ (by decide) (by decide) (by decide) (by decide)

theorem part6 : ∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic true B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔ BruhatLe x y) ∧ (BruhatLe x y → (P x y).coeff 0 = 1)) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        P 1 y = Polynomial.X + 1) := by
  refine ⟨_, _, barGq, klGq, ?_, ?_⟩
  · intro x y hx hy
    rw [hWG] at hx hy
    have key : ∀ x ∈ WG, ∀ y ∈ WG, (¬ ((tabF WG PGqtab x y).all (fun a => a == 0) = true) ↔
        bruhatB x y = true) ∧ (bruhatB x y = true → (tabF WG PGqtab x y).getD 0 0 = 1) := by decide
    unfold Pf
    rw [if_pos hx, tp_ne_zero_iff, (key x hx y hy).1, bruhatB_iff, coeff_tp, ← bruhatB_iff]
    exact ⟨Iff.rfl, (key x hx y hy).2⟩
  · refine ⟨mkP4 ![1,3,0,2] ![2,0,3,1], by rw [hWG]; decide, by decide, ?_⟩
    have : (if (1 : Equiv.Perm (Fin 4)) ∈ WG then tabF WG PGqtab 1 (mkP4 ![1,3,0,2] ![2,0,3,1])
      else []) = [1, 1] := by decide
    unfold Pf; rw [this, tp_11]

theorem hWuniv {n : ℕ} : ∀ x : Equiv.Perm (Fin n),
    IsMinCosetRep (Finset.univ : Finset (Fin (n - 1))) x ↔ x ∈ [(1 : Equiv.Perm (Fin n))] := by
  intro x
  rw [minrep_iff, List.mem_singleton]
  constructor
  · intro h
    apply eq_one_of_adj
    intro i hi
    exact h ⟨i, by omega⟩ (Finset.mem_univ _)
  · rintro rfl s _
    simp [Fin.lt_def]

theorem part7a (n : ℕ) (uIsQ : Bool) :
    ∃ B P, IsParabolicBarBasis (Finset.univ : Finset (Fin (n - 1))) uIsQ B ∧
          IsParabolicKL (Finset.univ : Finset (Fin (n - 1))) B P ∧
          (∀ x : Equiv.Perm (Fin n), IsMinCosetRep (Finset.univ : Finset (Fin (n - 1))) x ↔ x = 1) ∧
          P 1 1 = 1 := by
  refine ⟨Bf [1] (fun _ _ => [1]), Pf [1] (fun _ _ => [1]), ?_, ?_, ?_, ?_⟩
  · apply bar_of_check _ _ hWuniv uIsQ _ (List.mem_singleton_self _)
    · intro x hx; rw [List.mem_singleton] at hx; subst hx; simp; decide
    · intro y hy s hsy hl
      rw [List.mem_singleton] at hy; subst hy
      rw [len_one] at hl; omega
  · apply kl_of_check _ _ hWuniv (List.nodup_singleton _)
    · intro y _; decide
    · intro y hy x hx hne; rw [List.mem_singleton] at hx hy; subst hx; subst hy; exact absurd rfl hne
    · intro y hy x hx hl; rw [List.mem_singleton] at hx hy; subst hx; subst hy; omega
    · intro y hy x hx; rw [List.mem_singleton] at hx hy; subst hx; subst hy
      simp only [List.map_cons, List.map_nil, Nat.sub_self]; decide
  · intro x; rw [hWuniv, List.mem_singleton]
  · unfold Pf; simp [tp_one]

theorem hWE : ∀ x, IsMinCosetRep (∅ : Finset (Fin (3 - 1))) x ↔ x ∈ WE := by
  intro x; rw [minrep_iff]; revert x; decide

theorem hWS : ∀ x, IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x ↔ x ∈ WS := by
  intro x; rw [minrep_iff]; revert x; decide

theorem part7b : ∃ B₀ P₀ B₁ P₁ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Polynomial ℤ,
        IsParabolicBarBasis (∅ : Finset (Fin (3 - 1))) false B₀ ∧
        IsParabolicKL (∅ : Finset (Fin (3 - 1))) B₀ P₀ ∧
        IsParabolicBarBasis ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) false B₁ ∧
        IsParabolicKL ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) B₁ P₁ ∧
        (∀ x y : Equiv.Perm (Fin 3),
          (BruhatLe x y → P₀ x y = 1) ∧ (¬ BruhatLe x y → P₀ x y = 0)) ∧
        (∀ x y : Equiv.Perm (Fin 3),
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x →
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) y →
          P₁ x y = P₀ x y - P₀ (x * simpleRefl ⟨0, by omega⟩) y) := by
  refine ⟨Bf WE (tabF WE BEmtab), Pf WE (tabF WE PEmtab), Bf WS (tabF WS BSmtab),
    Pf WS (tabF WS PSmtab),
    bar_of_check _ WE hWE false _ (by decide) (by decide) (by decide),
    kl_of_check _ WE hWE (by decide) _ _ (by decide) (by decide) (by decide) (by decide),
    bar_of_check _ WS hWS false _ (by decide) (by decide) (by decide),
    kl_of_check _ WS hWS (by decide) _ _ (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
  · intro x y
    have hall : ∀ x : Equiv.Perm (Fin 3), x ∈ WE := by decide
    have key : ∀ x ∈ WE, ∀ y ∈ WE, (bruhatB x y = true → tabF WE PEmtab x y = [1]) ∧
        (bruhatB x y = false → tabF WE PEmtab x y = []) := by decide
    unfold Pf
    rw [if_pos (hall x)]
    constructor
    · intro h; rw [(key x (hall x) y (hall y)).1 ((bruhatB_iff x y).mpr h), tp_one]
    · intro h
      have : bruhatB x y = false := by
        cases hb : bruhatB x y
        · rfl
        · exact absurd ((bruhatB_iff x y).mp hb) h
      rw [(key x (hall x) y (hall y)).2 this]; rfl
  · intro x y hx hy
    rw [hWS] at hx hy
    have hall : ∀ x : Equiv.Perm (Fin 3), x ∈ WE := by decide
    have key : ∀ x ∈ WS, ∀ y ∈ WS, eqL (tabF WS PSmtab x y)
        (addL (tabF WE PEmtab x y) (smulL (-1) (tabF WE PEmtab (x * simpleRefl ⟨0, by omega⟩) y)))
        = true := by decide
    unfold Pf
    rw [if_pos hx, if_pos (hall x), if_pos (hall _), tp_eq_of_eqL (key x hx y hy), tp_add, tp_smul]
    simp; ring



def xm (n : ℕ) (m : Fin n) : Equiv.Perm (Fin n) where
  toFun a := ⟨if a.val = n - 1 then m.val else if a.val < m.val then a.val else a.val + 1, by
    have := a.isLt; have := m.isLt; split_ifs <;> omega⟩
  invFun b := ⟨if b.val = m.val then n - 1 else if b.val < m.val then b.val else b.val - 1, by
    have := b.isLt; have := m.isLt; split_ifs <;> omega⟩
  left_inv a := by
    apply Fin.ext; have := a.isLt; have := m.isLt
    simp only
    split_ifs <;> omega
  right_inv b := by
    apply Fin.ext; have := b.isLt; have := m.isLt
    simp only
    split_ifs <;> omega

theorem xm_apply (n : ℕ) (m a : Fin n) :
    (xm n m a).val = if a.val = n - 1 then m.val else if a.val < m.val then a.val else a.val + 1 := rfl

theorem xm_last (n : ℕ) (m : Fin n) : xm n m ⟨n - 1, by have := m.isLt; omega⟩ = m := by
  apply Fin.ext; rw [xm_apply, if_pos rfl]

theorem s_xm (n : ℕ) (i : Fin (n - 1)) :
    simpleRefl i * xm n ⟨i.val, by omega⟩ = xm n ⟨i.val + 1, by omega⟩ := by
  ext a
  have := a.isLt
  simp only [Equiv.Perm.mul_apply, simpleRefl, Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> simp only [Fin.ext_iff, xm_apply] at * <;> split_ifs at * <;> omega


theorem adj_mono {k n : ℕ} (f : Fin k → Fin n)
    (h : ∀ i : ℕ, ∀ hi : i + 1 < k, f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  cases k with
  | zero => intro a; exact a.elim0
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have := h i.val (by omega)
    have e1 : i.castSucc = ⟨i.val, by omega⟩ := rfl
    have e2 : i.succ = ⟨i.val + 1, by omega⟩ := rfl
    rw [e1, e2]; exact this

theorem xm_mem (n : ℕ) (m : Fin n) : IsMinCosetRep (projParabolic n) (xm n m) := by
  rw [minrep_iff]
  intro s hs
  simp only [projParabolic, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [Fin.lt_def, xm_apply, xm_apply]
  simp only [Fin.val_mk]
  split_ifs <;> omega

theorem mem_xm (n : ℕ) (hn : 1 ≤ n) (x : Equiv.Perm (Fin n)) (hx : IsMinCosetRep (projParabolic n) x) :
    x = xm n (x ⟨n - 1, by omega⟩) := by
  set m := x ⟨n - 1, by omega⟩ with hm
  set y := xm n m
  have hy := xm_mem n m
  have hyl : y ⟨n - 1, by omega⟩ = m := xm_last n m
  rw [minrep_iff] at hx hy
  let gx : Fin (n - 1) → Fin n := fun a => x ⟨a.val, by omega⟩
  let gy : Fin (n - 1) → Fin n := fun a => y ⟨a.val, by omega⟩
  have mx : StrictMono gx := adj_mono gx (fun i hi => hx ⟨i, by omega⟩ (by simp [projParabolic]; omega))
  have my : StrictMono gy := adj_mono gy (fun i hi => hy ⟨i, by omega⟩ (by simp [projParabolic]; omega))
  have rng : ∀ (z : Equiv.Perm (Fin n)), z ⟨n - 1, by omega⟩ = m →
      Set.range (fun a : Fin (n - 1) => z ⟨a.val, by omega⟩) = {b | b ≠ m} := by
    intro z hz
    ext b
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, rfl⟩ h
      rw [← hz] at h
      have := z.injective h
      simp [Fin.ext_iff] at this; omega
    · intro hb
      refine ⟨⟨(z⁻¹ b).val, ?_⟩, ?_⟩
      · have h1 := (z⁻¹ b).isLt
        have h2 : (z⁻¹ b).val ≠ n - 1 := by
          intro h; apply hb; rw [← hz]
          have : z⁻¹ b = ⟨n - 1, by omega⟩ := Fin.ext h
          rw [← this]; simp
        omega
      · simp
  have hr : Set.range gx = Set.range gy := by
    rw [rng x rfl, rng y hyl]
  have hg := (StrictMono.range_inj mx my).mp hr
  ext a
  by_cases ha : a.val = n - 1
  · have : a = ⟨n - 1, by omega⟩ := Fin.ext ha
    rw [this, hyl]
  · have := congrFun hg ⟨a.val, by have := a.isLt; omega⟩
    simp only [gx, gy] at this
    rw [this]

theorem xm_top (n : ℕ) (hn : 1 ≤ n) : xm n ⟨n - 1, by omega⟩ = 1 := by
  ext a; rw [xm_apply]; simp; split_ifs <;> omega

theorem xm_inv_m (n : ℕ) (m : Fin n) : (xm n m)⁻¹ m = ⟨n - 1, by have := m.isLt; omega⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq, xm_last]

theorem xm_inv_m1 (n : ℕ) (m : ℕ) (hm : m + 1 < n) :
    (xm n ⟨m, by omega⟩)⁻¹ ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq]; apply Fin.ext; rw [xm_apply]; simp only [Fin.val_mk]; split_ifs <;> omega

theorem len_xm (n : ℕ) (m : Fin n) : coxeterLen (xm n m) = n - 1 - m.val := by
  have key : ∀ d : ℕ, ∀ m : Fin n, n - 1 - m.val = d → coxeterLen (xm n m) = d := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have : m = ⟨n - 1, by have := m.isLt; omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [this, xm_top n (by have := m.isLt; omega), len_one]
    | succ d ih =>
      intro m hm
      have hlt : m.val + 1 < n := by omega
      have hs := s_xm n ⟨m.val, by omega⟩
      have h2 := (left_desc (xm n m) ⟨m.val, by omega⟩).2
      have e1 : (xm n m)⁻¹ ⟨m.val, by omega⟩ = ⟨n - 1, by omega⟩ := xm_inv_m n m
      have e2 : (xm n m)⁻¹ ⟨m.val + 1, by omega⟩ = ⟨m.val, by omega⟩ := xm_inv_m1 n m.val hlt
      rw [e1, e2] at h2
      have h3 := h2 (by rw [Fin.lt_def]; simp; omega)
      rw [hs, ih ⟨m.val + 1, hlt⟩ (by simp; omega)] at h3
      exact h3
  exact key _ m rfl

theorem xm_out (n : ℕ) (i : Fin (n - 1)) (m : Fin n) (h1 : m.val ≠ i.val) (h2 : m.val ≠ i.val + 1) :
    ¬ IsMinCosetRep (projParabolic n) (simpleRefl i * xm n m) := by
  rw [minrep_iff]
  intro h
  by_cases hc : i.val + 1 < m.val
  · have := h ⟨i.val, by omega⟩ (by simp [projParabolic]; omega)
    simp only [Equiv.Perm.mul_apply, simpleRefl, Equiv.swap_apply_def, Fin.lt_def] at this
    split_ifs at this with c1 c2 c3 c4 c5 c6 <;> simp only [Fin.ext_iff, xm_apply] at * <;>
      split_ifs at * <;> omega
  · have hc' : m.val < i.val := by omega
    have := h ⟨i.val - 1, by omega⟩ (by simp [projParabolic]; omega)
    simp only [Equiv.Perm.mul_apply, simpleRefl, Equiv.swap_apply_def, Fin.lt_def] at this
    split_ifs at this with c1 c2 c3 c4 c5 c6 <;> simp only [Fin.ext_iff, xm_apply] at * <;>
      split_ifs at * <;> omega

noncomputable def fB (u : Bool) (t j : ℕ) : Polynomial ℤ :=
  if j = t then 1 else if j < t then (if u then 1 - X else (1 - X) * (-X) ^ (t - 1 - j)) else 0

open Classical in
noncomputable def Bp (n : ℕ) (u : Bool) (y x : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  if IsMinCosetRep (projParabolic n) y ∧ IsMinCosetRep (projParabolic n) x then
    fB u (coxeterLen y) (coxeterLen x) else 0

theorem Bp_xm (n : ℕ) (u : Bool) (m k : Fin n) :
    Bp n u (xm n m) (xm n k) = fB u (n - 1 - m.val) (n - 1 - k.val) := by
  unfold Bp; rw [if_pos ⟨xm_mem n m, xm_mem n k⟩, len_xm, len_xm]

theorem Bp_out (n : ℕ) (u : Bool) (y x : Equiv.Perm (Fin n))
    (hx : ¬ IsMinCosetRep (projParabolic n) x) : Bp n u y x = 0 := by
  unfold Bp; rw [if_neg (fun h => hx h.2)]

theorem proj_rec (n : ℕ) (hn : 2 ≤ n) (u : Bool) (y : Equiv.Perm (Fin n))
    (hy : IsMinCosetRep (projParabolic n) y) (s : Fin (n - 1))
    (hsy : IsMinCosetRep (projParabolic n) (simpleRefl s * y))
    (hl : coxeterLen (simpleRefl s * y) < coxeterLen y) (x : Equiv.Perm (Fin n)) :
    Bp n u y x = heckeTilde (projParabolic n) u s (Bp n u (simpleRefl s * y)) x := by
  have hy' := mem_xm n (by omega) y hy
  set m := y ⟨n - 1, by omega⟩
  have hs1 := s_xm n s
  have hs2 : simpleRefl s * xm n ⟨s.val + 1, by omega⟩ = xm n ⟨s.val, by omega⟩ := by
    rw [← hs1, s_mul_s]
  have hm : m.val = s.val := by
    by_contra hc
    by_cases hc2 : m.val = s.val + 1
    · have : m = ⟨s.val + 1, by omega⟩ := Fin.ext hc2
      rw [hy', this, hs2, len_xm, len_xm] at hl
      simp at hl; omega
    · exact xm_out n s m hc hc2 (hy' ▸ hsy)
  have hmy : y = xm n ⟨s.val, by omega⟩ := hy'.trans (congrArg (xm n) (Fin.ext hm))
  rw [hmy, hs1]
  unfold heckeTilde
  by_cases hx : IsMinCosetRep (projParabolic n) x
  · have hx' := mem_xm n (by omega) x hx
    set k := x ⟨n - 1, by omega⟩
    rw [hx']
    by_cases hk1 : k.val = s.val
    · have hk : k = ⟨s.val, by omega⟩ := Fin.ext hk1
      rw [hk, heckeT_pos (xm_mem _ _) (by rw [hs1]; exact xm_mem _ _) (by rw [hs1, len_xm, len_xm]; simp only [Fin.val_mk]; omega),
        hs1, Bp_xm, Bp_xm, Bp_xm]
      simp only [fB, Fin.val_mk]
      split_ifs <;> first | omega | ring
    by_cases hk2 : k.val = s.val + 1
    · have hk : k = ⟨s.val + 1, by omega⟩ := Fin.ext hk2
      rw [hk, heckeT_up (xm_mem _ _) (by rw [hs2]; exact xm_mem _ _) (by rw [hs2, len_xm, len_xm]; simp only [Fin.val_mk]; omega),
        hs2, Bp_xm, Bp_xm, Bp_xm]
      simp only [fB, Fin.val_mk]
      rw [show n - 1 - s.val - 1 - (n - 1 - (s.val + 1)) = 0 by omega]
      split_ifs <;> first | omega | ring
    · rw [heckeT_out (xm_mem _ _) (xm_out n s k hk1 hk2), Bp_xm, Bp_xm]
      simp only [fB, Fin.val_mk]
      have hk3 : k.val < n := k.isLt
      by_cases hj : n - 1 - k.val < n - 1 - s.val
      · have hj' : n - 1 - k.val < n - 1 - (s.val + 1) := by omega
        rw [show n - 1 - s.val - 1 - (n - 1 - k.val) = (n - 1 - (s.val + 1) - 1 - (n - 1 - k.val)) + 1
            by omega, pow_succ]
        split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | ring
  · rw [heckeT_zero hx, Bp_out _ _ _ _ hx, Bp_out _ _ _ _ hx]; ring

theorem proj_bar (n : ℕ) (hn : 2 ≤ n) (u : Bool) : IsParabolicBarBasis (projParabolic n) u (Bp n u) := by
  have h1 : (1 : Equiv.Perm (Fin n)) = xm n ⟨n - 1, by omega⟩ := (xm_top n (by omega)).symm
  refine ⟨?_, fun y x hx => Bp_out n u y x hx, fun y hy s hsy hl x => proj_rec n hn u y hy s hsy hl x⟩
  intro x
  by_cases hx : IsMinCosetRep (projParabolic n) x
  · have hx' := mem_xm n (by omega) x hx
    rw [hx', h1, Bp_xm]
    simp only [fB, Fin.val_mk]
    by_cases hk : (x ⟨n - 1, by omega⟩).val = n - 1
    · rw [if_pos (by omega), if_pos]; congr 1; exact Fin.ext (by simp [hk])
    · rw [if_neg (by omega), if_neg (by omega), if_neg]
      intro h; apply hk; have := congrArg (fun z => (z ⟨n - 1, by omega⟩).val) h
      simp only [xm_last] at this; simpa using this
  · rw [Bp_out _ _ _ _ hx, if_neg]; rintro rfl; exact hx (by rw [h1]; exact xm_mem _ _)


theorem polyRev_one (d : ℕ) : polyRev d 1 = X ^ d := by
  ext e; rw [polyRev_coeff, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> omega

noncomputable def gP (u : Bool) (j L : ℕ) : Polynomial ℤ :=
  if u then (if j ≤ L then 1 else 0) else (if L = j ∨ L = j + 1 then 1 else 0)

theorem gP_zero (u : Bool) (j L : ℕ) (h : L < j) : gP u j L = 0 := by
  unfold gP; cases u <;> simp <;> omega

theorem sum_trunc (u : Bool) (N L j : ℕ) (hN : L < N) :
    ∑ r ∈ Finset.range N, polyRev (L - r) (gP u r L) * fB u r j =
      ∑ r ∈ Finset.range (L + 1), polyRev (L - r) (gP u r L) * fB u r j := by
  symm
  apply Finset.sum_subset
  · intro r; simp only [Finset.mem_range]; omega
  · intro r _ hr
    simp only [Finset.mem_range] at hr
    rw [gP_zero u r L (by omega), polyRev_zero, zero_mul]

theorem sum_true (L j : ℕ) :
    ∑ r ∈ Finset.range (L + 1), X ^ (L - r) * fB true r j = if j ≤ L then 1 else 0 := by
  induction L with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, fB]
    split_ifs <;> first | omega | simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ r ∈ Finset.range (L + 1), X ^ (L + 1 - r) * fB true r j =
        X * ∑ r ∈ Finset.range (L + 1), X ^ (L - r) * fB true r j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [show L + 1 - r = (L - r) + 1 by omega, pow_succ]; ring
    rw [e, ih]
    simp only [fB, Nat.sub_self, pow_zero, one_mul]
    split_ifs <;> first | omega | ring

theorem sum_id (u : Bool) (N L j : ℕ) (hN : L < N) :
    ∑ r ∈ Finset.range N, polyRev (L - r) (gP u r L) * fB u r j = gP u j L := by
  rw [sum_trunc u N L j hN]
  cases u with
  | true =>
    have : ∑ r ∈ Finset.range (L + 1), polyRev (L - r) (gP true r L) * fB true r j =
        ∑ r ∈ Finset.range (L + 1), X ^ (L - r) * fB true r j := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      simp only [gP, if_true, if_pos (show r ≤ L by omega), polyRev_one]
    rw [this, sum_true]; simp [gP]
  | false =>
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      simp only [zero_add, Finset.sum_range_one, gP, fB]
      simp only [Bool.false_eq_true, if_false, Nat.sub_self]
      split_ifs <;> simp_all [polyRev_one] <;> omega
    · rw [Finset.sum_eq_add L (L - 1) (by omega)]
      · have h1 : (L = L - 1 ∨ L = L - 1 + 1) := Or.inr (by omega)
        have h2 : (L = L ∨ L = L + 1) := Or.inl rfl
        simp only [gP, Bool.false_eq_true, if_false, true_or, if_true, if_pos h1]
        rw [show L - (L - 1) = 1 by omega, Nat.sub_self, polyRev_one, polyRev_one]
        simp only [fB, Bool.false_eq_true, if_false]
        split_ifs <;> try omega
        all_goals first
          | ring1
          | (rw [show L - 1 - j = 0 by omega]; ring1)
          | (rw [show L - 1 - j = (L - 1 - 1 - j) + 1 by omega, pow_succ]; ring)
      · intro r hr hne
        simp only [gP, Bool.false_eq_true, if_false]
        rw [if_neg (by omega), polyRev_zero, zero_mul]
      · intro h; exfalso; apply h; simp
      · intro h; exfalso; apply h; simp only [Finset.mem_range]; omega

open Classical in
noncomputable def Pp (n : ℕ) (u : Bool) (x y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  if IsMinCosetRep (projParabolic n) x ∧ IsMinCosetRep (projParabolic n) y then
    gP u (coxeterLen x) (coxeterLen y) else 0

theorem Pp_in (n : ℕ) (u : Bool) (x y : Equiv.Perm (Fin n))
    (hx : IsMinCosetRep (projParabolic n) x) (hy : IsMinCosetRep (projParabolic n) y) :
    Pp n u x y = gP u (coxeterLen x) (coxeterLen y) := by
  unfold Pp; rw [if_pos ⟨hx, hy⟩]

theorem Bp_in (n : ℕ) (u : Bool) (x y : Equiv.Perm (Fin n))
    (hx : IsMinCosetRep (projParabolic n) x) (hy : IsMinCosetRep (projParabolic n) y) :
    Bp n u y x = fB u (coxeterLen y) (coxeterLen x) := by
  unfold Bp; rw [if_pos ⟨hy, hx⟩]

theorem len_lt (n : ℕ) (hn : 1 ≤ n) (x : Equiv.Perm (Fin n)) (hx : IsMinCosetRep (projParabolic n) x) :
    coxeterLen x < n := by
  rw [mem_xm n hn x hx, len_xm]; omega

theorem eq_of_len (n : ℕ) (hn : 1 ≤ n) (x y : Equiv.Perm (Fin n))
    (hx : IsMinCosetRep (projParabolic n) x) (hy : IsMinCosetRep (projParabolic n) y)
    (h : coxeterLen x = coxeterLen y) : x = y := by
  rw [mem_xm n hn x hx, mem_xm n hn y hy] at h ⊢
  rw [len_xm, len_xm] at h
  congr 1; apply Fin.ext
  have := (x ⟨n - 1, by omega⟩).isLt; have := (y ⟨n - 1, by omega⟩).isLt
  omega

theorem sum_W (n : ℕ) (hn : 1 ≤ n) {inst : DecidablePred (IsMinCosetRep (projParabolic n))}
    (F : ℕ → Polynomial ℤ) (G : Equiv.Perm (Fin n) → Polynomial ℤ)
    (hG : ∀ z, IsMinCosetRep (projParabolic n) z → G z = F (coxeterLen z)) :
    ∑ z ∈ Finset.univ.filter (IsMinCosetRep (projParabolic n)), G z =
      ∑ r ∈ Finset.range n, F r := by
  rw [Finset.sum_congr rfl (fun z hz => hG z (Finset.mem_filter.mp hz).2)]
  have himg : Finset.univ.filter (IsMinCosetRep (projParabolic n)) =
      Finset.univ.image (xm n) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz; exact ⟨_, (mem_xm n hn z hz).symm⟩
    · rintro ⟨m, rfl⟩; exact xm_mem n m
  have hinj : Function.Injective (xm n) := by
    intro a b h
    have := congrArg (fun z => z ⟨n - 1, by have := a.isLt; omega⟩) h
    simpa [xm_last] using this
  rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  simp_rw [len_xm]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (n - 1 - k)) n]
  exact Finset.sum_range_reflect F n

theorem proj_kl (n : ℕ) (hn : 2 ≤ n) (u : Bool) : IsParabolicKL (projParabolic n) (Bp n u) (Pp n u) := by
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Pp_in n u y y hy hy]; unfold gP; cases u <;> simp
  · intro x hx
    rcases hx with hx | ⟨hne, hle⟩
    · unfold Pp; rw [if_neg (fun h => hx h.1)]
    · by_cases hxW : IsMinCosetRep (projParabolic n) x
      · rw [Pp_in n u x y hxW hy]
        apply gP_zero
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (eq_of_len n (by omega) x y hxW hy h.symm) hne
      · unfold Pp; rw [if_neg (fun h => hxW h.1)]
  · intro x hx hlt d hd
    rw [Pp_in n u x y hx hy]
    unfold gP
    have hd0 : d ≠ 0 := by omega
    split_ifs <;> simp [Polynomial.coeff_one, hd0]
  · intro x hx
    rw [sum_W n (by omega)
      (fun r => polyRev (coxeterLen y - r) (gP u r (coxeterLen y)) * fB u r (coxeterLen x)) _
      (fun z hz => by rw [Pp_in n u z y hz hy, Bp_in n u x z hx hz]),
      sum_id u n _ _ (len_lt n (by omega) y hy), Pp_in n u x y hx hy]

theorem NN_last {n : ℕ} (x y : Equiv.Perm (Fin n)) (i j : Fin n) (hi : i.val = n - 1) :
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card := by
  apply Finset.card_le_card_of_injOn (fun a => x.symm (y a))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
    refine ⟨?_, by simpa using ha.2⟩
    rw [Fin.le_def]; have := (x.symm (y a)).isLt; omega
  · intro a _ b _ h; simpa using h

theorem bruhat_xm (n : ℕ) (m m' : Fin n) (h : m'.val ≤ m.val) : BruhatLe (xm n m) (xm n m') := by
  intro i j
  by_cases hi : i.val = n - 1
  · exact NN_last _ _ i j hi
  · apply Finset.card_le_card
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [Fin.le_def] at h1 h2 ⊢
    rw [xm_apply] at h2 ⊢
    have := i.isLt
    split_ifs at h2 ⊢ <;> omega

theorem bruhat_xm_rev (n : ℕ) (hn : 2 ≤ n) (m m' : Fin n) (h : BruhatLe (xm n m) (xm n m')) :
    m'.val ≤ m.val := by
  by_contra hc
  push Not at hc
  have e := h ⟨n - 2, by omega⟩ m
  have c1 : (Finset.univ.filter (fun a : Fin n => a ≤ ⟨n - 2, by omega⟩ ∧ xm n m a ≤ m)) =
      Finset.univ.filter (fun a : Fin n => a.val < m.val) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, xm_apply]
    have := a.isLt
    split_ifs <;> omega
  have c2 : (Finset.univ.filter (fun a : Fin n => a ≤ ⟨n - 2, by omega⟩ ∧ xm n m' a ≤ m)) =
      Finset.univ.filter (fun a : Fin n => a.val < m.val + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, xm_apply]
    have := a.isLt
    split_ifs <;> omega
  rw [c1, c2] at e
  have k1 : (Finset.univ.filter (fun a : Fin n => a.val < m.val)).card = m.val := by
    rw [Fin.card_filter_val_lt]; have := m.isLt; omega
  have k2 : (Finset.univ.filter (fun a : Fin n => a.val < m.val + 1)).card = m.val + 1 := by
    rw [Fin.card_filter_val_lt]; have := m'.isLt; omega
  omega

theorem bruhat_proj (n : ℕ) (hn : 2 ≤ n) (x y : Equiv.Perm (Fin n))
    (hx : IsMinCosetRep (projParabolic n) x) (hy : IsMinCosetRep (projParabolic n) y) :
    BruhatLe x y ↔ coxeterLen x ≤ coxeterLen y := by
  rw [mem_xm n (by omega) x hx, mem_xm n (by omega) y hy, len_xm, len_xm]
  have := (x ⟨n - 1, by omega⟩).isLt; have := (y ⟨n - 1, by omega⟩).isLt
  constructor
  · intro h; have := bruhat_xm_rev n hn _ _ h; omega
  · intro h; exact bruhat_xm n _ _ (by omega)

theorem part3 : ∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) false B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          P x y = (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1 then 1 else 0) ∧
          (P x y ≠ 0 ↔ coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1)) ∧
        (3 ≤ n → ∃ x y, IsMinCosetRep (projParabolic n) x ∧ IsMinCosetRep (projParabolic n) y ∧
          BruhatLe x y ∧ x ≠ y ∧ P x y = 0) := by
  intro n hn
  refine ⟨Bp n false, Pp n false, proj_bar n hn false, proj_kl n hn false, ?_, ?_⟩
  · intro x y hx hy
    rw [Pp_in n false x y hx hy]
    refine ⟨by simp [gP], ?_⟩
    simp only [gP, Bool.false_eq_true, if_false]
    split_ifs with h <;> simp [h]
  · intro h3
    refine ⟨xm n ⟨n - 1, by omega⟩, xm n ⟨n - 3, by omega⟩, xm_mem _ _, xm_mem _ _,
      by rw [xm_top n (by omega)]; exact bruhat_one _, ?_, ?_⟩
    · intro h
      have := congrArg coxeterLen h
      rw [len_xm, len_xm] at this; simp only [Fin.val_mk] at this; omega
    · rw [Pp_in n false _ _ (xm_mem _ _) (xm_mem _ _), len_xm, len_xm]
      simp only [gP, Bool.false_eq_true, if_false, Fin.val_mk]
      rw [if_neg (by omega)]

theorem part4 : ∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) true B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          (BruhatLe x y → P x y = 1) ∧ (¬ BruhatLe x y → P x y = 0) ∧
          (P x y ≠ 0 ↔ BruhatLe x y)) := by
  intro n hn
  refine ⟨Bp n true, Pp n true, proj_bar n hn true, proj_kl n hn true, ?_⟩
  intro x y hx hy
  rw [Pp_in n true x y hx hy, bruhat_proj n hn x y hx hy]
  unfold gP
  simp only [if_true]
  refine ⟨fun h => if_pos h, fun h => if_neg h, ?_⟩
  split_ifs with h <;> simp [h]

end X269w2B

theorem OMA.solution : type_of% @OMA.S_mo_91414.main := by
  refine ⟨?_, ?_, X269w2B.part3, X269w2B.part4, X269w2B.part5, X269w2B.part6,
    ⟨X269w2B.part7a, X269w2B.part7b⟩⟩
  · intro n J x y z
    obtain ⟨h1, h2, h3⟩ := X269w2B.bruhat_part1 x y z
    exact ⟨h1, h2, h3, X269w2B.len_one, X269w2B.len_s, fun s => X269w2B.right_desc_iff x s,
      fun s hy hl => X269w2B.deodhar J y s hy hl⟩
  · intro n J u
    exact ⟨fun s v _ y hy => X269w2B.hecke_inv J u s v y hy, X269w2B.B_unique J u,
      fun B P₁ P₂ hBd hBt h₁ h₂ => X269w2B.P_unique J B P₁ P₂ hBd hBt h₁ h₂,
      fun B P hBd hBb hP => X269w2B.bruhat_support J B P hBd hBb hP⟩
