import OMAStatements.S_arxiv_2108_13406_c2
import Mathlib

namespace PsiSmall
open OMA.S_arxiv_2108_13406_c2 Finset
open scoped Pointwise

variable {n : ℕ} [NeZero n]

/-- the sumset of `{m, a, -a}` with `2m = 0` -/
lemma mem3 {a m : ZMod n} (hm : m + m = 0) (ℓ : ℕ) (x : ZMod n) :
    x ∈ ℓ • ({m, a, -a} : Finset (ZMod n)) ↔
      ∃ j : ℤ, ((|j| ≤ ℓ ∧ (2 : ℤ) ∣ ℓ - j ∧ x = j * a) ∨ (|j| + 1 ≤ ℓ ∧ (2 : ℤ) ∣ ℓ - j - 1 ∧ x = j * a + m)) := by
  induction ℓ generalizing x with
  | zero =>
    simp only [zero_smul, mem_zero]
    constructor
    · rintro rfl; exact ⟨0, Or.inl (by simp)⟩
    · rintro ⟨j, ⟨h, -, rfl⟩ | ⟨h, -⟩⟩
      · have : j = 0 := by simpa using h
        simp [this]
      · exfalso; have := abs_nonneg j; push_cast at h; omega
  | succ ℓ ih =>
    rw [succ_nsmul, mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨j, hj⟩ := (ih y).1 hy
      simp only [mem_insert, mem_singleton] at hz
      push_cast
      rcases hj with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> rcases hz with rfl | rfl | rfl
      · exact ⟨j, Or.inr ⟨by omega, by omega, rfl⟩⟩
      · exact ⟨j + 1, Or.inl ⟨by rw [abs_le] at *; omega, by omega, by push_cast; ring⟩⟩
      · exact ⟨j - 1, Or.inl ⟨by rw [abs_le] at *; omega, by omega, by push_cast; ring⟩⟩
      · exact ⟨j, Or.inl ⟨by omega, by omega, by rw [add_assoc, hm, add_zero]⟩⟩
      · exact ⟨j + 1, Or.inr ⟨by have := abs_add_le j 1; simp at this; omega, by omega, by push_cast; ring⟩⟩
      · exact ⟨j - 1, Or.inr ⟨by have := abs_sub j 1; simp at this; omega, by omega, by push_cast; ring⟩⟩
    · rintro ⟨j, h⟩
      push_cast at h
      have hp : a ∈ ({m, a, -a} : Finset (ZMod n)) := by simp
      have hq : -a ∈ ({m, a, -a} : Finset (ZMod n)) := by simp
      have hr : m ∈ ({m, a, -a} : Finset (ZMod n)) := by simp
      rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · rcases le_or_gt j 0 with h0 | h0
        · refine ⟨_, (ih (((j + 1 : ℤ) : ZMod n) * a)).2 ⟨j + 1, Or.inl ⟨?_, by omega, rfl⟩⟩, -a, hq, by push_cast; ring⟩
          rw [abs_le] at *; omega
        · refine ⟨_, (ih (((j - 1 : ℤ) : ZMod n) * a)).2 ⟨j - 1, Or.inl ⟨?_, by omega, rfl⟩⟩, a, hp, by push_cast; ring⟩
          rw [abs_le] at *; omega
      · exact ⟨_, (ih (j * a)).2 ⟨j, Or.inl ⟨by omega, by omega, rfl⟩⟩, m, hr, rfl⟩

/-- the sumset of `{a, -a}` -/
lemma mem2 {a : ZMod n} (ℓ : ℕ) (x : ZMod n) :
    x ∈ ℓ • ({a, -a} : Finset (ZMod n)) ↔ ∃ j : ℤ, |j| ≤ ℓ ∧ (2 : ℤ) ∣ ℓ - j ∧ x = j * a := by
  induction ℓ generalizing x with
  | zero =>
    simp only [zero_smul, mem_zero]
    constructor
    · rintro rfl; exact ⟨0, by simp⟩
    · rintro ⟨j, h, -, rfl⟩
      have : j = 0 := by simpa using h
      simp [this]
  | succ ℓ ih =>
    rw [succ_nsmul, mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨j, h1, h2, rfl⟩ := (ih y).1 hy
      simp only [mem_insert, mem_singleton] at hz
      push_cast
      rcases hz with rfl | rfl
      · exact ⟨j + 1, by rw [abs_le] at *; omega, by omega, by push_cast; ring⟩
      · exact ⟨j - 1, by rw [abs_le] at *; omega, by omega, by push_cast; ring⟩
    · rintro ⟨j, h1, h2, rfl⟩
      push_cast at h1 h2
      have hp : a ∈ ({a, -a} : Finset (ZMod n)) := by simp
      have hq : -a ∈ ({a, -a} : Finset (ZMod n)) := by simp
      rcases le_or_gt j 0 with h0 | h0
      · refine ⟨_, (ih (((j + 1 : ℤ) : ZMod n) * a)).2 ⟨j + 1, ?_, by omega, rfl⟩, -a, hq, by push_cast; ring⟩
        rw [abs_le] at *; omega
      · refine ⟨_, (ih (((j - 1 : ℤ) : ZMod n) * a)).2 ⟨j - 1, ?_, by omega, rfl⟩, a, hp, by push_cast; ring⟩
        rw [abs_le] at *; omega

lemma card_split {ℓ : ℕ} {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) :
    (ℓ • S).card + S.card = n := by
  rw [← card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 h.2.1), h.2.2, card_univ, ZMod.card]

lemma nonempty {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) : S.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have := card_split h
  have e : ℓ • (∅ : Finset (ZMod n)) = ∅ := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    rw [succ_nsmul, add_empty]
  rw [e] at this
  simp at this; exact NeZero.ne n this.symm

lemma two_card {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) :
    2 * S.card ≤ n := by
  have h1 := card_split h
  have hne := nonempty hℓ h
  have h2 : S.card ≤ (ℓ • S).card := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    rw [succ_nsmul]
    exact card_le_card_add_left (hne.nsmul)
  omega

lemma int_eq {u v : ℤ} (h : (u : ZMod n) = v) : (n : ℤ) ∣ u - v := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub v u n).1 h.symm
  exact this

lemma one_case {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (he : Even ℓ) {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S)
    (hc : S.card = 1) : n = 2 := by
  obtain ⟨a, rfl⟩ := card_eq_one.1 hc
  have h1 := card_split h
  have h2 : ℓ • ({a} : Finset (ZMod n)) = {ℓ • a} := by
    clear hℓ he h hc h1
    induction ℓ with
    | zero => ext; simp
    | succ k ih => rw [succ_nsmul, ih, singleton_add_singleton, succ_nsmul]
  rw [h2] at h1; simpa using h1.symm

lemma two_case {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (he : Even ℓ) {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S)
    (hc : S.card = 2) : n = 4 ∨ n = ℓ + 3 := by
  obtain ⟨l, rfl⟩ := he
  have hn := two_card hℓ h
  rw [hc] at hn
  -- shape of S
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  have hS : ({a, b} : Finset (ZMod n)) = {a, -a} := by
    have h1 := h.1 a (by simp)
    have h2 := h.1 b (by simp)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (by rw [← h1, ← h2, neg_neg]) hab
      · -- both are their own negatives: then the sumset argument uses n = 4 or contradiction
        exfalso
        have e1 : a + a = 0 := by nth_rw 1 [← h1]; simp
        have e2 : b + b = 0 := by nth_rw 1 [← h2]; simp
        -- at most one nonzero solution of 2x = 0
        have f : ∀ x : ZMod n, x + x = 0 → x = 0 ∨ 2 * x.val = n := by
          intro x hx
          have : ((2 * x.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hx
          rw [ZMod.natCast_eq_zero_iff] at this
          have hl := ZMod.val_lt x
          obtain ⟨c, hc⟩ := this
          have : c < 2 := by
            by_contra hh
            have := Nat.mul_le_mul_left n (not_lt.1 hh); omega
          interval_cases c
          · left; exact (ZMod.val_eq_zero x).1 (by omega)
          · right; omega
        have nz : (0 : ZMod n) ∉ ({a, b} : Finset (ZMod n)) := by
          intro h0
          have : (0 : ZMod n) ∈ (l + l) • ({a, b} : Finset (ZMod n)) := by
            have := nsmul_mem_nsmul (n := l + l) h0; simpa using this
          have := mem_inter.2 ⟨this, h0⟩
          rw [h.2.1] at this; simp at this
        simp only [mem_insert, mem_singleton, not_or] at nz
        rcases f a e1 with q1 | q1
        · exact nz.1 q1.symm
        · rcases f b e2 with q2 | q2
          · exact nz.2 q2.symm
          · exact hab (ZMod.val_injective n (by omega))
    · rw [h1]
  rw [hS] at h
  have hane : a ≠ -a := by
    intro hh; rw [hS, ← hh] at hc; simp at hc
  have cov : ∀ x : ZMod n, (x = a ∨ x = -a) ∨ ∃ j : ℤ, |j| ≤ ((l + l : ℕ) : ℤ) ∧ (2 : ℤ) ∣ ((l + l : ℕ) : ℤ) - j ∧ x = j * a := by
    intro x
    have := mem_univ x
    rw [← h.2.2, mem_union, mem2] at this
    rcases this with h | h
    · exact Or.inr h
    · left; simpa using h
  have dis : ∀ j : ℤ, |j| ≤ ((l + l : ℕ) : ℤ) → (2 : ℤ) ∣ ((l + l : ℕ) : ℤ) - j → (j : ZMod n) * a ≠ a := by
    intro j h1 h2 h3
    have := mem_inter.2 ⟨(mem2 (l + l) _).2 ⟨j, h1, h2, h3.symm⟩, (by simp : a ∈ ({a, -a} : Finset (ZMod n)))⟩
    rw [h.2.1] at this; simp at this
  -- upper bound by counting
  have hub : n ≤ l + l + 3 := by
    have h1 := card_split h
    have h2 : ((l + l) • ({a, -a} : Finset (ZMod n))).card ≤ l + l + 1 := by
      have : (l + l) • ({a, -a} : Finset (ZMod n)) ⊆
          (range (l + l + 1)).image (fun i : ℕ => ((2 * (i : ℤ) - (l + l) : ℤ) : ZMod n) * a) := by
        intro x hx
        obtain ⟨j, h1, h2, rfl⟩ := (mem2 _ _).1 hx
        rw [abs_le] at h1
        push_cast at h1 h2
        refine mem_image.2 ⟨((j + (l + l)) / 2).toNat, by simp; omega, ?_⟩
        congr 2; omega
      exact (card_le_card this).trans (card_image_le.trans (by simp))
    rw [hS] at hc; omega
  -- a is a unit
  obtain ⟨c, hc1⟩ : ∃ c : ZMod n, c * a = 1 := by
    rcases cov 1 with (h | h) | ⟨j, -, -, h⟩
    · exact ⟨1, by rw [one_mul, h]⟩
    · exact ⟨-1, by rw [neg_one_mul]; exact h.symm⟩
    · exact ⟨j, h.symm⟩
  have canc : ∀ u v : ZMod n, u * a = v * a → u = v := by
    intro u v h
    have := congrArg (· * c) h
    simpa [mul_assoc, mul_comm a c, hc1] using this
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · left
    rcases cov ((3 : ℤ) * a) with (h | h) | ⟨j, h1, h2, h⟩
    · have := int_eq (n := n) (u := 3) (v := 1) (canc _ _ (by rw [h]; push_cast; ring))
      have := Int.le_of_dvd (by norm_num) this
      omega
    · have := int_eq (n := n) (u := 3) (v := -1) (canc _ _ (by rw [h]; push_cast; ring))
      have := Int.le_of_dvd (by norm_num) this
      omega
    · have := int_eq (n := n) (canc _ _ h)
      have h3 : (2 : ℤ) ∣ 3 - j := dvd_trans ⟨k, by rw [hk]; push_cast; ring⟩ this
      push_cast at h2; omega
  · right
    by_contra hne
    refine dis (1 - n) (by rw [abs_le]; push_cast; omega) (by push_cast; omega) ?_
    push_cast; rw [ZMod.natCast_self]; ring

lemma three_case {ℓ : ℕ} {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) (hℓ : 2 ≤ ℓ)
    (hc : S.card = 3) : n ≤ 2 * ℓ + 4 := by
  -- an odd symmetric set has an element with m + m = 0
  obtain ⟨m, hmS, hm⟩ : ∃ m ∈ S, m + m = 0 := by
    by_contra hh
    push Not at hh
    have : Even S.card := by
      have := Finset.sum_involution (s := S) (f := fun _ => (1 : ZMod 2)) (fun a _ => -a)
        (fun a _ => by decide) (fun a ha _ e => hh a ha (by nth_rw 1 [← e]; simp))
        (fun a ha => h.1 a ha) (fun a _ => neg_neg a)
      rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at this
      exact even_iff_two_dvd.2 this
    rw [hc] at this; exact absurd this (by decide)
  obtain ⟨a, haS, ham⟩ : ∃ a ∈ S, a ≠ m := by
    by_contra hh
    push Not at hh
    have : S ⊆ {m} := fun x hx => by simpa using hh x hx
    have := card_le_card this; simp at this; omega
  have hS : S ⊆ {m, a, -a} ∨ a = -a := by
    by_cases h1 : a = -a
    · exact Or.inr h1
    · left
      have hmn : m ≠ -a := by
        intro e; apply ham
        have : a = -m := by rw [e, neg_neg]
        rw [this]; exact neg_eq_of_add_eq_zero_left hm
      have hsub : ({m, a, -a} : Finset (ZMod n)) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmS
        · exact haS
        · exact h.1 _ haS
      have h3 : ({m, a, -a} : Finset (ZMod n)).card = 3 := card_eq_three.2 ⟨m, a, -a, ham.symm, hmn, h1, rfl⟩
      exact (eq_of_subset_of_card_le hsub (by omega)).symm.subset
  rcases hS with hS | hS
  · have h1 := card_split h
    have h2 : (ℓ • S).card ≤ (ℓ + 1) + ℓ := by
      have : ℓ • S ⊆
          (range (ℓ + 1)).image (fun i : ℕ => ((2 * (i : ℤ) - ℓ : ℤ) : ZMod n) * a) ∪
          (range ℓ).image (fun i : ℕ => ((2 * (i : ℤ) - (ℓ - 1) : ℤ) : ZMod n) * a + m) := by
        intro x hx
        have hx := nsmul_subset_nsmul_left hS hx
        obtain ⟨j, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩ := (mem3 hm _ _).1 hx
        · rw [abs_le] at h1
          refine mem_union_left _ (mem_image.2 ⟨((j + ℓ) / 2).toNat, by simp; omega, ?_⟩)
          congr 2; omega
        · have h1 : |j| ≤ ℓ - 1 := by omega
          rw [abs_le] at h1
          refine mem_union_right _ (mem_image.2 ⟨((j + (ℓ - 1)) / 2).toNat, by simp; omega, ?_⟩)
          congr 3; omega
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
    omega
  · -- two different solutions of 2x = 0, so one is 0, impossible
    exfalso
    have f : ∀ x : ZMod n, x + x = 0 → x = 0 ∨ 2 * x.val = n := by
      intro x hx
      have : ((2 * x.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hx
      rw [ZMod.natCast_eq_zero_iff] at this
      have hl := ZMod.val_lt x
      obtain ⟨c, hc⟩ := this
      have : c < 2 := by
        by_contra hh
        have := Nat.mul_le_mul_left n (not_lt.1 hh); omega
      interval_cases c
      · left; exact (ZMod.val_eq_zero x).1 (by omega)
      · right; omega
    have nz : (0 : ZMod n) ∉ S := by
      intro h0
      have : (0 : ZMod n) ∈ ℓ • S := by
        have := nsmul_mem_nsmul (n := ℓ) h0; simpa using this
      have := mem_inter.2 ⟨this, h0⟩
      rw [h.2.1] at this; simp at this
    rcases f m hm with q1 | q1
    · exact nz (q1 ▸ hmS)
    · rcases f a (by nth_rw 1 [hS]; simp) with q2 | q2
      · exact nz (q2 ▸ haS)
      · exact ham (ZMod.val_injective n (by omega))

/-- a set of the smallest size exists once one set exists -/
lemma psi_spec {ℓ : ℕ} {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) :
    (∃ T : Finset (ZMod n), IsSymmCompleteSumFree ℓ n T ∧ T.card = psi ℓ n) ∧ psi ℓ n ≤ S.card :=
  ⟨Nat.sInf_mem (s := {k | ∃ S : Finset (ZMod n), IsSymmCompleteSumFree ℓ n S ∧ S.card = k}) ⟨_, S, h, rfl⟩,
    Nat.sInf_le ⟨S, h, rfl⟩⟩

lemma psi_get {ℓ : ℕ} (h : psi ℓ n ≠ 0) :
    ∃ T : Finset (ZMod n), IsSymmCompleteSumFree ℓ n T ∧ T.card = psi ℓ n := by
  have : {k | ∃ S : Finset (ZMod n), IsSymmCompleteSumFree ℓ n S ∧ S.card = k}.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty] at hh
    exact h (by rw [psi, hh, Nat.sInf_empty])
  exact Nat.sInf_mem this

lemma pos_of {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {S : Finset (ZMod n)} (h : IsSymmCompleteSumFree ℓ n S) : 0 < psi ℓ n := by
  obtain ⟨⟨T, hT, hc⟩, -⟩ := psi_spec h
  rw [← hc]; exact (nonempty hℓ hT).card_pos

/-- verification of a set `{1, -1}` -/
lemma ex2 {ℓ : ℕ} (he : Even ℓ) (hℓ : 2 ≤ ℓ) (hn : n = 4 ∨ n = ℓ + 3 ∨ n = 2) :
    IsSymmCompleteSumFree ℓ n ({1, -1} : Finset (ZMod n)) := by
  obtain ⟨l, rfl⟩ := he
  refine ⟨by simp, ?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, mem2] at hx
    obtain ⟨⟨j, h1, h2, rfl⟩, h3⟩ := hx
    rw [abs_le] at h1
    simp only [mem_insert, mem_singleton, mul_one] at h3
    push_cast at h1 h2
    have h3 : (n : ℤ) ∣ j - 1 ∨ (n : ℤ) ∣ j + 1 := by
      rcases h3 with h3 | h3
      · left; exact int_eq (by push_cast; exact h3)
      · right; have := int_eq (n := n) (u := j) (v := -1) (by push_cast; exact h3); simpa using this
    rcases hn with rfl | rfl | rfl
    · push_cast at h3; omega
    · push_cast at h3
      rcases h3 with ⟨c, h3⟩ | ⟨c, h3⟩
      all_goals
        have : -2 < c := by by_contra hh; nlinarith
        have : c < 2 := by by_contra hh; nlinarith
        obtain rfl | rfl | rfl : c = -1 ∨ c = 0 ∨ c = 1 := by omega
        all_goals omega
    · push_cast at h3; omega
  · rw [eq_univ_iff_forall]
    intro x
    rw [mem_union, mem2]
    have hl := ZMod.val_lt x
    have hv := ZMod.natCast_zmod_val x
    set v := x.val
    simp only [mem_insert, mem_singleton, mul_one]
    have pos : ∀ j : ℤ, |j| ≤ ((l + l : ℕ) : ℤ) → (2 : ℤ) ∣ ((l + l : ℕ) : ℤ) - j → x = j →
      (∃ j : ℤ, |j| ≤ ((l + l : ℕ) : ℤ) ∧ (2 : ℤ) ∣ ((l + l : ℕ) : ℤ) - j ∧ x = j) ∨ (x = 1 ∨ x = -1) :=
      fun j a b c => Or.inl ⟨j, a, b, c⟩
    have neg1 : v + 1 = n → x = -1 := by
      intro h
      have : ((v + 1 : ℕ) : ZMod n) = 0 := by rw [h, ZMod.natCast_self]
      push_cast at this; rw [hv] at this; linear_combination this
    have negj : x = ((v : ℤ) - n : ℤ) := by push_cast; rw [ZMod.natCast_self, hv]; ring
    have posj : x = ((v : ℤ) : ZMod n) := by push_cast; rw [hv]
    by_cases h1 : v = 1
    · right; left; rw [← hv, h1]; simp
    by_cases h2 : v + 1 = n
    · right; right; exact neg1 h2
    rcases Nat.even_or_odd' v with ⟨k, hk | hk⟩
    · exact pos v (by rw [abs_le]; push_cast; omega) (by push_cast; omega) posj
    · exact pos (v - n) (by rw [abs_le]; push_cast; omega) (by push_cast; omega) negj

lemma ex3 {ℓ : ℕ} (he : Even ℓ) (hℓ : 2 ≤ ℓ) :
    IsSymmCompleteSumFree ℓ (2 * ℓ + 4) ({((ℓ + 2 : ℕ) : ZMod (2 * ℓ + 4)), 1, -1} : Finset (ZMod (2 * ℓ + 4))) := by
  obtain ⟨l, rfl⟩ := he
  have hm : ((l + l + 2 : ℕ) : ZMod (2 * (l + l) + 4)) + ((l + l + 2 : ℕ) : ZMod (2 * (l + l) + 4)) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact ⟨1, by ring⟩
  have smal : ∀ u v : ℤ, ((u : ZMod (2 * (l + l) + 4)) = v) → -(2 * (l + l) + 4 : ℤ) < u - v → u - v < 2 * (l + l) + 4 → u = v := by
    intro u v h h1 h2
    obtain ⟨c, h3⟩ := int_eq h
    push_cast at h3
    have : -1 < c := by by_contra hh; nlinarith
    have : c < 1 := by by_contra hh; nlinarith
    obtain rfl : c = 0 := by omega
    omega
  have par : ∀ u v : ℤ, ((u : ZMod (2 * (l + l) + 4)) = v) → (2 : ℤ) ∣ u - v := by
    intro u v h
    exact dvd_trans ⟨l + l + 2, by push_cast; ring⟩ (int_eq h)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · left; exact neg_eq_of_add_eq_zero_left hm
    · right; right; rfl
    · right; left; simp
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, mem3 hm] at hx
    obtain ⟨⟨j, h⟩, h3⟩ := hx
    simp only [mem_insert, mem_singleton, mul_one] at h3 h
    rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · rw [abs_le] at h1
      push_cast at h1 h2
      rcases h3 with h3 | h3 | h3
      · have := smal j (l + l + 2) (by push_cast at h3 ⊢; exact h3) (by omega) (by omega); omega
      · have := par j 1 (by push_cast; exact h3); omega
      · have := par j (-1) (by push_cast; exact h3); omega
    · have h1 : |j| ≤ ((l + l : ℕ) : ℤ) - 1 := by omega
      rw [abs_le] at h1
      push_cast at h1 h2
      rcases h3 with h3 | h3 | h3
      · have := par j 0 (by push_cast at h3 ⊢; linear_combination h3); omega
      · have := smal (j + (l + l + 2)) 1 (by push_cast at h3 ⊢; exact h3) (by omega) (by omega); omega
      · have := smal (j + (l + l + 2)) (2 * (l + l) + 3)
          (by have h0 : ((2 * (l + l) + 4 : ℕ) : ZMod (2 * (l + l) + 4)) = 0 := ZMod.natCast_self _
              push_cast at h3 h0 ⊢; linear_combination h3 - h0) (by omega) (by omega)
        omega
  · rw [eq_univ_iff_forall]
    intro x
    rw [mem_union, mem3 hm]
    have hl := ZMod.val_lt x
    have hv := ZMod.natCast_zmod_val x
    set v := x.val
    have h0 : ((2 * (l + l) + 4 : ℕ) : ZMod (2 * (l + l) + 4)) = 0 := ZMod.natCast_self _
    simp only [mem_insert, mem_singleton, mul_one]
    by_cases h1 : v = 1
    · right; right; left; rw [← hv, h1]; simp
    by_cases h2 : v = 2 * (l + l) + 3
    · right; right; right; rw [← hv, h2]; push_cast at h0 ⊢; linear_combination h0
    by_cases h3 : v = l + l + 2
    · right; left; rw [← hv, h3]
    left
    rcases Nat.even_or_odd' v with ⟨k, hk | hk⟩
    · by_cases h4 : v ≤ l + l
      · exact ⟨v, Or.inl ⟨by rw [abs_le]; push_cast; omega, by push_cast; omega, by push_cast; rw [hv]⟩⟩
      · exact ⟨v - (2 * (l + l) + 4), Or.inl ⟨by rw [abs_le]; push_cast; omega, by push_cast; omega,
          by push_cast at h0 ⊢; rw [hv]; linear_combination h0⟩⟩
    · refine ⟨v - (l + l + 2), Or.inr ⟨?_, by push_cast; omega, by push_cast; rw [hv]; ring⟩⟩
      have : |(v : ℤ) - (l + l + 2)| ≤ ((l + l : ℕ) : ℤ) - 1 := by rw [abs_le]; push_cast; omega
      omega

lemma psi_two {ℓ : ℕ} (he : Even ℓ) (hℓ : 2 ≤ ℓ) : psi ℓ 2 = 1 := by
  have h := ex2 (n := 2) he hℓ (by simp)
  have h1 := (psi_spec h).2
  have h2 := pos_of hℓ h
  have : ({1, -1} : Finset (ZMod 2)).card = 1 := by decide
  omega

end PsiSmall

open PsiSmall in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13406_c2.main := by
  intro ℓ hℓ he
  refine ⟨fun n _ => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨T, hT, hc⟩ := psi_get (n := n) (ℓ := ℓ) (by omega)
    exact one_case hℓ he hT (by omega)
  · subst h
    have := psi_two he hℓ
    convert this
  · obtain ⟨T, hT, hc⟩ := psi_get (n := n) (ℓ := ℓ) (by omega)
    exact two_case hℓ he hT (by omega)
  · have hx := ex2 (n := n) he hℓ (by tauto)
    have h1 := (psi_spec hx).2
    have h2 := pos_of hℓ hx
    have h3 : ({1, -1} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two
    obtain ⟨T, hT, hc⟩ := psi_get (n := n) (ℓ := ℓ) (by omega)
    by_contra hne
    have := one_case hℓ he hT (by omega)
    omega
  · obtain ⟨T, hT, hc⟩ := psi_get (n := n) (ℓ := ℓ) (by omega)
    exact three_case hT hℓ (by omega)
  · by_cases h : OMA.S_arxiv_2108_13406_c2.psi ℓ n = 0
    · omega
    · obtain ⟨T, hT, hc⟩ := psi_get h
      rw [← hc]; exact two_card hℓ hT
  · have hx := ex3 he hℓ
    have h1 := (psi_spec hx).2
    have h2 := pos_of hℓ hx
    have h3 := h1.trans Finset.card_le_three
    obtain ⟨T, hT, hc⟩ := psi_get (n := 2 * ℓ + 4) (ℓ := ℓ) (by omega)
    by_contra hne
    rcases (by omega : OMA.S_arxiv_2108_13406_c2.psi ℓ (2 * ℓ + 4) = 1 ∨ OMA.S_arxiv_2108_13406_c2.psi ℓ (2 * ℓ + 4) = 2) with h | h
    · have := one_case hℓ he hT (by omega); omega
    · have := two_case hℓ he hT (by omega)
      obtain ⟨l, rfl⟩ := he
      omega
