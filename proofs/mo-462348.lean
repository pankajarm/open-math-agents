import OMAStatements.S_mo_462348

namespace OMA.S_mo_462348

-- ============================================================================
-- Section 1: Part (1) — Type B_{n+1} Weyl word and inversion set
-- ============================================================================

private lemma ascPrefix_length (n : ℕ) : ∀ (m : ℕ) (h : m ≤ n + 1), (ascPrefix n m h).length = m
  | 0, _ => rfl
  | m + 1, h => by simp [ascPrefix, ascPrefix_length n m (by omega)]

private lemma weylWord_length (n : ℕ) : (weylWord n).length = 2 * n + 1 := by
  simp only [weylWord, List.length_append, List.length_singleton, List.length_reverse,
    ascPrefix_length]
  omega

private lemma applyWord_append {n : ℕ} (l₁ l₂ : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (l₁ ++ l₂) v = applyWord l₁ (applyWord l₂ v) := by
  induction l₁ with
  | nil => rfl
  | cons k ks ih => simp [applyWord, ih]

private lemma applyWord_ascPrefix (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
      applyWord (ascPrefix n m (by omega)) v a =
        if a.val = 0 then v ⟨m, by omega⟩
        else if h : a.val ≤ m then v ⟨a.val - 1, by omega⟩
        else v a
  | 0, _, v, a => by
    simp only [ascPrefix, applyWord]
    split_ifs with h1 h2
    · exact congrArg v (Fin.ext h1)
    · exfalso; omega
    · rfl
  | m + 1, hm, v, a => by
    rw [ascPrefix, applyWord_append, applyWord_ascPrefix n m (by omega)]
    simp only [applyWord, simpleRefl, show m < n by omega, dite_true]
    split_ifs
    all_goals
      simp only [Fin.ext_iff] at *
      try rfl
      try (exfalso; omega)
      try (congr 1; apply Fin.ext; dsimp; omega)

private lemma applyWord_ascPrefix_reverse (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
      applyWord (ascPrefix n m (by omega)).reverse v a =
        if h : a.val < m then v ⟨a.val + 1, by omega⟩
        else if a.val = m then v 0
        else v a
  | 0, _, v, a => by
    simp only [ascPrefix, List.reverse_nil, applyWord, Nat.not_lt_zero, dite_false]
    split_ifs with h
    · exact congrArg v (Fin.ext h)
    · rfl
  | m + 1, hm, v, a => by
    rw [ascPrefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
      applyWord, simpleRefl]
    simp only [show m < n by omega, dite_true]
    by_cases h1 : a = ⟨m, by omega⟩
    · subst h1
      simp only [ite_true, applyWord_ascPrefix_reverse n m (by omega)]
      have hlt1 : ¬ (m + 1 < m) := by omega
      have heq1 : ¬ (m + 1 = m) := by omega
      have hlt2 : m < m + 1 := by omega
      simp [hlt1, heq1, hlt2]
    · by_cases h2 : a = ⟨m + 1, by omega⟩
      · subst h2
        simp only [if_neg h1, ite_true, applyWord_ascPrefix_reverse n m (by omega)]
        simp
      · simp only [if_neg h1, if_neg h2, applyWord_ascPrefix_reverse n m (by omega)]
        have ha1 : a.val ≠ m := fun h => h1 (Fin.ext h)
        have ha2 : a.val ≠ m + 1 := fun h => h2 (Fin.ext h)
        by_cases hlt : a.val < m
        · simp [hlt, show a.val < m + 1 by omega]
        · simp [hlt, ha1, ha2, show ¬ (a.val < m + 1) by omega]

private lemma applyWord_weylWord (n : ℕ) (v : Fin (n + 1) → ℤ) :
    applyWord (weylWord n) v 0 = -v 0 ∧
    ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a := by
  have h0 : applyWord (weylWord n) v 0 = -v 0 := by
    rw [weylWord, applyWord_append, applyWord_append, applyWord_ascPrefix n n le_rfl]
    simp only [Fin.val_zero, ite_true, applyWord, simpleRefl, Fin.val_last, lt_irrefl, dite_false]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hlast, if_pos rfl, applyWord_ascPrefix_reverse n n le_rfl]
    simp
  refine ⟨h0, fun a ha => ?_⟩
  have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have hale : a.val ≤ n := by omega
  rw [weylWord, applyWord_append, applyWord_append, applyWord_ascPrefix n n le_rfl]
  simp only [if_neg ha0, dif_pos hale, applyWord, simpleRefl, Fin.val_last, lt_irrefl, dite_false]
  have hne : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [if_neg hne, applyWord_ascPrefix_reverse n n le_rfl]
  have hlt : a.val - 1 < n := by omega
  rw [dif_pos hlt]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma convexRoot_isPosRootB (n : ℕ) (r : Fin (2 * n + 1)) :
    isPosRootB (convexRoot n r) := by
  unfold convexRoot
  split_ifs with h1 h2
  · right
    refine ⟨0, ⟨r.val + 1, by omega⟩, by simp [Fin.lt_def], Or.inl rfl⟩
  · left
    exact ⟨0, rfl⟩
  · right
    refine ⟨0, ⟨2 * n + 1 - r.val, by omega⟩, by simp [Fin.lt_def]; omega, Or.inr rfl⟩

private lemma applyWord_convexRoot (n : ℕ) (r : Fin (2 * n + 1)) :
    applyWord (weylWord n) (convexRoot n r) = negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩) := by
  funext a
  have hw := applyWord_weylWord n (convexRoot n r)
  by_cases ha : a = 0
  · subst ha
    rw [hw.1]
    simp only [negRoot, convexRoot, rootBasis]
    split_ifs <;> simp_all <;> omega
  · rw [hw.2 a ha]
    dsimp only [negRoot]
    by_cases h1 : r.val < n
    · have h2 : ¬ (2 * n - r.val < n) := by omega
      have h3 : ¬ (2 * n - r.val = n) := by omega
      simp only [convexRoot, dif_pos h1, dif_neg h2, dif_neg h3, rootBasis, if_neg ha,
        zero_sub, zero_add]
      have heq : (⟨2 * n + 1 - (2 * n - r.val), by omega⟩ : Fin (n + 1)) = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]
    · by_cases h2 : r.val = n
      · have h3 : ¬ (2 * n - r.val < n) := by omega
        have h4 : 2 * n - r.val = n := by omega
        simp [convexRoot, dif_neg h1, dif_pos h2, dif_neg h3, dif_pos h4, rootBasis, if_neg ha]
      · have h3 : 2 * n - r.val < n := by omega
        simp only [convexRoot, dif_neg h1, dif_neg h2, dif_pos h3, rootBasis, if_neg ha,
          zero_sub, zero_add, neg_neg]
        have heq : (⟨2 * n - r.val + 1, by omega⟩ : Fin (n + 1)) = ⟨2 * n + 1 - r.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]

private lemma isPosRootB_first_pos {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : isPosRootB v) :
    ∀ a : Fin (n + 1), v a < 0 → ∃ b : Fin (n + 1), b < a ∧ 0 < v b := by
  rcases hv with ⟨c, rfl⟩ | ⟨c, d, hcd, rfl | rfl⟩
  · intro a ha
    simp only [rootBasis] at ha
    split_ifs at ha <;> omega
  · intro a ha
    simp only [rootBasis] at ha
    by_cases hac : a = c
    · subst hac; simp [ne_of_lt hcd] at ha
    · by_cases had : a = d
      · subst had
        refine ⟨c, hcd, ?_⟩
        simp [rootBasis, ne_of_lt hcd]
      · simp [hac, had] at ha
  · intro a ha
    simp only [rootBasis] at ha
    split_ifs at ha <;> omega

private lemma inversion_set_complete (n : ℕ) (γ : Fin (n + 1) → ℤ)
    (hγ : isPosRootB γ) (hneg : isPosRootB (negRoot (applyWord (weylWord n) γ))) :
    ∃ r : Fin (2 * n + 1), γ = convexRoot n r := by
  have hw := applyWord_weylWord n γ
  rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · by_cases ha : a = 0
    · subst ha
      exact ⟨⟨n, by omega⟩, by funext c; simp [convexRoot]⟩
    · exfalso
      have hval : negRoot (applyWord (weylWord n) (rootBasis a)) a = -1 := by
        simp [negRoot, hw.2 a ha, rootBasis]
      obtain ⟨c, hca, hcpos⟩ := isPosRootB_first_pos hneg a (by omega)
      by_cases hc0 : c = 0
      · subst hc0
        simp [negRoot, hw.1, rootBasis, Ne.symm ha] at hcpos
      · have hne : c ≠ a := ne_of_lt hca
        simp [negRoot, hw.2 c hc0, rootBasis, hne] at hcpos
  · by_cases ha : a = 0
    · subst ha
      have hb0 : 0 < b.val := hab
      refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      funext c
      simp only [convexRoot, show b.val - 1 < n by omega, dite_true]
      congr 1
      have hbeq : (⟨b.val - 1 + 1, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp; omega)
      rw [hbeq]
    · exfalso
      have hval : negRoot (applyWord (weylWord n) (fun c => rootBasis a c - rootBasis b c)) a = -1 := by
        dsimp only [negRoot]; rw [hw.2 a ha]; simp [rootBasis, ne_of_lt hab]
      obtain ⟨c, hca, hcpos⟩ := isPosRootB_first_pos hneg a (by omega)
      have hcb : c ≠ b := ne_of_lt (lt_trans hca hab)
      by_cases hc0 : c = 0
      · subst hc0
        dsimp only [negRoot] at hcpos; rw [hw.1] at hcpos; simp [rootBasis, Ne.symm ha, hcb] at hcpos
      · dsimp only [negRoot] at hcpos; rw [hw.2 c hc0] at hcpos; simp [rootBasis, ne_of_lt hca, hcb] at hcpos
  · by_cases ha : a = 0
    · subst ha
      have hb0 : 0 < b.val := hab
      refine ⟨⟨2 * n + 1 - b.val, by omega⟩, ?_⟩
      funext c
      simp only [convexRoot, show ¬ (2 * n + 1 - b.val < n) by omega,
        show ¬ (2 * n + 1 - b.val = n) by omega, dite_false]
      congr 1
      have hbeq : (⟨2 * n + 1 - (2 * n + 1 - b.val), by omega⟩ : Fin (n + 1)) = b :=
        Fin.ext (by dsimp; omega)
      rw [hbeq]
    · exfalso
      have hval : negRoot (applyWord (weylWord n) (fun c => rootBasis a c + rootBasis b c)) a = -1 := by
        dsimp only [negRoot]; rw [hw.2 a ha]; simp [rootBasis, ne_of_lt hab]
      obtain ⟨c, hca, hcpos⟩ := isPosRootB_first_pos hneg a (by omega)
      have hcb : c ≠ b := ne_of_lt (lt_trans hca hab)
      by_cases hc0 : c = 0
      · subst hc0
        dsimp only [negRoot] at hcpos; rw [hw.1] at hcpos; simp [rootBasis, Ne.symm ha, hcb] at hcpos
      · dsimp only [negRoot] at hcpos; rw [hw.2 c hc0] at hcpos; simp [rootBasis, ne_of_lt hca, hcb] at hcpos

-- ============================================================================
-- Section 2: Part (2) — Inner products and intermediate-pair support
-- ============================================================================

private lemma rootInner_basis {n : ℕ} (a b : Fin (n + 1)) :
    rootInner (rootBasis a) (rootBasis b) = if a = b then 1 else 0 := by
  simp only [rootInner, rootBasis]
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro c _ hca; simp [hca]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma convexRoot_add_pair (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s)
    (hsum : r.val + s.val = 2 * n) :
    (fun a => convexRoot n r a + convexRoot n s a) =
      (fun a => 2 * rootBasis (0 : Fin (n + 1)) a) := by
  have hr : r.val < n := by omega
  have hs1 : ¬ s.val < n := by omega
  have hs2 : ¬ s.val = n := by omega
  funext a
  simp only [convexRoot, dif_pos hr, dif_neg hs1, dif_neg hs2]
  have heq : (⟨2 * n + 1 - s.val, by omega⟩ : Fin (n + 1)) = ⟨r.val + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq]
  omega

private lemma rootInner_convexRoot (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s) :
    (r.val + s.val = 2 * n → rootInner (convexRoot n r) (convexRoot n s) = 0) ∧
    (r.val + s.val ≠ 2 * n → rootInner (convexRoot n r) (convexRoot n s) = 1) := by
  have hlin : ∀ (u₁ u₂ v₁ v₂ : Fin (n + 1) → ℤ),
      rootInner (fun a => u₁ a + u₂ a) (fun a => v₁ a + v₂ a) =
        rootInner u₁ v₁ + rootInner u₁ v₂ + rootInner u₂ v₁ + rootInner u₂ v₂ := by
    intro u₁ u₂ v₁ v₂
    simp only [rootInner, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [add_mul, mul_add, mul_add, ← add_assoc]
  have hneg_r : ∀ (u v : Fin (n + 1) → ℤ),
      rootInner u (fun a => -v a) = -rootInner u v := by
    intro u v; simp only [rootInner, mul_neg, Finset.sum_neg_distrib]
  have hneg_l : ∀ (u v : Fin (n + 1) → ℤ),
      rootInner (fun a => -u a) v = -rootInner u v := by
    intro u v; simp only [rootInner, neg_mul, Finset.sum_neg_distrib]
  have hinner : ∀ (s1 s2 : ℤ) (a b : Fin (n + 1)), a ≠ 0 → b ≠ 0 →
      rootInner (fun c => rootBasis (0 : Fin (n + 1)) c + s1 * rootBasis a c)
        (fun c => rootBasis (0 : Fin (n + 1)) c + s2 * rootBasis b c) =
      1 + s1 * s2 * (if a = b then 1 else 0) := by
    intro s1 s2 a b ha hb
    rw [hlin]
    have h00 : rootInner (rootBasis (0 : Fin (n + 1))) (rootBasis 0) = 1 := by
      simp [rootInner_basis]
    have h0b : rootInner (rootBasis (0 : Fin (n + 1))) (fun c => s2 * rootBasis b c) = 0 := by
      simp only [rootInner, rootBasis]
      rw [Finset.sum_eq_single 0]
      · simp [Ne.symm hb]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have ha0 : rootInner (fun c => s1 * rootBasis a c) (rootBasis (0 : Fin (n + 1))) = 0 := by
      simp only [rootInner, rootBasis]
      rw [Finset.sum_eq_single 0]
      · simp [Ne.symm ha]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hab : rootInner (fun c => s1 * rootBasis a c) (fun c => s2 * rootBasis b c) =
        s1 * s2 * (if a = b then 1 else 0) := by
      have : rootInner (fun c => s1 * rootBasis a c) (fun c => s2 * rootBasis b c) =
          s1 * s2 * rootInner (rootBasis a) (rootBasis b) := by
        simp only [rootInner, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [mul_assoc, mul_left_comm (rootBasis a c) s2, ← mul_assoc]
      rw [this, rootInner_basis]
    rw [h00, h0b, ha0, hab, add_zero, add_zero]
  have hcase : ∀ t : Fin (2 * n + 1),
      (∃ h1 : t.val < n, convexRoot n t = fun c => rootBasis 0 c + (-1) * rootBasis ⟨t.val + 1, by omega⟩ c) ∨
      (t.val = n ∧ convexRoot n t = rootBasis 0) ∨
      (∃ h3 : n < t.val, convexRoot n t = fun c => rootBasis 0 c + 1 * rootBasis ⟨2 * n + 1 - t.val, by omega⟩ c) := by
    intro t
    by_cases h1 : t.val < n
    · left; exact ⟨h1, by funext c; simp [convexRoot, dif_pos h1, sub_eq_add_neg]⟩
    · by_cases h2 : t.val = n
      · right; left; exact ⟨h2, by simp [convexRoot, dif_neg h1, dif_pos h2]⟩
      · right; right; exact ⟨by omega, by funext c; simp [convexRoot, dif_neg h1, dif_neg h2]⟩
  have h0_with : ∀ (s1 : ℤ) (a : Fin (n + 1)), a ≠ 0 →
      rootInner (rootBasis (0 : Fin (n + 1))) (fun c => rootBasis 0 c + s1 * rootBasis a c) = 1 := by
    intro s1 a ha
    have := hinner 0 s1 a a ha ha
    simpa using this
  have hwith_0 : ∀ (s1 : ℤ) (a : Fin (n + 1)), a ≠ 0 →
      rootInner (fun c => rootBasis (0 : Fin (n + 1)) c + s1 * rootBasis a c) (rootBasis 0) = 1 := by
    intro s1 a ha
    have := hinner s1 0 a a ha ha
    simpa using this
  rcases hcase r with ⟨hr1, hr_eq⟩ | ⟨hr2, hr_eq⟩ | ⟨hr3, hr_eq⟩ <;>
  rcases hcase s with ⟨hs1, hs_eq⟩ | ⟨hs2, hs_eq⟩ | ⟨hs3, hs_eq⟩
  · -- r < n, s < n
    have hsum_ne : r.val + s.val ≠ 2 * n := by omega
    refine ⟨fun h => absurd h hsum_ne, fun _ => ?_⟩
    rw [hr_eq, hs_eq, hinner (-1) (-1) ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this)]
    have hne : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨s.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · -- r < n, s = n
    have hsum_ne : r.val + s.val ≠ 2 * n := by omega
    refine ⟨fun h => absurd h hsum_ne, fun _ => ?_⟩
    rw [hr_eq, hs_eq, hwith_0 (-1) ⟨r.val + 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this)]
  · -- r < n, s > n
    rw [hr_eq, hs_eq, hinner (-1) 1 ⟨r.val + 1, by omega⟩ ⟨2 * n + 1 - s.val, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    constructor
    · intro hsum
      have heq : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) = ⟨2 * n + 1 - s.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [heq]
    · intro hne
      have hne' : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne']
  · omega
  · omega
  · -- r = n, s > n
    have hsum_ne : r.val + s.val ≠ 2 * n := by omega
    refine ⟨fun h => absurd h hsum_ne, fun _ => ?_⟩
    rw [hr_eq, hs_eq, h0_with 1 ⟨2 * n + 1 - s.val, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  · omega
  · omega
  · -- r > n, s > n
    have hsum_ne : r.val + s.val ≠ 2 * n := by omega
    refine ⟨fun h => absurd h hsum_ne, fun _ => ?_⟩
    rw [hr_eq, hs_eq, hinner 1 1 ⟨2 * n + 1 - r.val, by omega⟩ ⟨2 * n + 1 - s.val, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    have hne : (⟨2 * n + 1 - r.val, by omega⟩ : Fin (n + 1)) ≠ ⟨2 * n + 1 - s.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]

private lemma intermediate_pair_support (n : ℕ) (r s u v : Fin (2 * n + 1))
    (hru : r < u) (huv : u ≤ v) (hvs : v < s) :
    ((fun a => convexRoot n u a + convexRoot n v a) =
      (fun a => convexRoot n r a + convexRoot n s a)) ↔
    r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n := by
  have hrs : r < s := lt_trans (lt_of_lt_of_le hru huv) hvs
  constructor
  · intro heq
    -- Check the sign of coordinates > 0!
    -- If r.val < n, at coordinate a = r.val + 1:
    -- convexRoot n r a = -1, while convexRoot n u a ≥ 0 and convexRoot n v a ≥ 0 (since r < u ≤ v).
    -- Thus convexRoot n u a + convexRoot n v a ≥ 0, so convexRoot n s a must be ≥ 1, forcing s.val = 2n - r.val!
    have hcoord : ∀ (t : Fin (2 * n + 1)) (a : Fin (n + 1)), a.val ≠ 0 →
        (convexRoot n t a = -1 ↔ t.val < n ∧ a.val = t.val + 1) ∧
        (convexRoot n t a = 1 ↔ n < t.val ∧ a.val = 2 * n + 1 - t.val) ∧
        (convexRoot n t a = 0 ∨ convexRoot n t a = 1 ∨ convexRoot n t a = -1) := by
      intro t a ha
      have ha0 : a ≠ 0 := fun h => ha (congrArg Fin.val h)
      by_cases h1 : t.val < n
      · simp only [convexRoot, dif_pos h1, rootBasis, if_neg ha0]
        by_cases he : a = ⟨t.val + 1, by omega⟩
        · subst he
          simp only [ite_true, zero_sub]
          exact ⟨⟨fun _ => ⟨h1, trivial⟩, fun _ => trivial⟩, ⟨fun h => by omega, fun h => by omega⟩,
            Or.inr (Or.inr trivial)⟩
        · simp only [if_neg he, sub_self]
          exact ⟨⟨fun h => by omega, fun h => absurd (Fin.ext h.2) he⟩,
            ⟨fun h => by omega, fun h => by omega⟩, Or.inl trivial⟩
      · by_cases h2 : t.val = n
        · simp only [convexRoot, dif_neg h1, dif_pos h2, rootBasis, if_neg ha0]
          exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩,
            Or.inl trivial⟩
        · simp only [convexRoot, dif_neg h1, dif_neg h2, rootBasis, if_neg ha0]
          by_cases he : a = ⟨2 * n + 1 - t.val, by omega⟩
          · subst he
            simp only [ite_true, zero_add]
            exact ⟨⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun _ => ⟨by omega, trivial⟩, fun _ => trivial⟩, Or.inr (Or.inl trivial)⟩
          · simp only [if_neg he, add_zero]
            exact ⟨⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun h => by omega, fun h => absurd (Fin.ext h.2) he⟩, Or.inl trivial⟩
    -- Step 1: show r.val + s.val = 2 * n
    have hrs_sum : r.val + s.val = 2 * n := by
      by_cases hrn : r.val < n
      · let a : Fin (n + 1) := ⟨r.val + 1, by omega⟩
        have ha0 : a.val ≠ 0 := by simp [a]
        have hra : convexRoot n r a = -1 := (hcoord r a ha0).1.mpr ⟨hrn, rfl⟩
        have hua : convexRoot n u a ≠ -1 := by
          intro h; have ⟨_, h'⟩ := (hcoord u a ha0).1.mp h; simp [a] at h'; omega
        have hva : convexRoot n v a ≠ -1 := by
          intro h; have ⟨_, h'⟩ := (hcoord v a ha0).1.mp h; simp [a] at h'; omega
        have hu0 : 0 ≤ convexRoot n u a := by rcases (hcoord u a ha0).2.2 with h | h | h <;> omega
        have hv0 : 0 ≤ convexRoot n v a := by rcases (hcoord v a ha0).2.2 with h | h | h <;> omega
        have heqa := congrFun heq a
        have hsa : convexRoot n s a = 1 := by
          rcases (hcoord s a ha0).2.2 with h | h | h <;> omega
        have ⟨_, hsa_eq⟩ := (hcoord s a ha0).2.1.mp hsa
        simp [a] at hsa_eq
        omega
      · -- r.val ≥ n, so s.val > n
        have hsn : n < s.val := by omega
        let a : Fin (n + 1) := ⟨2 * n + 1 - s.val, by omega⟩
        have ha0 : a.val ≠ 0 := by simp [a]; omega
        have hsa : convexRoot n s a = 1 := (hcoord s a ha0).2.1.mpr ⟨hsn, rfl⟩
        have hua : convexRoot n u a ≠ 1 := by
          intro h; have ⟨_, h'⟩ := (hcoord u a ha0).2.1.mp h; simp [a] at h'; omega
        have hva : convexRoot n v a ≠ 1 := by
          intro h; have ⟨_, h'⟩ := (hcoord v a ha0).2.1.mp h; simp [a] at h'; omega
        have hu0 : convexRoot n u a ≤ 0 := by rcases (hcoord u a ha0).2.2 with h | h | h <;> omega
        have hv0 : convexRoot n v a ≤ 0 := by rcases (hcoord v a ha0).2.2 with h | h | h <;> omega
        have heqa := congrFun heq a
        have hra : convexRoot n r a = -1 := by
          rcases (hcoord r a ha0).2.2 with h | h | h <;> omega
        have ⟨hr_lt, _⟩ := (hcoord r a ha0).1.mp hra
        omega
    -- Step 2: show u.val + v.val = 2 * n
    have huv_sum : u.val + v.val = 2 * n := by
      rw [convexRoot_add_pair n r s hrs hrs_sum] at heq
      by_cases hun : u.val < n
      · let a : Fin (n + 1) := ⟨u.val + 1, by omega⟩
        have ha0 : a.val ≠ 0 := by simp [a]
        have hua : convexRoot n u a = -1 := (hcoord u a ha0).1.mpr ⟨hun, rfl⟩
        have heqa := congrFun heq a
        dsimp [rootBasis] at heqa
        have ha0' : a ≠ 0 := fun h => ha0 (congrArg Fin.val h)
        simp only [if_neg ha0', mul_zero] at heqa
        have hva : convexRoot n v a = 1 := by omega
        have ⟨_, hva_eq⟩ := (hcoord v a ha0).2.1.mp hva
        simp [a] at hva_eq
        omega
      · by_cases hvn : n < v.val
        · let a : Fin (n + 1) := ⟨2 * n + 1 - v.val, by omega⟩
          have ha0 : a.val ≠ 0 := by simp [a]; omega
          have hva : convexRoot n v a = 1 := (hcoord v a ha0).2.1.mpr ⟨hvn, rfl⟩
          have heqa := congrFun heq a
          dsimp [rootBasis] at heqa
          have ha0' : a ≠ 0 := fun h => ha0 (congrArg Fin.val h)
          simp only [if_neg ha0', mul_zero] at heqa
          have hua : convexRoot n u a = -1 := by omega
          have ⟨hu_lt, _⟩ := (hcoord u a ha0).1.mp hua
          omega
        · omega
    exact ⟨hrs_sum, huv_sum⟩
  · rintro ⟨hrs_sum, huv_sum⟩
    rw [convexRoot_add_pair n r s hrs hrs_sum]
    by_cases huv_lt : u < v
    · exact convexRoot_add_pair n u v huv_lt huv_sum
    · have hun : u.val = n := by omega
      have hvn : v.val = n := by omega
      funext a
      simp only [convexRoot, dif_neg (show ¬ u.val < n by omega),
        dif_neg (show ¬ v.val < n by omega), dif_pos hun, dif_pos hvn]
      omega

-- ============================================================================
-- Section 3: Part (3) — Presentation isomorphism
-- ============================================================================

private lemma qInv_mul_q {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqq : q * qInv = 1) : qInv * q = 1 := by
  rw [← hq qInv, hqq]

private lemma comm_iff_qInv {A : Type*} [Ring A] {q qInv : A}
    (hq : isCentralScalar q) (hqq : q * qInv = 1) (a b : A) :
    a * b = q * (b * a) ↔ b * a = qInv * (a * b) := by
  have hqq' := qInv_mul_q hq hqq
  constructor
  · intro h
    rw [h, ← mul_assoc, hqq', one_mul]
  · intro h
    rw [h, ← mul_assoc, hqq, one_mul]

private lemma eucToSchubert_schubertToEuc {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) :
    eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E := by
  funext r
  simp only [eucToSchubert, schubertToEucZ, schubertToEucX, schubertToEucY]
  split_ifs with h1 h2
  · congr 1; apply Fin.ext; dsimp; omega
  · congr 1; apply Fin.ext; dsimp; omega
  · congr 1; apply Fin.ext; dsimp; omega

private lemma schubertToEuc_eucToSchubert {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) :
    schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
    schubertToEucX (eucToSchubert z0 x y) = x ∧
    schubertToEucY (eucToSchubert z0 x y) = y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [schubertToEucZ, eucToSchubert]
  · funext i
    simp only [schubertToEucX, eucToSchubert, show ¬ (n + 1 + i.val < n) by omega,
      show ¬ (n + 1 + i.val = n) by omega, dite_false]
    congr 1; apply Fin.ext; dsimp; omega
  · funext i
    simp only [schubertToEucY, eucToSchubert, show n - 1 - i.val < n by omega, dite_true]
    congr 1; apply Fin.ext; dsimp; omega

private lemma sum_euc_eq_sum_schubert {A : Type*} [Ring A] {n : ℕ}
    (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (hr : r.val < n) :
    (∑ l : Fin n, if l < ⟨n - 1 - r.val, by omega⟩ then y l * x l else 0) =
    ∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0 := by
  have hrhs : (∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * n + 1) => r.val < u.val ∧ u.val < n),
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    split_ifs <;> rfl
  rw [← Finset.sum_filter, hrhs]
  apply Finset.sum_bij (fun (l : Fin n) _ => (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1)))
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl ⊢
    omega
  · intro l₁ _ l₂ _ h
    have := congrArg Fin.val h; dsimp at this
    exact Fin.ext (by omega)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨⟨n - 1 - u.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · apply Fin.ext; dsimp; omega
  · intro l hl
    simp only [eucToSchubert, show n - 1 - l.val < n by omega, dite_true,
      show ¬ (2 * n - (n - 1 - l.val) < n) by omega,
      show ¬ (2 * n - (n - 1 - l.val) = n) by omega, dite_false]
    congr 1
    · congr 1; apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega

private lemma presentation_iso {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A)
    (hq : isCentralScalar q) (hqq : q * qInv = 1) (z0 : A) (x y : Fin n → A) :
    satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
    satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y) := by
  constructor
  · rintro ⟨hzx, hzy, hyy, hxy, hxx, hxy_diag⟩
    refine ⟨?_, ?_⟩
    · intro r s hrs hne
      by_cases hr1 : r.val < n
      · by_cases hs1 : s.val < n
        · simp only [eucToSchubert, dif_pos hr1, dif_pos hs1]
          exact hyy ⟨n - 1 - s.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        · by_cases hs2 : s.val = n
          · simp only [eucToSchubert, dif_pos hr1, dif_neg hs1, dif_pos hs2]
            exact hzy ⟨n - 1 - r.val, by omega⟩
          · simp only [eucToSchubert, dif_pos hr1, dif_neg hs1, dif_neg hs2]
            exact hxy ⟨s.val - (n + 1), by omega⟩ ⟨n - 1 - r.val, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · by_cases hr2 : r.val = n
        · have hs1 : ¬ s.val < n := by omega
          have hs2 : ¬ s.val = n := by omega
          simp only [eucToSchubert, dif_neg hr1, dif_pos hr2, dif_neg hs1, dif_neg hs2]
          exact (comm_iff_qInv hq hqq _ _).mp (hzx ⟨s.val - (n + 1), by omega⟩)
        · have hs1 : ¬ s.val < n := by omega
          have hs2 : ¬ s.val = n := by omega
          simp only [eucToSchubert, dif_neg hr1, dif_neg hr2, dif_neg hs1, dif_neg hs2]
          exact (comm_iff_qInv hq hqq _ _).mp
            (hxx ⟨r.val - (n + 1), by omega⟩ ⟨s.val - (n + 1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    · intro r hr
      have h1 : eucToSchubert z0 x y ⟨2 * n - r.val, by omega⟩ = x ⟨n - 1 - r.val, by omega⟩ := by
        simp only [eucToSchubert, show ¬ (2 * n - r.val < n) by omega,
          show ¬ (2 * n - r.val = n) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      have h2 : eucToSchubert z0 x y r = y ⟨n - 1 - r.val, by omega⟩ := by
        simp only [eucToSchubert, dif_pos hr]
      have h3 : eucToSchubert z0 x y ⟨n, by omega⟩ = z0 := by
        simp [eucToSchubert]
      rw [h1, h2, h3, ← sum_euc_eq_sum_schubert z0 x y r hr]
      exact hxy_diag ⟨n - 1 - r.val, by omega⟩
  · rintro ⟨hcomm, hdiag⟩
    have hzx : ∀ i : Fin n, z0 * x i = q * (x i * z0) := by
      intro i
      rw [comm_iff_qInv hq hqq]
      have h := hcomm ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (by simp [Fin.lt_def]; omega) (by dsimp; omega)
      have hE1 : eucToSchubert z0 x y ⟨n, by omega⟩ = z0 := by simp [eucToSchubert]
      have hE2 : eucToSchubert z0 x y ⟨n + 1 + i.val, by omega⟩ = x i := by
        simp only [eucToSchubert, show ¬ (n + 1 + i.val < n) by omega,
          show ¬ (n + 1 + i.val = n) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      rwa [hE1, hE2] at h
    have hzy : ∀ i : Fin n, z0 * y i = qInv * (y i * z0) := by
      intro i
      have h := hcomm ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩
        (by simp [Fin.lt_def]; omega) (by dsimp; omega)
      have hE1 : eucToSchubert z0 x y ⟨n, by omega⟩ = z0 := by simp [eucToSchubert]
      have hE2 : eucToSchubert z0 x y ⟨n - 1 - i.val, by omega⟩ = y i := by
        simp only [eucToSchubert, show n - 1 - i.val < n by omega, dite_true]
        congr 1; apply Fin.ext; dsimp; omega
      rwa [hE1, hE2] at h
    have hyy : ∀ i j : Fin n, i < j → y i * y j = qInv * (y j * y i) := by
      intro i j hij
      have h := hcomm ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
        (by simp [Fin.lt_def]; omega) (by dsimp; omega)
      have hE1 : eucToSchubert z0 x y ⟨n - 1 - i.val, by omega⟩ = y i := by
        simp only [eucToSchubert, show n - 1 - i.val < n by omega, dite_true]
        congr 1; apply Fin.ext; dsimp; omega
      have hE2 : eucToSchubert z0 x y ⟨n - 1 - j.val, by omega⟩ = y j := by
        simp only [eucToSchubert, show n - 1 - j.val < n by omega, dite_true]
        congr 1; apply Fin.ext; dsimp; omega
      rwa [hE1, hE2] at h
    have hxy : ∀ i j : Fin n, i ≠ j → x i * y j = qInv * (y j * x i) := by
      intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h := hcomm ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
        (by simp [Fin.lt_def]; omega) (by dsimp; omega)
      have hE1 : eucToSchubert z0 x y ⟨n + 1 + i.val, by omega⟩ = x i := by
        simp only [eucToSchubert, show ¬ (n + 1 + i.val < n) by omega,
          show ¬ (n + 1 + i.val = n) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      have hE2 : eucToSchubert z0 x y ⟨n - 1 - j.val, by omega⟩ = y j := by
        simp only [eucToSchubert, show n - 1 - j.val < n by omega, dite_true]
        congr 1; apply Fin.ext; dsimp; omega
      rwa [hE1, hE2] at h
    have hxx : ∀ i j : Fin n, i < j → x i * x j = q * (x j * x i) := by
      intro i j hij
      rw [comm_iff_qInv hq hqq]
      have h := hcomm ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
      have hE1 : eucToSchubert z0 x y ⟨n + 1 + i.val, by omega⟩ = x i := by
        simp only [eucToSchubert, show ¬ (n + 1 + i.val < n) by omega,
          show ¬ (n + 1 + i.val = n) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      have hE2 : eucToSchubert z0 x y ⟨n + 1 + j.val, by omega⟩ = x j := by
        simp only [eucToSchubert, show ¬ (n + 1 + j.val < n) by omega,
          show ¬ (n + 1 + j.val = n) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      rwa [hE1, hE2] at h
    have hxy_diag : ∀ i : Fin n,
        x i * y i = y i * x i +
          (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l else 0) +
          lam * (z0 * z0) := by
      intro i
      let r : Fin (2 * n + 1) := ⟨n - 1 - i.val, by omega⟩
      have hr : r.val < n := by simp [r]; omega
      have h := hdiag r hr
      have h1 : eucToSchubert z0 x y ⟨2 * n - r.val, by omega⟩ = x i := by
        simp only [eucToSchubert, show ¬ (2 * n - r.val < n) by simp [r]; omega,
          show ¬ (2 * n - r.val = n) by simp [r]; omega, dite_false]
        congr 1; apply Fin.ext; simp [r]; omega
      have h2 : eucToSchubert z0 x y r = y i := by
        simp only [eucToSchubert, dif_pos hr]
        congr 1; apply Fin.ext; simp [r]; omega
      have h3 : eucToSchubert z0 x y ⟨n, by omega⟩ = z0 := by simp [eucToSchubert]
      have h4 : (⟨n - 1 - r.val, by omega⟩ : Fin n) = i := Fin.ext (by simp [r]; omega)
      rw [h1, h2, h3, ← sum_euc_eq_sum_schubert z0 x y r hr, h4] at h
      exact h
    exact ⟨hzx, hzy, hyy, hxy, hxx, hxy_diag⟩

-- ============================================================================
-- Section 4: Part (4) — Centrality of the quantum Euclidean quadratic radius
-- ============================================================================

private lemma central_quantumRadius {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqInv : isCentralScalar qInv) (hlam : isCentralScalar lam)
    (hqq : q * qInv = 1) (hrel : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
    (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
    (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i) := by
  obtain ⟨hzx, hzy, hyy, hxy, hxx, hxy_diag⟩ := hrel
  have hqq' : qInv * q = 1 := qInv_mul_q hq hqq
  have hc1 : ∀ a : A, (1 - qInv * qInv) * a = a * (1 - qInv * qInv) := by
    intro a
    rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hqInv a, ← mul_assoc, hqInv a, mul_assoc]
  have hqq_inv : ∀ a b : A, a * b = qInv * (b * a) → b * a = q * (a * b) := by
    intro a b h; rw [h, ← mul_assoc, hqq, one_mul]
  have hqq_fwd : ∀ a b : A, a * b = q * (b * a) → b * a = qInv * (a * b) := by
    intro a b h; rw [h, ← mul_assoc, hqq', one_mul]
  -- Helper: split ∑ l, y l * x l at i into (l < i) + i + (i < l)
  have hsplit_radius : ∀ i : Fin n,
      quantumRadius qInv lam z0 x y =
        (lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l else 0)) +
        (1 - qInv * qInv) * (y i * x i) +
        (1 - qInv * qInv) * (∑ l : Fin n, if i < l then y l * x l else 0) := by
    intro i
    have hsum : ∑ l : Fin n, y l * x l =
        (∑ l : Fin n, if l < i then y l * x l else 0) + y i * x i +
        (∑ l : Fin n, if i < l then y l * x l else 0) := by
      have hterm : ∀ l : Fin n, y l * x l =
          (if l < i then y l * x l else 0) +
          (if l = i then y l * x l else 0) +
          (if i < l then y l * x l else 0) := by
        intro l
        rcases lt_trichotomy l i with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · simp
        · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      have hsum' : ∑ l : Fin n, y l * x l =
          ∑ l : Fin n, ((if l < i then y l * x l else 0) +
            (if l = i then y l * x l else 0) +
            (if i < l then y l * x l else 0)) :=
        Finset.sum_congr rfl fun l _ => hterm l
      rw [hsum', Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hmid : ∑ l : Fin n, (if l = i then y l * x l else 0) = y i * x i := by simp
      rw [hmid]
    rw [quantumRadius, hsum, mul_add, mul_add]
    simp only [add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. z0 commutes with quantumRadius
    have hz_term : ∀ l : Fin n, z0 * (y l * x l) = (y l * x l) * z0 := by
      intro l
      calc z0 * (y l * x l) = (z0 * y l) * x l := by rw [mul_assoc]
        _ = (qInv * (y l * z0)) * x l := by rw [hzy l]
        _ = qInv * (y l * (z0 * x l)) := by simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * z0))) := by rw [hzx l]
        _ = qInv * (q * (y l * (x l * z0))) := by
            rw [← mul_assoc (y l) q, ← hq (y l), mul_assoc]
        _ = (qInv * q) * ((y l * x l) * z0) := by simp only [mul_assoc]
        _ = (y l * x l) * z0 := by rw [hqq', one_mul]
    simp only [quantumRadius, mul_add, add_mul]
    congr 1
    · rw [← mul_assoc, ← hlam z0]; simp only [mul_assoc]
    · rw [← mul_assoc, ← hc1 z0, mul_assoc, Finset.mul_sum, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl; intro l _
      exact hz_term l
  · -- 2. y i commutes with quantumRadius
    intro i
    set Ωi : A := lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l else 0)
    have hdiag_i : x i * y i = y i * x i + Ωi := by
      rw [hxy_diag i]; simp only [Ωi, add_assoc]; rw [add_comm (lam * (z0 * z0))]
    -- qInv * qInv * (y i * Ωi) = Ωi * y i
    have hy_z0 : y i * (z0 * z0) = q * (q * ((z0 * z0) * y i)) := by
      have h1 : y i * z0 = q * (z0 * y i) := hqq_inv _ _ (hzy i)
      calc y i * (z0 * z0) = (y i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = (q * (z0 * y i)) * z0 := congrArg (· * z0) h1
        _ = q * (z0 * (y i * z0)) := by simp only [mul_assoc]
        _ = q * (z0 * (q * (z0 * y i))) := congrArg (fun t => q * (z0 * t)) h1
        _ = q * (q * ((z0 * z0) * y i)) := by
            rw [← mul_assoc z0 q, ← hq z0]; simp only [mul_assoc]
    have hy_lt : ∀ l : Fin n, l < i → y i * (y l * x l) = q * (q * ((y l * x l) * y i)) := by
      intro l hli
      have h1 : y i * y l = q * (y l * y i) := hqq_inv _ _ (hyy l i hli)
      have h2 : y i * x l = q * (x l * y i) := hqq_inv _ _ (hxy l i (ne_of_lt hli))
      calc y i * (y l * x l) = (y i * y l) * x l := by rw [mul_assoc]
        _ = q * (y l * (y i * x l)) := by rw [h1, mul_assoc, mul_assoc]
        _ = q * (y l * (q * (x l * y i))) := by rw [h2]
        _ = q * (q * ((y l * x l) * y i)) := by
            rw [← mul_assoc (y l) q, ← hq (y l), mul_assoc, mul_assoc]
    have hy_Ωi : qInv * qInv * (y i * Ωi) = Ωi * y i := by
      have hmul : y i * Ωi = q * (q * (Ωi * y i)) := by
        simp only [Ωi, mul_add, add_mul]
        congr 1
        · rw [← mul_assoc, ← hlam (y i), mul_assoc, hy_z0, ← mul_assoc lam q, ← hq lam,
            mul_assoc q lam, ← mul_assoc lam q, ← hq lam]
          simp only [mul_assoc]
        · rw [← mul_assoc, ← hc1 (y i), mul_assoc, Finset.mul_sum, mul_assoc, Finset.sum_mul]
          have hsum_q : ∑ l : Fin n, y i * (if l < i then y l * x l else 0) =
              q * (q * ∑ l : Fin n, (if l < i then y l * x l else 0) * y i) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l _
            split_ifs with hli
            · exact hy_lt l hli
            · simp
          rw [hsum_q, ← mul_assoc (1 - qInv * qInv) q, ← hq (1 - qInv * qInv),
            mul_assoc q (1 - qInv * qInv), ← mul_assoc (1 - qInv * qInv) q,
            ← hq (1 - qInv * qInv)]
          simp only [mul_assoc]
      rw [hmul]
      calc qInv * qInv * (q * (q * (Ωi * y i)))
          = qInv * ((qInv * q) * (q * (Ωi * y i))) := by simp only [mul_assoc]
        _ = qInv * (q * (Ωi * y i)) := by rw [hqq', one_mul]
        _ = (qInv * q) * (Ωi * y i) := by rw [← mul_assoc]
        _ = Ωi * y i := by rw [hqq', one_mul]
    have hy_gt : ∀ l : Fin n, i < l → y i * (y l * x l) = (y l * x l) * y i := by
      intro l hil
      have h1 : y i * y l = qInv * (y l * y i) := hyy i l hil
      have h2 : y i * x l = q * (x l * y i) := hqq_inv _ _ (hxy l i (ne_of_gt hil))
      calc y i * (y l * x l) = (y i * y l) * x l := by rw [mul_assoc]
        _ = qInv * (y l * (y i * x l)) := by rw [h1, mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * y i))) := by rw [h2]
        _ = qInv * (q * ((y l * x l) * y i)) := by
            rw [← mul_assoc (y l) q, ← hq (y l), mul_assoc, mul_assoc]
        _ = (qInv * q) * ((y l * x l) * y i) := by rw [← mul_assoc]
        _ = (y l * x l) * y i := by rw [hqq', one_mul]
    have hy_block : y i * (Ωi + (1 - qInv * qInv) * (y i * x i)) =
        (Ωi + (1 - qInv * qInv) * (y i * x i)) * y i := by
      symm
      calc (Ωi + (1 - qInv * qInv) * (y i * x i)) * y i
          = Ωi * y i + (1 - qInv * qInv) * (y i * (x i * y i)) := by
              rw [add_mul, mul_assoc, mul_assoc]
        _ = Ωi * y i + (1 - qInv * qInv) * (y i * (y i * x i + Ωi)) := by rw [hdiag_i]
        _ = Ωi * y i + (1 - qInv * qInv) * (y i * (y i * x i)) + (1 - qInv * qInv) * (y i * Ωi) := by
              rw [mul_add, mul_add, add_assoc]
        _ = (Ωi * y i + (y i * Ωi - qInv * qInv * (y i * Ωi))) +
              (1 - qInv * qInv) * (y i * (y i * x i)) := by
              rw [add_right_comm, sub_mul 1 (qInv * qInv) (y i * Ωi), one_mul]
        _ = y i * Ωi + (1 - qInv * qInv) * (y i * (y i * x i)) := by
              rw [hy_Ωi, add_sub_cancel]
        _ = y i * (Ωi + (1 - qInv * qInv) * (y i * x i)) := by
              rw [mul_add (y i) Ωi, ← mul_assoc (y i) (1 - qInv * qInv), ← hc1 (y i), mul_assoc]
    rw [hsplit_radius i, mul_add, add_mul, hy_block]
    congr 1
    rw [← mul_assoc, ← hc1 (y i), mul_assoc, Finset.mul_sum, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro l _
    split_ifs with hil
    · exact hy_gt l hil
    · simp
  · -- 3. x i commutes with quantumRadius
    intro i
    set Ωi : A := lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l else 0)
    have hdiag_i : x i * y i = y i * x i + Ωi := by
      rw [hxy_diag i]; simp only [Ωi, add_assoc]; rw [add_comm (lam * (z0 * z0))]
    -- x i * Ωi = qInv * qInv * (Ωi * x i)
    have hx_z0 : x i * (z0 * z0) = qInv * (qInv * ((z0 * z0) * x i)) := by
      have h1 : x i * z0 = qInv * (z0 * x i) := hqq_fwd _ _ (hzx i)
      calc x i * (z0 * z0) = (x i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = (qInv * (z0 * x i)) * z0 := congrArg (· * z0) h1
        _ = qInv * (z0 * (x i * z0)) := by simp only [mul_assoc]
        _ = qInv * (z0 * (qInv * (z0 * x i))) := congrArg (fun t => qInv * (z0 * t)) h1
        _ = qInv * (qInv * ((z0 * z0) * x i)) := by
            rw [← mul_assoc z0 qInv, ← hqInv z0]; simp only [mul_assoc]
    have hx_lt : ∀ l : Fin n, l < i → x i * (y l * x l) = qInv * (qInv * ((y l * x l) * x i)) := by
      intro l hli
      have h1 : x i * y l = qInv * (y l * x i) := hxy i l (ne_of_gt hli)
      have h2 : x i * x l = qInv * (x l * x i) := hqq_fwd _ _ (hxx l i hli)
      calc x i * (y l * x l) = (x i * y l) * x l := by rw [mul_assoc]
        _ = qInv * (y l * (x i * x l)) := by rw [h1, mul_assoc, mul_assoc]
        _ = qInv * (y l * (qInv * (x l * x i))) := by rw [h2]
        _ = qInv * (qInv * ((y l * x l) * x i)) := by
            rw [← mul_assoc (y l) qInv, ← hqInv (y l), mul_assoc, mul_assoc]
    have hx_Ωi : x i * Ωi = qInv * qInv * (Ωi * x i) := by
      rw [mul_assoc]
      simp only [Ωi, mul_add, add_mul]
      congr 1
      · rw [← mul_assoc, ← hlam (x i), mul_assoc, hx_z0, ← mul_assoc lam qInv, ← hqInv lam,
          mul_assoc qInv lam, ← mul_assoc lam qInv, ← hqInv lam]
        simp only [mul_assoc]
      · rw [← mul_assoc, ← hc1 (x i), mul_assoc, Finset.mul_sum, mul_assoc, Finset.sum_mul]
        have hsum_q : ∑ l : Fin n, x i * (if l < i then y l * x l else 0) =
            qInv * (qInv * ∑ l : Fin n, (if l < i then y l * x l else 0) * x i) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _
          split_ifs with hli
          · exact hx_lt l hli
          · simp
        rw [hsum_q, ← mul_assoc (1 - qInv * qInv) qInv, ← hqInv (1 - qInv * qInv),
          mul_assoc qInv (1 - qInv * qInv), ← mul_assoc (1 - qInv * qInv) qInv,
          ← hqInv (1 - qInv * qInv)]
        simp only [mul_assoc]
    have hx_gt : ∀ l : Fin n, i < l → x i * (y l * x l) = (y l * x l) * x i := by
      intro l hil
      have h1 : x i * y l = qInv * (y l * x i) := hxy i l (ne_of_lt hil)
      have h2 : x i * x l = q * (x l * x i) := hxx i l hil
      calc x i * (y l * x l) = (x i * y l) * x l := by rw [mul_assoc]
        _ = qInv * (y l * (x i * x l)) := by rw [h1, mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * x i))) := by rw [h2]
        _ = qInv * (q * ((y l * x l) * x i)) := by
            rw [← mul_assoc (y l) q, ← hq (y l), mul_assoc, mul_assoc]
        _ = (qInv * q) * ((y l * x l) * x i) := by rw [← mul_assoc]
        _ = (y l * x l) * x i := by rw [hqq', one_mul]
    have hx_block : x i * (Ωi + (1 - qInv * qInv) * (y i * x i)) =
        (Ωi + (1 - qInv * qInv) * (y i * x i)) * x i := by
      calc x i * (Ωi + (1 - qInv * qInv) * (y i * x i))
          = x i * Ωi + (1 - qInv * qInv) * ((x i * y i) * x i) := by
              rw [mul_add, ← mul_assoc (x i), ← hc1 (x i), mul_assoc, mul_assoc]
        _ = x i * Ωi + (1 - qInv * qInv) * ((y i * x i + Ωi) * x i) := by rw [hdiag_i]
        _ = x i * Ωi + (1 - qInv * qInv) * ((y i * x i) * x i) + (1 - qInv * qInv) * (Ωi * x i) := by
              rw [add_mul (y i * x i) Ωi, mul_add (1 - qInv * qInv), ← add_assoc]
        _ = (x i * Ωi + (Ωi * x i - qInv * qInv * (Ωi * x i))) +
              (1 - qInv * qInv) * ((y i * x i) * x i) := by
              rw [add_right_comm, sub_mul 1 (qInv * qInv) (Ωi * x i), one_mul]
        _ = Ωi * x i + (1 - qInv * qInv) * ((y i * x i) * x i) := by
              rw [hx_Ωi, add_sub_cancel]
        _ = (Ωi + (1 - qInv * qInv) * (y i * x i)) * x i := by
              rw [add_mul Ωi, mul_assoc (1 - qInv * qInv)]
    rw [hsplit_radius i, mul_add, add_mul, hx_block]
    congr 1
    rw [← mul_assoc, ← hc1 (x i), mul_assoc, Finset.mul_sum, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro l _
    split_ifs with hil
    · exact hx_gt l hil
    · simp

end OMA.S_mo_462348

open OMA.S_mo_462348

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨weylWord_length n, applyWord_weylWord n,
      fun r => ⟨convexRoot_isPosRootB n r, applyWord_convexRoot n r⟩,
      inversion_set_complete n⟩
  · intro n r s hrs
    have hi := rootInner_convexRoot n r s hrs
    exact ⟨fun hsum => ⟨hi.1 hsum, convexRoot_add_pair n r s hrs hsum⟩,
      hi.2,
      fun u v hru huv hvs => intermediate_pair_support n r s u v hru huv hvs⟩
  · intro A _ n q qInv lam hq hqq
    exact ⟨presentation_iso q qInv lam hq hqq,
      eucToSchubert_schubertToEuc,
      schubertToEuc_eucToSchubert⟩
  · exact fun q qInv lam z0 x y hq hqInv hlam hqq hrel =>
      central_quantumRadius q qInv lam z0 x y hq hqInv hlam hqq hrel
