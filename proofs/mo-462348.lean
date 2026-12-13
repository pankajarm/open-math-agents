import OMAStatements.S_mo_462348
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_462348

namespace OMA.X224w6B

theorem asc_length (n m : ℕ) (h : m ≤ n + 1) : (ascPrefix n m h).length = m := by
  induction m with
  | zero => simp [ascPrefix]
  | succ m ih => simp [ascPrefix, ih]

theorem weyl_length (n : ℕ) : (weylWord n).length = 2 * n + 1 := by
  simp [weylWord, asc_length]; omega

theorem applyWord_append {n : ℕ} (l1 l2 : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (l1 ++ l2) v = applyWord l1 (applyWord l2 v) := by
  induction l1 with
  | nil => simp [applyWord]
  | cons k ks ih => simp [applyWord, ih]

theorem rev_act {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (ascPrefix n m (by omega)).reverse v a =
      if h : a.val < m then v ⟨a.val + 1, by omega⟩ else if a.val = m then v 0 else v a := by
  induction m generalizing a with
  | zero =>
    simp only [ascPrefix, List.reverse_nil, applyWord]
    by_cases h : a.val = 0
    · have : a = 0 := Fin.ext h
      subst this; simp
    · simp [h]
  | succ m ih =>
    have hm' : m ≤ n := by omega
    simp only [ascPrefix, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyWord]
    have hk : (⟨m, by omega⟩ : Fin (n + 1)).val < n := by simp; omega
    simp only [simpleRefl, dif_pos hk]
    have e := ih hm'
    by_cases h1 : a = ⟨m, by omega⟩
    · subst h1
      simp only [if_true]
      rw [e]
      simp
    · rw [if_neg h1]
      by_cases h2 : a = ⟨m + 1, by omega⟩
      · subst h2
        simp only [if_true]
        rw [e]
        simp
      · rw [if_neg h2, e]
        have h1' : a.val ≠ m := fun h => h1 (Fin.ext h)
        have h2' : a.val ≠ m + 1 := fun h => h2 (Fin.ext h)
        by_cases h3 : a.val < m
        · rw [dif_pos h3, dif_pos (by omega)]
        · rw [dif_neg h3, dif_neg (by omega), if_neg h1', if_neg (by omega)]

theorem fwd_act {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (ascPrefix n m (by omega)) v a =
      if a.val = 0 then v ⟨m, by omega⟩ else if h : a.val ≤ m then v ⟨a.val - 1, by omega⟩
      else v a := by
  induction m generalizing v with
  | zero =>
    simp only [ascPrefix, applyWord]
    by_cases h : a.val = 0
    · have : a = 0 := Fin.ext h
      subst this; simp
    · rw [if_neg h, dif_neg (by omega)]
  | succ m ih =>
    have hm' : m ≤ n := by omega
    simp only [ascPrefix]
    rw [applyWord_append, ih hm']
    have hk : (⟨m, by omega⟩ : Fin (n + 1)).val < n := by simp; omega
    simp only [applyWord, simpleRefl, dif_pos hk]
    by_cases h0 : a.val = 0
    · rw [if_pos h0, if_pos h0]
      simp
    · rw [if_neg h0, if_neg h0]
      by_cases h3 : a.val ≤ m
      · rw [dif_pos h3, dif_pos (by omega)]
        have e1 : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        have e2 : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m + 1, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        rw [if_neg e1, if_neg e2]
      · rw [dif_neg h3]
        by_cases h4 : a.val = m + 1
        · rw [dif_pos (by omega)]
          have e1 : a ≠ ⟨m, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
          have e2 : a = ⟨m + 1, by omega⟩ := Fin.ext h4
          rw [if_neg e1, if_pos e2]
          congr 1; ext; simp; omega
        · rw [dif_neg (by omega)]
          have e1 : a ≠ ⟨m, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
          have e2 : a ≠ ⟨m + 1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
          rw [if_neg e1, if_neg e2]

theorem last_act (n : ℕ) (u : Fin (n + 1) → ℤ) (b : Fin (n + 1)) :
    applyWord [Fin.last n] u b = if b = Fin.last n then -u b else u b := by
  have e1 : applyWord [Fin.last n] u = simpleRefl (Fin.last n) u := rfl
  have e2 : ¬ (Fin.last n).val < n := by simp
  rw [e1]
  unfold simpleRefl
  rw [dif_neg e2]
  by_cases h : b = Fin.last n
  · subst h; simp
  · simp [h]

theorem w_act (n : ℕ) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (weylWord n) v a = if a.val = 0 then -v 0 else v a := by
  unfold weylWord
  rw [applyWord_append, applyWord_append, fwd_act n le_rfl]
  by_cases h0 : a.val = 0
  · rw [if_pos h0, if_pos h0]
    have e : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [last_act, if_pos e, rev_act n le_rfl]
    simp
  · rw [if_neg h0, if_neg h0, dif_pos (by omega)]
    have e : (⟨a.val - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; simp [Fin.ext_iff] at h; omega
    rw [last_act, if_neg e, rev_act n le_rfl]
    rw [dif_pos (by simp; omega)]
    congr 1; ext; simp; omega

theorem cr3 (n : ℕ) (r : Fin (2 * n + 1)) (a : Fin (n + 1)) :
    (a.val = 0 ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ r.val < n ∧ a.val = r.val + 1 ∧ convexRoot n r a = -1) ∨
    (a.val ≠ 0 ∧ n < r.val ∧ a.val = 2 * n + 1 - r.val ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ ¬ (r.val < n ∧ a.val = r.val + 1) ∧
      ¬ (n < r.val ∧ a.val = 2 * n + 1 - r.val) ∧ convexRoot n r a = 0) := by
  have hr := r.isLt
  rcases lt_trichotomy r.val n with h1 | h1 | h1
  · simp only [convexRoot, dif_pos h1, rootBasis, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  · simp only [convexRoot, dif_neg (show ¬ r.val < n by omega), dif_pos h1, rootBasis,
      Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  · simp only [convexRoot, dif_neg (show ¬ r.val < n by omega),
      dif_neg (show ¬ r.val = n by omega), rootBasis, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega

theorem inner_basis {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → ℤ) :
    ∑ a : Fin (n + 1), rootBasis i a * w a = w i := by
  simp [rootBasis]

theorem inner_cr {n : ℕ} (r : Fin (2 * n + 1)) (w : Fin (n + 1) → ℤ) :
    rootInner (convexRoot n r) w =
      w 0 - (if h : r.val < n then w ⟨r.val + 1, by omega⟩ else 0) +
        (if h : n < r.val then w ⟨2 * n + 1 - r.val, by omega⟩ else 0) := by
  unfold rootInner
  by_cases h1 : r.val < n
  · simp only [convexRoot, dif_pos h1, sub_mul, Finset.sum_sub_distrib, inner_basis]
    rw [dif_neg (by omega)]; ring
  · by_cases h2 : r.val = n
    · simp only [convexRoot, dif_neg h1, dif_pos h2, inner_basis]
      rw [dif_neg (by omega)]; ring
    · simp only [convexRoot, dif_neg h1, dif_neg h2, add_mul, Finset.sum_add_distrib, inner_basis]
      rw [dif_pos (by omega)]; ring

theorem part2 (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s) :
    (r.val + s.val = 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
        (fun a => convexRoot n r a + convexRoot n s a) =
          (fun a => 2 * rootBasis (0 : Fin (n + 1)) a)) ∧
      (r.val + s.val ≠ 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 1) ∧
      (∀ u v : Fin (2 * n + 1), r < u → u ≤ v → v < s →
        ((fun a => convexRoot n u a + convexRoot n v a) =
         (fun a => convexRoot n r a + convexRoot n s a) ↔
         r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n)) := by
  have hlt : r.val < s.val := hrs
  have hs := s.isLt
  have sum2 : ∀ x y : Fin (2 * n + 1), x.val + y.val = 2 * n →
      (fun a => convexRoot n x a + convexRoot n y a) =
        (fun a => 2 * rootBasis (0 : Fin (n + 1)) a) := by
    intro x y hxy
    funext a
    have h1 := cr3 n x a
    have h2 := cr3 n y a
    unfold rootBasis
    by_cases ha : a = 0
    · rw [if_pos ha]; subst ha; simp at h1 h2; omega
    · rw [if_neg ha]
      have : a.val ≠ 0 := fun h => ha (Fin.ext h)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro hsum
    refine ⟨?_, sum2 r s hsum⟩
    rw [inner_cr]
    have h0 := cr3 n s 0
    simp only [Fin.val_zero] at h0
    rw [dif_pos (by omega), dif_neg (by omega)]
    have h1 := cr3 n s ⟨r.val + 1, by omega⟩
    simp only at h1
    omega
  · intro hsum
    rw [inner_cr]
    have h0 := cr3 n s 0
    simp only [Fin.val_zero] at h0
    by_cases h1 : r.val < n
    · rw [dif_pos h1, dif_neg (by omega)]
      have h2 := cr3 n s ⟨r.val + 1, by omega⟩
      simp only at h2
      omega
    · rw [dif_neg h1]
      by_cases h3 : n < r.val
      · rw [dif_pos h3]
        have h2 := cr3 n s ⟨2 * n + 1 - r.val, by omega⟩
        simp only at h2
        omega
      · rw [dif_neg h3]; omega
  · intro u v hu huv hv
    have hu' : r.val < u.val := hu
    have huv' : u.val ≤ v.val := huv
    have hv' : v.val < s.val := hv
    constructor
    · intro h
      have hp : ∀ a, convexRoot n u a + convexRoot n v a =
          convexRoot n r a + convexRoot n s a := fun a => congrFun h a
      by_cases hrs2 : r.val + s.val = 2 * n
      · refine ⟨hrs2, ?_⟩
        by_contra huv2
        by_cases hu1 : u.val < n
        · obtain ⟨a0, ha0⟩ : ∃ a0 : Fin (n + 1), a0.val = u.val + 1 := ⟨⟨u.val + 1, by omega⟩, rfl⟩
          have := hp a0
          have c1 := cr3 n u a0
          have c2 := cr3 n v a0
          have c3 := cr3 n r a0
          have c4 := cr3 n s a0
          omega
        · have hv1 : n < v.val := by omega
          obtain ⟨a0, ha0⟩ : ∃ a0 : Fin (n + 1), a0.val = 2 * n + 1 - v.val := ⟨⟨2 * n + 1 - v.val, by omega⟩, rfl⟩
          have := hp a0
          have c1 := cr3 n u a0
          have c2 := cr3 n v a0
          have c3 := cr3 n r a0
          have c4 := cr3 n s a0
          omega
      · exfalso
        by_cases hr1 : r.val < n
        · obtain ⟨a0, ha0⟩ : ∃ a0 : Fin (n + 1), a0.val = r.val + 1 := ⟨⟨r.val + 1, by omega⟩, rfl⟩
          have := hp a0
          have c1 := cr3 n u a0
          have c2 := cr3 n v a0
          have c3 := cr3 n r a0
          have c4 := cr3 n s a0
          omega
        · obtain ⟨a0, ha0⟩ : ∃ a0 : Fin (n + 1), a0.val = 2 * n + 1 - s.val := ⟨⟨2 * n + 1 - s.val, by omega⟩, rfl⟩
          have := hp a0
          have c1 := cr3 n u a0
          have c2 := cr3 n v a0
          have c3 := cr3 n r a0
          have c4 := cr3 n s a0
          omega
    · rintro ⟨h1, h2⟩
      rw [sum2 u v h2, sum2 r s h1]

theorem cr_eq_of {n : ℕ} (r : Fin (2 * n + 1)) (g : Fin (n + 1) → ℤ)
    (h : ∀ a : Fin (n + 1), (a.val = 0 → g a = 1) ∧
      (a.val ≠ 0 → r.val < n → a.val = r.val + 1 → g a = -1) ∧
      (a.val ≠ 0 → n < r.val → a.val = 2 * n + 1 - r.val → g a = 1) ∧
      (a.val ≠ 0 → ¬ (r.val < n ∧ a.val = r.val + 1) →
        ¬ (n < r.val ∧ a.val = 2 * n + 1 - r.val) → g a = 0)) :
    g = convexRoot n r := by
  funext a
  have c := cr3 n r a
  have h' := h a
  by_cases h0 : a.val = 0
  · have := h'.1 h0; omega
  · by_cases h1 : r.val < n ∧ a.val = r.val + 1
    · have := h'.2.1 h0 h1.1 h1.2; omega
    · by_cases h2 : n < r.val ∧ a.val = 2 * n + 1 - r.val
      · have := h'.2.2.1 h0 h2.1 h2.2; omega
      · have := h'.2.2.2 h0 h1 h2; omega

theorem posP {n : ℕ} (v : Fin (n + 1) → ℤ) (hv : isPosRootB v) (i : Fin (n + 1))
    (hi : v i = -1) : ∃ j : Fin (n + 1), j.val < i.val ∧ v j = 1 := by
  rcases hv with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · unfold rootBasis at hi; split_ifs at hi
  · refine ⟨a, ?_, ?_⟩
    · simp only [rootBasis] at hi
      have hne : a ≠ b := ne_of_lt hab
      by_cases h1 : i = a <;> by_cases h2 : i = b
      · subst h1; exact absurd h2 hne
      · subst h1; simp [hne] at hi
      · subst h2; exact hab
      · simp [h1, h2] at hi
    · have : a ≠ b := ne_of_lt hab
      simp [rootBasis, this]
  · simp only [rootBasis] at hi
    split_ifs at hi <;> norm_num at hi

theorem part1 (n : ℕ) :
    (weylWord n).length = 2 * n + 1 ∧
      (∀ v : Fin (n + 1) → ℤ,
        applyWord (weylWord n) v 0 = -v 0 ∧
        ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a) ∧
      (∀ r : Fin (2 * n + 1),
        isPosRootB (convexRoot n r) ∧
        applyWord (weylWord n) (convexRoot n r) =
          negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩)) ∧
      (∀ γ : Fin (n + 1) → ℤ,
        isPosRootB γ → isPosRootB (negRoot (applyWord (weylWord n) γ)) →
        ∃ r : Fin (2 * n + 1), γ = convexRoot n r) := by
  refine ⟨weyl_length n, ?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, ?_⟩
    · rw [w_act]; simp
    · intro a ha
      have : a.val ≠ 0 := fun h => ha (Fin.ext (by simpa using h))
      rw [w_act, if_neg this]
  · intro r
    have hr := r.isLt
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy r.val n with h1 | h1 | h1
      · right
        refine ⟨0, ⟨r.val + 1, by omega⟩, ?_, Or.inl ?_⟩
        · simp [Fin.lt_def]
        · funext c; simp [convexRoot, h1]
      · left
        refine ⟨0, ?_⟩
        funext c; simp [convexRoot, h1]
      · right
        refine ⟨0, ⟨2 * n + 1 - r.val, by omega⟩, ?_, Or.inr ?_⟩
        · simp [Fin.lt_def]; omega
        · funext c
          simp [convexRoot, show ¬ r.val < n by omega, show r.val ≠ n by omega]
    · funext a
      rw [w_act]
      unfold negRoot
      have c1 := cr3 n r a
      have c2 := cr3 n ⟨2 * n - r.val, by omega⟩ a
      have c3 := cr3 n r 0
      simp only [Fin.val_zero] at c2 c3
      split_ifs with h0
      · omega
      · omega
  · intro γ hγ hneg
    have wv : ∀ a : Fin (n + 1), negRoot (applyWord (weylWord n) γ) a =
        if a.val = 0 then γ 0 else -γ a := by
      intro a; unfold negRoot; rw [w_act]; split_ifs <;> ring
    rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
    · by_cases ha : a.val = 0
      · refine ⟨⟨n, by omega⟩, cr_eq_of _ _ (fun c => ?_)⟩
        simp only [rootBasis, Fin.ext_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> omega
      · exfalso
        obtain ⟨j, hj, hj1⟩ := posP _ hneg a (by rw [wv]; simp [rootBasis, ha])
        rw [wv] at hj1
        simp only [rootBasis, Fin.ext_iff, Fin.val_zero] at hj1
        split_ifs at hj1 <;> omega
    · have hab' : a.val < b.val := hab
      have hb := b.isLt
      by_cases ha : a.val = 0
      · refine ⟨⟨b.val - 1, by omega⟩, cr_eq_of _ _ (fun c => ?_)⟩
        simp only [rootBasis, Fin.ext_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> omega
      · exfalso
        obtain ⟨j, hj, hj1⟩ := posP _ hneg a (by
          rw [wv]; simp only [rootBasis, Fin.ext_iff, Fin.val_zero]; split_ifs <;> omega)
        rw [wv] at hj1
        simp only [rootBasis, Fin.ext_iff, Fin.val_zero] at hj1
        split_ifs at hj1 <;> omega
    · have hab' : a.val < b.val := hab
      have hb := b.isLt
      by_cases ha : a.val = 0
      · refine ⟨⟨2 * n + 1 - b.val, by omega⟩, cr_eq_of _ _ (fun c => ?_)⟩
        simp only [rootBasis, Fin.ext_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> omega
      · exfalso
        obtain ⟨j, hj, hj1⟩ := posP _ hneg a (by
          rw [wv]; simp only [rootBasis, Fin.ext_iff, Fin.val_zero]; split_ifs <;> omega)
        rw [wv] at hj1
        simp only [rootBasis, Fin.ext_iff, Fin.val_zero] at hj1
        split_ifs at hj1 <;> omega

end OMA.X224w6B

namespace OMA.X224w6B

section P3

variable {A : Type*} [Ring A] {n : ℕ}

theorem Ey (z0 : A) (x y : Fin n → A) (k : Fin (2 * n + 1)) (i : Fin n)
    (hk : k.val + i.val + 1 = n) : eucToSchubert z0 x y k = y i := by
  unfold eucToSchubert
  rw [dif_pos (by omega)]
  congr 1; ext; simp; omega

theorem Ez (z0 : A) (x y : Fin n → A) (k : Fin (2 * n + 1)) (hk : k.val = n) :
    eucToSchubert z0 x y k = z0 := by
  unfold eucToSchubert
  rw [dif_neg (by omega), dif_pos hk]

theorem Ex (z0 : A) (x y : Fin n → A) (k : Fin (2 * n + 1)) (i : Fin n)
    (hk : k.val = n + 1 + i.val) : eucToSchubert z0 x y k = x i := by
  unfold eucToSchubert
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1; ext; simp; omega

theorem sum_conv (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (hr : r.val < n) :
    (∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0) =
    ∑ l : Fin n, if l < (⟨n - 1 - r.val, by omega⟩ : Fin n) then y l * x l else 0 := by
  symm
  refine Fintype.sum_of_injective (fun l : Fin n => (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1)))
    ?_ _ _ ?_ ?_
  · intro l1 l2 h
    simp [Fin.ext_iff] at h
    ext; omega
  · intro u hu
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hu ⟨⟨n - 1 - u.val, by omega⟩, by ext; simp; omega⟩
  · intro l
    have hl := l.isLt
    by_cases h : l < (⟨n - 1 - r.val, by omega⟩ : Fin n)
    · have h' : l.val < n - 1 - r.val := h
      rw [if_pos h, dif_pos (by simp; omega), Ey z0 x y _ l (by simp; omega),
        Ex z0 x y _ l (by simp; omega)]
    · have h' : ¬ l.val < n - 1 - r.val := h
      rw [if_neg h, dif_neg (by simp; omega)]

theorem part3 (q qInv lam : A) (hq : isCentralScalar q) (hqq : q * qInv = 1) :
    (∀ (z0 : A) (x y : Fin n → A),
        satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
        satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y)) ∧
      (∀ (E : Fin (2 * n + 1) → A),
        eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E) ∧
      (∀ (z0 : A) (x y : Fin n → A),
        schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
        schubertToEucX (eucToSchubert z0 x y) = x ∧
        schubertToEucY (eucToSchubert z0 x y) = y) := by
  have hqi : qInv * q = 1 := by rw [← hq qInv]; exact hqq
  -- q * (qInv * X) = X and qInv * (q * X) = X
  have k1 : ∀ X : A, q * (qInv * X) = X := fun X => by rw [← mul_assoc, hqq, one_mul]
  have k2 : ∀ X : A, qInv * (q * X) = X := fun X => by rw [← mul_assoc, hqi, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro z0 x y
    constructor
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      refine ⟨?_, ?_⟩
      · intro r s hrs hne
        have hrs' : r.val < s.val := hrs
        have hs := s.isLt
        rcases lt_trichotomy r.val n with h1 | h1 | h1
        · rcases lt_trichotomy s.val n with h2 | h2 | h2
          · rw [Ey z0 x y s ⟨n - 1 - s.val, by omega⟩ (by simp; omega),
              Ey z0 x y r ⟨n - 1 - r.val, by omega⟩ (by simp; omega)]
            exact e3 _ _ (by simp [Fin.lt_def]; omega)
          · rw [Ez z0 x y s h2, Ey z0 x y r ⟨n - 1 - r.val, by omega⟩ (by simp; omega)]
            exact e2 _
          · rw [Ex z0 x y s ⟨s.val - (n + 1), by omega⟩ (by simp; omega),
              Ey z0 x y r ⟨n - 1 - r.val, by omega⟩ (by simp; omega)]
            exact e4 _ _ (by simp [Fin.ext_iff]; omega)
        · rw [Ex z0 x y s ⟨s.val - (n + 1), by omega⟩ (by simp; omega), Ez z0 x y r h1]
          rw [e1, k2]
        · rw [Ex z0 x y s ⟨s.val - (n + 1), by omega⟩ (by simp; omega),
            Ex z0 x y r ⟨r.val - (n + 1), by omega⟩ (by simp; omega)]
          rw [e5 ⟨r.val - (n + 1), by omega⟩ ⟨s.val - (n + 1), by omega⟩
            (by simp [Fin.lt_def]; omega), k2]
      · intro r hr
        rw [Ex z0 x y ⟨2 * n - r.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩ (by simp; omega),
          Ey z0 x y r ⟨n - 1 - r.val, by omega⟩ (by simp; omega),
          Ez z0 x y ⟨n, by omega⟩ rfl, sum_conv z0 x y r hr]
        exact e6 _
    · rintro ⟨s1, s2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hi := i.isLt
        have h := s1 ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩ (by simp [Fin.lt_def]; omega)
          (by simp; omega)
        rw [Ex z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl, Ez z0 x y ⟨n, by omega⟩ rfl] at h
        rw [h, k1]
      · intro i
        have hi := i.isLt
        have h := s1 ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩ (by simp [Fin.lt_def]; omega)
          (by simp; omega)
        rwa [Ey z0 x y ⟨n - 1 - i.val, by omega⟩ i (by simp; omega),
          Ez z0 x y ⟨n, by omega⟩ rfl] at h
      · intro i j hij
        have hij' : i.val < j.val := hij
        have hj := j.isLt
        have h := s1 ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
          (by simp [Fin.lt_def]; omega) (by simp; omega)
        rwa [Ey z0 x y ⟨n - 1 - i.val, by omega⟩ i (by simp; omega),
          Ey z0 x y ⟨n - 1 - j.val, by omega⟩ j (by simp; omega)] at h
      · intro i j hij
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt
        have hj := j.isLt
        have h := s1 ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
          (by simp [Fin.lt_def]; omega) (by simp; omega)
        rwa [Ey z0 x y ⟨n - 1 - j.val, by omega⟩ j (by simp; omega),
          Ex z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl] at h
      · intro i j hij
        have hij' : i.val < j.val := hij
        have hj := j.isLt
        have h := s1 ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
          (by show n + 1 + i.val < n + 1 + j.val; omega) (by show n + 1 + i.val + (n + 1 + j.val) ≠ 2 * n; omega)
        rw [Ex z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl,
          Ex z0 x y ⟨n + 1 + j.val, by omega⟩ j rfl] at h
        rw [h, k1]
      · intro i
        have hi := i.isLt
        have h := s2 ⟨n - 1 - i.val, by omega⟩ (by simp; omega)
        rw [Ex z0 x y ⟨2 * n - (n - 1 - i.val), by omega⟩ i (by simp; omega),
          Ey z0 x y ⟨n - 1 - i.val, by omega⟩ i (by simp; omega), Ez z0 x y ⟨n, by omega⟩ rfl,
          sum_conv z0 x y ⟨n - 1 - i.val, by omega⟩ (by simp; omega)] at h
        have e : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by ext; simp; omega
        simp only [e] at h
        exact h
  · intro E
    funext r
    unfold eucToSchubert schubertToEucZ schubertToEucX schubertToEucY
    split_ifs with h1 h2
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  · intro z0 x y
    refine ⟨?_, ?_, ?_⟩
    · exact Ez z0 x y _ rfl
    · funext i; exact Ex z0 x y _ i rfl
    · funext i; exact Ey z0 x y _ i (by simp; omega)

end P3

end OMA.X224w6B

namespace OMA.X224w6B

section P4

variable {A : Type*} [Ring A] {n : ℕ}

theorem part4 (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqi : isCentralScalar qInv) (hl : isCentralScalar lam)
    (hqq : q * qInv = 1) (H : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
      (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
      (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := H
  have hqi1 : qInv * q = 1 := by rw [← hq qInv]; exact hqq
  have k1 : ∀ X : A, q * (qInv * X) = X := fun X => by rw [← mul_assoc, hqq, one_mul]
  have k2 : ∀ X : A, qInv * (q * X) = X := fun X => by rw [← mul_assoc, hqi1, one_mul]
  have cq : ∀ a b : A, a * (q * b) = q * (a * b) := fun a b => by
    rw [← mul_assoc, ← hq a, mul_assoc]
  have cqi : ∀ a b : A, a * (qInv * b) = qInv * (a * b) := fun a b => by
    rw [← mul_assoc, ← hqi a, mul_assoc]
  have cl : ∀ a b : A, a * (lam * b) = lam * (a * b) := fun a b => by
    rw [← mul_assoc, ← hl a, mul_assoc]
  have cc : ∀ a b : A, a * ((1 - qInv * qInv) * b) = (1 - qInv * qInv) * (a * b) := by
    intro a b
    simp only [sub_mul, mul_sub, one_mul, mul_assoc]
    rw [cqi, cqi]
  have yx : ∀ i l : Fin n, l ≠ i → y i * x l = q * (x l * y i) := by
    intro i l h; rw [e4 l i h, k1]
  have yz : ∀ i : Fin n, y i * z0 = q * (z0 * y i) := by
    intro i; rw [e2, k1]
  have xz : ∀ i : Fin n, x i * z0 = qInv * (z0 * x i) := by
    intro i; rw [e1, k2]
  have xxlt : ∀ i l : Fin n, l < i → x i * x l = qInv * (x l * x i) := by
    intro i l h; rw [e5 l i h, k2]
  have yylt : ∀ i l : Fin n, l < i → y i * y l = q * (y l * y i) := by
    intro i l h; rw [e3 l i h, k1]
  unfold quantumRadius
  refine ⟨?_, ?_, ?_⟩
  · -- z0
    have zT : ∀ l : Fin n, z0 * (y l * x l) = y l * x l * z0 := by
      intro l
      calc z0 * (y l * x l) = (z0 * y l) * x l := (mul_assoc _ _ _).symm
        _ = qInv * (y l * z0) * x l := by rw [e2]
        _ = qInv * (y l * (z0 * x l)) := by simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * z0))) := by rw [e1]
        _ = qInv * (q * (y l * (x l * z0))) := by rw [cq]
        _ = y l * x l * z0 := by rw [k2]; simp only [mul_assoc]
    rw [mul_add, add_mul]
    congr 1
    · rw [cl]; simp only [mul_assoc]
    · rw [cc, Finset.mul_sum, Finset.sum_congr rfl (fun l _ => zT l), ← Finset.sum_mul, mul_assoc]
  · -- y
    intro i
    have yZ : y i * (z0 * z0) = q * (q * (z0 * z0 * y i)) := by
      calc y i * (z0 * z0) = (y i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = q * (z0 * y i) * z0 := by rw [yz i]
        _ = q * (z0 * (y i * z0)) := by simp only [mul_assoc]
        _ = q * (z0 * (q * (z0 * y i))) := by conv_lhs => rw [yz i]
        _ = q * (q * (z0 * z0 * y i)) := by rw [cq]; simp only [mul_assoc]
    have yTlt : ∀ l : Fin n, l < i → y i * (y l * x l) = q * (q * (y l * x l * y i)) := by
      intro l hli
      calc y i * (y l * x l) = (y i * y l) * x l := (mul_assoc _ _ _).symm
        _ = q * (y l * (y i * x l)) := by rw [yylt i l hli]; simp only [mul_assoc]
        _ = q * (y l * (q * (x l * y i))) := by rw [yx i l (ne_of_lt hli)]
        _ = q * (q * (y l * x l * y i)) := by rw [cq]; simp only [mul_assoc]
    have yTgt : ∀ l : Fin n, i < l → y i * (y l * x l) = y l * x l * y i := by
      intro l hil
      calc y i * (y l * x l) = (y i * y l) * x l := (mul_assoc _ _ _).symm
        _ = qInv * (y l * (y i * x l)) := by rw [e3 i l hil]; simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * y i))) := by rw [yx i l (ne_of_gt hil)]
        _ = y l * x l * y i := by rw [cq, k2]; simp only [mul_assoc]
    set Si : A := ∑ l : Fin n, if l < i then y l * x l else 0 with hSi
    have ySi : y i * Si = q * (q * (Si * y i)) := by
      rw [hSi, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs with h
      · exact yTlt l h
      · simp
    have h6 : y i * x i = x i * y i - (1 - qInv * qInv) * Si - lam * (z0 * z0) := by
      rw [e6 i]; abel
    have yTi : y i * (y i * x i) = y i * x i * y i - (1 - qInv * qInv) * (q * (q * (Si * y i)))
        - lam * (q * (q * (z0 * z0 * y i))) := by
      calc y i * (y i * x i)
          = y i * (x i * y i) - y i * ((1 - qInv * qInv) * Si) - y i * (lam * (z0 * z0)) := by
            rw [h6]; simp only [mul_sub]
        _ = y i * x i * y i - (1 - qInv * qInv) * (y i * Si) - lam * (y i * (z0 * z0)) := by
            rw [cc, cl, mul_assoc]
        _ = _ := by rw [ySi, yZ]
    have per : ∀ l : Fin n, y i * (y l * x l) = y l * x l * y i +
        (if l < i then (q * q - 1) * (y l * x l * y i) else 0) +
        (if l = i then -((1 - qInv * qInv) * (q * (q * (Si * y i))))
          - lam * (q * (q * (z0 * z0 * y i))) else 0) := by
      intro l
      rcases lt_trichotomy l i with h | h | h
      · rw [if_pos h, if_neg (ne_of_lt h), yTlt l h]; noncomm_ring
      · subst h
        rw [if_neg (lt_irrefl l), if_pos rfl, yTi]; abel
      · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), yTgt l h]; abel
    have ysum : y i * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * y i +
        (q * q - 1) * (Si * y i) + (-((1 - qInv * qInv) * (q * (q * (Si * y i))))
          - lam * (q * (q * (z0 * z0 * y i)))) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun l _ => per l), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      congr 2
      · rw [Finset.sum_mul]
      rw [hSi, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp
    have hk : ∀ X : A, (1 - qInv * qInv) * (q * (q * X)) = q * (q * X) - X := by
      intro X; rw [sub_mul, one_mul, mul_assoc, k2, k2]
    rw [mul_add, cl, cc, yZ, ysum]
    have e7 : (1 - qInv * qInv) * (lam * (q * (q * (z0 * z0 * y i)))) =
        lam * ((1 - qInv * qInv) * (q * (q * (z0 * z0 * y i)))) := by
      rw [← mul_assoc, ← hl, mul_assoc]
    have e8 : (1 - qInv * qInv) * ((1 - qInv * qInv) * (q * (q * (Si * y i)))) =
        (1 - qInv * qInv) * (q * (q * (Si * y i)) - Si * y i) := by rw [hk]
    calc lam * (q * (q * (z0 * z0 * y i))) + (1 - qInv * qInv) *
          ((∑ l : Fin n, y l * x l) * y i + (q * q - 1) * (Si * y i) +
            (-((1 - qInv * qInv) * (q * (q * (Si * y i)))) - lam * (q * (q * (z0 * z0 * y i)))))
        = lam * (q * (q * (z0 * z0 * y i))) + (1 - qInv * qInv) * ((∑ l : Fin n, y l * x l) * y i)
          + (1 - qInv * qInv) * ((q * q - 1) * (Si * y i))
          - (1 - qInv * qInv) * ((1 - qInv * qInv) * (q * (q * (Si * y i))))
          - (1 - qInv * qInv) * (lam * (q * (q * (z0 * z0 * y i)))) := by noncomm_ring
      _ = lam * (q * (q * (z0 * z0 * y i))) + (1 - qInv * qInv) * ((∑ l : Fin n, y l * x l) * y i)
          + (1 - qInv * qInv) * ((q * q - 1) * (Si * y i))
          - (1 - qInv * qInv) * (q * (q * (Si * y i)) - Si * y i)
          - lam * (q * (q * (z0 * z0 * y i)) - z0 * z0 * y i) := by rw [e8, e7, hk]
      _ = (lam * (z0 * z0) + (1 - qInv * qInv) * ∑ l : Fin n, y l * x l) * y i := by
          noncomm_ring
  · -- x
    intro i
    have xZ : x i * (z0 * z0) = qInv * (qInv * (z0 * z0 * x i)) := by
      calc x i * (z0 * z0) = (x i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = qInv * (z0 * x i) * z0 := by rw [xz i]
        _ = qInv * (z0 * (x i * z0)) := by simp only [mul_assoc]
        _ = qInv * (z0 * (qInv * (z0 * x i))) := by conv_lhs => rw [xz i]
        _ = qInv * (qInv * (z0 * z0 * x i)) := by rw [cqi]; simp only [mul_assoc]
    have xTlt : ∀ l : Fin n, l < i → x i * (y l * x l) = qInv * (qInv * (y l * x l * x i)) := by
      intro l hli
      calc x i * (y l * x l) = (x i * y l) * x l := (mul_assoc _ _ _).symm
        _ = qInv * (y l * (x i * x l)) := by rw [e4 i l (ne_of_gt hli)]; simp only [mul_assoc]
        _ = qInv * (y l * (qInv * (x l * x i))) := by rw [xxlt i l hli]
        _ = qInv * (qInv * (y l * x l * x i)) := by rw [cqi]; simp only [mul_assoc]
    have xTgt : ∀ l : Fin n, i < l → x i * (y l * x l) = y l * x l * x i := by
      intro l hil
      calc x i * (y l * x l) = (x i * y l) * x l := (mul_assoc _ _ _).symm
        _ = qInv * (y l * (x i * x l)) := by rw [e4 i l (ne_of_lt hil)]; simp only [mul_assoc]
        _ = qInv * (y l * (q * (x l * x i))) := by rw [e5 i l hil]
        _ = y l * x l * x i := by rw [cq, k2]; simp only [mul_assoc]
    set Si : A := ∑ l : Fin n, if l < i then y l * x l else 0 with hSi
    have xTi : x i * (y i * x i) = y i * x i * x i + (1 - qInv * qInv) * (Si * x i)
        + lam * (z0 * z0 * x i) := by
      rw [← mul_assoc, e6 i, ← hSi]; simp only [add_mul, mul_assoc]
    have per : ∀ l : Fin n, x i * (y l * x l) = y l * x l * x i +
        (if l < i then (qInv * qInv - 1) * (y l * x l * x i) else 0) +
        (if l = i then (1 - qInv * qInv) * (Si * x i) + lam * (z0 * z0 * x i) else 0) := by
      intro l
      rcases lt_trichotomy l i with h | h | h
      · rw [if_pos h, if_neg (ne_of_lt h), xTlt l h]; noncomm_ring
      · subst h
        rw [if_neg (lt_irrefl l), if_pos rfl, xTi]; abel
      · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), xTgt l h]; abel
    have xsum : x i * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * x i +
        (qInv * qInv - 1) * (Si * x i) + ((1 - qInv * qInv) * (Si * x i) +
          lam * (z0 * z0 * x i)) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun l _ => per l), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      congr 2
      · rw [Finset.sum_mul]
      rw [hSi, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp
    rw [mul_add, cl, cc, xZ, xsum]
    have e7 : (1 - qInv * qInv) * (lam * (z0 * z0 * x i)) =
        lam * ((1 - qInv * qInv) * (z0 * z0 * x i)) := by
      rw [← mul_assoc, ← hl, mul_assoc]
    calc lam * (qInv * (qInv * (z0 * z0 * x i))) + (1 - qInv * qInv) *
          ((∑ l : Fin n, y l * x l) * x i + (qInv * qInv - 1) * (Si * x i) +
            ((1 - qInv * qInv) * (Si * x i) + lam * (z0 * z0 * x i)))
        = lam * (qInv * (qInv * (z0 * z0 * x i))) + (1 - qInv * qInv) * ((∑ l : Fin n, y l * x l) * x i)
          + (1 - qInv * qInv) * ((qInv * qInv - 1) * (Si * x i))
          + (1 - qInv * qInv) * ((1 - qInv * qInv) * (Si * x i))
          + (1 - qInv * qInv) * (lam * (z0 * z0 * x i)) := by noncomm_ring
      _ = lam * (qInv * (qInv * (z0 * z0 * x i))) + (1 - qInv * qInv) * ((∑ l : Fin n, y l * x l) * x i)
          + (1 - qInv * qInv) * ((qInv * qInv - 1) * (Si * x i))
          + (1 - qInv * qInv) * ((1 - qInv * qInv) * (Si * x i))
          + lam * ((1 - qInv * qInv) * (z0 * z0 * x i)) := by rw [e7]
      _ = (lam * (z0 * z0) + (1 - qInv * qInv) * ∑ l : Fin n, y l * x l) * x i := by
          noncomm_ring

end P4

end OMA.X224w6B

open OMA.X224w6B in
theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro n r s hrs
    exact part2 n r s hrs
  · intro A _ n q qInv lam hq hqq
    exact part3 q qInv lam hq hqq
  · intro A _ n q qInv lam z0 x y hq hqi hl hqq H
    exact part4 q qInv lam z0 x y hq hqi hl hqq H
