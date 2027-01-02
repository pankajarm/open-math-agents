import OMAStatements.S_oeis_a198717_c2
import Mathlib

/-
Route. Barker's closed form and the coefficient identity are the parent's proof (Ian Qvist, @Genbox,
pull request 27527), copied into the namespace Parent below. The count: GoodC u a b A says that the
rows A continue a proper array whose earlier rows used the colours below u and ended with the row
(a, b); goodC_cons splits off the first row, so the number CC k u a b of such continuations satisfies
a first-row recursion (CC_succ), and parent_step rewrites the parent's recursion for extensions in
the same shape. An array of the entry's name is a continuation of the empty prefix (good_iff), its
first row is forced to be (0, 1), and CC_eq gives the parent's extensions 7 m 0 0 1.
-/

namespace OMA.P_oeis_a198717_c2.Parent

open OMA.S_oeis_a198717_c2 Finset

def gg (L : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, t => ((t:ℤ)*t+t+1) * gg L n t + (if t+2 < L then 2*((t:ℤ)+1) * gg L n (t+1) else 0) +
      (if t+3 < L then gg L n (t+2) else 0)

theorem ext_eq (L : ℕ) : ∀ n t a b, a < t+2 → b < t+2 → a ≠ b → extensions L n t a b = gg L n t := by
  intro n
  induction n with
  | zero => intro t a b _ _ _; simp [extensions, gg]
  | succ n ih =>
    intro t a b ha hb hab
    have hbo : b ∈ range (t+2) := mem_range.2 hb
    have hao : a ∈ range (t+2) := mem_range.2 ha
    simp only [extensions, gg]
    have s1 : ∑ y ∈ (range (t+2)).erase b, extensions L n t b y = ((t:ℤ)+1) * gg L n t := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n t)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem hbo]; simp
      · intro y hy
        simp only [mem_erase, mem_range] at hy
        exact ih t b y hb hy.2 (Ne.symm hy.1)
    have s2 : ∑ x ∈ ((range (t+2)).erase a).erase b, ∑ y ∈ ((range (t+2)).erase b).erase x, extensions L n t x y
        = (t:ℤ) * t * gg L n t := by
      rw [Finset.sum_congr rfl (g := fun _ => (t:ℤ) * gg L n t)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_erase_of_mem hao]
        · simp; ring
        · simp [mem_erase, mem_range, hb, Ne.symm hab]
      · intro x hx
        simp only [mem_erase, mem_range] at hx
        rw [Finset.sum_congr rfl (g := fun _ => gg L n t)]
        · rw [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_erase_of_mem hbo]
          · simp
          · simp [mem_erase, mem_range, hx.2.2, hx.1]
        · intro y hy
          simp only [mem_erase, mem_range] at hy
          exact ih t x y hx.2.2 hy.2.2 (Ne.symm hy.1)
    have s3 : ∑ y ∈ (range (t+2)).erase b, extensions L n (t+1) (t+2) y = ((t:ℤ)+1) * gg L n (t+1) := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n (t+1))]
      · rw [Finset.sum_const, Finset.card_erase_of_mem hbo]; simp
      · intro y hy
        simp only [mem_erase, mem_range] at hy
        exact ih (t+1) (t+2) y (by omega) (by omega) (by omega)
    have s4 : ∑ x ∈ (range (t+2)).erase a, extensions L n (t+1) x (t+2) = ((t:ℤ)+1) * gg L n (t+1) := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n (t+1))]
      · rw [Finset.sum_const, Finset.card_erase_of_mem hao]; simp
      · intro x hx
        simp only [mem_erase, mem_range] at hx
        exact ih (t+1) x (t+2) (by omega) (by omega) (by omega)
    have s5 : ∀ c : ℤ, True := fun _ => trivial
    rw [s1, s2]
    by_cases h1 : t+2 < L
    · by_cases h2 : t+3 < L
      · simp only [h1, h2, if_true, s3, s4]
        rw [ih (t+2) (t+2) (t+3) (by omega) (by omega) (by omega)]
        ring
      · simp only [h1, h2, if_true, if_false, s3, s4]
        ring
    · have h2 : ¬ t+3 < L := by omega
      simp only [h1, h2, if_false]
      ring

theorem gg_closed : ∀ n : ℕ,
120 * gg 7 n 0 = 44 * 1^n + 45 * 3^n + 20 * 7^n + 10 * 13^n + 1 * 31^n ∧
    24 * gg 7 n 1 = 9 * 3^n + 8 * 7^n + 6 * 13^n + 1 * 31^n ∧
    6 * gg 7 n 2 = 2 * 7^n + 3 * 13^n + 1 * 31^n ∧
    2 * gg 7 n 3 = 1 * 13^n + 1 * 31^n ∧
    1 * gg 7 n 4 = 1 * 31^n ∧
    1 * gg 7 n 5 = 1 * 31^n := by
  intro n
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    simp only [one_pow] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gg, pow_succ] <;> linarith


theorem seq_eq (m : ℕ) : 120 * sequence (m+1) = 44 + 45 * 3^m + 20 * 7^m + 10 * 13^m + 31^m := by
  have : sequence (m+1) = gg 7 m 0 := by
    show extensions 7 m 0 0 1 = _
    exact ext_eq 7 m 0 0 1 (by omega) (by omega) (by omega)
  rw [this]
  have := (gg_closed m).1
  simpa using this

private theorem parent_conj :
    (∀ m : ℕ, 120 * sequence (m+1) = 44 + 15*3^(m+1) + 20*7^m + 10*13^m + 31^m) ∧
    (∀ n : ℕ, delayed 0 n - 55*delayed 1 n + 918*delayed 2 n - 5818*delayed 3 n + 13417*delayed 4 n - 8463*delayed 5 n = numerator n) := by
  have hs : ∀ m : ℕ, 120 * sequence (m+1) = 44 + 15*3^(m+1) + 20*7^m + 10*13^m + 31^m := by
    intro m
    have := seq_eq m
    rw [pow_succ]
    linarith
  refine ⟨hs, ?_⟩
  have s0 : sequence 0 = 0 := rfl
  have s1 : sequence 1 = 1 := by have := hs 0; norm_num at this; omega
  have s2 : sequence 2 = 4 := by have := hs 1; norm_num at this; omega
  have s3 : sequence 3 = 34 := by have := hs 2; norm_num at this; omega
  have s4 : sequence 4 = 499 := by have := hs 3; norm_num at this; omega
  have s5 : sequence 5 = 10507 := by have := hs 4; norm_num at this; omega
  intro n
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [delayed, numerator, s0]
  · simp [delayed, numerator, s0, s1]
  · simp [delayed, numerator, s0, s1, s2]
  · simp [delayed, numerator, s0, s1, s2, s3]
  · simp [delayed, numerator, s0, s1, s2, s3, s4]
  · simp [delayed, numerator, s0, s1, s2, s3, s4, s5]
  · simp only [delayed, numerator]
    have e : ∀ d, d ≤ 5 → d ≤ n + 6 := by intro d h; omega
    simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), if_true]
    have h5 := hs (n+5)
    have h4 := hs (n+4)
    have h3 := hs (n+3)
    have h2 := hs (n+2)
    have h1 := hs (n+1)
    have h0 := hs n
    have e0 : n + 6 - 0 = (n+5)+1 := by omega
    have e1 : n + 6 - 1 = (n+4)+1 := by omega
    have e2 : n + 6 - 2 = (n+3)+1 := by omega
    have e3 : n + 6 - 3 = (n+2)+1 := by omega
    have e4 : n + 6 - 4 = (n+1)+1 := by omega
    have e5 : n + 6 - 5 = n+1 := by omega
    rw [e0, e1, e2, e3, e4, e5]
    have hz : (if n + 6 = 1 then (1:ℤ) else if n + 6 = 2 then -51 else if n + 6 = 3 then 732 else if n + 6 = 4 then -3517 else if n + 6 = 5 then 4419 else 0) = 0 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hz]
    have : 120 * (sequence (n+5+1) - 55 * sequence (n+4+1) + 918 * sequence (n+3+1) - 5818 * sequence (n+2+1) + 13417 * sequence (n+1+1) - 8463 * sequence (n+1)) = 120 * 0 := by
      simp only [pow_succ] at h5 h4 h3 h2 h1 h0
      linarith
    omega

end OMA.P_oeis_a198717_c2.Parent

namespace OMA.P_oeis_a198717_c2

open Finset OMA.S_oeis_a198717_c2

def rowOK (u a b x y : ℕ) : Prop := x ≠ y ∧ x ≠ a ∧ y ≠ b ∧ x ≤ u ∧ y ≤ max u (x+1)

instance (u a b x y : ℕ) : Decidable (rowOK u a b x y) := by unfold rowOK; infer_instance

def unext (u x y : ℕ) : ℕ := max u (max (x+1) (y+1))

lemma sum_range7 (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (hS : ∀ y, y ∈ S ↔ y < 7 ∧ p y)
    (f : ℕ → ℤ) : ∑ y ∈ S, f y = ∑ y ∈ range 7, if p y then f y else 0 := by
  rw [← sum_filter]
  congr 1
  ext y
  simp [hS]

lemma parent_step (F : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) (hab : a ≠ b) (ha : a < t+2) (hb : b < t+2)
    (ht : t + 2 ≤ 7) :
    (∑ y ∈ (range (t+2)).erase b, F t b y) +
    (∑ x ∈ ((range (t+2)).erase a).erase b, ∑ y ∈ ((range (t+2)).erase b).erase x, F t x y) +
    (if t+2 < 7 then
       (∑ y ∈ (range (t+2)).erase b, F (t+1) (t+2) y) +
       (∑ x ∈ (range (t+2)).erase a, F (t+1) x (t+2)) else 0) +
    (if t+3 < 7 then F (t+2) (t+2) (t+3) else 0) =
    ∑ x ∈ range 7, ∑ y ∈ range 7,
      if rowOK (t+2) a b x y then F (unext (t+2) x y - 2) x y else 0 := by
  have p1 : ∑ y ∈ (range (t+2)).erase b, F t b y =
      ∑ x ∈ range 7, ∑ y ∈ range 7,
        if x = b then (if y < t+2 ∧ y ≠ b then F t x y else 0) else 0 := by
    symm
    rw [sum_eq_single b]
    · simp only [if_true]
      exact (sum_range7 _ _ (fun y => by (try simp) <;> omega) _).symm
    · intro x _ hx; simp [hx]
    · intro h; simp at h; omega
  have p2 : ∑ x ∈ ((range (t+2)).erase a).erase b, ∑ y ∈ ((range (t+2)).erase b).erase x, F t x y =
      ∑ x ∈ range 7, ∑ y ∈ range 7,
        if x < t+2 ∧ x ≠ a ∧ x ≠ b then
          (if y < t+2 ∧ y ≠ b ∧ y ≠ x then F t x y else 0) else 0 := by
    rw [sum_range7 _ (fun x => x < t+2 ∧ x ≠ a ∧ x ≠ b) (fun x => by (try simp) <;> omega)]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases hx : x < t+2 ∧ x ≠ a ∧ x ≠ b
    · rw [if_pos hx, sum_range7 _ (fun y => y < t+2 ∧ y ≠ b ∧ y ≠ x) (fun y => by (try simp) <;> omega)]
      simp only [if_pos hx]
    · rw [if_neg hx]
      simp only [if_neg hx, sum_const_zero]
  have p3 : (if t+2 < 7 then
       (∑ y ∈ (range (t+2)).erase b, F (t+1) (t+2) y) +
       (∑ x ∈ (range (t+2)).erase a, F (t+1) x (t+2)) else 0) =
      (∑ x ∈ range 7, ∑ y ∈ range 7,
        if x = t+2 then (if y < t+2 ∧ y ≠ b then F (t+1) x y else 0) else 0) +
      (∑ x ∈ range 7, ∑ y ∈ range 7,
        if x < t+2 ∧ x ≠ a then (if y = t+2 then F (t+1) x y else 0) else 0) := by
    by_cases h7 : t + 2 < 7
    · rw [if_pos h7]
      congr 1
      · symm
        rw [sum_eq_single (t+2)]
        · simp only [if_true]
          exact (sum_range7 _ _ (fun y => by (try simp) <;> omega) _).symm
        · intro x _ hx; simp [hx]
        · intro h; simp at h; omega
      · rw [sum_range7 _ (fun x => x < t+2 ∧ x ≠ a) (fun x => by (try simp) <;> omega)]
        refine sum_congr rfl (fun x _ => ?_)
        by_cases hx : x < t+2 ∧ x ≠ a
        · rw [if_pos hx]
          simp only [if_pos hx]
          rw [sum_ite_eq']
          rw [if_pos (mem_range.mpr h7)]
        · rw [if_neg hx]
          simp only [if_neg hx, sum_const_zero]
    · rw [if_neg h7]
      rw [sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => by simp only [mem_range] at hx hy; split_ifs <;> first | rfl | omega)),
        sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => by simp only [mem_range] at hx hy; split_ifs <;> first | rfl | omega))]
      simp
  have p4 : (if t+3 < 7 then F (t+2) (t+2) (t+3) else 0) =
      ∑ x ∈ range 7, ∑ y ∈ range 7,
        if x = t+2 then (if y = t+3 then F (t+2) x y else 0) else 0 := by
    by_cases h7 : t + 3 < 7
    · rw [if_pos h7]
      symm
      rw [sum_eq_single (t+2)]
      · simp only [if_true]
        rw [sum_ite_eq', if_pos (mem_range.mpr h7)]
      · intro x _ hx; simp [hx]
      · intro h; simp at h; omega
    · rw [if_neg h7]
      rw [sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => by simp only [mem_range] at hx hy; split_ifs <;> first | rfl | omega))]
  rw [p1, p2, p3, p4, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun y hy => ?_)
  simp only [mem_range] at hx hy
  by_cases hr : rowOK (t+2) a b x y
  · rw [if_pos hr]
    unfold rowOK at hr
    unfold unext
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first
      | omega
      | (rw [show max (t + 2) (max (x + 1) (y + 1)) - 2 = t by omega])
      | (rw [show max (t + 2) (max (x + 1) (y + 1)) - 2 = t + 1 by omega])
      | (rw [show max (t + 2) (max (x + 1) (y + 1)) - 2 = t + 2 by omega])
  · rw [if_neg hr]
    unfold rowOK at hr
    split_ifs <;> (try simp only [add_zero, zero_add]) <;> omega


def GoodC (u a b : ℕ) {k : ℕ} (A : Fin k → Fin 2 → Fin 7) : Prop :=
  (∀ i, A i 0 ≠ A i 1) ∧ (∀ i j : Fin k, (i : ℕ) + 1 = j → ∀ c, A i c ≠ A j c) ∧
  (∀ i : Fin k, (i : ℕ) = 0 → (A i 0 : ℕ) ≠ a ∧ (A i 1 : ℕ) ≠ b) ∧
  (∀ i c (v : ℕ), v < A i c →
    v < u ∨ ∃ (i' : Fin k) (c' : Fin 2), 2 * (i' : ℕ) + (c' : ℕ) < 2 * (i : ℕ) + (c : ℕ) ∧
      (A i' c' : ℕ) = v)

lemma mem_xy {u a b x y v : ℕ} (hrow : rowOK u a b x y) (hv1 : u ≤ v) (hv2 : v < unext u x y) :
    v = x ∨ v = y := by
  unfold rowOK at hrow; unfold unext at hv2; omega

lemma fin2_ne {x y : Fin 7} : x ≠ y ↔ (x : ℕ) ≠ y := by
  constructor
  · intro h q; exact h (Fin.ext q)
  · intro h q; exact h (congrArg Fin.val q)

lemma goodC_cons {u a b k : ℕ} (r : Fin 2 → Fin 7) (A : Fin k → Fin 2 → Fin 7) :
    GoodC u a b (Fin.cons r A : Fin (k+1) → Fin 2 → Fin 7) ↔
      rowOK u a b (r 0) (r 1) ∧ GoodC (unext u (r 0) (r 1)) (r 0) (r 1) A := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hx : (r 0 : ℕ) ≤ u := by
      by_contra hc
      rcases h4 0 0 u (by (try simp) <;> omega) with h | ⟨i', c', hlt, -⟩
      · omega
      · simp at hlt
    have hy : (r 1 : ℕ) ≤ max u (r 0 + 1) := by
      by_contra hc
      rcases h4 0 1 (max u (r 0 + 1)) (by (try simp) <;> omega) with h | ⟨i', c', hlt, hv⟩
      · omega
      · have z0 : ((0 : Fin (k+1)) : ℕ) = 0 := rfl
        have z1 : ((1 : Fin 2) : ℕ) = 1 := rfl
        have hi : (i' : ℕ) = 0 := by omega
        have hc' : (c' : ℕ) = 0 := by omega
        have : i' = 0 := Fin.ext hi
        have : c' = 0 := Fin.ext hc'
        subst i'; subst c'
        simp at hv; omega
    have hxy := h1 0
    have hab := h3 0 rfl
    simp only [Fin.cons_zero] at hxy hab
    refine ⟨⟨fin2_ne.mp hxy, hab.1, hab.2, hx, hy⟩, ?_, ?_, ?_, ?_⟩
    · intro i; have := h1 i.succ; simpa using this
    · intro i j hij c
      have := h2 i.succ j.succ (by (try simp) <;> omega) c
      simpa using this
    · intro i hi
      have e0 := h2 0 i.succ (by simp [hi]) 0
      have e1 := h2 0 i.succ (by simp [hi]) 1
      simp only [Fin.cons_zero, Fin.cons_succ] at e0 e1
      exact ⟨fun q => e0 (Fin.ext q.symm), fun q => e1 (Fin.ext q.symm)⟩
    · intro i c v hv
      rcases h4 i.succ c v (by simpa using hv) with h | ⟨i', c', hlt, hv'⟩
      · left; unfold unext; omega
      · induction i' using Fin.cases with
        | zero =>
          left
          simp only [Fin.cons_zero] at hv'
          unfold unext
          fin_cases c' <;> simp at hv' <;> omega
        | succ i' =>
          right
          refine ⟨i', c', by simp at hlt; omega, by simpa using hv'⟩
  · rintro ⟨hrow, h1, h2, h3, h4⟩
    have hrow' := hrow
    unfold rowOK at hrow'
    obtain ⟨hxy, hxa, hyb, hx, hy⟩ := hrow'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact fin2_ne.mpr hxy
      | succ i => simpa using h1 i
    · intro i j hij c
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := h3 j (by simp at hij; omega)
          fin_cases c
          · exact fun q => this.1 (congrArg Fin.val q).symm
          · exact fun q => this.2 (congrArg Fin.val q).symm
        | succ i =>
          simp only [Fin.cons_succ]
          exact h2 i j (by simp at hij; omega) c
    · intro i hi
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact ⟨hxa, hyb⟩
      | succ i => simp at hi
    · intro i c v hv
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hv
        fin_cases c
        · left; simp at hv; omega
        · simp at hv
          by_cases hvu : v < u
          · exact Or.inl hvu
          · right
            refine ⟨0, 0, by simp, ?_⟩
            simp only [Fin.cons_zero]
            omega
      | succ i =>
        simp only [Fin.cons_succ] at hv
        by_cases hvu : v < u
        · exact Or.inl hvu
        right
        rcases h4 i c v hv with h | ⟨i', c', hlt, hv'⟩
        · rcases mem_xy hrow (by omega) h with e | e
          · exact ⟨0, 0, by (try simp) <;> omega, by simp [e]⟩
          · exact ⟨0, 1, by (try simp) <;> omega, by simp [e]⟩
        · exact ⟨i'.succ, c', by (try simp) <;> omega, by simpa using hv'⟩

/-- The number of continuations of `k` rows after a prefix that used `u` colours and ended with
the row `(a, b)`. -/
noncomputable def CC (k u a b : ℕ) : ℕ := Nat.card {A : Fin k → Fin 2 → Fin 7 // GoodC u a b A}

lemma CC_zero (u a b : ℕ) : CC 0 u a b = 1 := by
  rw [CC, Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun y => Subtype.ext (funext (fun i => i.elim0))⟩

lemma CC_succ (k u a b : ℕ) :
    CC (k+1) u a b = ∑ x ∈ range 7, ∑ y ∈ range 7,
      if rowOK u a b x y then CC k (unext u x y) x y else 0 := by
  classical
  let e1 : {A : Fin (k+1) → Fin 2 → Fin 7 // GoodC u a b A} ≃
      {p : (Fin 2 → Fin 7) × (Fin k → Fin 2 → Fin 7) //
        rowOK u a b (p.1 0) (p.1 1) ∧ GoodC (unext u (p.1 0) (p.1 1)) (p.1 0) (p.1 1) p.2} :=
    (Fin.consEquiv (fun _ => Fin 2 → Fin 7)).symm.subtypeEquiv (fun A => by
      rw [← goodC_cons]
      simp [Fin.consEquiv, Fin.cons_self_tail])
  rw [CC, Nat.card_congr (e1.trans (Equiv.subtypeProdEquivSigmaSubtype (fun (r : Fin 2 → Fin 7) (A : Fin k → Fin 2 → Fin 7) =>
      rowOK u a b (r 0) (r 1) ∧ GoodC (unext u (r 0) (r 1)) (r 0) (r 1) A))), Nat.card_sigma]
  have hf : ∀ r : Fin 2 → Fin 7, Nat.card {A : Fin k → Fin 2 → Fin 7 //
      rowOK u a b (r 0) (r 1) ∧ GoodC (unext u (r 0) (r 1)) (r 0) (r 1) A} =
      if rowOK u a b (r 0) (r 1) then CC k (unext u (r 0) (r 1)) (r 0) (r 1) else 0 := by
    intro r
    split_ifs with h
    · exact Nat.card_congr (Equiv.subtypeEquivRight (fun A => and_iff_right h))
    · have : IsEmpty {A : Fin k → Fin 2 → Fin 7 //
          rowOK u a b (r 0) (r 1) ∧ GoodC (unext u (r 0) (r 1)) (r 0) (r 1) A} :=
        ⟨fun A => h A.2.1⟩
      exact Nat.card_of_isEmpty
  simp_rw [hf]
  let G : ℕ → ℕ → ℕ := fun x y => if rowOK u a b x y then CC k (unext u x y) x y else 0
  change ∑ r : Fin 2 → Fin 7, G (r 0) (r 1) = ∑ x ∈ range 7, ∑ y ∈ range 7, G x y
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 7) (fun r : Fin 2 → Fin 7 => G (r 0) (r 1))
      (fun p => G p.1 p.2) (fun r => rfl),
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun y => G x y)]

lemma CC_eq (k : ℕ) : ∀ t a b : ℕ, a < t + 2 → b < t + 2 → a ≠ b → t + 2 ≤ 7 →
    (CC k (t+2) a b : ℤ) = extensions 7 k t a b := by
  induction k with
  | zero => intro t a b _ _ _ _; rw [CC_zero]; simp [extensions]
  | succ k ih =>
    intro t a b ha hb hab ht
    rw [CC_succ]
    push_cast
    have step := parent_step (extensions 7 k) t a b hab ha hb ht
    rw [extensions]
    rw [step]
    refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
    simp only [mem_range] at hx hy
    split_ifs with hr
    · have hr' := hr
      unfold rowOK at hr'
      have e : unext (t+2) x y = (unext (t+2) x y - 2) + 2 := by unfold unext; omega
      rw [e, ih _ x y (by unfold unext; omega) (by unfold unext; omega) hr'.1
        (by unfold unext; omega)]
      rw [← e]
    · rfl

lemma good_iff {n : ℕ} (A : Fin n → Fin 2 → Fin 7) :
    IntroducedInOrder A ∧ NoEqualNeighbor A ↔ GoodC 0 7 7 A := by
  constructor
  · rintro ⟨hI, h1, h2⟩
    exact ⟨h1, h2, fun i _ => ⟨(A i 0).isLt.ne, (A i 1).isLt.ne⟩, fun i c v hv => Or.inr (hI i c v hv)⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨fun i c v hv => (h4 i c v hv).resolve_left (Nat.not_lt_zero _), h1, h2⟩

theorem arrays_eq : ∀ n : ℕ, 1 ≤ n → (arrays n : ℤ) = sequence n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : arrays (m+1) = CC (m+1) 0 7 7 :=
    Nat.card_congr (Equiv.subtypeEquivRight good_iff)
  have h2 : CC (m+1) 0 7 7 = CC m 2 0 1 := by
    rw [CC_succ, sum_eq_single 0, sum_eq_single 1]
    · rw [if_pos (by unfold rowOK; omega)]; rfl
    · intro y _ hy; rw [if_neg (by unfold rowOK; omega)]
    · intro h; simp at h
    · intro x _ hx
      exact sum_eq_zero (fun y _ => if_neg (by unfold rowOK; omega))
    · intro h; simp at h
  rw [h1, h2, CC_eq m 0 0 1 (by omega) (by omega) (by omega) (by omega)]
  rfl

end OMA.P_oeis_a198717_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a198717_c2.main :=
  ⟨OMA.P_oeis_a198717_c2.Parent.parent_conj, OMA.P_oeis_a198717_c2.arrays_eq⟩
