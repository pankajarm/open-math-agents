import OMAStatements.S_oeis_a110707_c2
import Mathlib

-- Credit. Part (i) copies the proof on upstream main by vavo (PR #204754); parts (ii) and (iii) are new.
open Finset Polynomial

namespace A110707C2

open OMA.S_oeis_a110707_c2 (franel)


def T1 (m : ℕ) : ℕ := ∑ a ∈ range (m + 1), (m + 1).choose (a + 1) * m.choose a ^ 2
def T2 (m : ℕ) : ℕ := ∑ a ∈ range (m + 2), (m + 1).choose a ^ 2 * m.choose a
def T (m : ℕ) : ℕ := ∑ j ∈ range (m + 1), (m + 1).choose (j + 1) * m.choose j * (2 * j + 2).choose (m + 1)

theorem pt2 (p q r : ℕ) (hr : r ≤ p) :
    (p + q + 1).choose (q + r + 1) * (q + r + 1).choose p = (p + q + 1).choose p * (q + 1).choose (p - r) := by
  rcases le_or_gt p (q + r + 1) with h | h
  · rw [Nat.choose_mul h]
    congr 1
    · rw [show p + q + 1 - p = q + 1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : q + 1 < p - r)]; simp

theorem pt1 (p q r : ℕ) (hr : r ≤ p) :
    (p + q + 1).choose (q + r + 1) * (q + r + 1).choose (p + 1) = (p + q + 1).choose (p + 1) * q.choose (p - r) := by
  rcases le_or_gt (p + 1) (q + r + 1) with h | h
  · rw [Nat.choose_mul h]
    congr 1
    rw [show p + q + 1 - (p + 1) = q by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : q < p - r)]; simp

/-- the inner sum -/
def V (m a b : ℕ) : ℕ := ∑ j ∈ range (m + 1), (m + 1).choose (j + 1) * m.choose j * ((j + 1).choose a * j.choose b)

theorem V_shift (m a b : ℕ) (hb : b ≤ m) :
    V m a b = ∑ r ∈ range (m + 1 - b), ((m + 1).choose (b + r + 1) * (b + r + 1).choose a) *
      (m.choose b * (m - b).choose r) := by
  unfold V
  rw [← sum_range_add_sum_Ico _ (by omega : b ≤ m + 1), sum_Ico_eq_sum_range]
  rw [sum_eq_zero (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj)]; simp), zero_add]
  refine sum_congr rfl fun r _ => ?_
  have h := @Nat.choose_mul m (b + r) b (by omega)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h, show b + r + 1 = b + r + 1 from rfl]
  ring

theorem K2 (p q : ℕ) : V (p + q) p q = (p + q + 1).choose p ^ 2 * (p + q).choose p := by
  rw [V_shift _ _ _ (by omega), show p + q + 1 - q = p + 1 by omega]
  rw [sum_congr rfl (g := fun r => (p + q + 1).choose p * (p + q).choose p * (p.choose r * (q + 1).choose (p - r)))]
  · rw [← mul_sum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.choose i * (q + 1).choose j),
      ← Nat.add_choose_eq, show p + (q + 1) = p + q + 1 by ring]
    ring
  · intro r hr
    have hr' : r ≤ p := by simpa [Nat.lt_succ_iff] using hr
    rw [pt2 p q r hr', Nat.add_sub_cancel, Nat.choose_symm_add]
    ring

theorem K1 (p q : ℕ) : V (p + q) (p + 1) q = (p + q + 1).choose (p + 1) * (p + q).choose p ^ 2 := by
  rw [V_shift _ _ _ (by omega), show p + q + 1 - q = p + 1 by omega]
  rw [sum_congr rfl (g := fun r => (p + q + 1).choose (p + 1) * (p + q).choose p * (p.choose r * q.choose (p - r)))]
  · rw [← mul_sum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.choose i * q.choose j),
      ← Nat.add_choose_eq]
    ring
  · intro r hr
    have hr' : r ≤ p := by simpa [Nat.lt_succ_iff] using hr
    rw [pt1 p q r hr', Nat.add_sub_cancel, Nat.choose_symm_add]
    ring

theorem alg1 (m : ℕ) : T m = T1 m + T2 m := by
  have hsplit : ∀ j, (2 * j + 2).choose (m + 1) =
      (∑ ij ∈ antidiagonal m, (j + 1).choose ij.1 * j.choose ij.2) +
      ∑ ij ∈ antidiagonal (m + 1), (j + 1).choose ij.1 * j.choose ij.2 := by
    intro j
    rw [← Nat.add_choose_eq, ← Nat.add_choose_eq, show 2 * j + 2 = (j + 1 + j) + 1 by ring,
      Nat.choose_succ_succ']
  unfold T
  simp only [hsplit, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, sum_comm (s := range (m + 1)) (t := antidiagonal (m + 1))]
  have e2 : ∑ ij ∈ antidiagonal m, V m ij.1 ij.2 = T2 m := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => V m a b)]
    unfold T2
    rw [sum_range_succ _ (m + 1)]
    simp only [Nat.choose_succ_self, mul_zero, add_zero]
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := by simpa [Nat.lt_succ_iff] using ha
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ha'
    rw [Nat.add_sub_cancel_left, K2]
  have e1 : ∑ ij ∈ antidiagonal (m + 1), V m ij.1 ij.2 = T1 m := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => V m a b), sum_range_succ']
    unfold T1
    rw [show V m 0 (m + 1 - 0) = 0 by
      unfold V; exact sum_eq_zero fun j hj => by
        rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega : j < m + 1 - 0)]; simp, add_zero]
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := by simpa [Nat.lt_succ_iff] using ha
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ha'
    rw [show a + q + 1 - (a + 1) = q by omega, K1]
  rw [← e1, ← e2]
  unfold V
  rw [add_comm]







theorem alg2 (m : ℕ) : 3 * (T1 m + T2 m) = 2 * franel m + 2 * franel (m + 1) := by
  have hY : franel m = (∑ t ∈ range (m + 1), m.choose (t + 1) ^ 3) + 1 := by
    unfold franel
    rw [sum_range_succ', sum_range_succ]
    simp
  have hF1 : franel (m + 1) = 1 + ∑ t ∈ range (m + 1), (m.choose t + m.choose (t + 1)) ^ 3 := by
    unfold franel
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ', Nat.choose_zero_right, one_pow]
    ring
  have hT1 : T1 m = ∑ t ∈ range (m + 1), (m.choose t + m.choose (t + 1)) * m.choose t ^ 2 := by
    unfold T1
    simp only [Nat.choose_succ_succ']
  have hT2 : T2 m = 1 + ∑ t ∈ range (m + 1), (m.choose t + m.choose (t + 1)) ^ 2 * m.choose (t + 1) := by
    unfold T2
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ', Nat.choose_zero_right, one_pow]
    ring
  have h2F : 2 * franel m = (∑ t ∈ range (m + 1), m.choose t ^ 3) +
      (∑ t ∈ range (m + 1), m.choose (t + 1) ^ 3) + 1 := by
    rw [two_mul]; nth_rewrite 2 [hY]; unfold franel; ring
  rw [hT1, hT2, hF1, h2F]
  have : ∀ t ∈ range (m + 1), 3 * ((m.choose t + m.choose (t + 1)) * m.choose t ^ 2 +
      (m.choose t + m.choose (t + 1)) ^ 2 * m.choose (t + 1)) =
      m.choose t ^ 3 + m.choose (t + 1) ^ 3 + 2 * (m.choose t + m.choose (t + 1)) ^ 3 := by
    intro t _; ring
  rw [show ∀ x y z w v : ℕ, 3 * (x + (1 + y)) = z + w + 1 + 2 * (1 + v) ↔ 3 * x + 3 * y = z + w + 2 * v
    from fun x y z w v => by omega]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t ht => by rw [← this t ht]; ring



abbrev Sh (n : ℕ) := Option (Fin n × Bool × Bool)

def bw {n : ℕ} : Sh n → ℕ
  | none => 0
  | some (k, _, _) => k.val + 1

def ew {n : ℕ} : Sh n → ℕ
  | none => 2
  | some (_, o1, o2) => o1.toNat + o2.toNat

/-- `1 2 1 2 ... 1` with `k + 1` ones. -/
def bc : ℕ → List (Fin 3)
  | 0 => [1]
  | k + 1 => 1 :: 2 :: bc k

def wordN : Option (ℕ × Bool × Bool) → List (Fin 3)
  | none => [2]
  | some (k, o1, o2) => (if o1 then [2] else []) ++ bc k ++ (if o2 then [2] else [])

def shN {n : ℕ} (σ : Sh n) : Option (ℕ × Bool × Bool) := σ.map (fun p => (p.1.val, p.2))

def word {n : ℕ} (σ : Sh n) : List (Fin 3) := wordN (shN σ)

theorem bc_count (k : ℕ) : (bc k).count 0 = 0 ∧ (bc k).count 1 = k + 1 ∧ (bc k).count 2 = k := by
  induction k with
  | zero => simp [bc]
  | succ k ih => simp only [bc, List.count_cons, ih]; simp

theorem bc_chain (k : ℕ) : (bc k).IsChain (· ≠ ·) ∧ (bc k).head? = some 1 ∧ (bc k).getLast? = some 1 := by
  induction k with
  | zero => simp [bc]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, by simp [bc], ?_⟩
    · cases hk : bc k with
      | nil => simp [hk] at h2
      | cons x t =>
        rw [hk] at h1 h2
        simp at h2; subst h2
        simp only [bc, hk]
        exact List.IsChain.cons_cons (by decide) (List.IsChain.cons_cons (by decide) h1)
    · simp only [bc]
      rw [List.getLast?_cons_cons, List.getLast?_cons, h3]; rfl

theorem bc_ne_nil (k : ℕ) : bc k ≠ [] := by cases k <;> simp [bc]

/-- letter counts of a block -/
theorem wordN_count (τ : Option (ℕ × Bool × Bool)) :
    (wordN τ).count 0 = 0 ∧
    (wordN τ).count 1 = (match τ with | none => 0 | some (k, _, _) => k + 1) ∧
    (wordN τ).count 2 + 1 = (match τ with | none => 2 | some (_, o1, o2) => o1.toNat + o2.toNat) +
      (match τ with | none => 0 | some (k, _, _) => k + 1) ∧
    (wordN τ).length = (wordN τ).count 1 + (wordN τ).count 2 := by
  rcases τ with _ | ⟨k, o1, o2⟩
  · simp [wordN]
  · obtain ⟨c0, c1, c2⟩ := bc_count k
    have hl : (bc k).length = (bc k).count 1 + (bc k).count 2 := by
      clear c0 c1 c2
      induction k with
      | zero => simp [bc]
      | succ k ih => simp only [bc, List.length_cons, List.count_cons, ih]; simp; omega
    cases o1 <;> cases o2 <;> simp [wordN, c0, c1, c2, hl] <;> omega

theorem wordN_props (τ : Option (ℕ × Bool × Bool)) :
    wordN τ ≠ [] ∧ 0 ∉ wordN τ ∧ (wordN τ).IsChain (· ≠ ·) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases τ with _ | ⟨k, o1, o2⟩
    · simp [wordN]
    · simp [wordN, bc_ne_nil]
  · intro h
    have := (wordN_count τ).1
    rw [List.count_eq_zero] at this
    exact this h
  · rcases τ with _ | ⟨k, o1, o2⟩
    · simp [wordN]
    · obtain ⟨h1, h2, h3⟩ := bc_chain k
      simp only [wordN]
      rw [List.isChain_append]
      refine ⟨?_, ?_, ?_⟩
      · cases o1
        · simpa using h1
        · rw [if_pos rfl, List.singleton_append]
          cases hk : bc k with
          | nil => exact absurd hk (bc_ne_nil k)
          | cons x t =>
            rw [hk] at h1 h2; simp at h2; subst h2
            exact List.IsChain.cons_cons (by decide) h1
      · cases o2 <;> simp
      · intro x hx y hy
        cases o2
        · simp at hy
        · simp at hy; subst hy
          cases o1
          · simp [h3] at hx; subst hx; decide
          · rw [if_pos rfl, List.singleton_append, List.getLast?_cons, h3] at hx; simp at hx; subst hx; decide

theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

theorem alt_parse (w : List (Fin 3)) (hne : w ≠ []) (h0 : 0 ∉ w) (hc : w.IsChain (· ≠ ·)) :
    ∃ τ, w = wordN τ := by
  induction w with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    cases t with
    | nil =>
      rcases fin3_cases x with h | h | h
      · exact absurd h hx0
      · exact ⟨some (0, false, false), by simp [wordN, bc, h]⟩
      · exact ⟨none, by simp [wordN, h]⟩
    | cons y t =>
      have hxy : x ≠ y := (List.isChain_cons_cons.1 hc).1
      obtain ⟨τ, hτ⟩ := ih (by simp) (fun h => h0 (List.mem_cons_of_mem _ h))
        (List.isChain_cons_cons.1 hc).2
      rcases τ with _ | ⟨k, o1, o2⟩
      · simp [wordN] at hτ
        obtain ⟨rfl, rfl⟩ := hτ
        rcases fin3_cases x with h | h | h
        · exact absurd h hx0
        · exact ⟨some (0, false, true), by simp [wordN, bc, h]⟩
        · exact absurd h hxy
      · cases o1
        · -- y :: t = bc k ++ tail, y = 1, so x = 2
          have hy : y = 1 := by
            cases k <;> simp [wordN, bc] at hτ <;> exact hτ.1
          rcases fin3_cases x with h | h | h
          · exact absurd h hx0
          · exact absurd (h.trans hy.symm) hxy
          · refine ⟨some (k, true, o2), ?_⟩
            rw [h, hτ]; simp [wordN]
        · have hy : y = 2 := by simp [wordN] at hτ; exact hτ.1
          rcases fin3_cases x with h | h | h
          · exact absurd h hx0
          · refine ⟨some (k + 1, false, o2), ?_⟩
            rw [h, hτ]; simp [wordN, bc]
          · exact absurd (h.trans hy.symm) hxy

theorem wordN_head (τ : Option (ℕ × Bool × Bool)) : (wordN τ).head? =
    (match τ with | none => some 2 | some (_, o1, _) => if o1 then some 2 else some 1) := by
  rcases τ with _ | ⟨k, o1, o2⟩
  · simp [wordN]
  · obtain ⟨_, h2, _⟩ := bc_chain k
    cases o1 <;> simp [wordN, h2, List.head?_append]

theorem wordN_last (τ : Option (ℕ × Bool × Bool)) : (wordN τ).getLast? =
    (match τ with | none => some 2 | some (_, _, o2) => if o2 then some 2 else some 1) := by
  rcases τ with _ | ⟨k, o1, o2⟩
  · simp [wordN]
  · obtain ⟨_, _, h3⟩ := bc_chain k
    cases o1 <;> cases o2 <;> simp [wordN, h3, List.getLast?_append, List.getLast?_cons]

theorem wordN_inj : Function.Injective wordN := by
  intro τ τ' h
  have c := congrArg (List.count 1) h
  have hh := congrArg List.head? h
  have hl := congrArg List.getLast? h
  rw [(wordN_count τ).2.1, (wordN_count τ').2.1] at c
  rw [wordN_head, wordN_head] at hh
  rw [wordN_last, wordN_last] at hl
  rcases τ with _ | ⟨k, o1, o2⟩ <;> rcases τ' with _ | ⟨k', o1', o2'⟩
  · rfl
  · simp at c
  · simp at c
  · simp at c; subst c
    cases o1 <;> cases o1' <;> cases o2 <;> cases o2' <;> simp_all

theorem word_inj {n : ℕ} : Function.Injective (word : Sh n → List (Fin 3)) := by
  intro σ σ' h
  have := wordN_inj h
  unfold shN at this
  refine Option.map_injective ?_ this
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  simp only [Prod.mk.injEq] at hab
  rw [Fin.ext hab.1, hab.2]

def decodeL (W : List (List (Fin 3))) : List (Fin 3) := (W.map (fun w => 0 :: w)).flatten

theorem decodeL_cons (w : List (Fin 3)) (W : List (List (Fin 3))) :
    decodeL (w :: W) = 0 :: (w ++ decodeL W) := by simp [decodeL]

theorem decodeL_head (W : List (List (Fin 3))) : decodeL W = [] ∨ (decodeL W).head? = some 0 := by
  cases W with
  | nil => left; rfl
  | cons w W => right; rw [decodeL_cons]; rfl

def Blk (w : List (Fin 3)) : Prop := w ≠ [] ∧ 0 ∉ w ∧ w.IsChain (· ≠ ·)

theorem decodeL_chain (W : List (List (Fin 3))) (hW : ∀ w ∈ W, Blk w) :
    (decodeL W).IsChain (· ≠ ·) ∧ ∀ x ∈ (decodeL W).getLast?, x ≠ 0 := by
  induction W with
  | nil => simp [decodeL]
  | cons w W ih =>
    obtain ⟨hne, h0, hc⟩ := hW w List.mem_cons_self
    obtain ⟨ihc, ihl⟩ := ih (fun v hv => hW v (List.mem_cons_of_mem _ hv))
    rw [decodeL_cons]
    have hwl : ∀ x ∈ w.getLast?, x ≠ 0 := by
      intro x hx h; subst h; exact h0 (List.mem_of_getLast? hx)
    constructor
    · rw [← List.cons_append, List.isChain_append]
      refine ⟨?_, ihc, ?_⟩
      · cases hw : w with
        | nil => exact absurd hw hne
        | cons y t =>
          rw [hw] at hc h0
          exact List.IsChain.cons_cons (fun h => h0 (h ▸ List.mem_cons_self)) hc
      · intro x hx y hy
        rcases decodeL_head W with h | h
        · simp [h] at hy
        · rw [h] at hy; simp at hy; subst hy
          cases hw : w with
          | nil => exact absurd hw hne
          | cons z t =>
            rw [hw, List.getLast?_cons_cons] at hx
            exact hwl x (hw ▸ hx)
    · intro x hx
      rw [← List.cons_append, List.getLast?_append] at hx
      cases hd : (decodeL W).getLast? with
      | some v => rw [hd] at hx; simp at hx; subst hx; exact ihl _ hd
      | none =>
        rw [hd] at hx
        cases hw : w with
        | nil => exact absurd hw hne
        | cons z t =>
          rw [hw, List.getLast?_cons_cons] at hx; simp at hx
          exact hwl x (hw ▸ hx)

theorem split_eq (w w' D D' : List (Fin 3)) (h0 : 0 ∉ w) (h0' : 0 ∉ w')
    (hD : D = [] ∨ D.head? = some 0) (hD' : D' = [] ∨ D'.head? = some 0)
    (h : w ++ D = w' ++ D') : w = w' ∧ D = D' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => exact ⟨rfl, h⟩
    | cons y t =>
      exfalso
      simp at h; subst h
      rcases hD with hD | hD
      · simp at hD
      · simp at hD; exact h0' (hD ▸ List.mem_cons_self)
  | cons x t ih =>
    cases w' with
    | nil =>
      exfalso
      simp at h; subst h
      rcases hD' with hD | hD
      · simp at hD
      · simp at hD; exact h0 (hD ▸ List.mem_cons_self)
    | cons y t' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := ih t' (fun hm => h0 (List.mem_cons_of_mem _ hm))
        (fun hm => h0' (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [h1], h2⟩

theorem decodeL_inj (W W' : List (List (Fin 3))) (hW : ∀ w ∈ W, 0 ∉ w) (hW' : ∀ w ∈ W', 0 ∉ w)
    (h : decodeL W = decodeL W') : W = W' := by
  induction W generalizing W' with
  | nil =>
    cases W' with
    | nil => rfl
    | cons w' W' => rw [decodeL_cons] at h; simp [decodeL] at h
  | cons w W ih =>
    cases W' with
    | nil => rw [decodeL_cons] at h; simp [decodeL] at h
    | cons w' W' =>
      rw [decodeL_cons, decodeL_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := split_eq w w' _ _ (hW w List.mem_cons_self) (hW' w' List.mem_cons_self)
        (decodeL_head W) (decodeL_head W') h.2
      rw [h1, ih W' (fun v hv => hW v (List.mem_cons_of_mem _ hv))
        (fun v hv => hW' v (List.mem_cons_of_mem _ hv)) h2]

theorem parse (l : List (Fin 3)) (hc : (0 :: l).IsChain (· ≠ ·))
    (hl : ∀ x ∈ (0 :: l).getLast?, x ≠ 0) : ∃ W, (∀ w ∈ W, Blk w) ∧ 0 :: l = decodeL W := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    subst hn
    have hlne : l ≠ [] := by rintro rfl; simp at hl
    have hlc : l.IsChain (· ≠ ·) := hc.tail
    set w := l.takeWhile (fun x => x != 0) with hw
    set R := l.dropWhile (fun x => x != 0) with hR
    have hsplit : w ++ R = l := List.takeWhile_append_dropWhile
    have hwR : (w ++ R).IsChain (· ≠ ·) := by rw [hsplit]; exact hlc
    have hwb : Blk w := by
      refine ⟨?_, ?_, (List.isChain_append.1 hwR).1⟩
      · cases hl' : l with
        | nil => exact absurd hl' hlne
        | cons x t =>
          have hx : x ≠ 0 := by
            rw [hl'] at hc; exact fun h => (List.isChain_cons_cons.1 hc).1 h.symm
          rw [hw, hl', List.takeWhile_cons_of_pos (by simpa using hx)]; simp
      · intro h
        have := List.mem_takeWhile_imp h
        simp at this
    cases hRc : R with
    | nil =>
      refine ⟨[w], fun v hv => by simp at hv; exact hv ▸ hwb, ?_⟩
      rw [decodeL_cons]; simp [decodeL]
      rw [← hsplit, hRc, List.append_nil]
    | cons y R' =>
      have hy : y = 0 := by
        have := List.head_dropWhile_not (fun x => x != 0) (l := l) (by rw [← hR, hRc]; simp)
        simp [← hR, hRc] at this; exact this
      subst hy
      have hRchain : (0 :: R').IsChain (· ≠ ·) := hRc ▸ (List.isChain_append.1 hwR).2.1
      have hRlast : ∀ x ∈ (0 :: R').getLast?, x ≠ 0 := by
        intro x hx
        apply hl
        have hl2 : 0 :: l = (0 :: w) ++ (0 :: R') := by rw [← hRc, List.cons_append, hsplit]
        rw [hl2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        exact hx
      have hlen : R'.length < l.length := by
        rw [← hsplit, hRc]; simp; omega
      obtain ⟨W', hW', hdec⟩ := ih _ hlen R' hRchain hRlast rfl
      refine ⟨w :: W', fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.1 hv with h | h
        · exact h ▸ hwb
        · exact hW' v h
      · rw [decodeL_cons, ← hdec, ← hRc, hsplit]




theorem SB {R : Type*} [CommSemiring R] (N j d : ℕ) (hd : d < N) :
    ((∑ k ∈ range N, (X : R[X]) ^ k) ^ (j + 1)).coeff d = ((d + j).choose j : R) := by
  induction j generalizing d with
  | zero =>
    simp only [zero_add, pow_one, finsetSum_coeff, coeff_X_pow, Nat.choose_zero_right, Nat.cast_one]
    rw [sum_ite_eq]; simp [hd]
  | succ j ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : ∀ u ∈ range (d + 1), ((∑ k ∈ range N, (X : R[X]) ^ k) ^ (j + 1)).coeff u *
        (∑ k ∈ range N, (X : R[X]) ^ k).coeff (d - u) = ((u + j).choose j : R) := by
      intro u hu
      have hu' : u ≤ d := by simpa [Nat.lt_succ_iff] using hu
      rw [ih u (by omega)]
      simp only [finsetSum_coeff, coeff_X_pow]
      rw [sum_ite_eq]; simp [show d - u < N by omega]
    rw [sum_congr rfl this, ← Nat.cast_sum, Nat.sum_range_add_choose]
    congr 2



def good (n : ℕ) : Finset (Fin n → Sh n) :=
  univ.filter (fun s => ∑ i, bw (s i) = n ∧ ∑ i, ew (s i) = n)

noncomputable def gpoly (n : ℕ) : (Polynomial ℕ)[X] := ∑ σ : Sh n, C ((X : ℕ[X]) ^ ew σ) * X ^ bw σ

theorem gpoly_pow (n : ℕ) : gpoly n ^ n =
    ∑ s : Fin n → Sh n, C ((X : ℕ[X]) ^ ∑ i, ew (s i)) * X ^ ∑ i, bw (s i) := by
  unfold gpoly
  refine (sum_pow' (R := (Polynomial ℕ)[X]) (univ : Finset (Sh n)) _ n).trans ?_
  rw [Fintype.piFinset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]

theorem card_good (n : ℕ) : (((gpoly n ^ n).coeff n).coeff n : ℕ) = (good n).card := by
  rw [gpoly_pow, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, apply_ite (fun p : ℕ[X] => p.coeff n), coeff_zero, coeff_X_pow]
  rw [good, card_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : n = ∑ i, bw (s i) <;> by_cases h2 : n = ∑ i, ew (s i) <;> simp [h1, h2, eq_comm]

theorem gpoly_eq (n : ℕ) : gpoly n =
    C (X ^ 2) + C ((1 + X) ^ 2) * X * ∑ k ∈ range n, (X : (Polynomial ℕ)[X]) ^ k := by
  unfold gpoly
  rw [Fintype.sum_option]
  simp only [ew, bw, pow_zero, mul_one]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun k => ∑ y : Bool × Bool, C ((X : ℕ[X]) ^ (y.1.toNat + y.2.toNat)) * X ^ (k + 1)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp [pow_succ]
  ring

theorem Cf (m j : ℕ) (hj : j ≤ m) :
    (((1 + X : ℕ[X]) ^ (2 * j + 2)) * X ^ (2 * (m - j))).coeff (m + 1) = (2 * j + 2).choose (m + 1) := by
  rw [coeff_mul_X_pow', coeff_one_add_X_pow]
  split_ifs with h
  · exact Nat.choose_symm_of_eq_add (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

theorem coeff_gpoly (m : ℕ) : (((gpoly (m + 1)) ^ (m + 1)).coeff (m + 1)).coeff (m + 1) = T m := by
  rw [gpoly_eq, add_comm]
  generalize hA : C ((1 + X : ℕ[X]) ^ 2) = A
  generalize hP : ∑ k ∈ range (m + 1), (X : ℕ[X][X]) ^ k = P
  rw [_root_.add_pow (R := ℕ[X][X]), ← hA, ← hP, finsetSum_coeff, sum_range_succ']
  have hterm : ∀ k, (C ((1 + X : ℕ[X]) ^ 2) * X * ∑ i ∈ range (m + 1), (X : ℕ[X][X]) ^ i) ^ k *
      C (X ^ 2) ^ (m + 1 - k) * ((m + 1).choose k : ℕ[X][X]) =
      C ((1 + X) ^ (2 * k) * X ^ (2 * (m + 1 - k)) * ((m + 1).choose k : ℕ[X])) *
        (X ^ k * (∑ i ∈ range (m + 1), (X : ℕ[X][X]) ^ i) ^ k) := by
    intro k
    rw [mul_pow (M := ℕ[X][X]), mul_pow (M := ℕ[X][X]), ← C_pow, ← C_pow, ← pow_mul (M := ℕ[X]),
      ← pow_mul (M := ℕ[X]), map_mul, map_mul, map_natCast]
    ring
  have h0 : ((C ((1 + X : ℕ[X]) ^ 2) * X * ∑ k ∈ range (m + 1), (X : ℕ[X][X]) ^ k) ^ 0 *
      (C (X ^ 2) : ℕ[X][X]) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℕ[X][X])).coeff (m + 1) = 0 := by
    rw [pow_zero (M := ℕ[X][X]), one_mul (M := ℕ[X][X]), ← C_pow, Nat.choose_zero_right, Nat.cast_one,
      mul_one (M := ℕ[X][X]), coeff_C, if_neg (by omega)]
  rw [h0, add_zero]
  simp only [hterm, coeff_C_mul, coeff_X_pow_mul']
  rw [finsetSum_coeff]
  unfold T
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  rw [if_pos (by omega), show m + 1 - (j + 1) = m - j by omega, SB _ _ _ (by omega),
    show m - j + j = m by omega, ← map_natCast (C : ℕ →+* ℕ[X]), ← map_natCast (C : ℕ →+* ℕ[X]),
    coeff_mul_C, coeff_mul_C, show 2 * (j + 1) = 2 * j + 2 by ring, Cf m j hj']
  simp only [Nat.cast_id]
  ring


def decode {n : ℕ} (s : Fin n → Sh n) : List (Fin 3) := decodeL (List.ofFn (fun i => word (s i)))

theorem decode_count {n : ℕ} (s : Fin n → Sh n) (c : Fin 3) :
    (decode s).count c = ∑ i, (0 :: word (s i)).count c := by
  unfold decode decodeL
  rw [List.count_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem decode_length {n : ℕ} (s : Fin n → Sh n) :
    (decode s).length = ∑ i, (0 :: word (s i)).length := by
  unfold decode decodeL
  rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

theorem word_stats {n : ℕ} (σ : Sh n) :
    (word σ).count 0 = 0 ∧ (word σ).count 1 = bw σ ∧ (word σ).count 2 + 1 = ew σ + bw σ ∧
    (word σ).length = (word σ).count 1 + (word σ).count 2 := by
  have := wordN_count (shN σ)
  rcases σ with _ | ⟨k, o1, o2⟩ <;> exact this

theorem decode_stats {n : ℕ} (s : Fin n → Sh n) :
    (decode s).count 0 = n ∧ (decode s).count 1 = ∑ i, bw (s i) ∧
    (decode s).count 2 + n = ∑ i, ew (s i) + ∑ i, bw (s i) ∧
    (decode s).length = n + (decode s).count 1 + (decode s).count 2 := by
  simp only [decode_count, decode_length]
  have h := fun i => word_stats (s i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [(h _).1]
  · refine sum_congr rfl fun i _ => ?_
    rw [List.count_cons, (h i).2.1]; simp
  · have : ∀ i, (0 :: word (s i)).count 2 + 1 = ew (s i) + bw (s i) := by
      intro i; rw [List.count_cons, (h i).2.2.1.symm]; simp
    have hs := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => this i)
    rw [sum_add_distrib, sum_add_distrib] at hs
    simpa using hs
  · have : ∀ i, (0 :: word (s i)).length = 1 + (0 :: word (s i)).count 1 + (0 :: word (s i)).count 2 := by
      intro i; rw [List.length_cons, (h i).2.2.2, List.count_cons, List.count_cons]; simp; omega
    rw [sum_congr rfl (fun i _ => this i), sum_add_distrib, sum_add_distrib]
    simp

open OMA.S_oeis_a110707_c2 in
theorem decode_arr {n : ℕ} (s : Fin n → Sh n) (hs : s ∈ good n) (hn : 1 ≤ n) :
    IsArrangement n (decode s) ∧ (decode s).head? = some 0 := by
  obtain ⟨c0, c1, c2, hlen⟩ := decode_stats s
  simp only [good, mem_filter, mem_univ, true_and] at hs
  have hblk : ∀ w ∈ List.ofFn (fun i => word (s i)), Blk w := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact wordN_props _
  obtain ⟨hch, hlast⟩ := decodeL_chain _ hblk
  have hhead : (decode s).head? = some 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    unfold decode
    rw [List.ofFn_succ, decodeL_cons]; rfl
  have hc1 : (decode s).count 1 = n := c1.trans hs.1
  have hc2 : (decode s).count 2 = n := by omega
  refine ⟨⟨by omega, fun c => ?_, hch, ?_⟩, hhead⟩
  · rcases fin3_cases c with rfl | rfl | rfl <;> assumption
  · rw [hhead]
    intro h
    exact hlast 0 (show (0 : Fin 3) ∈ (decode s).getLast? from h ▸ rfl) rfl

theorem map_swap_arr (n : ℕ) (c : Fin 3) (l : List (Fin 3))
    (hl : OMA.S_oeis_a110707_c2.IsArrangement n l) :
    OMA.S_oeis_a110707_c2.IsArrangement n (l.map (Equiv.swap 0 c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  have hinj := (Equiv.swap (0 : Fin 3) c).injective
  refine ⟨by simpa using h1, fun d => ?_, ?_, ?_⟩
  · have : d = Equiv.swap 0 c (Equiv.swap 0 c d) := by simp
    rw [this, List.count_map_of_injective _ _ hinj, h2]
  · rw [List.isChain_map]
    exact h3.imp fun a b hab h => hab (hinj h)
  · rw [List.getLast?_map, List.head?_map]
    intro h
    exact h4 (Option.map_injective hinj h)

open OMA.S_oeis_a110707_c2 in
theorem card_arr (m : ℕ) :
    Nat.card {l : List (Fin 3) // IsArrangement (m + 1) l} = 3 * (good (m + 1)).card := by
  let Φ : Fin 3 × (good (m + 1)) → {l : List (Fin 3) // IsArrangement (m + 1) l} :=
    fun p => ⟨(decode p.2.1).map (Equiv.swap 0 p.1),
      map_swap_arr _ _ _ (decode_arr p.2.1 p.2.2 (by omega)).1⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨c, s, hs⟩ ⟨c', s', hs'⟩ h
      simp only [Φ, Subtype.mk.injEq] at h
      have hh := congrArg List.head? h
      rw [List.head?_map, List.head?_map, (decode_arr s hs (by omega)).2,
        (decode_arr s' hs' (by omega)).2] at hh
      simp at hh
      subst hh
      have h2 := List.map_injective_iff.2 (Equiv.swap (0 : Fin 3) c).injective h
      have h3 := decodeL_inj _ _ (fun w hw => by
          rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw; exact (wordN_props _).2.1)
        (fun w hw => by
          rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw; exact (wordN_props _).2.1) h2
      have h4 := List.ofFn_injective h3
      have h5 : s = s' := funext fun i => word_inj (congrFun h4 i)
      subst h5; rfl
    · rintro ⟨l, hl⟩
      obtain ⟨hlen, hcnt, hch, hla⟩ := hl
      obtain ⟨c, t, hl0⟩ : ∃ c t, l = c :: t := by
        cases l with
        | nil => simp at hlen
        | cons c t => exact ⟨c, t, rfl⟩
      · 
        set l' := l.map (Equiv.swap 0 c) with hl'
        have harr' := map_swap_arr (m + 1) c l ⟨hlen, hcnt, hch, hla⟩
        have hl'0 : l' = 0 :: t.map (Equiv.swap 0 c) := by rw [hl', hl0]; simp
        obtain ⟨hlen', hcnt', hch', hla'⟩ := harr'
        rw [← hl'] at hlen' hcnt' hch' hla'
        obtain ⟨W, hW, hdec⟩ := parse (t.map (Equiv.swap 0 c)) (hl'0 ▸ hch') (by
          intro x hx h; subst h
          rw [← hl'0] at hx
          apply hla'
          rw [hl'0] at hx ⊢
          rw [hx]; rfl)
        rw [← hl'0] at hdec
        -- every block is a word of a shape with k < m + 1
        have hcnt1 : ∀ w ∈ W, w.count 1 ≤ m + 1 := by
          intro w hw
          rw [← hcnt' 1, hdec]
          unfold decodeL
          rw [List.count_flatten]
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.count 1)
            (List.mem_map_of_mem (f := fun w => (0 : Fin 3) :: w) hw))
          simp only [List.map_map] at this ⊢
          refine le_trans ?_ this
          simp
        have hsh : ∀ w ∈ W, ∃ σ : Sh (m + 1), w = word σ := by
          intro w hw
          obtain ⟨hne, h0, hc⟩ := hW w hw
          obtain ⟨τ, rfl⟩ := alt_parse w hne h0 hc
          have hb := hcnt1 _ hw
          rw [(wordN_count τ).2.1] at hb
          rcases τ with _ | ⟨k, o1, o2⟩
          · exact ⟨none, rfl⟩
          · exact ⟨some (⟨k, by simp at hb; omega⟩, o1, o2), rfl⟩
        have hWlen : W.length = m + 1 := by
          rw [← hcnt' 0, hdec]
          unfold decodeL
          rw [List.count_flatten]
          have : ∀ w ∈ W, ((0 : Fin 3) :: w).count 0 = 1 := by
            intro w hw
            rw [List.count_cons, List.count_eq_zero.2 (hW w hw).2.1]; simp
          rw [List.map_map, List.map_congr_left (f := List.count 0 ∘ fun w => (0 : Fin 3) :: w)
            (g := fun _ => (1 : ℕ)) (fun w hw => this w hw)]
          simp
        choose! f hf using hsh
        let s : Fin (m + 1) → Sh (m + 1) := fun i => f (W.get (i.cast hWlen.symm))
        have hsW : List.ofFn (fun i => word (s i)) = W := by
          apply List.ext_get (by simp [hWlen])
          intro i h1 h2
          simp only [List.get_eq_getElem, List.getElem_ofFn, s]
          exact (hf _ (List.getElem_mem _)).symm
        have hds : decode s = l' := by unfold decode; rw [hsW, hdec]
        have hsgood : s ∈ good (m + 1) := by
          obtain ⟨_, d1, d2, _⟩ := decode_stats s
          simp only [good, mem_filter, mem_univ, true_and]
          rw [hds] at d1 d2
          rw [hcnt' 1] at d1
          rw [hcnt' 2, ← d1] at d2
          exact ⟨d1.symm, by omega⟩
        refine ⟨(c, ⟨s, hsgood⟩), ?_⟩
        apply Subtype.ext
        show List.map _ (decode s) = l
        rw [hds, hl', List.map_map]
        conv_rhs => rw [← List.map_id l]
        congr 1
        funext x
        simp
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe]

open OMA.S_oeis_a110707_c2 in
theorem arr_eq (n : ℕ) (hn : 1 ≤ n) : arr n = a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold arr a
  rw [card_arr, ← card_good, coeff_gpoly, alg1]
  have := alg2 m
  simp only [Nat.add_sub_cancel]
  have h : (3 * (T1 m + T2 m) : ℕ) = 2 * franel m + 2 * franel (m + 1) := this
  exact_mod_cast h

end A110707C2

open OMA.S_oeis_a110707_c2

private theorem down (N k : ℕ) :
    (N.choose k : ℚ) = ((N+1).choose k : ℚ) * (N+1-k : ℚ) / (N+1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N+1) k with h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < k)]
  · simpa [Nat.cast_sub h] using congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq N k)

private theorem recurrence (n : ℕ) :
    8 * ((n : ℚ)+1)^2 * franel n + (7*(n : ℚ)^2+21*n+16) * franel (n+1)
      - ((n : ℚ)+2)^2 * franel (n+2) = 0 := by
  have extend (j : ℕ) (hj : j ≤ n+2) :
      (franel j : ℚ) = ∑ k ∈ range (n+3), (j.choose k : ℚ)^3 := by
    simp only [franel, Nat.cast_sum, Nat.cast_pow]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : j < k)]
  -- Write the shifted binomial as a difference, so Pascal's rule performs the step in k.
  let p (N k : ℚ) := (14*N-10)*N^2 - (27*N-15)*N*k + (18*N-6)*k^2 - 4*k^3
  let t (k : ℕ) := p (n+2) k * (((n+2).choose k : ℚ) - (n+1).choose k)^3 / (n+1)
  rw [extend n (by omega), extend (n+1) (by omega), extend (n+2) le_rfl]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans ∑ k ∈ range (n+3), (t (k+1) - t k)
  · apply sum_congr rfl
    intro k _
    unfold t p
    rw [Nat.choose_succ_succ' (n+1) k]
    push_cast
    rw [down n k, down (n+1) k]
    push_cast
    field_simp
    ring
  · rw [sum_range_sub]
    simp [t, Nat.choose_eq_zero_of_lt (by omega : n+1 < n+3)]


/-- Part (i): the former edition's proof from upstream main (PR #204754, by vavo), namespaces renamed. -/
private theorem part_i : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) ^ 2 * a n - 3 * (n : ℤ) * (2 * (n : ℤ) - 1) * a (n - 1) -
      3 * ((n : ℤ) - 1) * (5 * (n : ℤ) - 12) * a (n - 2) - 8 * ((n : ℤ) - 3) ^ 2 * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply Int.cast_injective (α := ℚ)
  have r₁ := recurrence (m+1)
  have r₂ := recurrence (m+2)
  simp [a] at r₁ r₂ ⊢
  linear_combination -2 * recurrence m - 4 * r₁ - 2 * r₂

theorem OMA.solution : type_of% @OMA.S_oeis_a110707_c2.main := by
  refine ⟨part_i, fun n hn => A110707C2.arr_eq n hn, ?_⟩
  intro n hn
  rw [A110707C2.arr_eq n (by omega), A110707C2.arr_eq (n - 1) (by omega),
    A110707C2.arr_eq (n - 2) (by omega)]
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    simp [a, franel, Finset.sum_range_succ]
  · rw [A110707C2.arr_eq (n - 3) (by omega)]
    exact part_i n h
