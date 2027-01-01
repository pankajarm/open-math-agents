import OMAStatements.S_oeis_a280520_c2
import Mathlib

namespace F4P.A280520

/-- hs w r = 1/w + 1/(w+1) + ... + 1/(w+r-1). -/
def hs : ℕ → ℕ → ℚ
  | _, 0 => 0
  | w, r+1 => 1/(w:ℚ) + hs (w+1) r

/-- Try the smallest entry w = w0, w0+1, ... while the bound hs allows it. -/
def loop (f : ℚ → ℕ → Bool) (r : ℕ) (need : ℚ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, w => if hs w (r+1) < need then false
      else ((decide ((1:ℚ)/w ≤ need) && f (need - 1/w) (w+1)) || loop f r need k (w+1))

/-- Is there a strictly increasing list of r integers, all at least v, with reciprocal sum need? -/
def search : ℕ → ℚ → ℕ → Bool
  | 0, need, _ => decide (need = 0)
  | r+1, need, v => loop (search r) r need (⌊((r:ℚ)+1)/need⌋₊ + 1) v

lemma hs_succ_le (r : ℕ) : ∀ w : ℕ, 1 ≤ w → hs (w+1) r ≤ hs w r := by
  induction r with
  | zero => intro w _; simp [hs]
  | succ r ih =>
    intro w hw
    have h1 := ih (w+1) (by omega)
    have hw' : (1:ℚ) ≤ (w:ℚ) := by exact_mod_cast hw
    have h2 : (1:ℚ)/((w:ℚ)+1) ≤ 1/(w:ℚ) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    simp only [hs]
    push_cast
    linarith

lemma hs_anti (r : ℕ) (w : ℕ) (hw : 1 ≤ w) : ∀ k : ℕ, hs (w+k) r ≤ hs w r := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := hs_succ_le r (w+k) (by omega)
    rw [← add_assoc]
    linarith

lemma hs_le_div (r : ℕ) : ∀ w : ℕ, 1 ≤ w → hs w r ≤ (r:ℚ) / w := by
  induction r with
  | zero => intro w _; simp [hs]
  | succ r ih =>
    intro w hw
    have h1 := ih (w+1) (by omega)
    have hw' : (1:ℚ) ≤ (w:ℚ) := by exact_mod_cast hw
    have hr : (0:ℚ) ≤ r := by positivity
    have h2 : (r:ℚ)/((w:ℚ)+1) ≤ (r:ℚ)/w :=
      div_le_div_of_nonneg_left hr (by linarith) (by linarith)
    simp only [hs]
    push_cast at h1 ⊢
    rw [add_div, add_comm ((r:ℚ)/w)]
    linarith

lemma sum_nonneg (l : List ℕ) : 0 ≤ (l.map (fun a : ℕ => (1:ℚ)/a)).sum := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  positivity

lemma sum_le_hs : ∀ (l : List ℕ) (w : ℕ), 1 ≤ w → l.Pairwise (· < ·) → (∀ a ∈ l, w ≤ a) →
    (l.map (fun a : ℕ => (1:ℚ)/a)).sum ≤ hs w l.length := by
  intro l
  induction l with
  | nil => intro w _ _ _; simp [hs]
  | cons a t ih =>
    intro w hw hp hall
    obtain ⟨hlt, ht⟩ := List.pairwise_cons.mp hp
    have hwa : w ≤ a := hall a (by simp)
    have h1 := ih (a+1) (by omega) ht (fun b hb => hlt b hb)
    have h2 := hs_anti t.length (w+1) (by omega) (a - w)
    have e : w + 1 + (a - w) = a + 1 := by omega
    rw [e] at h2
    have hw' : (1:ℚ) ≤ (w:ℚ) := by exact_mod_cast hw
    have haw : (w:ℚ) ≤ (a:ℚ) := by exact_mod_cast hwa
    have h3 : (1:ℚ)/(a:ℚ) ≤ 1/(w:ℚ) := one_div_le_one_div_of_le (by linarith) haw
    simp only [List.map_cons, List.sum_cons, List.length_cons, hs]
    linarith

lemma loop_true (f : ℚ → ℕ → Bool) (r : ℕ) (need : ℚ) (w : ℕ)
    (hn : need ≤ hs w (r+1)) (hw1 : (1:ℚ)/w ≤ need) (hf : f (need - 1/w) (w+1) = true) :
    ∀ k w0 : ℕ, 1 ≤ w0 → w0 ≤ w → w < w0 + k → loop f r need k w0 = true := by
  intro k
  induction k with
  | zero => intro w0 _ h1 h2; omega
  | succ k ih =>
    intro w0 h0 h1 h2
    have hmono := hs_anti (r+1) w0 h0 (w - w0)
    have e : w0 + (w - w0) = w := by omega
    rw [e] at hmono
    have hnot : ¬ hs w0 (r+1) < need := by linarith
    simp only [loop, hnot, if_false]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      have hd : decide ((1:ℚ)/w0 ≤ need) = true := decide_eq_true hw1
      rw [hd, hf, Bool.and_true, Bool.true_or]
    · rw [ih (w0+1) (by omega) (by omega) (by omega), Bool.or_true]

lemma search_true : ∀ (l : List ℕ) (need : ℚ) (v : ℕ), 1 ≤ v → l.Pairwise (· < ·) →
    (∀ a ∈ l, v ≤ a) → (l.map (fun a : ℕ => (1:ℚ)/a)).sum = need →
    search l.length need v = true := by
  intro l
  induction l with
  | nil => intro need v _ _ _ hs; simp at hs; subst hs; simp [search]
  | cons a t ih =>
    intro need v hv hp hall hsum
    obtain ⟨hlt, ht⟩ := List.pairwise_cons.mp hp
    have hva : v ≤ a := hall a (by simp)
    have ha1 : 1 ≤ a := le_trans hv hva
    have ha' : (1:ℚ) ≤ (a:ℚ) := by exact_mod_cast ha1
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest := sum_nonneg t
    have hle : need ≤ hs a (t.length + 1) := by
      have := sum_le_hs (a :: t) a ha1 hp (fun b hb => by
        rcases List.mem_cons.mp hb with h | h
        · omega
        · exact le_of_lt (hlt b h))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at this
      linarith
    have hdiv := hs_le_div (t.length + 1) a ha1
    have hpos : 0 < need := by
      have : (0:ℚ) < 1/(a:ℚ) := by positivity
      linarith
    have hfl : a ≤ ⌊((t.length:ℚ)+1)/need⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hpos]
      have h4 : need ≤ ((t.length:ℚ)+1)/a := by push_cast at hdiv; linarith
      rw [le_div_iff₀ (by linarith)] at h4
      linarith
    have hrec : search t.length (need - 1/a) (a+1) = true :=
      ih (need - 1/a) (a+1) (by omega) ht (fun b hb => hlt b hb) (by linarith)
    simp only [List.length_cons, search]
    exact loop_true (search t.length) t.length need a hle (by linarith) hrec _ v hv hva (by omega)

lemma key (n : ℕ) (t : ℚ) (hsr : search n t 2 = false) :
    ∀ x : Fin n → ℕ, StrictMono x → (∀ i, 0 < x i) →
      (∑ i, (1 : ℚ) / (x i : ℚ)) = t → ∀ h : 0 < n, x ⟨0, h⟩ = 1 := by
  intro x hx hpos hsum h
  by_contra hne
  have h2 : 2 ≤ x ⟨0, h⟩ := by have := hpos ⟨0, h⟩; omega
  have hall : ∀ a ∈ List.ofFn x, 2 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have : (⟨0, h⟩ : Fin n) ≤ i := by rw [Fin.le_def]; exact Nat.zero_le _
    exact le_trans h2 (hx.monotone this)
  have hpw : (List.ofFn x).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hx hij
  have hs2 : ((List.ofFn x).map (fun a : ℕ => (1:ℚ)/a)).sum = t := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact hsum
  have := search_true (List.ofFn x) t 2 (by norm_num) hpw hall hs2
  rw [List.length_ofFn] at this
  rw [hsr] at this
  exact Bool.false_ne_true this

end F4P.A280520

open OMA.S_oeis_a280520_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280520_c2.main := by
  have e10 : A055980 10 = 2 := by decide +kernel
  have e30 : A055980 30 = 3 := by decide +kernel
  have e82 : A055980 82 = 4 := by decide +kernel
  refine ⟨⟨e10, e30, e82⟩, ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨by decide +kernel, ?_⟩
    intro x hx hp hsum
    exact F4P.A280520.key 10 2 (by decide +kernel) x hx hp (by rw [hsum, e10]; norm_num)
  · refine ⟨by decide +kernel, ?_⟩
    intro x hx hp hsum
    exact F4P.A280520.key 30 3 (by decide +kernel) x hx hp (by rw [hsum, e30]; norm_num)
  · refine ⟨by decide +kernel, ?_⟩
    intro x hx hp hsum
    exact F4P.A280520.key 82 4 (by decide +kernel) x hx hp (by rw [hsum, e82]; norm_num)
