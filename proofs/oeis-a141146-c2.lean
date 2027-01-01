import OMAStatements.S_oeis_a141146_c2
import Mathlib

/-
Route. The recurrence is the parent's proof (Ian Qvist, pull request 33189, as trimmed by jazspid, pull
request 182598), copied into the namespace Parent below. The count: the n blue letters of an arrangement
sit at both ends and are never adjacent, so they cut the word into n - 1 nonempty gaps; each gap is a
red and green word with no two equal neighbours, so it is fixed by its length L and its first colour, and
it has (L + 1) / 2 or L / 2 red letters. The map from gap data to words (build) is a bijection onto the
arrangements; counting gap data gives the binomial sum.
-/

namespace OMA.P_oeis_a141146_c2.Parent
open OMA.S_oeis_a141146_c2


/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/
lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :   -- C(N,k)*(N+1) = C(N+1,k)*(N+1-k)
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  have h := Nat.choose_mul_succ_eq N k
  have h' : ((Nat.choose N k * (N + 1) : ℕ) : ℚ) = ((Nat.choose (N + 1) k * (N + 1 - k) : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
  push_cast at h'
  exact h'

lemma ch_up (N k : ℕ) :                      -- C(N+1,k+1)*(k+1) = (N+1)*C(N,k)
    ((Nat.choose (N + 1) (k + 1) : ℚ)) * ((k : ℚ) + 1) = ((N : ℚ) + 1) * Nat.choose N k := by
  have h := Nat.add_one_mul_choose_eq N k
  have h' : (((N + 1) * Nat.choose N k : ℕ) : ℚ) = ((Nat.choose (N + 1) (k + 1) * (k + 1) : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  linarith

lemma ch_right (N k : ℕ) (hk : k ≤ N) :      -- C(N,k+1)*(k+1) = (N-k)*C(N,k)
    (Nat.choose N (k + 1) : ℚ) * ((k : ℚ) + 1) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) := by
  have h := Nat.choose_succ_right_eq N k
  have h' : ((Nat.choose N (k + 1) * (k + 1) : ℕ) : ℚ) = ((Nat.choose N k * (N - k) : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
  push_cast at h'
  linarith

/-- C(N,k) = C(N+1,k)*(N+1-k)/(N+1), for all k (both sides vanish for k > N+1). -/
lemma ch_down (N k : ℕ) :
    (Nat.choose N k : ℚ) = (Nat.choose (N + 1) k : ℚ) * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := ch_succ N k h
    linarith

/-- C(N,k+1) = (N-k)*C(N,k)/(k+1), for all k. -/
lemma ch_next (N k : ℕ) :
    (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge N k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · exact ch_right N k h

/-- C(N+1,k) = C(N,k)*(N+1)/(N+1-k) for k ≤ N. -/
lemma ch_upN (N k : ℕ) (hk : k ≤ N) :
    (Nat.choose (N + 1) k : ℚ) = (Nat.choose N k : ℚ) * ((N : ℚ) + 1) / (((N : ℚ) + 1) - k) := by
  have : ((N : ℚ) + 1) - k ≠ 0 := by
    have : (k : ℚ) ≤ N := by exact_mod_cast hk
    linarith
  rw [eq_div_iff this]
  have := ch_succ N k (by omega)
  linarith

/-- support extension: sum over range N of a term that vanishes for k > n equals the sum over range (n+1). -/
lemma sum_ext {f : ℕ → ℚ} (n N : ℕ) (hN : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k _ hk
  exact hf k (by simpa using hk)

noncomputable def Fq (m k : ℕ) : ℚ :=
  (Nat.choose m (2 * k) : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + k) (k + 1) : ℚ) * ((2 : ℚ) ^ m / 4 ^ k)
noncomputable def GG (m k : ℕ) : ℚ :=
  6 * (k : ℚ) ^ 2 * ((k : ℚ) + 1) * ((m : ℚ) + 1) * (3 * (m : ℚ) + 4)
    / (((m : ℚ) + 2) * ((k : ℚ) + m + 1) * ((k : ℚ) + m + 2))
    * ((Nat.choose (m + 2) (2 * k) : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + 2 + k) (k + 1) : ℚ)
      * ((2 : ℚ) ^ (m + 2) / 4 ^ k))

lemma cb_succ (k : ℕ) : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) / ((k : ℚ) + 1) := by
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  have h' : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) = ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    rw [this]
  push_cast at h'
  rw [eq_div_iff (by positivity)]; linarith

lemma term (m k : ℕ) :
    (8 * ((m : ℚ) + 1) ^ 2) * Fq m k + (7 * (m : ℚ) ^ 2 + 29 * m + 28) * Fq (m + 1) k
    + (-(((m : ℚ) + 1) * ((m : ℚ) + 4))) * Fq (m + 2) k = GG m (k + 1) - GG m k := by
  have r1 : (Nat.choose (m + 1) (2 * k) : ℚ) = (Nat.choose (m + 2) (2 * k) : ℚ) * (((m : ℚ) + 2) - (2 * k : ℕ)) / ((m : ℚ) + 2) := by
    have := ch_down (m + 1) (2 * k)
    rw [show m + 1 + 1 = m + 2 by ring] at this
    push_cast at this ⊢
    rw [this]; ring
  have r0 : (Nat.choose m (2 * k) : ℚ) = (Nat.choose (m + 1) (2 * k) : ℚ) * (((m : ℚ) + 1) - (2 * k : ℕ)) / ((m : ℚ) + 1) := ch_down m (2 * k)
  have y1 : (Nat.choose (m + 1 + k) (k + 1) : ℚ) = (Nat.choose (m + 2 + k) (k + 1) : ℚ) * (((m : ℚ) + 1)) / ((m : ℚ) + 2 + k) := by
    have := ch_down (m + 1 + k) (k + 1)
    rw [show m + 1 + k + 1 = m + 2 + k by ring] at this
    push_cast at this ⊢
    have e : ((m : ℚ) + 1 + k + 1 - (k + 1)) = (m : ℚ) + 1 := by ring
    rw [e] at this
    rw [this]; congr 1; ring
  have y0 : (Nat.choose (m + k) (k + 1) : ℚ) = (Nat.choose (m + 1 + k) (k + 1) : ℚ) * (m : ℚ) / ((m : ℚ) + 1 + k) := by
    have := ch_down (m + k) (k + 1)
    rw [show m + k + 1 = m + 1 + k by ring] at this
    push_cast at this ⊢
    have e : ((m : ℚ) + k + 1 - (k + 1)) = (m : ℚ) := by ring
    rw [e] at this
    rw [this]; congr 1; ring
  have n1 := ch_next (m + 2) (2 * k)
  have n2 := ch_next (m + 2) (2 * k + 1)
  have u1 := ch_up (m + 2 + k) (k + 1)
  have cb := cb_succ k
  have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have e2 : m + 2 + (k + 1) = m + 2 + k + 1 := by ring
  have e3 : m + 1 + 1 = m + 2 := by ring
  have p1 : (2 : ℚ) ^ (m + 1) = 2 ^ m * 2 := by ring
  have p2 : (2 : ℚ) ^ (m + 2) = 2 ^ m * 4 := by ring
  have p3 : (4 : ℚ) ^ (k + 1) = 4 ^ k * 4 := by ring
  have hk2 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
  have u1' : (Nat.choose (m + 2 + k + 1) (k + 1 + 1) : ℚ) = ((m : ℚ) + 2 + k + 1) * (Nat.choose (m + 2 + k) (k + 1) : ℚ) / ((k : ℚ) + 1 + 1) := by
    rw [eq_div_iff hk2]; push_cast at u1; linarith
  have hv : (4 : ℚ) ^ k ≠ 0 := by positivity
  unfold Fq GG
  rw [cb, e1, e2, e3, n2, n1, u1', r0, r1, y0, y1, p1, p2, p3]
  push_cast
  generalize (Nat.choose (m + 2) (2 * k) : ℚ) = x
  generalize (Nat.choose (2 * k) k : ℚ) = c
  generalize (Nat.choose (m + 2 + k) (k + 1) : ℚ) = y
  generalize ((2 : ℚ) ^ m) = u
  generalize hvv : ((4 : ℚ) ^ k) = v at hv ⊢
  field_simp
  ring

noncomputable def Aq (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), Fq m k

lemma Fq_zero (m k : ℕ) (hk : m < 2 * k) : Fq m k = 0 := by
  unfold Fq; rw [Nat.choose_eq_zero_of_lt hk]; simp

lemma ext3 (m i : ℕ) (hi : i ≤ 2) :
    Aq (m + i) = ∑ k ∈ Finset.range (m + 3), Fq (m + i) k := by
  unfold Aq; symm
  apply sum_ext (f := fun k => Fq (m + i) k) (m + i) (m + 3) (by omega)
  intro k hk; exact Fq_zero _ _ (by omega)

lemma rec_A (m : ℕ) :
    (8 * ((m : ℚ) + 1) ^ 2) * Aq m + (7 * (m : ℚ) ^ 2 + 29 * m + 28) * Aq (m + 1)
    + (-(((m : ℚ) + 1) * ((m : ℚ) + 4))) * Aq (m + 2) = 0 := by
  have s0 := ext3 m 0 (by omega)
  simp only [Nat.add_zero] at s0
  rw [s0, ext3 m 1 (by omega), ext3 m 2 (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => term m k)]
  rw [Finset.sum_range_sub (fun k => GG m k)]
  have h0 : GG m 0 = 0 := by simp [GG]
  have h1 : GG m (m + 3) = 0 := by
    rw [GG, Nat.choose_eq_zero_of_lt (show m + 2 < 2 * (m + 3) by omega)]; simp
  rw [h0, h1]; ring

lemma a_cast (m : ℕ) : (a (m + 1) : ℚ) = Aq m := by
  unfold a
  push_cast
  try simp only [Nat.add_sub_cancel]
  set f : ℕ → ℚ := fun k => (Nat.choose m (2 * k) : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + k) (k + 1) : ℚ) * (2 : ℚ) ^ (m - 2 * k) with hf
  have h1 : ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.range ((m + 1) / 2 + 1), f k :=
    sum_ext (f := f) ((m + 1) / 2) (m + 1) (by omega)
      (fun k hk => by simp only [hf]; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
  have h2 : ∑ k ∈ Finset.range ((m + 1) / 2 + 1), f k = ∑ k ∈ Finset.range (m + 1), f k := h1.symm
  show ∑ k ∈ Finset.range ((m + 1) / 2 + 1), f k = Aq m
  rw [h2]
  unfold Aq
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : 2 * k ≤ m
  · obtain ⟨d, hd⟩ : ∃ d, m = 2 * k + d := ⟨m - 2 * k, by omega⟩
    simp only [hf, Fq]
    rw [show m - 2 * k = d by omega, hd, pow_add]
    have : (4 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [this]
    have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
    field_simp
  · have hlt : m < 2 * k := by omega
    simp only [hf]
    rw [Nat.choose_eq_zero_of_lt hlt, Fq_zero m k hlt]; simp

private theorem parent_rec : ∀ n : ℕ, 3 ≤ n →
    -((n : ℤ) + 1) * ((n : ℤ) - 2) * a n
      + (7 * (n : ℤ) ^ 2 - 13 * (n : ℤ) + 4) * a (n - 1)
      + 8 * ((n : ℤ) - 2) ^ 2 * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := rec_A m
  rw [show m + 3 - 1 = m + 1 + 1 from rfl, show m + 3 - 2 = m + 1 from rfl]
  have c2 := a_cast (m + 1)
  have c1 := a_cast m
  have c0 : (a (m + 3) : ℚ) = Aq (m + 2) := a_cast (m + 2)
  have : (((-(((m + 3 : ℕ) : ℤ) + 1) * (((m + 3 : ℕ) : ℤ) - 2)) * a (m + 3)
      + (7 * ((m + 3 : ℕ) : ℤ) ^ 2 - 13 * ((m + 3 : ℕ) : ℤ) + 4) * a (m + 1 + 1)
      + 8 * (((m + 3 : ℕ) : ℤ) - 2) ^ 2 * a (m + 1) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [c0, c2, c1]
    linear_combination h
  have e : (-(((m + 3 : ℕ) : ℤ) + 1) * (((m + 3 : ℕ) : ℤ) - 2)) * a (m + 3)
      + (7 * ((m + 3 : ℕ) : ℤ) ^ 2 - 13 * ((m + 3 : ℕ) : ℤ) + 4) * a (m + 1 + 1)
      + 8 * (((m + 3 : ℕ) : ℤ) - 2) ^ 2 * a (m + 1) = 0 := by exact_mod_cast this
  exact e

end OMA.P_oeis_a141146_c2.Parent

namespace OMA.P_oeis_a141146_c2.GapCount

open Finset

def redCount (L : ℕ) (b : Bool) : ℕ := if b then (L + 1) / 2 else L / 2

/-- stars and bars for functions `Fin g → ℕ` -/
lemma card_piAntidiag_fin (g s : ℕ) :
    #(piAntidiag (univ : Finset (Fin g)) s) = (g + s - 1).choose s := by
  classical
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin g))) s
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_nbij' (fun f => Finsupp.equivFunOnFinite.symm f) (fun f => ⇑f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_piAntidiag] at hf
    simp only [mem_coe, mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf.1
  · intro f hf
    simp only [mem_coe, mem_finsuppAntidiag] at hf
    simp only [mem_coe, mem_piAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf.1
  · intro f _
    simp
  · intro f _
    simp

abbrev PP (g : ℕ) (f : Fin g → Fin (2 * (g + 1) + 1) × Bool) : Prop :=
  (∀ i, 0 < ((f i).1 : ℕ)) ∧ (∑ i, ((f i).1 : ℕ)) = 2 * (g + 1) ∧
    (∑ i, redCount (f i).1 (f i).2) = g + 1

def oddSet {g : ℕ} (f : Fin g → Fin (2 * (g + 1) + 1) × Bool) : Finset (Fin g) :=
  univ.filter (fun i => ((f i).1 : ℕ) % 2 = 1)

def bSet {g : ℕ} (f : Fin g → Fin (2 * (g + 1) + 1) × Bool) : Finset (Fin g) :=
  univ.filter (fun i => (f i).2 = true)

def phi (g j i : ℕ) : ℕ := if i + i = j then (g + i).choose (i + 1) else 0

lemma len_aux (L : ℕ) (h : 0 < L) :
    L + (if L % 2 = 1 then 1 else 0) = 2 * ((L - 1) / 2) + 2 := by
  split_ifs <;> omega

lemma red_aux (L : ℕ) (b : Bool) (h : 0 < L) :
    redCount L b + (if L % 2 = 1 ∧ b = false then 1 else 0) = (L - 1) / 2 + 1 := by
  cases b <;> simp only [redCount] <;> split_ifs <;> simp_all <;> omega

lemma sum_add_eq {g : ℕ} (a b c : Fin g → ℕ) (h : ∀ i, a i + b i = c i) :
    ∑ i, a i + ∑ i, b i = ∑ i, c i := by
  rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => h i)

lemma sum_two_mul_add_two {g : ℕ} (m : Fin g → ℕ) :
    ∑ i, (2 * m i + 2) = 2 * ∑ i, m i + 2 * g := by
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma bound_aux (g : ℕ) (hg : 1 ≤ g) (S B : Finset (Fin g)) (m : Fin g → ℕ)
    (hm : m ∈ (piAntidiag (univ : Finset (Fin g)) (#(S \ B) + 1)).filter
      (fun _ => #(S ∩ B) = #(S \ B))) (i : Fin g) :
    2 * m i + (if i ∈ S then 1 else 2) < 2 * (g + 1) + 1 := by
  rw [mem_filter, mem_piAntidiag] at hm
  obtain ⟨⟨hsum, -⟩, hc⟩ := hm
  have hle : m i ≤ #(S \ B) + 1 := by
    rw [← hsum]; exact single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
  have hSg : #S ≤ g := by simpa using card_le_univ S
  have h4 := card_sdiff_add_card_inter S B
  split_ifs <;> omega

lemma fiber_card (g : ℕ) (hg : 1 ≤ g) (S B : Finset (Fin g)) :
    #{f ∈ (univ.filter (PP g)) | (oddSet f, bSet f) = (S, B)} =
      if #(S ∩ B) = #(S \ B) then (g + #(S \ B)).choose (#(S \ B) + 1) else 0 := by
  have key : #{f ∈ (univ.filter (PP g)) | (oddSet f, bSet f) = (S, B)} =
      #((piAntidiag (univ : Finset (Fin g)) (#(S \ B) + 1)).filter
        (fun _ => #(S ∩ B) = #(S \ B))) := by
    refine Finset.card_nbij' (fun f i => (((f i).1 : ℕ) - 1) / 2)
      (fun m i => (Fin.ofNat (2 * (g + 1) + 1) (2 * m i + if i ∈ S then 1 else 2),
        decide (i ∈ B))) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_coe, mem_filter, mem_filter] at hf
      obtain ⟨⟨-, hpos, hsum, hred⟩, hk⟩ := hf
      rw [Prod.mk.injEq] at hk
      obtain ⟨hS, hB⟩ := hk
      subst hS hB
      have h1 : ∑ i, ((f i).1 : ℕ) + ∑ i, (if ((f i).1 : ℕ) % 2 = 1 then 1 else 0) =
          ∑ i, (2 * ((((f i).1 : ℕ) - 1) / 2) + 2) :=
        sum_add_eq _ _ _ (fun i => len_aux _ (hpos i))
      have h2 : ∑ i, redCount (f i).1 (f i).2 +
          ∑ i, (if ((f i).1 : ℕ) % 2 = 1 ∧ (f i).2 = false then 1 else 0) =
          ∑ i, ((((f i).1 : ℕ) - 1) / 2 + 1) :=
        sum_add_eq _ _ _ (fun i => red_aux _ _ (hpos i))
      rw [sum_two_mul_add_two, sum_boole] at h1
      rw [sum_boole, sum_add_distrib] at h2
      have e1 : univ.filter (fun i => ((f i).1 : ℕ) % 2 = 1) = oddSet f := rfl
      have e2 : univ.filter (fun i => ((f i).1 : ℕ) % 2 = 1 ∧ (f i).2 = false) =
          oddSet f \ bSet f := by
        ext i; simp [oddSet, bSet]
      simp only [Nat.cast_id, e1, e2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h1 h2
      have h4 := card_sdiff_add_card_inter (oddSet f) (bSet f)
      rw [mem_coe, mem_filter, mem_piAntidiag]
      refine ⟨⟨?_, fun _ _ => mem_univ _⟩, ?_⟩
      · show ∑ i, ((((f i).1 : ℕ) - 1) / 2) = _
        omega
      · omega
    · intro m hm
      have hlt := bound_aux g hg S B m hm
      have hval : ∀ i, ((Fin.ofNat (2 * (g + 1) + 1) (2 * m i + if i ∈ S then 1 else 2)) : ℕ)
          = 2 * m i + if i ∈ S then 1 else 2 := fun i => by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hlt i)]
      have hm' := hm
      rw [mem_coe, mem_filter, mem_piAntidiag] at hm'
      obtain ⟨⟨hsum, -⟩, hc⟩ := hm'
      have hsum' : ∑ i, m i = #(S \ B) + 1 := hsum
      have h4 := card_sdiff_add_card_inter S B
      rw [mem_coe, mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp only
        rw [hval]
        split_ifs <;> omega
      · dsimp only
        simp only [hval]
        have hc1 : ∑ i, (if i ∈ S then 1 else 2 : ℕ) + ∑ i, (if i ∈ S then 1 else 0 : ℕ) =
            ∑ _i : Fin g, (2 : ℕ) := sum_add_eq _ _ _ (fun i => by split_ifs <;> rfl)
        rw [sum_boole] at hc1
        simp only [Nat.cast_id, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul] at hc1
        rw [sum_add_distrib, ← mul_sum]
        omega
      · dsimp only
        simp only [hval]
        have hr : ∑ i, redCount (2 * m i + if i ∈ S then 1 else 2) (decide (i ∈ B)) +
            ∑ i, (if i ∈ S ∧ i ∉ B then 1 else 0 : ℕ) = ∑ i, (m i + 1) :=
          sum_add_eq _ _ _ (fun i => by
            by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ B <;> simp [h1, h2, redCount] <;> omega)
        have e3 : univ.filter (fun i => i ∈ S ∧ i ∉ B) = S \ B := by ext i; simp
        rw [sum_boole, sum_add_distrib, e3] at hr
        simp only [Nat.cast_id, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hr
        omega
      · rw [Prod.mk.injEq]
        constructor
        · ext i
          simp only [oddSet, mem_filter, mem_univ, true_and]
          rw [hval]
          by_cases h : i ∈ S <;> simp [h]
        · ext i
          simp [bSet]
    · intro f hf
      rw [mem_coe, mem_filter, mem_filter] at hf
      obtain ⟨⟨-, hP⟩, hk⟩ := hf
      rw [Prod.mk.injEq] at hk
      obtain ⟨hS, hB⟩ := hk
      subst hS hB
      funext i
      dsimp only
      have hpos := hP.1 i
      have hlt := (f i).1.isLt
      refine Prod.ext (Fin.ext ?_) ?_
      · rw [Fin.val_ofNat]
        by_cases h : ((f i).1 : ℕ) % 2 = 1
        · have : i ∈ oddSet f := by simp [oddSet, h]
          rw [if_pos this, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : i ∉ oddSet f := by simp [oddSet, h]
          rw [if_neg this, Nat.mod_eq_of_lt (by omega)]
          omega
      · simp [bSet]
    · intro m hm
      have hlt := bound_aux g hg S B m hm
      funext i
      dsimp only
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (hlt i)]
      split_ifs <;> omega
  rw [key]
  split_ifs with h
  · rw [filter_true_of_mem (fun _ _ => h), card_piAntidiag_fin]
    congr 1
  · rw [filter_false_of_mem (fun _ _ => h)]
    simp

lemma count_B (g : ℕ) (S X : Finset (Fin g)) (hX : X ⊆ S) :
    #{B ∈ (univ : Finset (Finset (Fin g))) | S ∩ B = X} = 2 ^ (g - #S) := by
  have : #(Sᶜ.powerset) = 2 ^ (g - #S) := by rw [card_powerset, card_compl, Fintype.card_fin]
  rw [← this]
  refine card_nbij' (fun B => B \ S) (fun Y => X ∪ Y) ?_ ?_ ?_ ?_
  · intro B _
    rw [mem_coe, mem_powerset]
    intro a
    simp
  · intro Y hY
    rw [mem_coe, mem_powerset] at hY
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext a
    have h1 := @hX a
    have h2 := @hY a
    simp at h1 h2 ⊢
    tauto
  · intro B hB
    rw [mem_coe, mem_filter] at hB
    have h := Finset.ext_iff.mp hB.2
    show X ∪ (B \ S) = B
    ext a
    have ha := h a
    simp at ha ⊢
    tauto
  · intro Y hY
    rw [mem_coe, mem_powerset] at hY
    show (X ∪ Y) \ S = Y
    ext a
    have h1 := @hX a
    have h2 := @hY a
    simp at h1 h2 ⊢
    tauto

lemma sum_B (g : ℕ) (S : Finset (Fin g)) (ψ : ℕ → ℕ) :
    ∑ B : Finset (Fin g), ψ #(S ∩ B) = 2 ^ (g - #S) * ∑ X ∈ S.powerset, ψ #X := by
  rw [← sum_fiberwise_of_maps_to (g := fun B => S ∩ B) (t := S.powerset)
    (fun B _ => mem_powerset.mpr inter_subset_left)]
  rw [mul_sum]
  refine sum_congr rfl (fun X hX => ?_)
  rw [sum_congr rfl (fun B hB => by rw [(mem_filter.mp hB).2])]
  rw [sum_const, count_B g S X (mem_powerset.mp hX), smul_eq_mul]

lemma sum_range_two_mul (H : ℕ → ℕ) (M : ℕ) :
    ∑ j ∈ range (2 * M), H j = ∑ k ∈ range M, (H (2 * k) + H (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma sum_even (H : ℕ → ℕ) (g M : ℕ) (hodd : ∀ k, H (2 * k + 1) = 0)
    (hbig : ∀ j, g < j → H j = 0) (hM : g + 1 ≤ 2 * M) :
    ∑ j ∈ range (g + 1), H j = ∑ k ∈ range M, H (2 * k) := by
  rw [sum_subset (range_subset_range.mpr hM) (fun j _ hj => hbig j (by simp at hj; omega)),
    sum_range_two_mul]
  simp [hodd]

theorem core (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card {f : Fin g → Fin (2 * (g + 1) + 1) × Bool // PP g f}
      = ∑ k ∈ range ((g + 1) / 2 + 1), g.choose (2 * k) * (2 * k).choose k *
          (g + k).choose (k + 1) * 2 ^ (g - 2 * k) := by
  rw [Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun f => (oddSet f, bSet f)) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  rw [Fintype.sum_prod_type]
  have step : ∀ S : Finset (Fin g),
      ∑ B : Finset (Fin g), #{f ∈ (univ.filter (PP g)) | (oddSet f, bSet f) = (S, B)} =
        2 ^ (g - #S) * ∑ i ∈ range (#S + 1), (#S).choose i * phi g #S i := by
    intro S
    rw [sum_congr rfl (fun B _ => fiber_card g hg S B)]
    have : ∀ B : Finset (Fin g),
        (if #(S ∩ B) = #(S \ B) then (g + #(S \ B)).choose (#(S \ B) + 1) else 0) =
          phi g #S #(S ∩ B) := by
      intro B
      have h4 := card_sdiff_add_card_inter S B
      by_cases h : #(S ∩ B) = #(S \ B)
      · rw [if_pos h, phi, if_pos (by omega), h]
      · rw [if_neg h, phi, if_neg (by omega)]
    rw [sum_congr rfl (fun B _ => this B), sum_B, sum_powerset_apply_card]
    simp only [smul_eq_mul]
  rw [sum_congr rfl (fun S _ => step S)]
  have hp := sum_powerset_apply_card
    (fun j => 2 ^ (g - j) * ∑ i ∈ range (j + 1), j.choose i * phi g j i)
    (x := (univ : Finset (Fin g)))
  rw [powerset_univ] at hp
  rw [hp]
  simp only [card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_even _ g ((g + 1) / 2 + 1) ?_ ?_ (by omega)]
  · refine sum_congr rfl (fun k _ => ?_)
    rw [sum_eq_single k]
    · rw [phi, if_pos (by omega)]
      ring
    · intro b _ hb
      rw [phi, if_neg (by omega), mul_zero]
    · intro hk
      exfalso
      simp at hk
      omega
  · intro k
    rw [sum_eq_zero (fun i _ => by rw [phi, if_neg (by omega), mul_zero]), mul_zero, mul_zero]
  · intro j hj
    rw [Nat.choose_eq_zero_of_lt hj, zero_mul]

theorem card_gapData (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card {f : Fin (n - 1) → Fin (2 * n + 1) × Bool //
        (∀ i, 0 < ((f i).1 : ℕ)) ∧ (∑ i, ((f i).1 : ℕ)) = 2 * n ∧ (∑ i, redCount (f i).1 (f i).2) = n}
      = ∑ k ∈ Finset.range (n / 2 + 1), (n - 1).choose (2 * k) * (2 * k).choose k *
          (n - 1 + k).choose (k + 1) * 2 ^ (n - 1 - 2 * k) := by
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 1 := ⟨n - 1, by omega⟩
  exact core g (by omega)

end OMA.P_oeis_a141146_c2.GapCount

namespace OMA.P_oeis_a141146_c2
open OMA.S_oeis_a141146_c2 OMA.P_oeis_a141146_c2.GapCount

def col (b : Bool) : Fin 3 := if b then 1 else 2

def alt : ℕ → Bool → List (Fin 3)
  | 0, _ => []
  | L + 1, b => col b :: alt L (!b)

def build : List (ℕ × Bool) → List (Fin 3)
  | [] => [0]
  | p :: gs => 0 :: (alt p.1 p.2 ++ build gs)

theorem alt_length (L : ℕ) (b : Bool) : (alt L b).length = L := by
  induction L generalizing b with
  | zero => rfl
  | succ L ih => simp [alt, ih]

theorem zero_notMem_alt (L : ℕ) (b : Bool) : (0 : Fin 3) ∉ alt L b := by
  induction L generalizing b with
  | zero => simp [alt]
  | succ L ih =>
    simp only [alt, List.mem_cons, not_or]
    exact ⟨by cases b <;> decide, ih _⟩

theorem alt_count1 (L : ℕ) (b : Bool) : (alt L b).count 1 = redCount L b := by
  induction L generalizing b with
  | zero => cases b <;> simp [alt, redCount]
  | succ L ih =>
    cases b
    · simp [alt, col, ih, redCount, List.count_cons]
    · simp [alt, col, ih, redCount, List.count_cons]
      omega

theorem build_length (gs : List (ℕ × Bool)) :
    (build gs).length = gs.length + 1 + (gs.map Prod.fst).sum := by
  induction gs with
  | nil => simp [build]
  | cons p gs ih => simp [build, alt_length, ih]; ring

theorem build_count0 (gs : List (ℕ × Bool)) : (build gs).count 0 = gs.length + 1 := by
  induction gs with
  | nil => simp [build]
  | cons p gs ih =>
    simp [build, List.count_append, ih, List.count_eq_zero_of_not_mem (zero_notMem_alt _ _)]

theorem build_count1 (gs : List (ℕ × Bool)) :
    (build gs).count 1 = (gs.map fun p => redCount p.1 p.2).sum := by
  induction gs with
  | nil => simp [build]
  | cons p gs ih =>
    simp [build, List.count_append, ih, alt_count1, List.count_cons]

theorem count_total (l : List (Fin 3)) : l.length = l.count 0 + l.count 1 + l.count 2 := by
  induction l with
  | nil => simp
  | cons x l ih => fin_cases x <;> simp [List.count_cons, ih] <;> omega

theorem build_eq_cons (gs : List (ℕ × Bool)) : ∃ t, build gs = 0 :: t := by
  cases gs <;> simp [build]

theorem build_getLast (gs : List (ℕ × Bool)) : (build gs).getLast? = some 0 := by
  induction gs with
  | nil => simp [build]
  | cons p gs ih =>
    simp only [build]
    rw [← List.cons_append, List.getLast?_append, ih]
    rfl

theorem chain_alt_append (L : ℕ) (b : Bool) (t : List (Fin 3)) (h : (0 :: t).IsChain (· ≠ ·)) :
    (alt L b ++ 0 :: t).IsChain (· ≠ ·) := by
  induction L generalizing b with
  | zero => simpa [alt] using h
  | succ L ih =>
    simp only [alt, List.cons_append]
    rw [List.isChain_cons]
    refine ⟨?_, ih _⟩
    intro y hy
    cases L with
    | zero => simp [alt] at hy; subst hy; cases b <;> decide
    | succ L => simp [alt] at hy; subst hy; cases b <;> decide

theorem build_chain (gs : List (ℕ × Bool)) (hpos : ∀ p ∈ gs, 0 < p.1) :
    (build gs).IsChain (· ≠ ·) := by
  induction gs with
  | nil => simp [build]
  | cons p gs ih =>
    obtain ⟨t, ht⟩ := build_eq_cons gs
    have hc : (build gs).IsChain (· ≠ ·) := ih (fun q hq => hpos q (by simp [hq]))
    have hp : 0 < p.1 := hpos p (by simp)
    simp only [build]
    rw [List.isChain_cons]
    refine ⟨?_, ?_⟩
    · obtain ⟨L, hL⟩ : ∃ L, p.1 = L + 1 := ⟨p.1 - 1, by omega⟩
      intro y hy
      rw [hL] at hy
      simp [alt] at hy
      subst hy
      cases p.2 <;> decide
    · rw [ht] at hc ⊢
      exact chain_alt_append _ _ _ hc

theorem alt_append_inj (L L' : ℕ) (b b' : Bool) (t t' : List (Fin 3))
    (h : alt L b ++ 0 :: t = alt L' b' ++ 0 :: t') : L = L' ∧ t = t' ∧ (L = 0 ∨ b = b') := by
  induction L generalizing L' b b' with
  | zero =>
    cases L' with
    | zero => simp [alt] at h; exact ⟨rfl, h, Or.inl rfl⟩
    | succ L' => cases b' <;> simp [alt, col] at h
  | succ L ih =>
    cases L' with
    | zero => cases b <;> simp [alt, col] at h
    | succ L' =>
      simp only [alt, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨e1, e2, -⟩ := ih L' _ _ h2
      refine ⟨by omega, e2, Or.inr ?_⟩
      cases b <;> cases b' <;> simp_all [col]

theorem build_inj : ∀ (gs hs : List (ℕ × Bool)), (∀ p ∈ gs, 0 < p.1) → (∀ p ∈ hs, 0 < p.1) →
    build gs = build hs → gs = hs
  | [], [], _, _, _ => rfl
  | [], q :: hs, _, _, h => by
    obtain ⟨t', ht'⟩ := build_eq_cons hs
    simp [build, ht'] at h
  | p :: gs, [], _, _, h => by
    obtain ⟨t, ht⟩ := build_eq_cons gs
    simp [build, ht] at h
  | p :: gs, q :: hs, hg, hh, h => by
    obtain ⟨t, ht⟩ := build_eq_cons gs
    obtain ⟨t', ht'⟩ := build_eq_cons hs
    simp only [build, List.cons.injEq, true_and] at h
    rw [ht, ht'] at h
    obtain ⟨e1, e2, e3⟩ := alt_append_inj _ _ _ _ _ _ h
    have hp := hg p (by simp)
    have e4 : p.2 = q.2 := e3.resolve_left (by omega)
    have := build_inj gs hs (fun r hr => hg r (by simp [hr])) (fun r hr => hh r (by simp [hr]))
      (by rw [ht, ht', e2])
    rw [Prod.ext e1 e4, this]

theorem split0 : ∀ t : List (Fin 3), (∀ x ∈ t, x ≠ 0) ∨ ∃ u v, (∀ x ∈ u, x ≠ 0) ∧ t = u ++ 0 :: v
  | [] => Or.inl (by simp)
  | x :: t => by
    by_cases hx : x = 0
    · exact Or.inr ⟨[], t, by simp, by simp [hx]⟩
    · rcases split0 t with h | ⟨u, v, hu, huv⟩
      · exact Or.inl (by simp [hx]; exact h)
      · exact Or.inr ⟨x :: u, v, by simp [hx]; exact hu, by simp [huv]⟩

theorem eq_alt : ∀ (u : List (Fin 3)) (x : Fin 3), x ≠ 0 → (∀ y ∈ u, y ≠ 0) →
    (x :: u).IsChain (· ≠ ·) → x :: u = alt (u.length + 1) (decide (x = 1))
  | [], x, hx, _, _ => by fin_cases x <;> simp_all [alt, col]
  | y :: u, x, hx, hu, hc => by
    rw [List.isChain_cons_cons] at hc
    have hy : y ≠ 0 := hu y (by simp)
    have ih := eq_alt u y hy (fun z hz => hu z (by simp [hz])) hc.2
    simp only [List.length_cons]
    rw [ih]
    have key : col (decide (x = 1)) = x ∧ decide (y = 1) = !decide (x = 1) := by
      have hxy := hc.1
      fin_cases x <;> fin_cases y <;> simp_all [col]
    rw [show alt (u.length + 1 + 1) (decide (x = 1)) =
      col (decide (x = 1)) :: alt (u.length + 1) (!decide (x = 1)) from rfl, key.1, ← key.2]

theorem build_surj (t : List (Fin 3)) (hc : (0 :: t).IsChain (· ≠ ·))
    (hl : (0 :: t).getLast? = some 0) :
    ∃ gs : List (ℕ × Bool), (∀ p ∈ gs, 0 < p.1) ∧ build gs = 0 :: t := by
  induction hm : t.length using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  rcases split0 t with h | ⟨u, v, hu, rfl⟩
  · rcases t with _ | ⟨x, t⟩
    · exact ⟨[], by simp, rfl⟩
    · exfalso
      rw [List.getLast?_cons_cons] at hl
      exact h 0 (List.mem_of_getLast? hl) rfl
  · rcases u with _ | ⟨x, u⟩
    · simp at hc
    · have hx : x ≠ 0 := hu x (by simp)
      rw [List.isChain_cons] at hc
      have hc2 := hc.2
      have hcu : (x :: u).IsChain (· ≠ ·) := hc2.left_of_append
      have hcv : (0 :: v).IsChain (· ≠ ·) := hc2.right_of_append
      have hlv : (0 :: v).getLast? = some 0 := by
        rw [← hl, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
      obtain ⟨gs, hgs, hb⟩ := ih v.length (by simp at hm; omega) v hcv hlv rfl
      have ha := eq_alt u x hx (fun z hz => hu z (by simp [hz])) hcu
      refine ⟨(u.length + 1, decide (x = 1)) :: gs, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact hgs p hp
      · simp only [build]
        rw [← ha, hb]


theorem card_filter_eq_count : ∀ (m : ℕ) (w : Fin m → Fin 3) (c : Fin 3),
    (Finset.univ.filter fun i => w i = c).card = (List.ofFn w).count c
  | 0, w, c => by simp
  | m + 1, w, c => by
    rw [List.ofFn_succ, List.count_cons, ← card_filter_eq_count m (fun i => w i.succ) c,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : w 0 = c <;> simp [h, add_comm]

theorem ofFn_getD {α : Type*} (l : List α) (d : α) (m : ℕ) (h : l.length = m) :
    List.ofFn (fun i : Fin m => l.getD i d) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem _ _ h2]

theorem le_sum_of_mem' : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: l, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := le_sum_of_mem' l x h
      simp; omega

/-- the arrangement conditions on a word, as in `arrangements` -/
def ArrP (n : ℕ) (w : Fin (3 * n) → Fin 3) : Prop :=
    (∀ c : Fin 3, (Finset.univ.filter fun i => w i = c).card = n) ∧
    (∀ i : Fin (3 * n), ((i : ℕ) = 0 ∨ (i : ℕ) = 3 * n - 1) → w i = 0) ∧
    (∀ i : Fin (3 * n), ∀ hi : (i : ℕ) + 1 < 3 * n, w i ≠ w ⟨(i : ℕ) + 1, hi⟩)

theorem arrP_iff (n : ℕ) (hn : 1 ≤ n) (w : Fin (3 * n) → Fin 3) :
    ArrP n w ↔ ((List.ofFn w).count 0 = n ∧ (List.ofFn w).count 1 = n ∧ (List.ofFn w).count 2 = n) ∧
      (List.ofFn w).head? = some 0 ∧ (List.ofFn w).getLast? = some 0 ∧
      (List.ofFn w).IsChain (· ≠ ·) := by
  have h0 : 0 < 3 * n := by omega
  have hhead : (List.ofFn w).head? = some (w ⟨0, h0⟩) := by
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]; simp [h0]
  have hlast : (List.ofFn w).getLast? = some (w ⟨3 * n - 1, by omega⟩) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_ofFn]; simp; omega
  rw [hhead, hlast, List.isChain_ofFn]
  simp only [ArrP, ← card_filter_eq_count, Option.some.injEq]
  constructor
  · rintro ⟨hc, he, hch⟩
    refine ⟨⟨hc 0, hc 1, hc 2⟩, he _ (Or.inl rfl), he _ (Or.inr rfl), ?_⟩
    intro i hi
    exact hch ⟨i, by omega⟩ hi
  · rintro ⟨⟨c0, c1, c2⟩, e0, e1, hch⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c; fin_cases c
      · exact c0
      · exact c1
      · exact c2
    · rintro ⟨i, hi⟩ (h | h)
      · simp only at h; subst h; exact e0
      · simp only at h; subst h; exact e1
    · rintro ⟨i, hi⟩ hi2
      exact hch i hi2

/-- gap data predicate -/
def GapP (n : ℕ) (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) : Prop :=
  (∀ i, 0 < ((f i).1 : ℕ)) ∧ (∑ i, ((f i).1 : ℕ)) = 2 * n ∧ (∑ i, redCount (f i).1 (f i).2) = n

def gl {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) : List (ℕ × Bool) :=
  List.ofFn fun j => (((f j).1 : ℕ), (f j).2)

theorem gl_length {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) : (gl f).length = n - 1 := by
  simp [gl]

theorem gl_fst {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) :
    ((gl f).map Prod.fst).sum = ∑ i, ((f i).1 : ℕ) := by
  simp [gl, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem gl_red {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) :
    ((gl f).map fun p => redCount p.1 p.2).sum = ∑ i, redCount (f i).1 (f i).2 := by
  simp [gl, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem gl_pos {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) (h : ∀ i, 0 < ((f i).1 : ℕ)) :
    ∀ p ∈ gl f, 0 < p.1 := by
  intro p hp
  rw [gl, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  exact h i

def word {n : ℕ} (f : Fin (n - 1) → Fin (2 * n + 1) × Bool) : Fin (3 * n) → Fin 3 :=
  fun i => (build (gl f)).getD i 0

theorem build_gl_length {n : ℕ} (hn : 1 ≤ n) (f : Fin (n - 1) → Fin (2 * n + 1) × Bool)
    (hf : GapP n f) : (build (gl f)).length = 3 * n := by
  rw [build_length, gl_length, gl_fst, hf.2.1]; omega

theorem ofFn_word {n : ℕ} (hn : 1 ≤ n) (f : Fin (n - 1) → Fin (2 * n + 1) × Bool)
    (hf : GapP n f) : List.ofFn (word f) = build (gl f) :=
  ofFn_getD _ _ _ (build_gl_length hn f hf)

theorem word_arr {n : ℕ} (hn : 1 ≤ n) (f : Fin (n - 1) → Fin (2 * n + 1) × Bool)
    (hf : GapP n f) : ArrP n (word f) := by
  rw [arrP_iff n hn, ofFn_word hn f hf]
  have c0 := build_count0 (gl f)
  have c1 := build_count1 (gl f)
  have ct := count_total (build (gl f))
  rw [gl_length] at c0
  rw [gl_red, hf.2.2] at c1
  rw [build_gl_length hn f hf] at ct
  obtain ⟨t, ht⟩ := build_eq_cons (gl f)
  refine ⟨⟨by omega, c1, by omega⟩, by rw [ht]; rfl, build_getLast _, build_chain _ (gl_pos f hf.1)⟩

theorem card_arr_eq (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {f : Fin (n - 1) → Fin (2 * n + 1) × Bool //
        (∀ i, 0 < ((f i).1 : ℕ)) ∧ (∑ i, ((f i).1 : ℕ)) = 2 * n ∧ (∑ i, redCount (f i).1 (f i).2) = n}
      = arrangements n := by
  unfold arrangements
  refine Fintype.card_of_bijective (f := fun f => ⟨word f.1, word_arr hn f.1 f.2⟩) ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have h' : word f = word g := congrArg Subtype.val h
    have h2 : build (gl f) = build (gl g) := by
      rw [← ofFn_word hn f hf, ← ofFn_word hn g hg, h']
    have h3 := build_inj _ _ (gl_pos f hf.1) (gl_pos g hg.1) h2
    apply Subtype.ext
    funext j
    have h4 := congrArg (fun l => l.getD j (0, false)) h3
    simp only [gl, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h4
    simp at h4
    exact Prod.ext (Fin.ext h4.1) h4.2
  · rintro ⟨w, hw⟩
    have hw' := (arrP_iff n hn w).1 hw
    obtain ⟨⟨c0, c1, c2⟩, hh, hl, hc⟩ := hw'
    obtain ⟨t, ht⟩ : ∃ t, List.ofFn w = 0 :: t := by
      rcases hlw : List.ofFn w with _ | ⟨x, t⟩
      · rw [hlw] at hh; simp at hh
      · rw [hlw] at hh; simp at hh; exact ⟨t, by rw [hh]⟩
    rw [ht] at hc hl
    obtain ⟨gs, hpos, hb⟩ := build_surj t hc hl
    rw [← ht] at hb
    have e0 := build_count0 gs
    have e1 := build_count1 gs
    have el := build_length gs
    rw [hb, c0] at e0
    rw [hb, c1] at e1
    rw [hb, List.length_ofFn] at el
    have hlen : gs.length = n - 1 := by omega
    have hsum : (gs.map Prod.fst).sum = 2 * n := by omega
    have hbnd : ∀ j : Fin (n - 1), (gs.getD j (0, false)).1 < 2 * n + 1 := by
      intro j
      have hj : (j : ℕ) < gs.length := by omega
      rw [List.getD_eq_getElem _ _ hj]
      have := le_sum_of_mem' (gs.map Prod.fst) _ (List.mem_map_of_mem (List.getElem_mem (by omega)))
      omega
    let f : Fin (n - 1) → Fin (2 * n + 1) × Bool :=
      fun j => (⟨(gs.getD j (0, false)).1, hbnd j⟩, (gs.getD j (0, false)).2)
    have hgl : gl f = gs := by
      simp only [gl, f]
      exact ofFn_getD gs (0, false) (n - 1) hlen
    have hf : GapP n f := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        show 0 < (gs.getD j (0, false)).1
        have hj : (j : ℕ) < gs.length := by omega
        rw [List.getD_eq_getElem _ _ hj]
        exact hpos _ (List.getElem_mem _)
      · rw [← gl_fst, hgl, hsum]
      · rw [← gl_red, hgl, e1]
    refine ⟨⟨f, hf⟩, ?_⟩
    apply Subtype.ext
    show word f = w
    have := ofFn_word hn f hf
    rw [hgl, hb] at this
    exact List.ofFn_injective this

theorem arr_one : arrangements 1 = 0 := by
  rw [← card_arr_eq 1 le_rfl]
  apply Fintype.card_eq_zero_iff.2
  constructor
  rintro ⟨f, -, h, -⟩
  simp at h

theorem count_eq_a (n : ℕ) (hn : 1 ≤ n) : (arrangements n : ℤ) = a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [arr_one]; decide
  · rw [← card_arr_eq n hn, card_gapData n h, a]
    push_cast
    rfl

end OMA.P_oeis_a141146_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a141146_c2.main :=
  ⟨OMA.P_oeis_a141146_c2.Parent.parent_rec, OMA.P_oeis_a141146_c2.count_eq_a⟩
