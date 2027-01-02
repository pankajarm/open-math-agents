import OMAStatements.S_oeis_a284388_c2
import Mathlib

/-!
Route.
* Conjecture 4: the proof of the earlier edition oeis-a284388 (@ceejcake, pull request 58235),
  reproduced in the namespace `Dist`; it gives a(j+3) = e(j), where e is the limit of D(0) = 1,
  D(k+1) = 1 sub(D(k)).
* Conjectures 2 and 3. Let d(j) = 1 if tm(j) /= tm(j+1), else 0 (the period-doubling word). From
  tm(2j) = tm(j) and tm(2j+1) = 1 - tm(j): d(2j) = 1 and d(2j+1) = 1 - d(j). With psi(1) = 1,
  psi(0) = 00 and PD(c) = 1 (1-c), one has 1 sub(psi(w)) = psi(PD(w)) 1 for every word w (Allouche's
  conjugacy, Theorem 16), and the first 2M letters of d are PD of the first M; so every D(k) is psi of
  a prefix of d, and a(p(j) + 3) = d(j), a(p(j) + 4) = 0 when d(j) = 0, where p(j) = 2j - #{i < j :
  d(i) = 1} is where the block psi(d(j)) starts. The runs of tm end exactly where d = 1, and the
  number of such ends below 2j is p(j); this gives conjecture 2. The runs of 1s of a start at the
  blocks j = 0 and j = 2u+2 with d(u) = 1, and the count of such starts gives the codes (the helper
  `item3c`, Allouche's corrected form, which is not claimed here); the literal readings fail at the
  runs starting at 3 and 6.
* Conjecture 1 is not in `main`. The namespace `Freq` keeps @xor2k's oeis-a284391 proof (pull
  requests 52679/52684) as a credited helper, `conj1_not_claimed`, which is not claimed here and is
  not used by `OMA.solution`.
-/
namespace OMA.P_oeis_a284388_c2

open OMA.S_oeis_a284388_c2 in
/-- A284391 (offset 1): the n-th letter of the 1-limiting word, read off the odd iterate 2n+1
(as in the statement of oeis-a284391). -/
def oneLim (n : ℕ) : ℕ := (iter (2 * n + 1)).getD (n - 1) 0

/-- The number of 0's among the first n letters w(1), ..., w(n) of a word w. -/
def zeros (w : ℕ → ℕ) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun m => w m = 0)).card

namespace Freq


open OMA.S_oeis_a284388_c2 Filter Topology

/-- The square of the morphism on words. -/
def s2 (l : List ℕ) : List ℕ := (l.flatMap sub).flatMap sub

/-- Number of 0's minus number of other letters. -/
def D (l : List ℕ) : ℤ := (l.map (fun x => if x = 0 then (1 : ℤ) else -1)).sum

theorem D_append (l1 l2 : List ℕ) : D (l1 ++ l2) = D l1 + D l2 := by
  simp [D]

theorem D_abs_le (l : List ℕ) : |D l| ≤ l.length := by
  induction l with
  | nil => simp [D]
  | cons c l ih =>
    have h : D (c :: l) = D [c] + D l := D_append [c] l
    rw [h, List.length_cons]
    have hc : |D [c]| ≤ 1 := by
      by_cases hc : c = 0 <;> simp [D, hc]
    have := abs_add_le (D [c]) (D l)
    push_cast
    linarith

theorem s2_cons (c : ℕ) (l : List ℕ) : s2 (c :: l) = s2 [c] ++ s2 l := by
  simp [s2, List.flatMap_append]

theorem s2_single (c : ℕ) :
    (c = 0 ∧ s2 [c] = [0, 0, 1]) ∨ (c ≠ 0 ∧ s2 [c] = [1, 1, 0, 0, 1]) := by
  rcases Nat.eq_zero_or_pos c with h | h
  · left; subst h; exact ⟨rfl, rfl⟩
  · right
    refine ⟨by omega, ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rfl

theorem s2_single_D (c : ℕ) : D (s2 [c]) = D [c] ∧ 3 ≤ (s2 [c]).length ∧
    (s2 [c]).length ≤ 5 := by
  rcases s2_single c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> simp [D, h1]

theorem step (l : List ℕ) (n : ℕ) :
    ∃ m, 3 * m ≤ n ∧ |D ((s2 l).take n) - D (l.take m)| ≤ 5 := by
  induction l generalizing n with
  | nil => exact ⟨0, by omega, by simp [s2, D]⟩
  | cons c l ih =>
    obtain ⟨hD, h3, h5⟩ := s2_single_D c
    rw [s2_cons, List.take_append]
    by_cases hn : n ≤ (s2 [c]).length
    · refine ⟨0, by omega, ?_⟩
      have h0 : n - (s2 [c]).length = 0 := by omega
      rw [h0]
      have hD0 : D [] = 0 := rfl
      simp only [List.take_zero, List.append_nil, hD0, sub_zero]
      have h1 := D_abs_le ((s2 [c]).take n)
      have h2 : (((s2 [c]).take n).length : ℤ) ≤ 5 := by
        rw [List.length_take]; exact_mod_cast (show min n (s2 [c]).length ≤ 5 by omega)
      linarith
    · obtain ⟨m, hm, hb⟩ := ih (n - (s2 [c]).length)
      refine ⟨m + 1, by omega, ?_⟩
      rw [List.take_of_length_le (by omega), D_append, List.take_succ_cons]
      rw [show c :: l.take m = [c] ++ l.take m from rfl, D_append, hD]
      have : D [c] + D (List.take (n - (s2 [c]).length) (s2 l)) - (D [c] + D (List.take m l)) =
          D (List.take (n - (s2 [c]).length) (s2 l)) - D (List.take m l) := by ring
      rw [this]
      exact hb

theorem s2_append (l1 l2 : List ℕ) : s2 (l1 ++ l2) = s2 l1 ++ s2 l2 := by
  simp [s2, List.flatMap_append]

theorem s2_len (l : List ℕ) : 3 * l.length ≤ (s2 l).length := by
  induction l with
  | nil => simp [s2]
  | cons c l ih =>
    rw [s2_cons, List.length_append, List.length_cons]
    have := (s2_single_D c).2.1
    omega

theorem iter_two (k : ℕ) : iter (k + 2) = s2 (iter k) := rfl

/-- The bound on every prefix of every iterate. -/
theorem bound (e k n : ℕ) (he : e ≤ 1) :
    |D ((iter (2 * k + e)).take n)| ≤ 5 * (Nat.log 3 n : ℤ) + 6 := by
  induction k generalizing n with
  | zero =>
    have h1 := D_abs_le ((iter (2 * 0 + e)).take n)
    have h2 : (iter (2 * 0 + e)).length ≤ 1 := by
      interval_cases e
      · simp [iter]
      · simp [iter, sub]
    have h3 : (((iter (2 * 0 + e)).take n).length : ℤ) ≤ 1 := by
      rw [List.length_take]; exact_mod_cast (show min n _ ≤ 1 by omega)
    have : (0 : ℤ) ≤ Nat.log 3 n := by positivity
    linarith
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two]
    obtain ⟨m, hm, hb⟩ := step (iter (2 * k + e)) n
    have hi := ih m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hD0 : D ((iter (2 * k + e)).take 0) = 0 := rfl
      rw [hD0, sub_zero] at hb
      have : (0 : ℤ) ≤ Nat.log 3 n := by positivity
      linarith
    · have hlog : Nat.log 3 m + 1 ≤ Nat.log 3 n := by
        have h1 : Nat.log 3 (3 * m) = Nat.log 3 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
        rw [← h1]
        exact Nat.log_mono_right hm
      have hlog' : (Nat.log 3 m : ℤ) + 1 ≤ Nat.log 3 n := by exact_mod_cast hlog
      have := abs_sub_abs_le_abs_sub (D (List.take n (s2 (iter (2 * k + e)))))
        (D (List.take m (iter (2 * k + e))))
      linarith

theorem s2_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) : s2 l1 <+: s2 l2 := by
  obtain ⟨t, rfl⟩ := h
  rw [s2_append]
  exact List.prefix_append _ _

theorem iter_prefix_base (e : ℕ) (he : e ≤ 1) : iter e <+: iter (e + 2) := by
  interval_cases e
  · exact ⟨[0, 1], rfl⟩
  · exact ⟨[1, 0, 0, 1], rfl⟩

theorem iter_prefix (e k d : ℕ) (he : e ≤ 1) : iter (2 * k + e) <+: iter (2 * (k + d) + e) := by
  induction k generalizing d with
  | zero =>
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih =>
      refine ih.trans ?_
      rw [show 2 * (0 + (d + 1)) + e = 2 * (0 + d) + e + 2 by ring, iter_two]
      rw [show 2 * (0 + d) + e = 2 * 0 + e + 2 * d by ring]
      clear ih
      induction d with
      | zero => simpa [iter_two] using iter_prefix_base e he
      | succ d ih2 =>
        rw [show 2 * 0 + e + 2 * (d + 1) = 2 * 0 + e + 2 * d + 2 by ring, iter_two]
        exact s2_prefix ih2
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two,
      show 2 * (k + 1 + d) + e = 2 * (k + d) + e + 2 by ring, iter_two]
    exact s2_prefix (ih d)

theorem iter_len (e k : ℕ) : k + 1 ≤ (iter (2 * k + e)).length := by
  induction k with
  | zero =>
    rcases e with _ | e
    · simp [iter]
    · have : ∀ j, 1 ≤ (iter j).length := by
        intro j
        induction j with
        | zero => simp [iter]
        | succ j ihj =>
          obtain ⟨c, t, ht⟩ : ∃ c t, iter j = c :: t := by
            rcases h : iter j with _ | ⟨c, t⟩
            · rw [h] at ihj; simp at ihj
            · exact ⟨c, t, rfl⟩
          show 1 ≤ ((iter j).flatMap sub).length
          rw [ht, List.flatMap_cons, List.length_append]
          rcases c with _ | c <;> simp [sub] <;> omega
      exact this _
  | succ k ih =>
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by ring, iter_two]
    have := s2_len (iter (2 * k + e))
    omega

theorem stable (e m n : ℕ) (he : e ≤ 1) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    (iter (2 * n + e)).getD (m - 1) 0 = (iter (2 * m + e)).getD (m - 1) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  obtain ⟨t, ht⟩ := iter_prefix e m d he
  rw [← ht]
  exact List.getD_append _ _ _ _ (by have := iter_len e m; omega)

theorem zeros_succ (w : ℕ → ℕ) (n : ℕ) :
    zeros w (n + 1) = zeros w n + if w (n + 1) = 0 then 1 else 0 := by
  unfold zeros
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (by omega)]

theorem cnt (w : ℕ → ℕ) (L : List ℕ) (n : ℕ) (hlen : n ≤ L.length)
    (hw : ∀ m, 1 ≤ m → m ≤ n → w m = L.getD (m - 1) 0) :
    2 * (zeros w n : ℤ) - n = D (L.take n) := by
  induction n with
  | zero => simp [zeros, D]
  | succ n ih =>
    rw [zeros_succ, List.take_add_one, D_append, ← ih (by omega) (fun m h1 h2 => hw m h1 (by omega))]
    have hx : L[n]? = some (L.getD n 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    rw [hx, hw (n + 1) (by omega) le_rfl]
    simp only [Nat.add_sub_cancel, Option.toList_some]
    generalize L.getD n 0 = x
    by_cases h : x = 0 <;> simp [h, D] <;> ring

theorem key (e : ℕ) (he : e ≤ 1) (w : ℕ → ℕ)
    (hw : ∀ m, w m = (iter (2 * m + e)).getD (m - 1) 0) (n : ℕ) :
    |2 * (zeros w n : ℤ) - n| ≤ 5 * (Nat.log 3 n : ℤ) + 6 := by
  rw [cnt w (iter (2 * n + e)) n (by have := iter_len e n; omega)
    (fun m h1 h2 => by rw [hw, stable e m n he h1 h2])]
  exact bound e n n he

theorem freq (f : ℕ → ℕ) (hf : ∀ n, |2 * (f n : ℤ) - n| ≤ 5 * (Nat.log 3 n : ℤ) + 6) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hg : Tendsto (fun n : ℕ => (5 * Real.logb 3 n + 6) / (2 * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.logb 3 x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_logb_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1' := h1.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h3 := ((h1'.const_mul (5 / 2)).add (h2.const_mul 3))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp, pow_one, one_mul]
    field_simp
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : |2 * (f n : ℝ) - n| ≤ 5 * (Nat.log 3 n : ℝ) + 6 := by exact_mod_cast hf n
  have hl : (Nat.log 3 n : ℝ) ≤ Real.logb 3 n := by exact_mod_cast Real.natLog_le_logb n 3
  rw [Real.norm_eq_abs, show (f n : ℝ) / n - 1 / 2 = (2 * f n - n) / (2 * n) by field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)


end Freq

open OMA.S_oeis_a284388_c2 Filter Topology in
/-- Conjecture 1 (the limiting frequency of 0's in both limiting words is 1/2). Not claimed here:
this is @xor2k's result, the `main` of the registered problem oeis-a284391 (pull requests
52679/52684), reproduced in `Freq` with credit. It is not part of `main` and not used below. -/
theorem conj1_not_claimed :
    Tendsto (fun n : ℕ => (zeros a n : ℝ) / n) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => (zeros oneLim n : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  ⟨Freq.freq _ (Freq.key 0 (by omega) _ (fun _ => rfl)),
    Freq.freq _ (Freq.key 1 le_rfl _ (fun _ => rfl))⟩

namespace Dist


open OMA.S_oeis_a284388_c2
open List hiding iter

/-- D(0) = 1, D(k+1) = 1 followed by the image of D(k). -/
def D : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => 1 :: (D k).flatMap sub

lemma D_succ (k : ℕ) : D (k + 1) = 1 :: (D k).flatMap sub := rfl

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sub := rfl

lemma iter_even_odd (n : ℕ) :
    iter (2 * n + 2) = [0, 0] ++ D (2 * n) ∧ iter (2 * n + 3) = [1] ++ D (2 * n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 : iter (2 * (n + 1) + 2) = [0, 0] ++ D (2 * (n + 1)) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 3) + 1 by ring, iter_succ, ih.2,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, D_succ (2 * n + 1)]
      simp [sub]
    refine ⟨h1, ?_⟩
    rw [show 2 * (n + 1) + 3 = (2 * (n + 1) + 2) + 1 by ring, iter_succ, h1,
      D_succ (2 * (n + 1))]
    simp [sub]

lemma flatMap_prefix {u v : List ℕ} (h : u <+: v) : u.flatMap sub <+: v.flatMap sub := by
  obtain ⟨t, rfl⟩ := h
  rw [flatMap_append]
  exact prefix_append _ _

lemma D_prefix_succ (k : ℕ) : D k <+: D (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 0, 1], rfl⟩
  | succ k ih =>
    rw [D_succ, D_succ (k + 1)]
    exact cons_prefix_cons.mpr ⟨rfl, flatMap_prefix ih⟩

lemma D_mono {j k : ℕ} (h : j ≤ k) : D j <+: D k := by
  induction k, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ k _ ih => exact ih.trans (D_prefix_succ k)

lemma flatMap_length_ge (w : List ℕ) : w.length ≤ (w.flatMap sub).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [flatMap_cons, length_append, length_cons]
    have : 1 ≤ (sub x).length := by cases x <;> simp [sub]
    omega

lemma D_length (k : ℕ) : k + 1 ≤ (D k).length := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [D_succ, length_cons]
    have := flatMap_length_ge (D k)
    omega

/-- Letter j (from 0) of the limit of the D(k). -/
def e (j : ℕ) : ℕ := (D j).getD j 0

lemma D_get (k j : ℕ) (h : j < (D k).length) : (D k)[j]? = some (e j) := by
  have hj : j < (D j).length := by have := D_length j; omega
  have key : (D k)[j]? = (D j)[j]? := by
    rcases le_total j k with hjk | hkj
    · obtain ⟨t, ht⟩ := D_mono hjk
      rw [← ht, getElem?_append_left hj]
    · obtain ⟨t, ht⟩ := D_mono hkj
      rw [← ht, getElem?_append_left h]
  rw [key, e, getD_eq_getElem?_getD, getElem?_eq_getElem hj]
  rfl

lemma a_get (K j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ K + 1) :
    (iter (2 * K + 2))[j - 1]? = some (a j) := by
  have hj : 2 * j = 2 * (j - 1) + 2 := by omega
  have hA : iter (2 * j) = [0, 0] ++ D (2 * (j - 1)) := by rw [hj]; exact (iter_even_odd _).1
  obtain ⟨t, ht⟩ := D_mono (show 2 * (j - 1) ≤ 2 * K by omega)
  have hlen := D_length (2 * (j - 1))
  have hlt : j - 1 < ([0, 0] ++ D (2 * (j - 1))).length := by simp; omega
  unfold a
  rw [(iter_even_odd K).1, ← ht, hA, ← append_assoc, getElem?_append_left hlt,
    getD_eq_getElem?_getD, getElem?_eq_getElem hlt]
  rfl

lemma a_e (j : ℕ) : a (j + 3) = e j := by
  have h := a_get (j + 2) (j + 3) (by omega) (by omega)
  rw [(iter_even_odd (j + 2)).1, show j + 3 - 1 = 2 + j by omega,
    getElem?_append_right (by simp), D_get] at h
  · simp at h
    exact h.symm
  · have := D_length (2 * (j + 2))
    simp
    omega

lemma iter_le_one (k : ℕ) : ∀ x ∈ iter k, x ≤ 1 := by
  induction k with
  | zero => intro x hx; simp [iter] at hx; omega
  | succ k ih =>
    intro x hx
    rw [iter_succ, mem_flatMap] at hx
    obtain ⟨y, _, hy⟩ := hx
    cases y <;> simp [sub] at hy <;> omega

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  unfold a
  rw [getD_eq_getElem?_getD]
  rcases h : (iter (2 * n))[n - 1]? with _ | x
  · simp
  · simpa using iter_le_one _ x (mem_of_getElem? h)

lemma sub_ne_zero {x : ℕ} (hx : x ≠ 0) : sub x = [0, 0, 1] := by
  cases x
  exacts [(hx rfl).elim, rfl]

lemma head_info (w : List ℕ) :
    (w[0]? = some 0 → (w.flatMap sub)[0]? = some 1) ∧
    (∀ x, w[0]? = some x → x ≠ 0 →
      (w.flatMap sub)[0]? = some 0 ∧ (w.flatMap sub)[1]? = some 0 ∧
      (w.flatMap sub)[2]? = some 1) := by
  cases w with
  | nil => simp
  | cons z w =>
    refine ⟨fun h => ?_, fun x h hx => ?_⟩
    · simp at h
      subst h
      simp [sub]
    · simp at h
      subst h
      simp [sub_ne_zero hx]

/-- In the image of w, the 1 at index t is the c-th 1, c the number of 1s before it; the next
letters are given by the image of letter c + 1 of w. -/
lemma G (w : List ℕ) (t : ℕ) (ht : (w.flatMap sub)[t]? = some 1) :
    (w[((w.flatMap sub).take t).count 1 + 1]? = some 0 → (w.flatMap sub)[t + 1]? = some 1) ∧
    (∀ x, w[((w.flatMap sub).take t).count 1 + 1]? = some x → x ≠ 0 →
      (w.flatMap sub)[t + 1]? = some 0 ∧ (w.flatMap sub)[t + 2]? = some 0 ∧
      (w.flatMap sub)[t + 3]? = some 1) := by
  induction w generalizing t with
  | nil => simp at ht
  | cons y w ih =>
    rw [flatMap_cons] at ht ⊢
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [sub] at ht ⊢
      rcases t with _ | t
      · simpa using head_info w
      · have ht' : (w.flatMap sub)[t]? = some 1 := by simpa using ht
        obtain ⟨ih1, ih2⟩ := ih t ht'
        simpa using And.intro ih1 ih2
    · rw [sub_ne_zero (by omega)] at ht ⊢
      rcases t with _ | _ | _ | t
      · simp at ht
      · simp at ht
      · simpa using head_info w
      · have ht' : (w.flatMap sub)[t]? = some 1 := by simpa using ht
        obtain ⟨ih1, ih2⟩ := ih t ht'
        simpa using And.intro ih1 ih2

/-- The indices of 1s of the sequence. -/
abbrev isOne (i : ℕ) : Prop := 1 ≤ i ∧ a i = 1

lemma count_eq (K : ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ K + 2) :
    Nat.count isOne i = ((iter (2 * K + 2)).take (i - 1)).count 1 := by
  induction i, h1 using Nat.le_induction with
  | base => simp [Nat.count_succ]
  | succ i hi ih =>
    rw [Nat.count_succ, ih (by omega), show i + 1 - 1 = (i - 1) + 1 by omega, take_add_one,
      a_get K i hi (by omega), count_append]
    by_cases h : a i = 1 <;> simp [isOne, hi, h]

lemma key (i : ℕ) (hi : 1 ≤ i) (ha : a i = 1) :
    (a (i + 1) = 1 ∧ a (Nat.count isOne i + 3) = 0) ∨
    (a (i + 1) = 0 ∧ a (i + 2) = 0 ∧ a (i + 3) = 1 ∧ a (Nat.count isOne i + 3) = 1) := by
  have hL : iter (2 * (i + 3) + 2) = (iter (2 * (i + 2) + 3)).flatMap sub := rfl
  have ht : (iter (2 * (i + 3) + 2))[i - 1]? = some 1 := by
    rw [a_get (i + 3) i hi (by omega), ha]
  have hc := count_eq (i + 3) i hi (by omega)
  rw [hL] at ht hc
  obtain ⟨g1, g2⟩ := G _ _ ht
  rw [← hc, ← hL] at g1 g2
  set c := Nat.count isOne i
  have := Nat.count_le (p := isOne) (n := i)
  have hW : (iter (2 * (i + 2) + 3))[c + 1]? = some (a (c + 3)) := by
    rw [(iter_even_odd (i + 2)).2, a_e, getElem?_append_right (by simp)]
    simp only [length_singleton, Nat.add_sub_cancel]
    apply D_get
    have := D_length (2 * (i + 2) + 1)
    omega
  have e (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) :
      (iter (2 * (i + 3) + 2))[i - 1 + k]? = some (a (i + k)) := by
    rw [show i - 1 + k = (i + k) - 1 by omega]; exact a_get _ _ (by omega) (by omega)
  rcases Nat.eq_zero_or_pos (a (c + 3)) with h0 | hpos
  · left
    have := g1 (by rw [hW, h0])
    rw [e 1 (by omega)] at this
    exact ⟨by simpa using this, h0⟩
  · right
    obtain ⟨f1, f2, f3⟩ := g2 _ hW (by omega)
    rw [e 1 (by omega)] at f1
    rw [e 2 (by omega)] at f2
    rw [e 3 (by omega)] at f3
    have := a_le_one (c + 3)
    exact ⟨by simpa using f1, by simpa using f2, by simpa using f3, by omega⟩

lemma exists_ge (n : ℕ) : ∃ j, n ≤ j ∧ isOne j := by
  induction n with
  | zero => exact ⟨3, by omega, by omega, by decide⟩
  | succ n ih =>
    obtain ⟨j, hj, hp⟩ := ih
    rcases Nat.lt_or_ge n j with h | h
    · exact ⟨j, h, hp⟩
    · rcases key j hp.1 hp.2 with ⟨h1, _⟩ | ⟨_, _, h3, _⟩
      · exact ⟨j + 1, by omega, by omega, h1⟩
      · exact ⟨j + 3, by omega, by omega, h3⟩

lemma inf : (Set.ofPred isOne).Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro n
  obtain ⟨j, hj, hp⟩ := exists_ge (n + 1)
  exact ⟨j, hp, by omega⟩

theorem sol : ∀ m : ℕ, 1 ≤ m →
    (onePos (m + 1) - onePos m = 1 ∧ a (m + 2) = 0) ∨
    (onePos (m + 1) - onePos m = 3 ∧ a (m + 2) = 1) := by
  intro m hm
  show (Nat.nth isOne (m + 1 - 1) - Nat.nth isOne (m - 1) = 1 ∧ a (m + 2) = 0) ∨
    (Nat.nth isOne (m + 1 - 1) - Nat.nth isOne (m - 1) = 3 ∧ a (m + 2) = 1)
  have hpP : isOne (Nat.nth isOne (m - 1)) := Nat.nth_mem_of_infinite inf (m - 1)
  have hcP : Nat.count isOne (Nat.nth isOne (m - 1)) = m - 1 :=
    Nat.count_nth_of_infinite inf (m - 1)
  rw [show m + 1 - 1 = m by omega]
  generalize Nat.nth isOne (m - 1) = P at hpP hcP
  rcases key P hpP.1 hpP.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left
    have hc : Nat.count isOne (P + 1) = m := by
      rw [Nat.count_succ, hcP, if_pos hpP]; omega
    have hq : Nat.nth isOne m = P + 1 := by
      rw [← hc]; exact Nat.nth_count ⟨by omega, h1⟩
    rw [hcP, show m - 1 + 3 = m + 2 by omega] at h2
    exact ⟨by omega, h2⟩
  · right
    have n1 : ¬ isOne (P + 1) := fun h => by have := h.2; omega
    have n2 : ¬ isOne (P + 2) := fun h => by have := h.2; omega
    have hc : Nat.count isOne (P + 3) = m := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, hcP, if_pos hpP, if_neg n1, if_neg n2]
      omega
    have hq : Nat.nth isOne m = P + 3 := by
      rw [← hc]; exact Nat.nth_count ⟨by omega, h3⟩
    rw [hcP, show m - 1 + 3 = m + 2 by omega] at h4
    exact ⟨by omega, h4⟩


end Dist

open OMA.S_oeis_a284388_c2

/-! ## Thue-Morse and the period-doubling word -/

theorem tm_lt (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by norm_num)

theorem tm_double (j : ℕ) : tm (2 * j) = tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * j)]
    rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]
    simp

theorem tm_double_add_one (j : ℕ) : tm (2 * j + 1) = (tm j + 1) % 2 := by
  unfold tm
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * j + 1)]
  rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
  simp only [List.sum_cons]
  omega

/-- The runs of `tm` end at `i`. -/
abbrev Ch (i : ℕ) : Prop := tm i ≠ tm (i + 1)

/-- The period-doubling word. -/
def ds (i : ℕ) : ℕ := if Ch i then 1 else 0

theorem ch_even (j : ℕ) : Ch (2 * j) := by
  show tm (2 * j) ≠ tm (2 * j + 1)
  rw [tm_double, tm_double_add_one]
  have := tm_lt j
  omega

theorem ch_odd (j : ℕ) : Ch (2 * j + 1) ↔ ¬ Ch j := by
  show tm (2 * j + 1) ≠ tm (2 * j + 1 + 1) ↔ ¬ tm j ≠ tm (j + 1)
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, tm_double, tm_double_add_one]
  have := tm_lt j
  have := tm_lt (j + 1)
  omega

theorem ds_le (i : ℕ) : ds i ≤ 1 := by unfold ds; split_ifs <;> omega

theorem ds_even (j : ℕ) : ds (2 * j) = 1 := by simp [ds, ch_even j]

theorem ds_odd (j : ℕ) : ds (2 * j + 1) = 1 - ds j := by
  by_cases h : Ch j
  · have : ¬ Ch (2 * j + 1) := fun h' => (ch_odd j).1 h' h
    simp [ds, h, this]
  · have : Ch (2 * j + 1) := (ch_odd j).2 h
    simp [ds, h, this]

theorem ds_one_iff (i : ℕ) : ds i = 1 ↔ Ch i := by unfold ds; split_ifs with h <;> simp [h]

theorem ds_zero_iff (i : ℕ) : ds i = 0 ↔ ¬ Ch i := by unfold ds; split_ifs with h <;> simp [h]

theorem ds_succ_of_zero (j : ℕ) (h : ds j = 0) : ds (j + 1) = 1 := by
  rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul, ds_even] at h; omega
  · rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, ds_even]

/-! ## The blocks psi(d(j)) of the 0-limiting word -/

/-- `psi(1) = 1`, `psi(0) = 00`. -/
def psi (c : ℕ) : List ℕ := if c = 1 then [1] else [0, 0]

/-- The period-doubling morphism on letters. -/
def PD (c : ℕ) : List ℕ := [1, if c = 1 then 0 else 1]

theorem conj_letter (c : ℕ) : 1 :: (psi c).flatMap sub = (PD c).flatMap psi ++ [1] := by
  by_cases h : c = 1 <;> simp [psi, PD, h, sub]

theorem conj (w : List ℕ) :
    1 :: (w.flatMap psi).flatMap sub = (w.flatMap PD).flatMap psi ++ [1] := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [← List.cons_append, conj_letter, List.append_assoc, List.singleton_append, ih,
      List.append_assoc]

theorem range_double (n : ℕ) :
    (List.range (2 * n)).map ds = ((List.range n).map ds).flatMap PD := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, List.map_append, ih,
      List.flatMap_append, List.append_assoc]
    congr 1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PD, ds_even, ds_odd, List.singleton_append]
    have := ds_le n
    by_cases h : ds n = 1
    · simp [h]
    · have h0 : ds n = 0 := by omega
      simp [h0]

theorem D_eq (k : ℕ) : ∃ M, k < M ∧ Dist.D k = ((List.range M).map ds).flatMap psi := by
  induction k with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have : ds 0 = 1 := ds_even 0
    simp [Dist.D, this, psi]
  | succ k ih =>
    obtain ⟨M, hM, hD⟩ := ih
    refine ⟨2 * M + 1, by omega, ?_⟩
    rw [Dist.D_succ, hD, conj, ← range_double, List.range_succ, List.map_append,
      List.flatMap_append]
    simp [ds_even, psi]

/-- Where the block of `d(j)` starts. -/
def pos (j : ℕ) : ℕ := (((List.range j).map ds).flatMap psi).length

theorem pos_zero : pos 0 = 0 := by simp [pos]

theorem pos_succ (j : ℕ) : pos (j + 1) = pos j + (if ds j = 1 then 1 else 2) := by
  unfold pos
  rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
  by_cases h : ds j = 1 <;> simp [h, psi]

theorem pos_succ_one (j : ℕ) (h : ds j = 1) : pos (j + 1) = pos j + 1 := by
  rw [pos_succ, if_pos h]

theorem pos_succ_zero (j : ℕ) (h : ds j = 0) : pos (j + 1) = pos j + 2 := by
  rw [pos_succ, if_neg (by omega)]

theorem split (M j : ℕ) (hj : j < M) : ∃ rest,
    ((List.range M).map ds).flatMap psi =
      ((List.range j).map ds).flatMap psi ++ (psi (ds j) ++ rest) := by
  obtain ⟨t, rfl⟩ : ∃ t, M = j + 1 + t := ⟨M - j - 1, by omega⟩
  refine ⟨(((List.range t).map (fun x => j + 1 + x)).map ds).flatMap psi, ?_⟩
  rw [List.range_add, List.range_succ, List.map_append, List.map_append, List.flatMap_append,
    List.flatMap_append]
  simp [List.append_assoc]

theorem e_block (j r : ℕ) (hr : r < (psi (ds j)).length) :
    (psi (ds j))[r]? = some (Dist.e (pos j + r)) := by
  obtain ⟨M, hM, hD⟩ := D_eq j
  obtain ⟨rest, hrest⟩ := split M j hM
  have hlen : pos j + r < (Dist.D j).length := by
    rw [hD, hrest]; simp [pos]; omega
  have h := Dist.D_get j (pos j + r) hlen
  rw [hD, hrest, List.getElem?_append_right (by simp [pos]),
    show pos j + r - (((List.range j).map ds).flatMap psi).length = r by simp [pos],
    List.getElem?_append_left hr] at h
  exact h

theorem a_block0 (j : ℕ) : a (pos j + 3) = ds j := by
  have h := e_block j 0 (by unfold psi; split_ifs <;> simp)
  rw [add_zero] at h
  rw [Dist.a_e, ← Option.some_inj, ← h]
  have := ds_le j
  unfold psi
  split_ifs with h1
  · simp [h1]
  · simp; omega

theorem a_block1 (j : ℕ) (hj : ds j = 0) : a (pos j + 4) = 0 := by
  have h := e_block j 1 (by simp [psi, hj])
  rw [show pos j + 4 = (pos j + 1) + 3 by ring, Dist.a_e, ← Option.some_inj, ← h]
  simp [psi, hj]

theorem a_prev (j : ℕ) : a (pos (j + 1) + 2) = ds j := by
  by_cases h : ds j = 1
  · rw [pos_succ_one j h, show pos j + 1 + 2 = pos j + 3 by ring, a_block0]
  · have h0 : ds j = 0 := by have := ds_le j; omega
    rw [pos_succ_zero j h0, show pos j + 2 + 2 = pos j + 4 by ring, a_block1 j h0, h0]

theorem cover (y : ℕ) : ∃ j, y = pos j ∨ (y = pos j + 1 ∧ ds j = 0) := by
  induction y with
  | zero => exact ⟨0, Or.inl pos_zero.symm⟩
  | succ y ih =>
    obtain ⟨j, h | ⟨h, h0⟩⟩ := ih
    · by_cases h1 : ds j = 1
      · exact ⟨j + 1, Or.inl (by rw [pos_succ_one j h1, h])⟩
      · exact ⟨j, Or.inr ⟨by rw [h], by have := ds_le j; omega⟩⟩
    · exact ⟨j + 1, Or.inl (by rw [pos_succ_zero j h0, h])⟩

/-! ## Counting -/

theorem count_Ch_succ (j : ℕ) : Nat.count Ch (j + 1) = Nat.count Ch j + ds j := by
  rw [Nat.count_succ]
  unfold ds
  split_ifs <;> simp

theorem pos_add_count (j : ℕ) : pos j + Nat.count Ch j = 2 * j := by
  induction j with
  | zero => simp [pos_zero]
  | succ j ih =>
    rw [count_Ch_succ, pos_succ]
    have := ds_le j
    by_cases h : ds j = 1 <;> simp [h] <;> omega

theorem count_double (j : ℕ) : Nat.count Ch (2 * j) + Nat.count Ch j = 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, count_Ch_succ, count_Ch_succ, count_Ch_succ,
      ds_even, ds_odd]
    have := ds_le j
    omega

theorem count_even (j : ℕ) : Nat.count Ch (2 * j) = pos j := by
  have h1 := pos_add_count j
  have h2 := count_double j
  omega

theorem count_odd (j : ℕ) : Nat.count Ch (2 * j + 1) = pos j + 1 := by
  rw [count_Ch_succ, count_even, ds_even]

/-- The key fact for the Thue-Morse runs. -/
theorem Q (c : ℕ) (hc : Ch c) :
    (Ch (c + 1) ↔ a (Nat.count Ch c + 3) = 0) ∧ (¬ Ch (c + 1) → Ch (c + 2)) := by
  rcases Nat.even_or_odd c with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, count_even, a_block0, ← ds_zero_iff] at *
    refine ⟨?_, fun _ => ?_⟩
    · rw [ch_odd, ds_zero_iff]
    · rw [show 2 * j + 2 = 2 * (j + 1) by ring]; exact ch_even _
  · have hj : ds j = 0 := by
      rw [ds_zero_iff]; exact (ch_odd j).1 hc
    rw [count_odd, show pos j + 1 + 3 = pos j + 4 by ring, a_block1 j hj,
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
    exact ⟨by simp [ch_even], fun h => absurd (ch_even _) h⟩

theorem count_start (n : ℕ) : Nat.count runStartTM (n + 1) = Nat.count Ch n + 1 := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n ih =>
    rw [Nat.count_succ, ih, Nat.count_succ]
    by_cases h : tm n = tm (n + 1) <;> simp [runStartTM, h]

theorem a_two : a 2 = 0 := by decide

theorem item2 : ∀ i : ℕ, runStartTM i → runLenTM i (a (Nat.count runStartTM i + 2) + 1) := by
  intro i hi
  rcases hi with rfl | hi
  · rw [Nat.count_zero, show 0 + 2 = 2 from rfl, a_two]
    refine ⟨fun t ht => by interval_cases t; rfl, ?_⟩
    decide
  · obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hi
      · omega⟩
    simp only [Nat.add_sub_cancel] at hi
    have hc : Ch c := hi
    rw [count_start, show Nat.count Ch c + 1 + 2 = Nat.count Ch c + 3 by ring]
    obtain ⟨q1, q2⟩ := Q c hc
    by_cases h : Ch (c + 1)
    · rw [q1.1 h]
      refine ⟨fun t ht => by interval_cases t; rfl, ?_⟩
      exact fun h' => h h'.symm
    · have ha : a (Nat.count Ch c + 3) = 1 := by
        have := Dist.a_le_one (Nat.count Ch c + 3)
        have : a (Nat.count Ch c + 3) ≠ 0 := fun h0 => h (q1.2 h0)
        omega
      rw [ha]
      have h2 := q2 h
      have e1 : tm (c + 1 + 1) = tm (c + 1) := by
        simp only [Ch, ne_eq, not_not] at h; exact h.symm
      refine ⟨fun t ht => ?_, ?_⟩
      · interval_cases t
        · rfl
        · exact e1
      · show tm (c + 1 + 2) ≠ tm (c + 1)
        intro h3
        apply h2
        rw [show c + 2 + 1 = c + 1 + 2 by ring, h3, show c + 2 = c + 1 + 1 by ring, e1]

/-! ## Runs of 1s (conjecture 3) -/

/-- A run of 1s of the period-doubling word starts at i. -/
abbrev dstart (i : ℕ) : Prop := ds i = 1 ∧ (i = 0 ∨ ds (i - 1) = 0)

theorem start_iff (j : ℕ) : oneRunStart (pos j + 3) ↔ dstart j := by
  simp only [oneRunStart, dstart, a_block0, show pos j + 3 - 1 = pos j + 2 by omega]
  rcases j with _ | j
  · simp [pos_zero, a_two]
  · rw [a_prev]
    simp

theorem count_oneRun (j : ℕ) : Nat.count oneRunStart (pos j + 3) = Nat.count dstart j := by
  induction j with
  | zero =>
    rw [pos_zero, Nat.count_zero]
    simp [Nat.count_succ]
  | succ j ih =>
    by_cases h : ds j = 1
    · rw [pos_succ_one j h, show pos j + 1 + 3 = pos j + 3 + 1 by ring,
        Nat.count_succ oneRunStart (pos j + 3), Nat.count_succ dstart j, ih]
      have := start_iff j
      by_cases hs : dstart j
      · rw [if_pos hs, if_pos (this.2 hs)]
      · rw [if_neg hs, if_neg (fun h' => hs (this.1 h'))]
    · have h0 : ds j = 0 := by have := ds_le j; omega
      rw [pos_succ_zero j h0, show pos j + 2 + 3 = pos j + 3 + 1 + 1 by ring,
        Nat.count_succ oneRunStart (pos j + 3 + 1), Nat.count_succ oneRunStart (pos j + 3),
        Nat.count_succ dstart j, ih]
      have n1 : ¬ oneRunStart (pos j + 3) := fun h' => by
        have := h'.2.1; rw [a_block0] at this; omega
      have n2 : ¬ oneRunStart (pos j + 3 + 1) := fun h' => by
        have := h'.2.1; rw [show pos j + 3 + 1 = pos j + 4 by ring, a_block1 j h0] at this
        omega
      have n3 : ¬ dstart j := fun h' => by have := h'.1; omega
      rw [if_neg n1, if_neg n2, if_neg n3]

theorem ds_zero : ds 0 = 1 := ds_even 0

theorem ds_one : ds 1 = 0 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, ds_odd, ds_zero]

theorem count_dstart (u : ℕ) : Nat.count dstart (2 * u + 2) = Nat.count Ch u + 1 := by
  induction u with
  | zero =>
    rw [show 2 * 0 + 2 = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    have h0 : dstart 0 := ⟨ds_even 0, Or.inl rfl⟩
    have h1 : ¬ dstart (0 + 1) := fun h => by have := h.1; rw [ds_one] at this; omega
    rw [if_pos h0, if_neg h1]
    simp
  | succ u ih =>
    rw [show 2 * (u + 1) + 2 = 2 * u + 2 + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih,
      count_Ch_succ]
    have e2 : ds (2 * u + 2) = 1 := by rw [show 2 * u + 2 = 2 * (u + 1) by ring]; exact ds_even _
    have n3 : ¬ dstart (2 * u + 2 + 1) := fun h => by
      rcases h.2 with h' | h'
      · omega
      · rw [show 2 * u + 2 + 1 - 1 = 2 * u + 2 by omega, e2] at h'; omega
    rw [if_neg n3]
    have hiff : dstart (2 * u + 2) ↔ ds u = 1 := by
      simp only [dstart, e2, true_and, show 2 * u + 2 - 1 = 2 * u + 1 by omega, ds_odd]
      have := ds_le u
      constructor
      · rintro (h | h) <;> omega
      · intro h; right; omega
    have := ds_le u
    by_cases hu : ds u = 1
    · rw [if_pos (hiff.2 hu), hu]
    · rw [if_neg (fun h => hu (hiff.1 h))]; omega

theorem aK (i : ℕ) (hi : ds i = 1) : a (Nat.count Ch i + 3) = 1 - ds (i + 1) := by
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul, count_even, a_block0, ds_odd]
    have := ds_le t
    omega
  · rw [ds_odd] at hi
    have ht : ds t = 0 := by have := ds_le t; omega
    rw [count_odd, show pos t + 1 + 3 = pos t + 4 by ring, a_block1 t ht,
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring, ds_even]

/-- Helper, not claimed here: the codes of the runs of 1s are a(2), a(3), ... (Allouche's corrected
conjecture 3, Theorem 18(i); the same claim as the first conjunct of oeis-a284391-c2). Used only to
refute the two literal readings. -/
theorem item3c : ∀ s : ℕ, oneRunStart s → oneRunCode s (a (Nat.count oneRunStart s + 2)) := by
  intro s hs
  obtain ⟨h3, h1, _⟩ := hs
  obtain ⟨j, hj | ⟨hj, hj0⟩⟩ := cover (s - 3)
  swap
  · rw [show s = pos j + 4 by omega, a_block1 j hj0] at h1; omega
  have hs' : s = pos j + 3 := by omega
  subst hs'
  have hd : dstart j := (start_iff j).1 ⟨h3, h1, by assumption⟩
  rw [count_oneRun]
  have hj1 : ds j = 1 := hd.1
  have hs1 : a (pos j + 3 + 1) = ds (j + 1) := by
    rw [← a_block0, pos_succ_one j hj1]
  rcases j with _ | j
  · rw [Nat.count_zero, show 0 + 2 = 2 from rfl, a_two]
    left
    rw [hs1, ds_one]
    exact ⟨rfl, rfl⟩
  · have hj0 : ds j = 0 := by
      rcases hd.2 with h | h
      · omega
      · simpa using h
    obtain ⟨u, rfl⟩ : ∃ u, j = 2 * u + 1 := by
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [← two_mul, ds_even] at hj0; omega
      · exact ⟨t, rfl⟩
    have hu : ds u = 1 := by rw [ds_odd] at hj0; have := ds_le u; omega
    rw [show 2 * u + 1 + 1 = 2 * u + 2 by ring] at hs1 hj1 ⊢
    rw [count_dstart, show Nat.count Ch u + 1 + 2 = Nat.count Ch u + 3 by ring, aK u hu]
    have e3 : ds (2 * u + 2 + 1) = 1 - ds (u + 1) := by
      rw [show 2 * u + 2 + 1 = 2 * (u + 1) + 1 by ring, ds_odd]
    have := ds_le (u + 1)
    by_cases hu1 : ds (u + 1) = 1
    · left
      rw [hs1, e3, hu1]
      exact ⟨rfl, rfl⟩
    · have hu0 : ds (u + 1) = 0 := by omega
      right
      have e4 : ds (2 * u + 2 + 1 + 1) = 1 := by
        rw [show 2 * u + 2 + 1 + 1 = 2 * (u + 2) by ring]; exact ds_even _
      have e5 : ds (2 * u + 2 + 1 + 1 + 1) = 0 := by
        rw [show 2 * u + 2 + 1 + 1 + 1 = 2 * (u + 2) + 1 by ring, ds_odd,
          ds_succ_of_zero (u + 1) hu0]
      have p1 : pos (2 * u + 2 + 1) = pos (2 * u + 2) + 1 := pos_succ_one _ hj1
      have p2 : pos (2 * u + 2 + 1 + 1) = pos (2 * u + 2) + 2 := by
        rw [pos_succ_one _ (by rw [e3, hu0]), p1]
      have p3 : pos (2 * u + 2 + 1 + 1 + 1) = pos (2 * u + 2) + 3 := by
        rw [pos_succ_one _ e4, p2]
      have a2 : a (pos (2 * u + 2) + 3 + 2) = 1 := by
        rw [show pos (2 * u + 2) + 3 + 2 = pos (2 * u + 2 + 1 + 1) + 3 by rw [p2], a_block0, e4]
      have a3 : a (pos (2 * u + 2) + 3 + 3) = 0 := by
        rw [show pos (2 * u + 2) + 3 + 3 = pos (2 * u + 2 + 1 + 1 + 1) + 3 by rw [p3], a_block0, e5]
      rw [hs1, e3, hu0]
      exact ⟨rfl, a2, a3, rfl⟩

theorem code_uniq (s c c' : ℕ) (h : oneRunCode s c) (h' : oneRunCode s c') : c = c' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, -, -, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, -, -, rfl⟩ <;> omega

theorem a_three : a 3 = 1 := by decide

theorem start_three : oneRunStart 3 := ⟨le_rfl, a_three, a_two⟩

theorem count_three : Nat.count oneRunStart 3 = 0 := by
  have := count_oneRun 0
  rwa [pos_zero, Nat.count_zero] at this

theorem pos_two : pos 2 = 3 := by
  rw [pos_succ_zero 1 ds_one, pos_succ_one 0 (ds_even 0), pos_zero]

theorem start_six : oneRunStart 6 := by
  have h := (start_iff 2).2 ⟨ds_even 1, Or.inr ds_one⟩
  rwa [pos_two] at h

theorem count_six : Nat.count oneRunStart 6 = 1 := by
  have h := count_oneRun 2
  rw [pos_two] at h
  rw [h, show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
  have h0 : dstart 0 := ⟨ds_even 0, Or.inl rfl⟩
  have h1 : ¬ dstart (0 + 1) := fun h => by have := h.1; rw [ds_one] at this; omega
  rw [if_pos h0, if_neg h1]

/-- Conjecture 3 as worded is false in both literal readings (codes a(k) or a(k+2)). -/
theorem item3 :
    ¬ (∀ s : ℕ, oneRunStart s → oneRunCode s (a (Nat.count oneRunStart s + 1))) ∧
      ¬ (∀ s : ℕ, oneRunStart s → oneRunCode s (a (Nat.count oneRunStart s + 3))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h 6 start_six
    have h2 := item3c 6 start_six
    rw [count_six] at h1 h2
    have := code_uniq _ _ _ h1 h2
    rw [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl, a_two, a_three] at this
    omega
  · have h1 := h 3 start_three
    have h2 := item3c 3 start_three
    rw [count_three] at h1 h2
    have := code_uniq _ _ _ h1 h2
    rw [show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl, a_two, a_three] at this
    omega

end OMA.P_oeis_a284388_c2

open OMA.P_oeis_a284388_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284388_c2.main :=
  ⟨item2, item3, Dist.sol⟩
