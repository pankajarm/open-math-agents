import OMAStatements.S_oeis_a287676_c2
import Mathlib

/-!
Proof of Liu's closed form for A287676. The word lemmas (I, S, X, L, A, Z, C and the shape of F, J, H)
are adapted from the current proof of oeis-a287676 (batch pull request 334779 from @tictaqqn; earlier
proofs by Ian Qvist, Hubert Gabrys and Anton Pomper). New here: sharp intervals K for the running value
(3 - sqrt 5) * length - 2 * (number of 1s) along the Fibonacci word, preserved exactly by the morphism;
each letter of the Fibonacci word gives one block of the transformed word ending in its only 1, so
a(n) = n + 2 c(n) with c(n) the number of 1s among the first n letters; the sharp interval then pins
c(n) = 2n + 1 - floor((n+1) phi).
-/

open OMA.S_oeis_a287676_c2

namespace Liu

abbrev W (k : ℕ) := (fib k).flatMap phi

lemma I (k) : fib (k + 1) = (fib k).flatMap fibSigma := by
  simp [fib, Function.iterate_succ_apply']

lemma S : 2.2360 < √5 ∧ √5 < 2.2361 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

/-- Sharp intervals for the running value `(3 - √5) * length - 2 * #ones` of the Fibonacci word. -/
def K : ℝ → List ℕ → Prop
  | _, [] => True
  | e, 0 :: w => √5 - 3 < e ∧ e < 2 * √5 - 4 ∧ K (e + (3 - √5)) w
  | e, _ :: w => 2 * √5 - 4 < e ∧ e < √5 - 1 ∧ K (e + (1 - √5)) w

lemma F {e w} (h : K e w) : K ((1/2 - √5 / 2) * e) (w.flatMap fibSigma) := by
  have := S
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  induction w generalizing e with
  | nil => simp [K]
  | cons y w g =>
    rcases y with _ | y <;> obtain ⟨a, b, h⟩ := h <;>
      simp only [List.flatMap_cons, fibSigma, List.cons_append, List.nil_append, K] <;>
      and_intros <;> first | nlinarith | (convert (g h) using 1; grind)

lemma J (k) : K 0 (fib k) := by
  induction k with
  | zero => have := S; simp [fib, K] <;> grind
  | succ k h => simpa [I] using F h


lemma H {e w n} (h : K e w) (l : n < w.length) :
    K (e + (3 - √5) * n - 2 * (w.take n).countP (· ≠ 0)) [w[n]] := by
  induction w generalizing e n with
  | nil => simp at l
  | cons y w g =>
    rcases n with _ | n <;> rcases y with _ | y
    · simp_all [K]
    · simp_all [K]
    all_goals
      convert g h.2.2 (Nat.lt_of_succ_lt_succ l) using 1 <;> simp
      ring

lemma Kb {e y} (h : K e [y]) : √5 - 3 < e ∧ e < √5 - 1 := by
  have := S
  rcases y with _ | y <;> simp [K] at h <;> constructor <;> linarith [h.1, h.2]

lemma flen (k) : k + 1 ≤ (fib k).length := by
  have : ∃ u, fib k = 0 :: u ∧ k ≤ u.length := by
    induction k with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ k h =>
      obtain ⟨u, e, h⟩ := h
      refine ⟨1 :: u.flatMap fibSigma, by rw [I, e]; rfl, ?_⟩
      have : u.length ≤ (u.flatMap fibSigma).length := by
        clear * -
        induction u with
        | nil => simp
        | cons y w h => rcases y with _ | y <;> simp [fibSigma] at * <;> omega
      grind
  obtain ⟨u, e, h⟩ := this
  rw [e]; simp; omega

lemma plen (v : List ℕ) : (v.flatMap phi).length = v.length + 2 * v.countP (· ≠ 0) := by
  induction v with
  | nil => simp
  | cons y w h => rcases y with _ | y <;> simp [phi, List.countP_cons] at * <;> omega

lemma pcnt (v : List ℕ) : (v.flatMap phi).countP (· ≠ 0) = v.length := by
  induction v with
  | nil => simp
  | cons y w h => rcases y with _ | y <;> simp [phi, List.countP_cons] at * <;> omega

lemma X {i k} (h : i ≤ k) : W i <+: W k :=
  (Nat.rel_of_forall_rel_succ_of_le (r := (· <+: ·)) (f := fib) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap fibSigma) h).flatMap phi

lemma L (k) : k < (W k).length := by
  have := flen k
  rw [plen]; omega

lemma A {n k} (h : n + 1 ≤ k) : A287674 (n + 1) = (W k)[n]'(h.trans (L k).le) := by
  have l := L (n + 1)
  rw [← (X h).getElem (by omega)]
  exact List.getD_eq_getElem (W (n + 1)) 0 (by omega)

lemma Z {k y} (h : y ∈ W k) : y < 2 := by
  obtain ⟨z, a, h⟩ := List.mem_flatMap.1 h
  rcases z with _ | z <;> simp [phi] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A287674 i = 1

lemma C {n k} (h : n ≤ k) : ((W k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have := Z ((W k).getElem_mem (n := n) (by omega))
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    simp [P, *, A h, List.countP_singleton]
    grind


lemma blk (v r : List ℕ) (x : ℕ) : ∃ q, q + 1 = v.length + 1 + 2 * (v ++ [x]).countP (· ≠ 0) ∧
    ∃ hq : q < ((v ++ [x] ++ r).flatMap phi).length, ((v ++ [x] ++ r).flatMap phi)[q] = 1 ∧
      (((v ++ [x] ++ r).flatMap phi).take q).countP (· ≠ 0) = v.length := by
  have e : (v ++ [x] ++ r).flatMap phi = v.flatMap phi ++ (phi x ++ r.flatMap phi) := by
    simp [List.flatMap_append]
  have hc : (v ++ [x]).countP (· ≠ 0) = v.countP (· ≠ 0) + if x = 0 then 0 else 1 := by
    rw [List.countP_append]; rcases x with _ | x <;> simp
  rw [e]
  rcases x with _ | x
  · refine ⟨(v.flatMap phi).length, ?_, ?_⟩
    · rw [plen, hc]; simp; omega
    · refine ⟨by simp [phi], ?_, ?_⟩
      · rw [List.getElem_append_right (by simp)]; simp [phi]
      · rw [List.take_left']; exact pcnt v; rfl
  · refine ⟨(v.flatMap phi).length + 2, ?_, ?_⟩
    · rw [plen, hc]; simp; omega
    · refine ⟨by simp [phi], ?_, ?_⟩
      · rw [List.getElem_append_right (by simp)]; simp [phi]
      · rw [List.take_append, List.countP_append, List.take_of_length_le (by omega), pcnt]; simp [phi]

end Liu

open Liu in
theorem OMA.solution : type_of% @OMA.S_oeis_a287676_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := flen (3 * (m + 1) + 1)
  have Jw := J (3 * (m + 1) + 1)
  set w := fib (3 * (m + 1) + 1) with hw
  have hm : m < w.length := by omega
  have ec : w.take (m + 1) = w.take m ++ [w[m]] := List.take_succ_eq_append_getElem hm
  have e : w = w.take m ++ [w[m]] ++ w.drop (m + 1) := by rw [← ec, List.take_append_drop]
  set c := (w.take (m + 1)).countP (· ≠ 0) with hc
  -- the position of the (m+1)-th one
  have ha : (a (m + 1) : ℤ) = (m + 1) + 2 * c := by
    obtain ⟨q, hq1, hq, h1, h2⟩ := blk (w.take m) (w.drop (m + 1)) w[m]
    have lt : (w.take m).length = m := by simp; omega
    rw [← ec, lt, ← hc] at hq1
    rw [lt] at h2
    have hW : W (3 * (m + 1) + 1) = (w.take m ++ [w[m]] ++ w.drop (m + 1)).flatMap phi := by
      rw [← e]
    have qk : q + 1 ≤ 3 * (m + 1) + 1 := by
      have : c ≤ m + 1 := by
        rw [hc]; exact (List.countP_le_length).trans (by simp)
      omega
    have hP : P (q + 1) := by
      refine ⟨by omega, ?_⟩
      rw [A qk]
      simp only [hW]; exact h1
    have hC : Nat.count P (q + 1) = m := by
      rw [← C (k := 3 * (m + 1) + 1) (by omega)]
      simp only [hW]; exact h2
    have := Nat.nth_count hP
    rw [hC] at this
    simp only [a, Nat.add_sub_cancel]
    rw [show (fun i => 1 ≤ i ∧ A287674 i = 1) = P from rfl, this]
    push_cast; omega
  -- the floor
  have hb := Kb (H Jw (n := m + 1) (by omega))
  rw [← hc] at hb
  have := S
  have hf : ⌊((↑(m + 1) : ℝ) + 1) * ((1 + Real.sqrt 5) / 2)⌋ = 2 * (m + 1) + 1 - c := by
    rw [Int.floor_eq_iff]
    push_cast at hb ⊢
    constructor <;> nlinarith [hb.1, hb.2]
  rw [ha, hf]; push_cast; ring
