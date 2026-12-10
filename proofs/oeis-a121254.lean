import OMAStatements.S_oeis_a121254
import Mathlib

namespace OMA.S_oeis_a121254.Pf

open Finset PowerSeries

abbrev V := ℤ × ℤ × ℤ × ℤ

def inS (s : Pair) : Prop := s = 0 ∨ s = 3 ∨ s = 12 ∨ s = 15

instance : DecidablePred inS := fun s => by unfold inS; infer_instance

def psi (s : Pair) : ℕ := if s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 14 then 3 else 0

def tab (s t : Pair) (d : ℕ) : V :=
  match s.val, t.val, d with
  | 0, 0, 0 => (5, 0, 0, 0)
  | 0, 0, 6 => (0, -2, 8, -4)
  | 0, 3, 5 => (0, 5, 0, 0)
  | 0, 12, 5 => (0, 5, 0, 0)
  | 0, 15, 0 => (0, 5, 0, 0)
  | 0, 15, 6 => (0, -4, -4, 12)
  | 3, 0, 1 => (0, 5, 0, 0)
  | 3, 0, 5 => (5, -5, 0, 0)
  | 3, 3, 6 => (5, -5, 0, 0)
  | 3, 12, 6 => (5, -5, 0, 0)
  | 3, 15, 1 => (5, -5, 0, 0)
  | 3, 15, 5 => (-5, 10, 0, 0)
  | 12, 0, 1 => (0, 5, 0, 0)
  | 12, 0, 5 => (5, -5, 0, 0)
  | 12, 3, 6 => (5, -5, 0, 0)
  | 12, 12, 6 => (5, -5, 0, 0)
  | 12, 15, 1 => (5, -5, 0, 0)
  | 12, 15, 5 => (-5, 10, 0, 0)
  | 15, 0, 0 => (0, 5, 0, 0)
  | 15, 0, 6 => (0, -4, -4, 12)
  | 15, 3, 5 => (5, -5, 0, 0)
  | 15, 12, 5 => (5, -5, 0, 0)
  | 15, 15, 0 => (5, -5, 0, 0)
  | 15, 15, 6 => (-10, 12, 12, -16)
  | _, _, _ => (0, 0, 0, 0)

def sh (c : V) : V :=
  (2*c.1 + c.2.1 + 2*c.2.2.1 + c.2.2.2, c.1 + c.2.1 + c.2.2.1 + c.2.2.2,
    2*c.2.2.1 + c.2.2.2, c.2.2.1 + c.2.2.2)

def ev (c : V) (n : ℕ) : ℤ :=
  c.1 * Nat.fib (2*n+1) + c.2.1 * Nat.fib (2*n) + c.2.2.1 * n * Nat.fib (2*n+1)
    + c.2.2.2 * n * Nat.fib (2*n)

lemma fib2 (n : ℕ) : (Nat.fib (2*(n+1)) : ℤ) = Nat.fib (2*n+1) + Nat.fib (2*n) := by
  have : 2*(n+1) = 2*n+2 := by ring
  rw [this, Nat.fib_add_two]; push_cast; ring

lemma fib3 (n : ℕ) : (Nat.fib (2*(n+1)+1) : ℤ) = 2*Nat.fib (2*n+1) + Nat.fib (2*n) := by
  have : 2*(n+1)+1 = (2*n+1)+2 := by ring
  rw [this, Nat.fib_add_two, show 2*n+1+1 = 2*n+2 by ring, Nat.fib_add_two]; push_cast; ring

lemma ev_succ (c : V) (n : ℕ) : ev c (n+1) = ev (sh c) n := by
  simp only [ev, sh, fib2, fib3]; push_cast; ring

lemma ev_add (c c' : V) (n : ℕ) : ev (c + c') n = ev c n + ev c' n := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; ring

lemma ev_zero (n : ℕ) : ev 0 n = 0 := by simp [ev]

lemma ev_sum {X : Type} (L : List X) (g : X → V) (n : ℕ) :
    (L.map (fun x => ev (g x) n)).sum = ev ((L.map g).sum) n := by
  induction L with
  | nil => simp [ev_zero]
  | cons a L ih => simp [ih, ev_add]

lemma count_step (n : ℕ) (s t : Pair) (d : ℕ) :
    (walks (n+1) s).count (t, d) = ((unitSteps s).map
      (fun u => if u.2 ≤ d then (walks n u.1).count (t, d - u.2) else 0)).sum := by
  simp only [walks, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split_ifs with h
  · have hinj : Function.Injective (fun v : Pair × ℕ => (v.1, u.2 + v.2)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (by omega)
    have := List.count_map_of_injective (walks n u.1) _ hinj (t, d - u.2)
    simp only at this
    rw [show u.2 + (d - u.2) = d by omega] at this
    exact this
  · rw [List.count_eq_zero]
    simp only [List.mem_map, not_exists, not_and]
    intro v _ hv
    simp only [Prod.mk.injEq] at hv
    omega

lemma tab_check : ∀ s : Pair, inS s → ∀ t : Pair, inS t → ∀ d : Fin 7,
    ((unitSteps s).map (fun u => if u.2 ≤ d.val then tab u.1 t (d.val - u.2) else 0)).sum
      = sh (tab s t d.val) := by decide

lemma closed_S : ∀ s : Pair, inS s → ∀ u ∈ unitSteps s, inS u.1 := by decide

lemma base_check : ∀ s : Pair, inS s → ∀ t : Pair, inS t → ∀ d : Fin 7,
    5 * (((walks 1 s).count (t, d.val) : ℕ) : ℤ) = ev (tab s t d.val) 1 := by
  decide


lemma step_list (n : ℕ) (t : Pair) (d : ℕ)
    (H : ∀ s', inS s' → ∀ d', d' ≤ 6 → (5:ℤ) * ((walks n s').count (t, d') : ℕ) = ev (tab s' t d') n)
    (hd : d ≤ 6) :
    ∀ L : List (Pair × ℕ), (∀ u ∈ L, inS u.1) →
      (5:ℤ) * (((L.map (fun u => if u.2 ≤ d then (walks n u.1).count (t, d - u.2) else 0)).sum : ℕ) : ℤ)
        = (L.map (fun u => ev (if u.2 ≤ d then tab u.1 t (d - u.2) else 0) n)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro hL
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [mul_add, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
    congr 1
    split_ifs with h
    · exact H a.1 (hL a (List.mem_cons_self)) _ (by omega)
    · simp [ev_zero]

lemma count_S (n : ℕ) (hn : 1 ≤ n) : ∀ s, inS s → ∀ t, inS t → ∀ d, d ≤ 6 →
    (5:ℤ) * ((walks n s).count (t, d) : ℕ) = ev (tab s t d) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro s hs t ht d hd
    exact base_check s hs t ht ⟨d, by omega⟩
  | succ n hn ih =>
    intro s hs t ht d hd
    rw [count_step, step_list n t d (fun s' hs' d' hd' => ih s' hs' t ht d' hd') hd _
      (closed_S s hs), ev_sum, ev_succ]
    exact congrArg (fun c => ev c n) (tab_check s hs t ht ⟨d, by omega⟩)

lemma closed_N : ∀ s : Pair, ¬ inS s → ∀ u ∈ unitSteps s, ¬ inS u.1 ∧ (u.2 + psi u.1) % 4 = psi s := by
  decide

lemma psi_le (s : Pair) : psi s = 0 ∨ psi s = 3 := by
  unfold psi; split_ifs <;> simp

lemma notS_inv (n : ℕ) : ∀ s, ¬ inS s → ∀ v ∈ walks n s, ¬ inS v.1 ∧ (v.2 + psi v.1) % 4 = psi s := by
  induction n with
  | zero =>
    intro s hs v hv
    simp only [walks, List.mem_singleton] at hv
    subst hv
    refine ⟨hs, ?_⟩
    rcases psi_le s with h | h <;> simp [h]
  | succ n ih =>
    intro s hs v hv
    simp only [walks, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := closed_N s hs u hu
    obtain ⟨h3, h4⟩ := ih u.1 h1 w hw
    refine ⟨h3, ?_⟩
    simp only
    omega

lemma count_N (n : ℕ) (s : Pair) (hs : ¬ inS s) : (walks n s).count (s, 6) = 0 := by
  rw [List.count_eq_zero]
  intro hm
  have := (notS_inv n s hs _ hm).2
  simp only at this
  rcases psi_le s with h | h <;> omega

lemma tabN : ∀ s : Pair, ¬ inS s → tab s s 6 = 0 := by decide

lemma tab_diag : ∑ s : Pair, tab s s 6 = ((0, 0, 20, -20) : V) := by decide

lemma ev_fsum {X : Type} (S : Finset X) (g : X → V) (n : ℕ) :
    ∑ x ∈ S, ev (g x) n = ev (∑ x ∈ S, g x) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ev_add]

def c0 : V := (0, 0, 4, -4)

lemma hf (n : ℕ) : circuits n 6 = ev c0 n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [ev, c0, circuits]; decide
  · have key : (5:ℤ) * circuits n 6 = ev ((0, 0, 20, -20) : V) n := by
      rw [← tab_diag, ← ev_fsum, circuits, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : inS s
      · exact count_S n h s hs s hs 6 le_rfl
      · rw [count_N n s hs, tabN s hs, ev_zero]; simp
    have : ev ((0, 0, 20, -20) : V) n = 5 * ev c0 n := by simp [ev, c0]; ring
    linarith


lemma ev_iter (c : V) (n k : ℕ) : ev c (n + k) = ev (sh^[k] c) n := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k+1) = (n+k)+1 from rfl, ev_succ, Function.iterate_succ_apply, ih]

lemma conj1 (n : ℕ) : difference (fun m => circuits m 6) n = 0 := by
  simp only [difference, hf]
  rw [ev_iter c0 n 4, ev_iter c0 n 3, ev_iter c0 n 2, ev_iter c0 n 1]
  simp [Function.iterate_succ_apply', ev, sh, c0]
  ring

lemma conj3 : (fun n => circuits n 6) = formula 1 := by
  funext n
  cases n with
  | zero => show circuits 0 6 = 0; rw [hf]; simp [ev, c0]
  | succ n => rw [hf, ev_succ]; simp [formula, stride, ev, sh, c0]; ring

lemma fibsum (m : ℕ) : ∀ r, ∑ j ∈ range (m+1), m.choose j * Nat.fib (j + r) = Nat.fib (2*m + r) := by
  induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ range (m+1), m.choose j * Nat.fib (j+1+r) = Nat.fib (2*m+(r+1)) := by
      rw [← ih (r+1)]
      apply Finset.sum_congr rfl
      intro j _
      rw [show j+1+r = j+(r+1) by ring]
    have h3 := Finset.sum_range_succ' (fun j => m.choose j * Nat.fib (j+r)) (m+1)
    have h4 := Finset.sum_range_succ (fun j => m.choose j * Nat.fib (j+r)) (m+1)
    simp only [Nat.choose_succ_self, zero_mul, add_zero] at h4
    rw [ih r] at h4
    have h5 : Nat.fib (2*(m+1)+r) = Nat.fib (2*m+r) + Nat.fib (2*m+(r+1)) := by
      rw [show 2*(m+1)+r = (2*m+r)+2 by ring, Nat.fib_add_two]; rfl
    simp only [Nat.choose_zero_right] at h3 ⊢
    rw [h1, h5]
    have h6 : ∑ j ∈ range (m+1), m.choose (j+1) * Nat.fib (j+1+r) + 1 * Nat.fib (0+r) = Nat.fib (2*m+r) := by
      rw [← h4, h3]
    omega

lemma wf (n : ℕ) : 4 * (weightedFib n : ℤ) = formula 1 n := by
  cases n with
  | zero => simp [weightedFib, formula]
  | succ n =>
    have : weightedFib (n+1) = (n+1) * Nat.fib (2*n+1) := by
      unfold weightedFib
      rw [Finset.sum_range_succ']
      simp only [mul_zero, zero_mul, add_zero]
      rw [← fibsum n 1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have := Nat.add_one_mul_choose_eq n j
      calc (n+1).choose (j+1) * (j+1) * Nat.fib (j+1) = ((n+1) * n.choose j) * Nat.fib (j+1) := by rw [this]
        _ = _ := by ring
    rw [this]; simp [formula, stride]; ring

lemma small (n : ℕ) (h : n < 4) : circuits n 6 = [0, 4, 16, 60][n]?.getD 0 := by
  interval_cases n <;> rw [hf] <;> simp [ev, c0, Nat.fib_add_two]

lemma conj2 : series 6 * (1 - 3*X + X^2)^2 = 4*X*(1 - 2*X + 2*X^2) := by
  have e1 : series 6 * (1 - 3*X + X^2)^2 = series 6 - (6:ℤ) • (series 6 * X^1)
      + (11:ℤ) • (series 6 * X^2) - (6:ℤ) • (series 6 * X^3) + series 6 * X^4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have e2 : (4*X*(1 - 2*X + 2*X^2) : S) = (4:ℤ) • X^1 - (8:ℤ) • X^2 + (8:ℤ) • X^3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', coeff_X_pow, series, coeff_mk]
  rcases (show n < 4 ∨ 4 ≤ n by omega) with h | h
  · interval_cases n <;> simp [small]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := conj1 m
    simp only [difference] at this
    simp [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    linarith

end OMA.S_oeis_a121254.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main := by
  open OMA.S_oeis_a121254 OMA.S_oeis_a121254.Pf in
  refine ⟨conj1, conj2, conj3, fun n => ?_⟩
  rw [wf n, ← conj3]
