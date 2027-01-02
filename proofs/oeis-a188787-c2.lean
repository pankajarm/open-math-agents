import OMAStatements.S_oeis_a188787_c2
import Mathlib

/-
Route. The parent's part is the parent's proof on main (first by caa1982, pull request 26470; the
version on main by oneski, pull request 217505, trimmed by dreadloop, pull request 292752), copied
into the namespace Parent below. The count: a walk is fixed by its start and its three moves, each one
of the 8 unit vectors; a move triple is self-avoiding or not independently of the start, and the
starts that keep the walk in the grid are a product over the four coordinates of windows of length
n minus the span of the walk in that coordinate. Summing over the 392 self-avoiding move triples and
expanding the products in n for n at least 3 gives the quartic, and the parent's shape list gives the
same quartic (both by kernel computation of five sums).
-/

namespace OMA.P_oeis_a188787_c2.Parent
open OMA.S_oeis_a188787_c2

theorem T (L : List Profile) (k : ℕ) (h : L.all fun w => w.2 ≤ 3) :
    (L.map (placed (k + 8))).sum = 5 * (L.map (placed (k + 7))).sum -
      10 * (L.map (placed (k + 6))).sum + 10 * (L.map (placed (k + 5))).sum -
      5 * (L.map (placed (k + 4))).sum + (L.map (placed (k + 3))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp [Prod.le_def] at *
    simp (disch := omega) [placed, Nat.cast_sub]
    linarith [ih h.2]

private theorem parent_part :
    (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n) ∧
      (∀ k : ℕ, sequence (k+8) = 5*sequence (k+7) - 10*sequence (k+6) + 10*sequence (k+5) - 5*sequence (k+4) + sequence (k+3)) := by
  have R k := T shapes k (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases n with _|_|_|_|_|_|_|_|k <;> try decide +kernel
  simp [lag, numerator, S_oeis_a188787_c2.sequence]
  linarith [R k]

end OMA.P_oeis_a188787_c2.Parent

namespace OMA.P_oeis_a188787_c2
open OMA.S_oeis_a188787_c2

abbrev Tri := Fin 8 × Fin 8 × Fin 8

def dir (k : Fin 8) (j : Fin 4) : ℤ :=
  if j.val = k.val / 2 then (if k.val % 2 = 0 then 1 else -1) else 0

def stp (c : Tri) : Fin 3 → Fin 8 := ![c.1, c.2.1, c.2.2]

def off (c : Tri) (k : Fin 4) (j : Fin 4) : ℤ :=
  (if 0 < k.val then dir c.1 j else 0) + (if 1 < k.val then dir c.2.1 j else 0)
    + (if 2 < k.val then dir c.2.2 j else 0)

def hiO (o : Fin 4 → ℤ) : ℤ := max (max (o 0) (o 1)) (max (o 2) (o 3))
def loO (o : Fin 4 → ℤ) : ℤ := min (min (o 0) (o 1)) (min (o 2) (o 3))

def span (c : Tri) (j : Fin 4) : ℕ := (hiO (fun k => off c k j) - loO (fun k => off c k j)).toNat

def SAW (c : Tri) : Prop := ∀ k l : Fin 4, off c k = off c l → k = l

instance : DecidablePred SAW := fun c => by unfold SAW; infer_instance

def decode (v : Fin 4 → ℤ) : Fin 8 :=
  if v = dir 0 then 0 else if v = dir 1 then 1 else if v = dir 2 then 2 else if v = dir 3 then 3
  else if v = dir 4 then 4 else if v = dir 5 then 5 else if v = dir 6 then 6 else 7

lemma decode_dir : ∀ k : Fin 8, decode (dir k) = k := by decide

def delta {n : ℕ} (w : Fin 4 → GridPt n) (i : Fin 3) (j : Fin 4) : ℤ :=
  (w i.succ j : ℤ) - w i.castSucc j

def code {n : ℕ} (w : Fin 4 → GridPt n) : Tri :=
  (decode (delta w 0), decode (delta w 1), decode (delta w 2))

lemma adj_iff {n : ℕ} (p q : GridPt n) :
    Adj p q ↔ ∃ k : Fin 8, ∀ j, (q j : ℤ) = p j + dir k j := by
  constructor
  · rintro ⟨j, hs, hr⟩
    rcases hs with hs | hs
    · refine ⟨⟨2 * j.val, by omega⟩, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [dir, hs]
      · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [dir, hr i hij]; omega
    · refine ⟨⟨2 * j.val + 1, by omega⟩, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [dir, hs]; omega
      · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [dir, hr i hij]; omega
  · rintro ⟨k, hk⟩
    refine ⟨⟨k.val / 2, by omega⟩, ?_, fun i hi => ?_⟩
    · have := hk ⟨k.val / 2, by omega⟩
      simp only [dir, if_true] at this
      split_ifs at this with h
      · left; exact this
      · right; linarith
    · have := hk i
      have hne : i.val ≠ k.val / 2 := fun h => hi (Fin.ext h)
      simp only [dir, hne, if_false, add_zero] at this
      exact Fin.ext (by exact_mod_cast this)

lemma off_succ (c : Tri) (i : Fin 3) (j : Fin 4) :
    off c i.succ j = off c i.castSucc j + dir (stp c i) j := by
  fin_cases i <;> simp [off, stp]

lemma off_zero (c : Tri) (j : Fin 4) : off c 0 j = 0 := by simp [off]

lemma chain_off {n : ℕ} (w : Fin 4 → GridPt n) (c : Tri)
    (h : ∀ i : Fin 3, ∀ j, (w i.succ j : ℤ) = w i.castSucc j + dir (stp c i) j) :
    ∀ k j, (w k j : ℤ) = w 0 j + off c k j := by
  intro k j
  have h0 := h 0 j; have h1 := h 1 j; have h2 := h 2 j
  fin_cases k <;> simp [off, stp] at h0 h1 h2 ⊢ <;> linarith

lemma walk_steps {n : ℕ} (w : Fin 4 → GridPt n) (hw : w ∈ walks n) :
    ∀ i : Fin 3, ∀ j, (w i.succ j : ℤ) = w i.castSucc j + dir (stp (code w) i) j := by
  intro i
  have ha := ((Finset.mem_filter.1 hw).2.1 i)
  obtain ⟨k, hk⟩ := (adj_iff _ _).1 ha
  have hd : delta w i = dir k := by
    funext j; simp [delta, hk j]
  have hs : stp (code w) i = k := by
    have : stp (code w) i = decode (delta w i) := by fin_cases i <;> rfl
    rw [this, hd, decode_dir]
  intro j; rw [hs]; exact hk j

def V (n : ℕ) (c : Tri) (s : GridPt n) : Prop :=
  ∀ k j, 0 ≤ (s j : ℤ) + off c k j ∧ (s j : ℤ) + off c k j < n

instance (n : ℕ) (c : Tri) : DecidablePred (V n c) := fun s => by unfold V; infer_instance

lemma fiber_card (n : ℕ) (c : Tri) :
    ((walks n).filter (fun w => code w = c)).card =
      if SAW c then (Finset.univ.filter (V n c)).card else 0 := by
  split_ifs with hc
  · refine Finset.card_bij (fun w _ => w 0) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw1, hc1⟩ := Finset.mem_filter.1 hw
      have hst := walk_steps w hw1
      rw [hc1] at hst
      have hof := chain_off w _ hst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V]
      intro k j
      rw [← hof k j]; exact ⟨by positivity, by exact_mod_cast (w k j).isLt⟩
    · intro w hw w' hw' h0
      obtain ⟨hw1, hc1⟩ := Finset.mem_filter.1 hw
      obtain ⟨hw1', hc1'⟩ := Finset.mem_filter.1 hw'
      have hst := walk_steps w hw1
      have hst' := walk_steps w' hw1'
      rw [hc1] at hst
      rw [hc1'] at hst'
      have hof := chain_off w _ hst
      have hof' := chain_off w' _ hst'
      funext k j
      apply Fin.ext
      have := hof k j; have := hof' k j
      have : (w 0 j : ℤ) = w' 0 j := by rw [h0]
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hs
      let w : Fin 4 → GridPt n := fun k j =>
        ⟨((s j : ℤ) + off c k j).toNat, by have := hs k j; omega⟩
      have hwv : ∀ k j, (w k j : ℤ) = s j + off c k j := by
        intro k j; have := hs k j; simp [w]; omega
      have hst : ∀ i : Fin 3, ∀ j, (w i.succ j : ℤ) = w i.castSucc j + dir (stp c i) j := by
        intro i j; rw [hwv, hwv, off_succ]; ring
      have hmem : w ∈ walks n := by
        simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i => (adj_iff _ _).2 ⟨stp c i, hst i⟩, fun k l hkl => hc k l ?_⟩
        funext j
        have := congrArg (fun p => (p j : ℤ)) hkl
        simp only [hwv] at this; linarith
      have hcode : code w = c := by
        have hd : ∀ i, delta w i = dir (stp c i) := by
          intro i; funext j; simp only [delta, hst i j]; ring
        simp only [code, hd, decode_dir]; rfl
      refine ⟨w, Finset.mem_filter.2 ⟨hmem, hcode⟩, ?_⟩
      funext j; apply Fin.ext
      have := hwv 0 j; rw [off_zero] at this; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcw
    apply hc
    intro k l hkl
    have hof := chain_off w _ (walk_steps w hw)
    rw [hcw] at hof
    apply (Finset.mem_filter.1 hw).2.2
    funext j; apply Fin.ext
    have := hof k j; have := hof l j; have := congrFun hkl j
    omega

def windowEquiv (n a b : ℕ) :
    {x : Fin n // a ≤ x.val ∧ x.val + b < n} ≃ Fin (n - (a + b)) where
  toFun x := ⟨x.1.val - a, by have h := x.2; omega⟩
  invFun y := ⟨⟨y.val + a, by have h := y.2; omega⟩, by
    have h := y.2
    refine ⟨?_, ?_⟩
    · show a ≤ y.val + a; omega
    · show y.val + a + b < n; omega⟩
  left_inv x := by
    have h2 : a ≤ x.1.val ∧ x.1.val + b < n := x.2
    apply Subtype.ext; apply Fin.ext
    show x.1.val - a + a = x.1.val; omega
  right_inv y := by
    apply Fin.ext
    show y.val + a - a = y.val; omega

lemma card_window (n a b : ℕ) :
    (Finset.univ.filter (fun x : Fin n => a ≤ x.val ∧ x.val + b < n)).card = n - (a + b) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (windowEquiv n a b)]
  simp

lemma card_coord (n : ℕ) (o : Fin 4 → ℤ) (h0 : o 0 = 0) :
    (Finset.univ.filter (fun x : Fin n => ∀ k, 0 ≤ (x : ℤ) + o k ∧ (x : ℤ) + o k < n)).card
      = n - (hiO o - loO o).toNat := by
  have hlo : loO o ≤ 0 := by simp only [loO, h0]; omega
  have hhi : 0 ≤ hiO o := by simp only [hiO, h0]; omega
  have e : (Finset.univ.filter (fun x : Fin n => ∀ k, 0 ≤ (x : ℤ) + o k ∧ (x : ℤ) + o k < n)) =
      Finset.univ.filter (fun x : Fin n => (-loO o).toNat ≤ x.val ∧ x.val + (hiO o).toNat < n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3
      simp only [hiO, loO] at *
      omega
    · intro h k
      have : loO o ≤ o k ∧ o k ≤ hiO o := by
        fin_cases k <;> simp [hiO, loO]
      omega
  rw [e, card_window]; omega

lemma card_V (n : ℕ) (c : Tri) :
    (Finset.univ.filter (V n c)).card = ∏ j, (n - span c j) := by
  have e : Finset.univ.filter (V n c) = Fintype.piFinset (fun j =>
      Finset.univ.filter (fun x : Fin n => ∀ k, 0 ≤ (x : ℤ) + off c k j ∧ (x : ℤ) + off c k j < n)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, V]
    exact ⟨fun h j k => h k j, fun h k j => h j k⟩
  rw [e, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [card_coord n (fun k => off c k j) (off_zero c j)]; rfl

def F : Finset Tri := Finset.univ.filter SAW

lemma card_walks (n : ℕ) : (walks n).card = ∑ c ∈ F, ∏ j, (n - span c j) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := code) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [fiber_card, card_V, F, Finset.sum_filter]

def e1 (a b c d : ℕ) : ℕ := a + b + c + d
def e2 (a b c d : ℕ) : ℕ := a * b + a * c + a * d + b * c + b * d + c * d
def e3 (a b c d : ℕ) : ℕ := a * b * c + a * b * d + a * c * d + b * c * d
def e4 (a b c d : ℕ) : ℕ := a * b * c * d

lemma poly4 (x : ℤ) (a b c d : ℕ) :
    (x - a) * (x - b) * (x - c) * (x - d) =
      x ^ 4 - (e1 a b c d : ℤ) * x ^ 3 + (e2 a b c d : ℤ) * x ^ 2 - (e3 a b c d : ℤ) * x
        + (e4 a b c d : ℤ) := by
  simp only [e1, e2, e3, e4]; push_cast; ring

lemma span_le : ∀ c : Tri, ∀ j : Fin 4, span c j ≤ 3 := by decide +kernel

lemma sums_F :
    (F.card : ℤ) = 392 ∧
    (∑ c ∈ F, (e1 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ)) = 1128 ∧
    (∑ c ∈ F, (e2 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ)) = 912 ∧
    (∑ c ∈ F, (e3 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ)) = 192 ∧
    (∑ c ∈ F, (e4 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ)) = 0 := by
  decide +kernel

lemma count_poly (m : ℕ) :
    ((∑ c ∈ F, ∏ j, (m + 3 - span c j) : ℕ) : ℤ) =
      392 * ((m + 3 : ℕ) : ℤ) ^ 4 - 1128 * ((m + 3 : ℕ) : ℤ) ^ 3 + 912 * ((m + 3 : ℕ) : ℤ) ^ 2
        - 192 * ((m + 3 : ℕ) : ℤ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sums_F
  have e : ∀ c ∈ F, ((∏ j, (m + 3 - span c j) : ℕ) : ℤ) =
      ((m + 3 : ℕ) : ℤ) ^ 4 - (e1 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ) * ((m + 3 : ℕ) : ℤ) ^ 3
        + (e2 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ) * ((m + 3 : ℕ) : ℤ) ^ 2
        - (e3 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ) * ((m + 3 : ℕ) : ℤ)
        + (e4 (span c 0) (span c 1) (span c 2) (span c 3) : ℤ) := by
    intro c _
    rw [← poly4, Nat.cast_prod, Fin.prod_univ_four]
    have := span_le c
    rw [Nat.cast_sub (by have := this 0; omega), Nat.cast_sub (by have := this 1; omega),
      Nat.cast_sub (by have := this 2; omega), Nat.cast_sub (by have := this 3; omega)]
  rw [Nat.cast_sum, Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul]
  rw [h0, h1, h2, h3, h4]; ring

lemma list_poly (L : List Profile) (m : ℕ) (h : L.all fun w => w.2 ≤ 3) :
    (L.map (placed (m + 3))).sum =
      (L.map fun w => (w.1 : ℤ)).sum * ((m + 3 : ℕ) : ℤ) ^ 4
        - (L.map fun w => (w.1 : ℤ) * (e1 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum * ((m + 3 : ℕ) : ℤ) ^ 3
        + (L.map fun w => (w.1 : ℤ) * (e2 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum * ((m + 3 : ℕ) : ℤ) ^ 2
        - (L.map fun w => (w.1 : ℤ) * (e3 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum * ((m + 3 : ℕ) : ℤ)
        + (L.map fun w => (w.1 : ℤ) * (e4 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons]
    rw [ih h.2]
    have hh := h.1
    simp [Prod.le_def] at hh
    obtain ⟨ha, hb, hc, hd⟩ := hh
    have hw : placed (m + 3) w = (w.1 : ℤ) * ((((m + 3 : ℕ) : ℤ) - (w.2.1 : ℤ)) * (((m + 3 : ℕ) : ℤ) - (w.2.2.1 : ℤ))
        * (((m + 3 : ℕ) : ℤ) - ((w.2.2.2).1 : ℤ)) * (((m + 3 : ℕ) : ℤ) - ((w.2.2.2).2 : ℤ))) := by
      simp only [placed]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      ring
    rw [hw, poly4]; ring

lemma sums_shapes :
    (shapes.map fun w => (w.1 : ℤ)).sum = 392 ∧
    (shapes.map fun w => (w.1 : ℤ) * (e1 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum = 1128 ∧
    (shapes.map fun w => (w.1 : ℤ) * (e2 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum = 912 ∧
    (shapes.map fun w => (w.1 : ℤ) * (e3 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum = 192 ∧
    (shapes.map fun w => (w.1 : ℤ) * (e4 w.2.1 w.2.2.1 (w.2.2.2).1 (w.2.2.2).2 : ℤ)).sum = 0 := by
  decide +kernel

lemma seq_poly (m : ℕ) :
    sequence (m + 3) =
      392 * ((m + 3 : ℕ) : ℤ) ^ 4 - 1128 * ((m + 3 : ℕ) : ℤ) ^ 3 + 912 * ((m + 3 : ℕ) : ℤ) ^ 2
        - 192 * ((m + 3 : ℕ) : ℤ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sums_shapes
  show (shapes.map (placed (m + 3))).sum = _
  rw [list_poly shapes m (by decide +kernel), h0, h1, h2, h3, h4]; ring

theorem count_eq (n : ℕ) : ((walks n).card : ℤ) = sequence n := by
  rw [card_walks]
  rcases n with _ | _ | _ | m
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [count_poly m, seq_poly m]

theorem count_formula (n : ℕ) (hn : 3 ≤ n) :
    ((walks n).card : ℤ) = 392 * (n : ℤ) ^ 4 - 1128 * (n : ℤ) ^ 3 + 912 * (n : ℤ) ^ 2 - 192 * (n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_walks, count_poly m]

end OMA.P_oeis_a188787_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188787_c2.main :=
  ⟨OMA.P_oeis_a188787_c2.Parent.parent_part, OMA.P_oeis_a188787_c2.count_eq,
    OMA.P_oeis_a188787_c2.count_formula⟩
