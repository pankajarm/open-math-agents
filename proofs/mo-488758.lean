import OMAStatements.S_mo_488758
import Mathlib
namespace W196M

open OMA.S_mo_488758

def len : FreeMagma Unit → ℕ
  | FreeMagma.of _ => 1
  | FreeMagma.mul a b => len a + len b

def depth : FreeMagma Unit → ℕ
  | FreeMagma.of _ => 0
  | FreeMagma.mul a b => max (depth a) (depth b) + 1

lemma len_pos (t : FreeMagma Unit) : 1 ≤ len t := by
  induction t using FreeMagma.rec with
  | of u => simp [len]
  | mul a b iha ihb => simp only [len]; omega

lemma len_mul (a b : FreeMagma Unit) : len (a * b) = len a + len b := rfl

lemma depth_mul (a b : FreeMagma Unit) : depth (a * b) = max (depth a) (depth b) + 1 := rfl

def stepA : Bool × FreeMagma Unit → FreeMagma Unit → FreeMagma Unit
  | (true, s), w => w * s
  | (false, s), w => s * w

def app : List (Bool × FreeMagma Unit) → FreeMagma Unit → FreeMagma Unit
  | [], w => w
  | s :: c, w => stepA s (app c w)

def cl : List (Bool × FreeMagma Unit) → ℕ
  | [] => 0
  | s :: c => len s.2 + cl c

lemma app_append (c1 c2 : List (Bool × FreeMagma Unit)) (w : FreeMagma Unit) :
    app (c1 ++ c2) w = app c1 (app c2 w) := by
  induction c1 with
  | nil => rfl
  | cons s c ih => simp [app, ih]

lemma eval_mul {M : Type} [Mul M] (x : M) (a b : FreeMagma Unit) :
    eval x (a * b) = eval x a * eval x b := by
  simp [eval, map_mul]

lemma eval_app_congr {M : Type} [Mul M] (x : M) (c : List (Bool × FreeMagma Unit))
    (w w' : FreeMagma Unit) (h : eval x w = eval x w') :
    eval x (app c w) = eval x (app c w') := by
  induction c with
  | nil => simpa [app]
  | cons s c ih =>
    obtain ⟨b, s⟩ := s
    cases b <;> simp [app, stepA, eval_mul, ih]

lemma len_app (c : List (Bool × FreeMagma Unit)) (w : FreeMagma Unit) :
    len (app c w) = len w + cl c := by
  induction c with
  | nil => simp [app, cl]
  | cons s c ih =>
    obtain ⟨b, s⟩ := s
    cases b <;> simp [app, stepA, len_mul, cl, ih] <;> omega

lemma cl_pos (c : List (Bool × FreeMagma Unit)) (h : c ≠ []) : 1 ≤ cl c := by
  cases c with
  | nil => exact absurd rfl h
  | cons s c => have := len_pos s.2; simp only [cl]; omega

lemma depth_finite (k : ℕ) : {t : FreeMagma Unit | depth t ≤ k}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton (FreeMagma.of ())).subset
    intro t ht
    cases t with
    | of u => simp
    | mul a b => simp [depth] at ht
  | succ k ih =>
    apply ((Set.finite_singleton (FreeMagma.of ())).union (ih.image2 (· * ·) ih)).subset
    intro t ht
    cases t with
    | of u => simp
    | mul a b =>
      right
      simp only [Set.mem_setOf_eq, depth] at ht
      exact ⟨a, by simp only [Set.mem_setOf_eq]; omega, b, by simp only [Set.mem_setOf_eq]; omega, rfl⟩

lemma decomp (j : ℕ) : ∀ t : FreeMagma Unit, j ≤ depth t →
    ∃ c w, c.length = j ∧ app c w = t := by
  induction j with
  | zero => intro t _; exact ⟨[], t, rfl, rfl⟩
  | succ j ih =>
    intro t ht
    cases t with
    | of u => simp [depth] at ht
    | mul a b =>
      simp only [depth] at ht
      rcases le_total (depth b) (depth a) with h | h
      · obtain ⟨c, w, hc, hw⟩ := ih a (by omega)
        exact ⟨(true, b) :: c, w, by simp [hc], by simp [app, stepA, hw]⟩
      · obtain ⟨c, w, hc, hw⟩ := ih b (by omega)
        exact ⟨(false, a) :: c, w, by simp [hc], by simp [app, stepA, hw]⟩

lemma eval_one_mult (q : ℕ) (t : FreeMagma Unit) :
    eval (Multiplicative.ofAdd (1 : ZMod q)) t = Multiplicative.ofAdd ((len t : ℕ) : ZMod q) := by
  induction t using FreeMagma.rec with
  | of u => simp [eval, len, FreeMagma.lift_of]
  | mul a b iha ihb =>
    rw [FreeMagma.mul_eq, eval_mul, iha, ihb, len_mul]
    simp [← ofAdd_add]

end W196M

open W196M in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  intro M _ _ x m hS
  classical
  haveI : Fintype M := Fintype.ofFinite M
  set n := Fintype.card M
  obtain ⟨t, htS, htd⟩ := (hS.diff (depth_finite n)).nonempty
  simp only [Set.mem_setOf_eq, not_le] at htS htd
  obtain ⟨c, w, hc, hcw⟩ := decomp n t htd.le
  let v : Fin (n + 1) → M := fun i => OMA.S_mo_488758.eval x (app (c.drop i) w)
  obtain ⟨i0, j0, hij0, hv0⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp [n])
  obtain ⟨i, j, hij, hv⟩ : ∃ i j : ℕ, i < j ∧ j ≤ n ∧
      OMA.S_mo_488758.eval x (app (c.drop i) w) = OMA.S_mo_488758.eval x (app (c.drop j) w) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij0) with h | h
    · exact ⟨i0, j0, h, by omega, hv0⟩
    · exact ⟨j0, i0, h, by omega, hv0.symm⟩
  obtain ⟨hjn, hv⟩ := hv
  set c1 := c.take i
  set c2 := (c.drop i).take (j - i)
  set u := app (c.drop j) w
  have hdrop : c.drop i = c2 ++ c.drop j := by
    rw [← List.take_append_drop (j - i) (c.drop i), List.drop_drop]
    congr 2
    omega
  have hc2 : c2 ≠ [] := by
    intro h
    have : c2.length = 0 := by simp [h]
    simp [c2, hc] at this
    omega
  have hd : 1 ≤ cl c2 := cl_pos c2 hc2
  have ht : t = app c1 (app c2 u) := by
    rw [← hcw]
    conv_lhs => rw [← List.take_append_drop i c, app_append, hdrop, app_append]
  have hloop : OMA.S_mo_488758.eval x (app c2 u) = OMA.S_mo_488758.eval x u := by
    rw [← hv, hdrop, app_append]
  set P : ℕ → FreeMagma Unit := fun k => app c1 ((app c2)^[k] u)
  have hPe : ∀ k, OMA.S_mo_488758.eval x ((app c2)^[k] u) = OMA.S_mo_488758.eval x u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hloop]
      exact eval_app_congr x c2 _ _ ih
  have hPm : ∀ k, OMA.S_mo_488758.eval x (P k) = m := by
    intro k
    rw [← htS, ht]
    simp only [P]
    rw [eval_app_congr x c1 _ _ (hPe k), eval_app_congr x c1 _ (app c2 u) hloop.symm]
  set d := cl c2
  set A := len (app c1 u)
  have hPl : ∀ k, len (P k) = A + k * d := by
    intro k
    have : len ((app c2)^[k] u) = len u + k * d := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', len_app, ih]; ring
    simp only [P, A, len_app, this]; ring
  haveI : NeZero (2 * d) := ⟨by omega⟩
  have hinj : ∀ f : ℕ → ℕ, Function.Injective f → Function.Injective (fun k => P (f k)) := by
    intro f hf a b hab
    have := congrArg len hab
    simp only [hPl] at this
    apply hf
    have h2 : f a * d = f b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  have hzero : ((2 * d : ℕ) : ZMod (2 * d)) = 0 := ZMod.natCast_self _
  refine ⟨Multiplicative (ZMod (2 * d)), inferInstance, inferInstance,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd (A : ZMod (2 * d)),
    Multiplicative.ofAdd ((A + d : ℕ) : ZMod (2 * d)), ?_, ?_, ?_⟩
  · intro h
    have h' : ((A : ℕ) : ZMod (2 * d)) = ((A + d : ℕ) : ZMod (2 * d)) := Multiplicative.ofAdd.injective h
    push_cast at h'
    have h3 : ((d : ℕ) : ZMod (2 * d)) = 0 := by
      have := congrArg (fun z => z - (A : ZMod (2 * d))) h'
      simpa using this.symm
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  · apply Set.Infinite.mono _ (Set.infinite_range_of_injective (hinj (fun k => 2 * k) (by intro a b h; simpa using h)))
    rintro _ ⟨k, rfl⟩
    refine ⟨hPm _, ?_⟩
    rw [eval_one_mult, hPl]
    congr 1
    have : A + 2 * k * d = A + k * (2 * d) := by ring
    rw [this]
    push_cast
    rw [show ((2 : ZMod (2 * d)) * (d : ZMod (2 * d))) = ((2 * d : ℕ) : ZMod (2 * d)) by push_cast; rfl, hzero]
    ring
  · apply Set.Infinite.mono _ (Set.infinite_range_of_injective (hinj (fun k => 2 * k + 1) (by intro a b h; simpa using h)))
    rintro _ ⟨k, rfl⟩
    refine ⟨hPm _, ?_⟩
    rw [eval_one_mult, hPl]
    congr 1
    have : A + (2 * k + 1) * d = (A + d) + k * (2 * d) := by ring
    rw [this]
    push_cast
    rw [show ((2 : ZMod (2 * d)) * (d : ZMod (2 * d))) = ((2 * d : ℕ) : ZMod (2 * d)) by push_cast; rfl, hzero]
    ring

