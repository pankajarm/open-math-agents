import OMAStatements.S_mo_129058
import Mathlib

namespace OMA_H_O
open OMA.S_mo_129058

lemma back_pos {w : ℕ} (J β : ℝ) (b : Fields w) :
    ∀ (n t : ℕ) (a : Option (Row w)), 0 < back J β b n t a := by
  intro n
  induction n with
  | zero => intro t a; simp [back]
  | succ n ih =>
    intro t a
    rw [back]
    exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _) (ih _ _)) Finset.univ_nonempty

lemma above_zero {n w : ℕ} (a : Option (Row w)) (x : Grid (n + 1) w) :
    above a x 0 = a := rfl

lemma above_succ {n w : ℕ} (a : Option (Row w)) (s : Row w) (y : Grid n w) (i : Fin n) :
    above a (Fin.cons s y : Grid (n + 1) w) i.succ = above (some s) y i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

noncomputable def G {w : ℕ} (J β : ℝ) (b : Fields w) (n t : ℕ) (a : Option (Row w))
    (x : Grid n w) : ℝ :=
  ∏ i : Fin n, Real.exp (-β * rowEnergy J (b (t + i.val)) (above a x i) (x i))

lemma G_cons {w : ℕ} (J β : ℝ) (b : Fields w) (n t : ℕ) (a : Option (Row w))
    (s : Row w) (y : Grid n w) :
    G J β b (n + 1) t a (Fin.cons s y : Grid (n + 1) w) =
      Real.exp (-β * rowEnergy J (b t) a s) * G J β b n (t + 1) (some s) y := by
  unfold G
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [above_succ, Fin.cons_succ, Fin.val_succ, show t + (i.val + 1) = t + 1 + i.val by omega]

lemma back_eq {w : ℕ} (J β : ℝ) (b : Fields w) :
    ∀ (n t : ℕ) (a : Option (Row w)), back J β b n t a = ∑ x : Grid n w, G J β b n t a x := by
  intro n
  induction n with
  | zero => intro t a; simp [back, G]
  | succ n ih =>
    intro t a
    rw [back, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Row w)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (G_cons J β b n t a s y).symm

lemma tele {w : ℕ} (J β : ℝ) (b : Fields w) :
    ∀ (n t : ℕ) (a : Option (Row w)) (x : Grid n w),
      ∏ i : Fin n, (Real.exp (-β * rowEnergy J (b (t + i.val)) (above a x i) (x i)) *
        back J β b (n - (i.val + 1)) (t + i.val + 1) (some (x i)) /
        back J β b (n - i.val) (t + i.val) (above a x i)) =
      G J β b n t a x / back J β b n t a := by
  intro n
  induction n with
  | zero => intro t a x; simp [back, G]
  | succ n ih =>
    intro t a x
    obtain ⟨s, y, rfl⟩ : ∃ (s : Row w) (y : Grid n w), x = (Fin.cons s y : Grid (n + 1) w) :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [G_cons, Fin.prod_univ_succ]
    have h2 := ih (t + 1) (some s) y
    have h3 : ∀ i : Fin n,
        (Real.exp (-β * rowEnergy J (b (t + i.succ.val))
          (above a (Fin.cons s y : Grid (n + 1) w) i.succ)
          ((Fin.cons s y : Grid (n + 1) w) i.succ)) *
        back J β b (n + 1 - (i.succ.val + 1)) (t + i.succ.val + 1)
          (some ((Fin.cons s y : Grid (n + 1) w) i.succ)) /
        back J β b (n + 1 - i.succ.val) (t + i.succ.val)
          (above a (Fin.cons s y : Grid (n + 1) w) i.succ)) =
        (Real.exp (-β * rowEnergy J (b (t + 1 + i.val)) (above (some s) y i) (y i)) *
        back J β b (n - (i.val + 1)) (t + 1 + i.val + 1) (some (y i)) /
        back J β b (n - i.val) (t + 1 + i.val) (above (some s) y i)) := by
      intro i
      rw [above_succ, Fin.cons_succ, Fin.val_succ, show t + (i.val + 1) = t + 1 + i.val by omega,
        show n + 1 - (i.val + 1 + 1) = n - (i.val + 1) by omega,
        show n + 1 - (i.val + 1) = n - i.val by omega]
    rw [Finset.prod_congr rfl fun i _ => h3 i, h2, above_zero, Fin.cons_zero]
    have p := (back_pos J β b n (t + 1) (some s)).ne'
    have q := (back_pos J β b (n + 1) t a).ne'
    simp only [Fin.val_zero, add_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel]
    field_simp

lemma G_ham {h w : ℕ} (J β : ℝ) (b : Fields w) (x : Grid h w) :
    G J β b h 0 none x = Real.exp (-β * hamiltonian J b x) := by
  unfold G hamiltonian
  rw [Finset.mul_sum, Real.exp_sum]
  simp only [zero_add]

lemma mass {h w : ℕ} (J β : ℝ) (b : Fields w) (x : Grid h w) :
    sampleMass J β b x = Real.exp (-β * hamiltonian J b x) /
          ∑ y : Grid h w, Real.exp (-β * hamiltonian J b y) := by
  have h1 := tele J β b h 0 none x
  rw [back_eq] at h1
  simp only [G_ham, zero_add] at h1
  exact h1

end OMA_H_O

open OMA.S_mo_129058 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_129058.main := by
  intro h w J β b
  refine ⟨by simp [Fintype.card_option], fun i a => ⟨fun s => ?_, ?_⟩, ?_, mass J β b⟩
  · exact div_pos (mul_pos (Real.exp_pos _) (back_pos _ _ _ _ _ _)) (back_pos _ _ _ _ _ _)
  · unfold transition
    rw [← Finset.sum_div, div_eq_one_iff_eq (back_pos _ _ _ _ _ _).ne',
      show h - i.val = (h - (i.val + 1)) + 1 by omega, back]
  · simp only [mass]
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
