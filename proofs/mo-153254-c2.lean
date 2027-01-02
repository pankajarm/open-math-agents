import OMAStatements.S_mo_153254_c2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

open OMA.S_mo_153254_c2

theorem OMA.solution : type_of% @OMA.S_mo_153254_c2.main := by
  intro O _ N nz pos mul bound
  have crit : ∀ (I : Type) (A : I → O) (D : I → Nat), (∀ i, 0 < D i) →
      (∀ i, ∃ u v : O, u * A i + v * D i = 1) →
      (clears A D ↔ ∃ B, ∀ i, D i ≤ B) := by
    intro I A D hD hA
    constructor
    · rintro ⟨c,hc,h⟩
      refine ⟨N c, ?_⟩
      intro i
      obtain ⟨u,v,hu⟩ := hA i
      obtain ⟨y,hy⟩ := h i
      have he : c = (D i : O) * (u * y + v * c) := by
        calc
          c = (u * A i + v * D i) * c := by rw [hu,one_mul]
          _ = u * (c * A i) + D i * (v * c) := by ring
          _ = _ := by rw [hy]; ring
      apply le_trans (bound (D i))
      apply Nat.le_of_dvd (pos c hc)
      exact ⟨N (u * y + v * c), by rw [← mul, ← he]⟩
    · rintro ⟨B,hB⟩
      refine ⟨(B.factorial : O), ?_, ?_⟩
      · intro he
        have h := bound B.factorial
        rw [he,nz] at h
        exact (Nat.not_le_of_gt (Nat.factorial_pos B)) h
      · intro i
        obtain ⟨w,hw⟩ := Nat.dvd_factorial (hD i) (hB i)
        exact ⟨(w : O) * A i, by rw [hw,Nat.cast_mul,mul_assoc]⟩
  refine ⟨crit,?_⟩
  intro p hp
  refine ⟨fun n => ?_, ?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  · intro k m n h
    rw [pow_succ']
    exact (h.mul_left' p).add_right 1
  · intro S hS hclear
    obtain ⟨B,hB⟩ := (crit _ _ _ (fun i => Nat.succ_pos _) (fun i =>
      ⟨1,0,by simp⟩)).mp hclear
    obtain ⟨n,hn,big⟩ := hS B
    have low : n ≤ p*n := Nat.le_mul_of_pos_left _ (by omega)
    have upper : p*n + 1 ≤ B := hB ⟨n,hn⟩
    omega
