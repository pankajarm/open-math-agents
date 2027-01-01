import OMAStatements.S_wp_telescope_conjecture_c2
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Logic.Function.Iterate

open OMA.S_wp_telescope_conjecture_c2

theorem OMA.solution : type_of% @OMA.S_wp_telescope_conjecture_c2.main := by
  intro R inst v H hz K n h0 h1 hm hoff hn detect
  let q := Quot.mk (step v)
  have jump (d : ℕ) (r : R) (k : ℕ) :
      q (d,r) = q (d+k, v^k*r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply ih.trans
      apply Quot.sound
      unfold step
      simp [pow_succ', mul_assoc, Nat.add_assoc]
  have nil : (∃ k : ℕ, v^k = 0) → Subsingleton (Quot (step v)) := by
    rintro ⟨k, hk⟩
    have eq0 (d : ℕ) (r : R) : q (d,r) = q (0,0) := by
      exact (jump d r k).trans (by simpa [hk] using (jump 0 0 (d+k)).symm)
    constructor
    intro a b
    induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b => exact (eq0 a.1 a.2).trans (eq0 b.1 b.2).symm
  have van : Subsingleton (Quot (step v)) → ∀ x : H n, x = 0 := by
    intro h x
    have hzero : K n v 0 = 0 := by
      simpa [h0] using (hm n v 0 0).symm
    let test : Quot (step v) → Prop := Quot.lift (fun a => K n a.2 x = 0) (by
      intro a b hab
      change b = (a.1+1, v*a.2) at hab
      subst b
      change (K n a.2 x = 0) = (K n (v*a.2) x = 0)
      rw [hm]
      exact propext ⟨fun e => by rw [e, hzero], fun e => hn.1 (e.trans hzero.symm)⟩)
    have he : test (q (0,1)) := by
      rw [h.elim (q (0,1)) (q (0,0))]
      exact h0 n x
    exact (h1 n x).symm.trans he
  have imp : (∀ x : H n, x = 0) → ∃ k : ℕ, v^k = 0 := by
    intro hz'
    apply detect
    intro i
    by_cases e : i = n
    · subst i
      exact ⟨1, fun x => hz' _⟩
    exact hoff i e
  exact ⟨⟨fun h => imp (van h), nil⟩, ⟨van, fun h => nil (imp h)⟩⟩
