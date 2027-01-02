import OMAStatements.S_mo_446284_c2
import Mathlib

namespace C2Lucas3

open OMA.S_mo_446284_c2

/-- Two sequences in a ring obeying the same order three recurrence and agreeing on the first
three terms agree everywhere. -/
theorem three_unique {A : Type} [Ring A] (a b c : A) {u v : ℕ → A}
    (hu : ∀ n, u (n + 3) = a * u (n + 2) - b * u (n + 1) + c * u n)
    (hv : ∀ n, v (n + 3) = a * v (n + 2) - b * v (n + 1) + c * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : ∀ n, u n = v n := by
  have key : ∀ n, u n = v n ∧ u (n + 1) = v (n + 1) ∧ u (n + 2) = v (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [hu k, hv k, ih.1, ih.2.1, ih.2.2]
  exact fun n => (key n).1

theorem hh_sol (P Q R : ℤ) : IsSol P Q R (hh P Q R) := fun _ => rfl

theorem pp_sol (P Q R : ℤ) : IsSol P Q R (pp P Q R) := fun _ => rfl

theorem uu_sol (P Q R : ℤ) : IsSol P Q R (uu P Q R) := by
  intro n
  cases n with
  | zero =>
    show hh P Q R 2 = P * hh P Q R 1 - Q * hh P Q R 0 + R * 0
    rw [show hh P Q R 2 = P ^ 2 - Q from rfl, show hh P Q R 1 = P from rfl,
      show hh P Q R 0 = 1 from rfl]
    ring
  | succ k => exact hh_sol P Q R k

theorem ww_sol (P Q R : ℤ) : IsSol P Q R (ww P Q R) := by
  intro n
  match n with
  | 0 =>
    show hh P Q R 1 = P * hh P Q R 0 - Q * 0 + R * 0
    rw [show hh P Q R 1 = P from rfl, show hh P Q R 0 = 1 from rfl]
    ring
  | 1 =>
    show hh P Q R 2 = P * hh P Q R 1 - Q * hh P Q R 0 + R * 0
    rw [show hh P Q R 2 = P ^ 2 - Q from rfl, show hh P Q R 1 = P from rfl,
      show hh P Q R 0 = 1 from rfl]
    ring
  | k + 2 => exact hh_sol P Q R k

/-- The sum of two solutions is a solution. -/
theorem sol_add {P Q R : ℤ} {u v : ℕ → ℤ} (hu : IsSol P Q R u) (hv : IsSol P Q R v) :
    IsSol P Q R (fun n => u n + v n) := by
  intro n
  show u (n + 3) + v (n + 3) = _
  rw [hu n, hv n]; ring

/-- An integer multiple of a solution is a solution. -/
theorem sol_smul {P Q R : ℤ} (a : ℤ) {u : ℕ → ℤ} (hu : IsSol P Q R u) :
    IsSol P Q R (fun n => a * u n) := by
  intro n
  show a * u (n + 3) = _
  rw [hu n]; ring

/-- A shift of a solution is a solution. -/
theorem sol_shift {P Q R : ℤ} {u : ℕ → ℤ} (hu : IsSol P Q R u) :
    IsSol P Q R (fun n => u (n + 1)) := fun n => hu (n + 1)

end C2Lucas3

open OMA.S_mo_446284_c2 C2Lucas3

theorem OMA.solution : type_of% @OMA.S_mo_446284_c2.main := by
  classical
  intro P Q R
  refine ⟨⟨hh_sol P Q R, uu_sol P Q R, ww_sol P Q R, pp_sol P Q R⟩, ?_, ?_, ?_, ?_⟩
  · -- the power sums of any triple of roots of g
    intro A _ x y z hx hq hr
    have hx3 : x ^ 3 = (P : A) * x ^ 2 - (Q : A) * x + (R : A) := by
      rw [← hx, ← hq, ← hr]; ring
    have hy3 : y ^ 3 = (P : A) * y ^ 2 - (Q : A) * y + (R : A) := by
      rw [← hx, ← hq, ← hr]; ring
    have hz3 : z ^ 3 = (P : A) * z ^ 2 - (Q : A) * z + (R : A) := by
      rw [← hx, ← hq, ← hr]; ring
    refine three_unique (P : A) (Q : A) (R : A) ?_ ?_ ?_ ?_ ?_
    · intro n
      have := congrArg (fun t : ℤ => ((t : ℤ) : A)) (pp_sol P Q R n)
      push_cast at this
      simpa using this
    · intro n
      have hxx : x ^ (n + 3) = (P : A) * x ^ (n + 2) - (Q : A) * x ^ (n + 1) + (R : A) * x ^ n := by
        have : x ^ (n + 3) = x ^ n * x ^ 3 := by ring
        rw [this, hx3]; ring
      have hyy : y ^ (n + 3) = (P : A) * y ^ (n + 2) - (Q : A) * y ^ (n + 1) + (R : A) * y ^ n := by
        have : y ^ (n + 3) = y ^ n * y ^ 3 := by ring
        rw [this, hy3]; ring
      have hzz : z ^ (n + 3) = (P : A) * z ^ (n + 2) - (Q : A) * z ^ (n + 1) + (R : A) * z ^ n := by
        have : z ^ (n + 3) = z ^ n * z ^ 3 := by ring
        rw [this, hz3]; ring
      rw [hxx, hyy, hzz]; ring
    · show ((pp P Q R 0 : ℤ) : A) = _
      rw [show pp P Q R 0 = 3 from rfl]; push_cast; ring
    · show ((pp P Q R 1 : ℤ) : A) = _
      rw [show pp P Q R 1 = P from rfl, ← hx]
      ring
    · show ((pp P Q R 2 : ℤ) : A) = _
      rw [show pp P Q R 2 = P ^ 2 - 2 * Q from rfl]
      push_cast
      rw [← hx, ← hq]
      ring
  · -- p (n+3) = P h (n+2) - 2 Q h (n+1) + 3 R h n
    have hR : IsSol P Q R (fun n => P * hh P Q R (n + 2) - 2 * Q * hh P Q R (n + 1)
        + 3 * R * hh P Q R n) := by
      intro n
      show P * hh P Q R (n + 3 + 2) - 2 * Q * hh P Q R (n + 3 + 1) + 3 * R * hh P Q R (n + 3) = _
      rw [show n + 3 + 2 = n + 2 + 3 from rfl, show n + 3 + 1 = n + 1 + 3 from rfl,
        hh_sol P Q R (n + 2), hh_sol P Q R (n + 1), hh_sol P Q R n]
      show _ = P * (P * hh P Q R (n + 2 + 2) - 2 * Q * hh P Q R (n + 2 + 1)
          + 3 * R * hh P Q R (n + 2))
        - Q * (P * hh P Q R (n + 1 + 2) - 2 * Q * hh P Q R (n + 1 + 1)
          + 3 * R * hh P Q R (n + 1))
        + R * (P * hh P Q R (n + 2) - 2 * Q * hh P Q R (n + 1) + 3 * R * hh P Q R n)
      rw [show n + 2 + 2 = n + 1 + 3 from rfl, show n + 1 + 2 = n + 3 from rfl,
        hh_sol P Q R (n + 1), hh_sol P Q R n]
      ring
    have hL : IsSol P Q R (fun n => pp P Q R (n + 3)) := fun n => pp_sol P Q R (n + 3)
    have := three_unique (u := fun n => pp P Q R (n + 3))
      (v := fun n => P * hh P Q R (n + 2) - 2 * Q * hh P Q R (n + 1) + 3 * R * hh P Q R n)
      P Q R hL hR ?_ ?_ ?_
    · exact this
    · show pp P Q R 3 = _
      rw [show pp P Q R 3 = P * pp P Q R 2 - Q * pp P Q R 1 + R * pp P Q R 0 from rfl,
        show pp P Q R 2 = P ^ 2 - 2 * Q from rfl, show pp P Q R 1 = P from rfl,
        show pp P Q R 0 = 3 from rfl, show hh P Q R 2 = P ^ 2 - Q from rfl,
        show hh P Q R 1 = P from rfl, show hh P Q R 0 = 1 from rfl]
      ring
    · show pp P Q R 4 = _
      rw [show pp P Q R 4 = P * pp P Q R 3 - Q * pp P Q R 2 + R * pp P Q R 1 from rfl,
        show pp P Q R 3 = P * pp P Q R 2 - Q * pp P Q R 1 + R * pp P Q R 0 from rfl,
        show pp P Q R 2 = P ^ 2 - 2 * Q from rfl, show pp P Q R 1 = P from rfl,
        show pp P Q R 0 = 3 from rfl,
        show hh P Q R 3 = P * hh P Q R 2 - Q * hh P Q R 1 + R * hh P Q R 0 from rfl,
        show hh P Q R 2 = P ^ 2 - Q from rfl, show hh P Q R 1 = P from rfl,
        show hh P Q R 0 = 1 from rfl]
      ring
    · show pp P Q R 5 = _
      rw [show pp P Q R 5 = P * pp P Q R 4 - Q * pp P Q R 3 + R * pp P Q R 2 from rfl,
        show pp P Q R 4 = P * pp P Q R 3 - Q * pp P Q R 2 + R * pp P Q R 1 from rfl,
        show pp P Q R 3 = P * pp P Q R 2 - Q * pp P Q R 1 + R * pp P Q R 0 from rfl,
        show pp P Q R 2 = P ^ 2 - 2 * Q from rfl, show pp P Q R 1 = P from rfl,
        show pp P Q R 0 = 3 from rfl,
        show hh P Q R 4 = P * hh P Q R 3 - Q * hh P Q R 2 + R * hh P Q R 1 from rfl,
        show hh P Q R 3 = P * hh P Q R 2 - Q * hh P Q R 1 + R * hh P Q R 0 from rfl,
        show hh P Q R 2 = P ^ 2 - Q from rfl, show hh P Q R 1 = P from rfl,
        show hh P Q R 0 = 1 from rfl]
      ring
  · -- the three shifts are a basis of the solution module
    intro u hu
    refine ⟨![u 0, u 1 - P * u 0, u 2 - P * u 1 + Q * u 0], ?_, ?_⟩
    · have hcomb : IsSol P Q R (fun n => u 0 * hh P Q R n +
          ((u 1 - P * u 0) * uu P Q R n + (u 2 - P * u 1 + Q * u 0) * ww P Q R n)) :=
        sol_add (sol_smul _ (hh_sol P Q R))
          (sol_add (sol_smul _ (uu_sol P Q R)) (sol_smul _ (ww_sol P Q R)))
      have key := three_unique (u := u)
        (v := fun n => u 0 * hh P Q R n +
          ((u 1 - P * u 0) * uu P Q R n + (u 2 - P * u 1 + Q * u 0) * ww P Q R n))
        P Q R hu hcomb ?_ ?_ ?_
      · intro n
        rw [show (![u 0, u 1 - P * u 0, u 2 - P * u 1 + Q * u 0] : Fin 3 → ℤ) 0 = u 0 from rfl,
          show (![u 0, u 1 - P * u 0, u 2 - P * u 1 + Q * u 0] : Fin 3 → ℤ) 1
            = u 1 - P * u 0 from rfl,
          show (![u 0, u 1 - P * u 0, u 2 - P * u 1 + Q * u 0] : Fin 3 → ℤ) 2
            = u 2 - P * u 1 + Q * u 0 from rfl]
        linarith [key n]
      · show u 0 = _
        rw [show hh P Q R 0 = 1 from rfl, show uu P Q R 0 = 0 from rfl,
          show ww P Q R 0 = 0 from rfl]
        ring
      · show u 1 = _
        rw [show hh P Q R 1 = P from rfl, show uu P Q R 1 = 1 from rfl,
          show ww P Q R 1 = 0 from rfl]
        ring
      · show u 2 = _
        rw [show hh P Q R 2 = P ^ 2 - Q from rfl, show uu P Q R 2 = P from rfl,
          show ww P Q R 2 = 1 from rfl]
        ring
    · intro c hc
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      rw [show hh P Q R 0 = 1 from rfl, show uu P Q R 0 = 0 from rfl,
        show ww P Q R 0 = 0 from rfl] at h0
      rw [show hh P Q R 1 = P from rfl, show uu P Q R 1 = 1 from rfl,
        show ww P Q R 1 = 0 from rfl] at h1
      rw [show hh P Q R 2 = P ^ 2 - Q from rfl, show uu P Q R 2 = P from rfl,
        show ww P Q R 2 = 1 from rfl] at h2
      have e0 : c 0 = u 0 := by linarith
      have e1 : c 1 = u 1 - P * u 0 := by rw [e0] at h1; linarith
      have e2 : c 2 = u 2 - P * u 1 + Q * u 0 := by rw [e0, e1] at h2; linarith
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
  · -- the addition relation
    intro m n
    have hL : IsSol P Q R (fun k => hh P Q R (m + k)) := by
      intro k
      exact hh_sol P Q R (m + k)
    have hRs : IsSol P Q R (fun k => hh P Q R m * hh P Q R k +
        ((hh P Q R (m + 1) - P * hh P Q R m) * uu P Q R k +
          (hh P Q R (m + 2) - P * hh P Q R (m + 1) + Q * hh P Q R m) * ww P Q R k)) :=
      sol_add (sol_smul _ (hh_sol P Q R))
        (sol_add (sol_smul _ (uu_sol P Q R)) (sol_smul _ (ww_sol P Q R)))
    have := three_unique (u := fun k => hh P Q R (m + k))
      (v := fun k => hh P Q R m * hh P Q R k +
        ((hh P Q R (m + 1) - P * hh P Q R m) * uu P Q R k +
          (hh P Q R (m + 2) - P * hh P Q R (m + 1) + Q * hh P Q R m) * ww P Q R k))
      P Q R hL hRs ?_ ?_ ?_
    · linarith [this n]
    · show hh P Q R (m + 0) = _
      rw [show hh P Q R 0 = 1 from rfl, show uu P Q R 0 = 0 from rfl,
        show ww P Q R 0 = 0 from rfl]
      show hh P Q R m = _
      ring
    · show hh P Q R (m + 1) = _
      rw [show hh P Q R 1 = P from rfl, show uu P Q R 1 = 1 from rfl,
        show ww P Q R 1 = 0 from rfl]
      ring
    · show hh P Q R (m + 2) = _
      rw [show hh P Q R 2 = P ^ 2 - Q from rfl, show uu P Q R 2 = P from rfl,
        show ww P Q R 2 = 1 from rfl]
      ring
