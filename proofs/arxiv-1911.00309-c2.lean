import OMAStatements.S_arxiv_1911_00309_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Divisibility.Basic

open OMA.S_arxiv_1911_00309_c2

variable {R : Type} [CommRing R]

private theorem diff (p : List R) (x y : R) :
    ev y p - ev x p = (y-x) * slope x y p := by
  induction p with
  | nil => simp [ev, slope]
  | cons c p ih =>
    simp only [ev, slope]
    rw [show ev x p = ev y p - (y-x)*slope x y p by rw [← ih]; ring]
    ring

private theorem near (p : List R) {a x y π : R}
    (hx : π ∣ x-a) (hy : π ∣ y-a) :
    π ∣ slope x y p - slope a a p := by
  induction p with
  | nil => simp [slope]
  | cons c p ih =>
    simp only [slope]
    rw [show ev y p + x*slope x y p - (ev a p + a*slope a a p) =
      (y-a)*slope a y p + ((x-a)*slope x y p + a*(slope x y p-slope a a p)) by
        rw [← diff]; ring]
    exact dvd_add (dvd_mul_of_dvd_left hy _) (dvd_add
      (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right ih _))

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00309_c2.main := by
  intro R _ π sep complete p a b ha hb
  let g := fun x => x - b * ev x p
  let u : ℕ → R := fun n => (g^[n]) a
  have step (n : ℕ) : u (n+1) = u n - b * ev (u n) p :=
    Function.iterate_succ_apply' g n a
  have init : u 0 = a := rfl
  have bound (n : ℕ) : π ∣ u n - a ∧ π^(n+1) ∣ ev (u n) p := by
    induction n with
    | zero => simpa [init] using ha
    | succ n ih =>
      have e : π ∣ ev (u n) p := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero n)) ih.2
      have hy : π ∣ u (n+1) - a := by
        rw [step, sub_right_comm]
        exact dvd_sub ih.1 (dvd_mul_of_dvd_right e _)
      refine ⟨hy, ?_⟩
      have hs := near p ih.1 hy
      have eq := diff p (u n) (u (n+1))
      rw [show u (n+1) - u n = -(b * ev (u n) p) by rw [step]; ring] at eq
      rw [show ev (u (n+1)) p = ev (u n) p *
            ((1-b*slope a a p) - b*(slope (u n) (u (n+1)) p - slope a a p)) by
        rw [← sub_add_cancel (ev (u (n+1)) p) (ev (u n) p), eq]; ring, pow_succ π (n+1)]
      exact mul_dvd_mul ih.2 (dvd_sub hb (dvd_mul_of_dvd_right hs _))
  obtain ⟨x, hx⟩ := complete u (by
    intro n
    rw [step, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (bound n).2 _))
  refine ⟨x, sep _ (fun n => ?_), by simpa [init] using hx 0⟩
  rw [← sub_add_cancel (ev x p) (ev (u n) p), diff]
  exact dvd_add (dvd_mul_of_dvd_left (hx n) _) (bound n).2
