import OMAStatements.S_arxiv_2307_00416_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2307_00416_c2

private def iter {R : Type} [CommRing R] (p : ℕ) (a : R) : ℕ → R
  | 0 => 0
  | n+1 => (iter p a n)^p - a

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416_c2.main := by
  intro R _ p hp frob x h hx
  let a := x*((1+x)*h)
  let f := iter p a
  have recf : ∀ n, f (n+1) = (f n)^p - a := fun _ => rfl
  have step : ∀ n : ℕ, x^(n+1) ∣ f (n+1) - f n := by
    intro n
    induction n with
    | zero =>
      rw [recf, show f 0 = 0 from rfl, zero_pow (by omega), pow_one]
      exact ⟨-((1+x)*h), by dsimp [a]; ring⟩
    | succ n ih =>
      rw [recf n.succ, recf n, sub_sub_sub_cancel_right, ← frob, ← recf n]
      have hn : n+1+1 ≤ (n+1)*p := by
        have hh := Nat.mul_le_mul_left (n+1) hp
        omega
      apply dvd_trans (pow_dvd_pow x hn)
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd ih _
  obtain ⟨c,hc⟩ := hx.1 f step
  have eq : c^p - c = a := by
    apply sub_eq_zero.mp
    apply hx.2
    intro n
    rw [show c^p - c - a = (c-f n)^p + (f (n+1)-f n) - (c-f n) by
      rw [frob, recf]; ring]
    exact dvd_sub (dvd_add (dvd_pow (hc n) (by omega)) (step n)) (hc n)
  have h0 := hc 0
  rw [pow_one, show f 0 = 0 from rfl, sub_zero] at h0
  refine ⟨c,h0,?_⟩
  intro y t s
  dsimp only
  have hshift : x^p * ((t-c)^p-(t-c)) = x^p*(t^p-t) - (1+x)*x^(p+1)*h := by
    rw [frob, show t^p-c^p-(t-c) = (t^p-t)-(c^p-c) by ring, eq, pow_succ]
    dsimp [a]
    ring
  rw [hshift, show (1+x)*(s-x^(p+1)*h) = (1+x)*s - (1+x)*x^(p+1)*h by ring]
  simp
