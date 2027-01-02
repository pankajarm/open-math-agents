import OMAStatements.S_arxiv_2103_11947_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2103_11947_c2

open Complex

private theorem polyStep (x : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    poly x z (n+1) = poly x z n + x n * z^n := rfl

private theorem formula (a z : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    poly (filt a x) z (n+1) = poly x z (n+1) + a*z*poly x z n := by
  induction n with
  | zero => simp [poly, filt]
  | succ n ih =>
    rw [polyStep _ _ (n+1), ih, filt, polyStep x z (n+1), polyStep x z n, pow_succ]
    ring

private theorem bound (x y : ℂ) : normSq (x+y) ≤ 2*(normSq x + normSq y) := by
  have h := normSq_nonneg (x-y)
  rw [normSq_sub] at h
  rw [normSq_add]
  linarith

private theorem uniqueZero {x : ℕ → ℂ} {z w : ℂ}
    (h : sums x z w) (h0 : sums x z 0) : w = 0 := by
  by_contra hw
  have hp : 0 < normSq w / 4 := by linarith [normSq_pos.mpr hw]
  obtain ⟨m,hm⟩ := h _ hp
  obtain ⟨n,hn⟩ := h0 _ hp
  let k := max m n
  have a := hm k (le_max_left _ _)
  have b := hn k (le_max_right _ _)
  rw [sub_zero] at b
  have q := bound (poly x z k) (-(poly x z k-w))
  rw [normSq_neg,show poly x z k + -(poly x z k-w) = w by ring] at q
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947_c2.main := by
  intro Ω X E a ha h1 orth
  constructor
  · refine ⟨?_,ha⟩
    have eq : (fun s => filt a (X s) 1 * star (filt a (X s) 0)) =
        (fun s => X s 1 * star (X s 0)) + a • (fun s => X s 0 * star (X s 0)) := by
      funext s
      simp [filt,add_mul,mul_assoc]
    rw [eq, map_add, map_smul, orth, orth]
    simp
  intro s z w hz hw
  have hq : normSq (a*z) < 1 := by
    rw [normSq_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (normSq_nonneg z) h1) hz
  have out : sums (filt a (X s)) z ((1+a*z)*w) := by
    intro ε he
    obtain ⟨N,hN⟩ := hw (ε/4) (by linarith)
    refine ⟨N+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [formula]
      let U := poly (X s) z (n+1) - w
      let V := poly (X s) z n - w
      rw [show poly (X s) z (n+1)+a*z*poly (X s) z n-(1+a*z)*w = U+a*z*V by
        dsimp [U,V]; ring]
      apply lt_of_le_of_lt (bound _ _)
      rw [normSq_mul]
      have hU : normSq U < ε/4 := hN _ (by omega)
      have hV : normSq V < ε/4 := hN _ (by omega)
      linarith [mul_le_of_le_one_left (normSq_nonneg V) hq.le]
  refine ⟨out, ?_, ?_⟩
  · intro h
    have nz : 1+a*z ≠ 0 := by
      intro e
      have eq : a*z = -1 := (neg_add_eq_zero.mp (show -(-1:ℂ)+a*z = 0 by simpa using e)).symm
      rw [eq,normSq_neg,map_one] at hq
      exact lt_irrefl _ hq
    exact (mul_eq_zero.mp (uniqueZero out h)).resolve_left nz
  · intro h
    simpa [h] using out
