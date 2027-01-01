import OMAStatements.S_mo_338326_c2
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_338326_c2

private def twist : G := (1, 0)

private lemma signSquare : sign + sign = 0 := by decide

private def integrate (w : ℤ → ℤ) (a n : ℤ) : ℤ :=
  Int.inductionOn' (motive := fun _ => ℤ) n 0 a
    (fun i _ b => b - w i) (fun i _ b => b + w (i - 1))

private lemma atZero (w : ℤ → ℤ) (a : ℤ) : integrate w a 0 = a := by
  unfold integrate
  rw [Int.inductionOn'_self]

private lemma step (w : ℤ → ℤ) (a n : ℤ) :
    integrate w a (n + 1) = integrate w a n - w n := by
  by_cases h : 0 ≤ n
  · unfold integrate
    rw [Int.inductionOn'_add_one h]
  · have hf : integrate w a (n + 1 - 1) = integrate w a (n + 1) + w (n + 1 - 1) := by
      unfold integrate
      rw [Int.inductionOn'_sub_one (show n + 1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at hf
    omega

private lemma vanishes (d : G → G → ℤ) (hd : Cocycle d)
    (hs : ∀ x, d x twist = 0) (ht : d sign sign = 0) (x y : G) : d x y = 0 := by
  have period (a b : G) : d a (b + twist) = d a b := by
    have h := hd.2.2 a b twist
    rw [hs, hs] at h
    omega
  have reduce (a : G) (j : ZMod 2) (n : ℤ) : d a (n, j) = d a (0, j) := by
    refine Int.inductionOn' (motive := fun i => d a (i, j) = d a (0, j)) n 0 rfl ?_ ?_
    · intro k _ ih
      have h := period a (k, j)
      simpa [twist, ih] using h
    · intro k _ ih
      have h := period a (k - 1, j)
      simpa [twist, ih] using h.symm
  have casesTwo : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  have left (v : G) : d sign v = 0 := by
    obtain ⟨n,j⟩ := v
    rw [reduce]
    rcases casesTwo j with rfl | rfl
    · exact hd.1 sign
    · exact ht
  have right : d x sign = 0 := by
    have h := hd.2.2 sign x sign
    rw [left, left, add_comm sign x] at h
    have k := hd.2.2 x sign sign
    rw [signSquare, hd.1, ht] at k
    omega
  obtain ⟨n,j⟩ := y
  rw [reduce]
  rcases casesTwo j with rfl | rfl
  · exact hd.1 x
  · exact right

private lemma exactness (f : G → G → ℤ) (hf : Cocycle f) (r : ℤ) (hr : f sign sign = 2 * r) :
    ∃ b : G → ℤ, b 0 = 0 ∧ ∀ x y, f x y = boundary b x y := by
  let b (x : G) := integrate (fun i => f (i, x.2) twist) (if x.2 = 0 then 0 else r) x.1
  have h0 : b 0 = 0 := by simp [b, atZero]
  have ht : b sign = r := by simp [sign, b, atZero]
  have hs (x : G) : b (x + twist) = b x - f x twist := by
    obtain ⟨n,j⟩ := x
    simp [b, twist, step]
  have h1 := hs 0
  rw [zero_add, h0, hf.2.1, sub_zero] at h1
  let d (x y : G) := f x y - boundary b x y
  have hd : Cocycle d := by
    refine ⟨fun x => ?_, fun y => ?_, fun x y z => ?_⟩
    · simp [d, boundary, hf.1, h0]
    · simp [d, boundary, hf.2.1, h0]
    · have h := hf.2.2 x y z
      simp only [d, boundary, add_assoc x y z]
      omega
  have ds (x : G) : d x twist = 0 := by
    simp only [d, boundary, hs, h1]
    omega
  have dt : d sign sign = 0 := by
    simp only [d, boundary, signSquare, h0, ht, hr]
    omega
  exact ⟨b, h0, fun x y => sub_eq_zero.mp (vanishes d hd ds dt x y)⟩

theorem OMA.solution : type_of% @OMA.S_mo_338326_c2.main := by
  constructor
  · intro f g hf hg
    constructor
    · rintro ⟨b, h0, hb⟩
      refine ⟨b sign, ?_⟩
      rw [hb, boundary, signSquare, h0]
      omega
    · rintro ⟨r, hr⟩
      apply exactness (fun x y => f x y - g x y) _ r hr
      refine ⟨fun x => by simp [hf.1, hg.1], fun y => by simp [hf.2.1, hg.2.1], ?_⟩
      intro x y z
      have h := hf.2.2 x y z
      have k := hg.2.2 x y z
      dsimp only
      omega
  · intro r
    let f (x y : G) := if x.2 = 1 ∧ y.2 = 1 then r else 0
    refine ⟨f, ⟨fun x => by simp [f], fun y => by simp [f], ?_⟩, by simp [f, sign]⟩
    intro x y z
    have casesTwo : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases casesTwo x.2 with hx | hx <;>
      rcases casesTwo y.2 with hy | hy <;>
      rcases casesTwo z.2 with hz | hz <;>
      simp [f, hx, hy, hz, show (1 : ZMod 2) + 1 = 0 by decide]
