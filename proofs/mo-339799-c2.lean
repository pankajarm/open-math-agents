import OMAStatements.S_mo_339799_c2
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_339799_c2

variable {X : Type} (D : CellData X)

private theorem stabilize (x : X) (n : ℕ) (hn : D.bound x ≤ n) :
    alternating (D.b x) n = chi D x := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [alternating,D.finite x n hn,ih]

private theorem discrete (n : ℕ) : chi D (D.inc n) = (n : ℤ) := by
  have h (k : ℕ) : alternating (D.b (D.inc n)) (k+1) = (n : ℤ) := by
    induction k with
    | zero => simp [alternating,D.rankZero]
    | succ k ih =>
      rw [alternating, D.higher, ih]
      simp
  rw [← stabilize D (D.inc n) (D.bound (D.inc n)+1) (by omega)]
  exact h _

private theorem mv_rank (a x y z : X) (hp : D.P a x y z) :
    chi D a + chi D z = chi D x + chi D y := by
  obtain ⟨δ,h0,hδ⟩ := D.mv a x y z hp
  have tel (n : ℕ) :
      alternating (D.b a) n + alternating (D.b z) n + (-1)^n * (δ n : ℤ) =
        alternating (D.b x) n + alternating (D.b y) n := by
    induction n with
    | zero => simp [alternating,h0]
    | succ n ih =>
      have step : (D.b a n : ℤ) + D.b z n =
          (D.b x n : ℤ) + D.b y n + δ n + δ (n+1) := by
        exact_mod_cast hδ n
      simp only [alternating,pow_succ]
      linear_combination ih + (-1 : ℤ)^n * step
  let N := D.bound a + D.bound z + D.bound x + D.bound y
  have ha : D.bound a ≤ N := by unfold N; omega
  have hz : D.bound z ≤ N := by unfold N; omega
  have hx : D.bound x ≤ N := by unfold N; omega
  have hy : D.bound y ≤ N := by unfold N; omega
  have eq := hδ N
  rw [D.finite a N ha,D.finite z N hz] at eq
  have hn : δ N = 0 := by omega
  have goal := tel N
  rw [stabilize D a N ha,stabilize D z N hz,stabilize D x N hx,
    stabilize D y N hy,hn] at goal
  simpa using goal

private theorem euler : additive D (chi D) := by
  refine ⟨by simp [discrete],?_,mv_rank D⟩
  intro x y h
  let N := D.bound x + D.bound y
  rw [← stabilize D x N (by unfold N; omega),
      ← stabilize D y N (by unfold N; omega),D.respects x y h]

theorem OMA.solution : type_of% @OMA.S_mo_339799_c2.main := by
  intro X D
  refine ⟨euler D,discrete D,?_⟩
  intro G inst g
  constructor
  · intro hg
    let f : X → G := fun x => chi D x • g 1
    have hinc (n : ℕ) : f (D.inc n) = g n := by
      dsimp [f]
      rw [discrete]
      induction n with
      | zero => simp [hg.1]
      | succ n ih =>
        have hs := hg.2 0 n 1 (n+1) (by omega) (by omega)
        rw [hg.1,zero_add] at hs
        rw [Nat.cast_succ, add_zsmul, one_zsmul, ih, ← hs]
    have hf : additive D f := by
      refine ⟨(hinc 0).trans hg.1,?_,?_⟩
      · intro x y h
        dsimp [f]
        rw [(euler D).2.1 x y h]
      · intro a x y z hp
        dsimp [f]
        rw [← add_zsmul, ← add_zsmul,mv_rank D a x y z hp]
    refine ⟨f,⟨hf,hinc⟩,?_⟩
    rintro k ⟨hk,hkinc⟩
    apply funext
    apply D.generate (fun x => k x = f x)
    · intro n
      exact (hkinc n).trans (hinc n).symm
    · intro x y h hx
      exact (hk.2.1 x y h).symm.trans (hx.trans (hf.2.1 x y h))
    · intro a x y z hp ha hx hy
      apply add_left_cancel (a := f a)
      have hk' := hk.2.2 a x y z hp
      rw [ha,hx,hy] at hk'
      exact hk'.trans (hf.2.2 a x y z hp).symm
  · rintro ⟨f,⟨hf,hg⟩,_⟩
    refine ⟨(hg 0).symm.trans hf.1,?_⟩
    intro i j k l hi he
    rw [← hg,← hg,← hg,← hg]
    exact hf.2.2 _ _ _ _ (D.finitePush i j k l hi he)
