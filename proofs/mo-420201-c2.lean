import OMAStatements.S_mo_420201_c2
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_420201_c2

theorem OMA.solution : type_of% @OMA.S_mo_420201_c2.main := by
  intro V _ r w d c x pair hr hc hc' diag sep eval
  constructor
  · intro h
    by_contra! g
    obtain ⟨ε,he,bad⟩ := g
    obtain ⟨s,hs,thick⟩ := Nat.exists_strictMono_subsequence
      (P := fun i => ε ≤ |w i| * r i) (fun N => by
        obtain ⟨i,hi,p⟩ := bad (N+1)
        exact ⟨i,hi,p⟩)
    obtain ⟨φ,hφ,y,lim⟩ := h s
    classical
    let f := fun i => if ∃ j, s (φ (2*j)) = i then c*r i else 0
    have sz (i : ℕ) : |f i| ≤ c*r i := by
      unfold f
      split
      · exact (abs_of_pos (mul_pos hc (hr i))).le
      rw [abs_zero]
      exact (mul_pos hc (hr i)).le
    have tf : test r d f := by
      constructor
      · intro i
        exact (sz i).trans (mul_le_of_le_one_left (hr i).le hc')
      intro i j
      by_cases e : i = j
      · simp [e,diag]
      have b := sep i j e
      rw [mul_add] at b
      exact (abs_sub _ _).trans ((add_le_add (sz i) (sz j)).trans b)
    obtain ⟨N,a⟩ := lim f tf (c*ε/2) (half_pos (mul_pos hc he))
    have even : f (s (φ (2*N))) = c*r (s (φ (2*N))) := if_pos ⟨N,rfl⟩
    have odd : f (s (φ (2*N+1))) = 0 := by
      apply if_neg
      rintro ⟨j,e⟩
      have := hφ.injective (hs.injective e)
      omega
    have p := a (2*N) (by omega)
    have q := a (2*N+1) (by omega)
    rw [(eval f tf).2,even] at p
    rw [(eval f tf).2,odd,mul_zero,zero_sub,abs_neg] at q
    have t := abs_sub (w (s (φ (2*N))) * (c*r (s (φ (2*N)))) - pair y f) (-(pair y f))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (hr _)] at t
    linarith [mul_le_mul_of_nonneg_left (thick (φ (2*N))) hc.le]
  intro h s
  by_cases rep : ∃ i, ∀ N, ∃ n > N, s n = i
  · obtain ⟨i,hi⟩ := rep
    obtain ⟨φ,hφ,e⟩ := Nat.exists_strictMono_subsequence hi
    exact ⟨φ,hφ,x i,fun f _ ε he => ⟨0,fun n _ => by simpa [e n] using he⟩⟩
  push Not at rep
  have leaves (i : ℕ) : ∃ N, ∀ n ≥ N, i ≤ s n := by
    induction i with
    | zero => exact ⟨0,fun n _ => Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨N,hn⟩ := ih
      obtain ⟨M,hm⟩ := rep i
      exact ⟨N+M+1,fun n h => by
        have := hn n (by omega)
        have := hm n (by omega)
        omega⟩
  refine ⟨id,strictMono_id,0,?_⟩
  intro f tf ε he
  obtain ⟨i,hi⟩ := h ε he
  obtain ⟨N,hn⟩ := leaves i
  refine ⟨N,?_⟩
  intro n en
  rw [(eval f tf).1,sub_zero,(eval f tf).2,abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tf.1 (s n)) (abs_nonneg _)) (hi _ (hn n en))
