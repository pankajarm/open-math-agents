import OMAStatements.S_oeis_a131357_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a131357_c2

private lemma choice (b s : Nat) (hs : 0 < s) : least b s (nextC b s) := by
  classical
  have ex : ∃ x, works b s x := by
    have le := Nat.le_mul_of_pos_right (b+1) hs
    exact ⟨1+(b+1)*s,by omega,by simp [Nat.Coprime]⟩
  unfold nextC
  rw [dif_pos ex]
  exact ⟨Nat.find_spec ex, fun _ hy => Nat.find_min' ex hy⟩

private lemma positive (k : Nat) : 0 < (state k).2 := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    rw [state]
    exact Nat.add_pos_left ih _

private lemma grow (k : Nat) : 2*term k + 3 ≤ term (k+1) := by
  let s := (state k).2
  let x := nextC (term k) s
  have hx : term k < x := (choice (term k) _ (positive k)).1.1
  have hy : x < nextC x s := (choice x _ (positive k)).1.1
  have eq : term (k+1) = x + nextC x s := by
    unfold term
    rw [state]
    rfl
  rw [eq]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a131357_c2.main := by
  intro k
  refine ⟨⟨choice _ _ (positive k), choice _ _ (positive k)⟩,?_,grow k⟩
  induction k with
  | zero =>
    rw [term,state]
  | succ k ih =>
    rw [Nat.pow_succ]
    have := grow k
    omega
