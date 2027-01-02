import OMAStatements.S_arxiv_2010_07521_c2
import Mathlib.Init

open OMA.S_arxiv_2010_07521_c2

namespace AfandiSingle

private def prev (x : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => x k

private theorem delta_elem (b : Int) (i k g : Nat) :
    diff (elem b (i+1)) (k+1) g =
      diff (fun n => (2 * (n : Int) + b) * elem b i n) k g := by
  induction k generalizing g with
  | zero => simp [diff, elem]; omega
  | succ k ih => rw [diff, ih, ih, ← diff]

private theorem delta_mul (b : Int) (f : Nat → Int) (k g : Nat) :
    diff (fun n => (2 * (n : Int) + b) * f n) k g =
      (2 * ((g : Int) + k) + b) * diff f k g +
      2 * (k : Int) * prev (fun t => diff f t g) k := by
  induction k generalizing g with
  | zero => simp [diff]
  | succ k ih =>
    rw [diff, ih (g+1), ih g, prev]
    cases k with
    | zero => simp [diff]; grind
    | succ k =>
      simp only [prev, diff]
      grind

private theorem step (b : Int) (i k : Nat) :
    coeff b (i+1) (k+1) =
    (2 * (k : Int) + b) * coeff b i k + 2 * (k : Int) * prev (coeff b i) k := by
  unfold coeff
  rw [delta_elem, delta_mul]
  simp

-- A four-term determinant expansion for the row transformation.
private theorem cross (u v b a x c d y z : Int) (hu : 0 ≤ u) (hv : u ≤ v) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : x*z ≤ c*y) (h₂ : a*y ≤ x*d) (h₃ : a*z ≤ x*y) (h₄ : x*y ≤ c*d) :
    ((u+b)*x + u*a) * ((v+2+b)*z + (v+2)*y) ≤
    ((u+2+b)*c + (u+2)*x) * ((v+b)*y + v*d) := by
  have eq :
      ((u+2+b)*c + (u+2)*x) * ((v+b)*y + v*d) -
      ((u+b)*x + u*a) * ((v+2+b)*z + (v+2)*y) =
      (u+2+b)*(v+b)*(c*y-x*z) + (u+2)*v*(x*d-a*y) +
      u*(v+2+b)*(x*y-a*z) + (u+2+b)*v*(c*d-x*y) +
      2*(v-u)*(x*z + a*y + 2*(x*y)) := by grind
  apply Int.le_of_sub_nonneg
  rw [eq]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.sub_nonneg_of_le h₁))
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.sub_nonneg_of_le h₂)))
    (Int.mul_nonneg (Int.mul_nonneg hu (by omega)) (Int.sub_nonneg_of_le h₃)))
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.sub_nonneg_of_le h₄)))
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hx hz) (Int.mul_nonneg ha hy))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg hx hy))))

private theorem const_diff (b : Int) (k g : Nat) : diff (elem b 0) (k+1) g = 0 := by
  induction k generalizing g with
  | zero => simp [diff,elem]
  | succ k ih => rw [diff, ih, ih]; simp

private theorem rows (b : Int) (hb : 0 ≤ b) (i : Nat) :
    (∀ k, 0 ≤ coeff b i k) ∧
    (∀ k j, k ≤ j → coeff b i k * coeff b i (j+1) ≤ coeff b i (k+1) * coeff b i j) := by
  induction i with
  | zero =>
    constructor
    · intro k
      cases k with
      | zero => simp [coeff,diff,elem]
      | succ k => simp [coeff, const_diff]
    · intro k j _
      simp [coeff,const_diff]
  | succ i ih =>
    obtain ⟨pos, minors⟩ := ih
    have hp (k : Nat) : 0 ≤ prev (coeff b i) k := by
      cases k with
      | zero => simp [prev]
      | succ k => exact pos k
    have hn (k : Nat) : 0 ≤ coeff b (i+1) k := by
      cases k with
      | zero => simp [coeff,diff,elem]
      | succ k =>
        rw [step]
        exact Int.add_nonneg (Int.mul_nonneg (by omega) (pos k)) (Int.mul_nonneg (by omega) (hp k))
    refine ⟨hn, ?_⟩
    intro k j h
    by_cases e : k = j
    · subst j; rw [Int.mul_comm]; exact Int.le_refl _
    cases k with
    | zero =>
      have hz : coeff b (i+1) 0 = 0 := by simp [coeff,diff,elem]
      rw [hz, Int.zero_mul]
      exact Int.mul_nonneg (hn _) (hn _)
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        have h₂ : prev (coeff b i) k * coeff b i j ≤ coeff b i k * prev (coeff b i) j := by
          cases k with
          | zero => rw [prev,Int.zero_mul]; exact Int.mul_nonneg (pos _) (hp _)
          | succ k =>
            cases j with
            | zero => omega
            | succ j => exact minors k j (by omega)
        have h₃ : prev (coeff b i) k * coeff b i (j+1) ≤ coeff b i k * coeff b i j := by
          cases k with
          | zero => rw [prev,Int.zero_mul]; exact Int.mul_nonneg (pos _) (pos _)
          | succ k => exact minors k j (by omega)
        have h₄ : coeff b i k * coeff b i j ≤ coeff b i (k+1) * prev (coeff b i) j := by
          cases j with
          | zero => omega
          | succ j => exact minors k j (by omega)
        rw [step, step, step, step, prev, prev,
          show 2 * ((k+1 : Nat) : Int) = 2 * (k : Int) + 2 by omega,
          show 2 * ((j+1 : Nat) : Int) = 2 * (j : Int) + 2 by omega]
        exact cross _ _ _ _ _ _ _ _ _ (by omega) (by omega) hb
          (hp k) (pos k) (pos j) (pos (j+1)) (minors k j (by omega)) h₂ h₃ h₄

end AfandiSingle

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_07521_c2.main := by
  intro b hb i k
  obtain ⟨hp, ht⟩ := AfandiSingle.rows b (by omega) i
  exact ⟨hp k, ht k (k+1) (by omega)⟩
