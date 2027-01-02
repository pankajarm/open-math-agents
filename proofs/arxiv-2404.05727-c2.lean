import OMAStatements.S_arxiv_2404_05727_c2
open OMA.S_arxiv_2404_05727_c2
namespace WeightProduct

variable {I R : Type} [CommRing R] (x : I → R)

private theorem paired (l : List (Coord I)) (u z : R) (hz : z^2 = 0) (c : ℕ) :
    orbit x l (u + z) c * orbit x l (u - z) c = (orbit x l u c)^2 := by
  induction l generalizing u c with
  | nil =>
    simp only [orbit, ← mul_pow, show (u + z)*(u - z) = u^2 by
      rw [show (u + z)*(u - z) = u^2 - z^2 by ring, hz, sub_zero]]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  | cons h l ih =>
    rcases h with ⟨i,a,k⟩
    simp only [orbit]
    rw [show u + z + a * x i = u + a * x i + z by ring,
        show u - z + a * x i = u + a * x i - z by ring,
        show u + z - a * x i = u - a * x i + z by ring,
        show u - z - a * x i = u - a * x i - z by ring,
        mul_mul_mul_comm, ih, ih, mul_pow]

private theorem extra (sq : ∀ i, x i ^ 2 = 0)
    (l : List (Coord I)) (u : R) (c b : ℕ) :
    orbit x l u (c+b) = u^(2^l.length * b) * orbit x l u c := by
  induction l generalizing u c with
  | nil => simp [orbit, pow_add, mul_comm]
  | cons h l ih =>
    rcases h with ⟨i,a,k⟩
    simp only [orbit, List.length_cons]
    have e : (u + a * x i) * (u - a * x i) = u^2 := by
      rw [show (u + a * x i) * (u - a * x i) = u^2 - (a * x i)^2 by ring,
          mul_pow, sq, mul_zero, sub_zero]
    rw [show c+b+k = c+k+b by omega, ih, ih (u - a * x i) c,
        mul_mul_mul_comm, ← mul_pow, e, ← pow_mul,
        show 2*(2^l.length*b) = 2^(l.length+1)*b by rw [pow_succ]; ring]

private theorem collapse (sq : ∀ i, x i ^ 2 = 0)
    (l : List (Coord I)) (c : ℕ) : orbit x l 1 c = factors x l := by
  induction l with
  | nil => simp [orbit, factors]
  | cons h l ih =>
    rcases h with ⟨i,a,k⟩
    rw [orbit, factors, extra x sq l _ c k, mul_assoc,
        paired x l 1 (a * x i) (by rw [mul_pow, sq, mul_zero]), ih]

private theorem posFactors (l : List (Coord I)) : Positive x (factors x l) := by
  have one : Positive x 1 := by simpa using Positive.nat (x:=x) 1
  have pw (y : R) (hy : Positive x y) (n : ℕ) : Positive x (y^n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact .mul ih hy
  induction l with
  | nil => exact one
  | cons h l ih =>
    rcases h with ⟨i,a,k⟩
    exact .mul (pw _ (.add one (.mul (.nat a) (.hodge i))) _) (pw _ ih 2)

end WeightProduct

open WeightProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05727_c2.main := by
  intro I R _ x sq
  refine ⟨collapse x sq, ?_⟩
  intro ls
  induction ls with
  | nil => simpa [total] using Positive.nat (x:=x) 1
  | cons h ls ih =>
    rcases h with ⟨l,c⟩
    rw [total, collapse x sq]
    exact .mul (posFactors x l) ih
