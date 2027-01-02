import OMAStatements.S_arxiv_2005_07736_c2
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2005_07736_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736_c2.main := by
  let P := fun x y z w : ℤ => x%5 = 0 ∧ y%5 = 0 ∧ w%5 = 1 ∧
    (2*x + 5*z*(z+1)) % 25 = 0
  have shift (x z w : ℤ) (hw : w%5 = 1) :
      (2*(x+5*z) + 5*(z-w)*(z-w+1)) % 25 = (2*x + 5*z*(z+1)) % 25 := by
    let u := w / 5
    have ew : w = 1+5*u := by unfold u; omega
    have eq : 2*(x+5*z) + 5*(z-w)*(z-w+1) =
        (2*x + 5*z*(z+1)) + 25*(u*(5*u+1-2*z)) := by
      rw [ew]
      ring
    rw [eq]
    omega
  have zeroGen (x y z w) : P x y z w ↔ P (x+5*z) (x+y+5*z-5*w) (z-w) w := by
    unfold P
    by_cases hw : w%5 = 1
    · rw [shift x z w hw]
      omega
    · omega
  have oneGen (x y z w) : P x y z w ↔ P x y z (w+y) := by
    unfold P
    omega
  have necessary (a b c d) (h : orbit a b c d) :
      (2*a + 5*c*(c+1)) % 25 = 0 :=
    (h P (by decide) zeroGen oneGen).2.2.2
  refine ⟨necessary, ?_⟩
  intro t a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _ _ _ hm
    by_cases hn : 0 ≤ m
    · exact Or.inl (Int.eq_one_of_dvd_one hn hm)
    · have hneg : -m ∣ (1 : ℤ) := by simpa using hm
      have := Int.eq_one_of_dvd_one (by omega) hneg
      omega
  · unfold a
    omega
  · unfold a
    omega
  · intro h
    have obstruction := necessary _ _ _ _ h
    unfold a at obstruction
    omega
