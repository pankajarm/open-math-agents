import OMAStatements.S_arxiv_2405_00996_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2405_00996_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00996_c2.main := by
  intro E V _ _ _ _ B G D P M W C hc hP hM cs grad rule
  have cross : ∀ f g r s, eigen B G D f r → eigen B G D g s →
      |G (D f) (W g)| ≤ r*C := by
    rintro f g r s ⟨hr,hf,h⟩ ⟨_,hg,_⟩
    have e := h f
    rw [hf,mul_one] at e
    have w := grad g
    rw [hg,mul_one] at w
    have z := cs (D f) (W g)
    rw [e] at z
    have z' := z.trans (mul_le_mul_of_nonneg_left w (sq_nonneg _))
    rw [← mul_pow, ← sq_abs] at z'
    nlinarith [mul_nonneg hr.le hc,abs_nonneg (G (D f) (W g))]
  have estimate : ∀ f g r s, eigen B G D f r → eigen B G D g s →
      |r-s| * |B f (P g)| ≤ C := by
    intro f g r s hf hg
    have pos := add_pos hf.1 hg.1
    have a := hf.2.2 (P g)
    have b := hg.2.2 (P f)
    rw [rule,map_add] at a
    rw [rule,map_add,hM (D g),hP g] at b
    have eq : (r+s)*((r-s)*B f (P g)) = G (D f) (W g) - G (D g) (W f) := by
      linarith
    apply le_of_mul_le_mul_left _ pos
    calc
      _ = |(r+s)*((r-s)*B f (P g))| := by rw [abs_mul, abs_of_pos pos, abs_mul]
      _ ≤ |G (D f) (W g)| + |G (D g) (W f)| := by rw [eq]; exact abs_sub _ _
      _ ≤ r*C+s*C := add_le_add (cross _ _ _ _ hf hg) (cross _ _ _ _ hg hf)
      _ = _ := (add_mul r s C).symm
  refine ⟨estimate,?_⟩
  intro f g r s hf hg gap ε hε
  obtain ⟨N,hN⟩ := gap (C/ε)
  refine ⟨N,?_⟩
  intro n hn
  have h := (div_lt_iff₀ hε).mp (hN n hn)
  apply lt_of_not_ge
  intro he
  have e := mul_le_mul_of_nonneg_left he (abs_nonneg (r n-s n))
  exact (not_le_of_gt h) (e.trans (estimate _ _ _ _ (hf n) (hg n)))
