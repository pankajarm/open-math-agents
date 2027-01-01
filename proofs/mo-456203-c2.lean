import OMAStatements.S_mo_456203_c2
import Mathlib

namespace W5_456203

open OMA.S_mo_456203_c2

/-- The unit `1 + 0 i`. -/
def one (p : ℕ) : circle p := ⟨(1, 0), by simp⟩

lemma mul_conj {p : ℕ} (z : circle p) : cmul z (conj z) = one p := by
  apply Subtype.ext
  simp only [cmul, conj, one, Prod.mk.injEq]
  exact ⟨by linear_combination z.2, by ring⟩

lemma f_one {p : ℕ} (f : circle p → (ZMod (p + 2))ˣ) (hf : ∀ z w, f (cmul z w) = f z * f w) :
    f (one p) = 1 := by
  have h : cmul (one p) (one p) = one p := by
    apply Subtype.ext; simp [cmul, one]
  have := hf (one p) (one p)
  rw [h] at this
  exact (mul_eq_left.mp this.symm)

end W5_456203

open W5_456203 OMA.S_mo_456203_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_456203_c2.main := by
  intro p hp f hf
  have h1 := f_one f hf
  have hinv : ∀ z, f (conj z) = (f z)⁻¹ := by
    intro z
    have := hf z (conj z)
    rw [mul_conj, h1] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)
  refine ⟨hinv, fun hinj hsym => ?_⟩
  have : Fact (2 < p) := ⟨hp⟩
  let z : circle p := ⟨(0, 1), by simp⟩
  have hz : f (cmul z z) = f (one p) := by
    rw [hf, h1]
    have e := hinv z
    rw [hsym z] at e
    calc f z * f z = f z * (f z)⁻¹ := by rw [← e]
      _ = 1 := mul_inv_cancel _
  have := congrArg (fun w : circle p => w.1.1) (hinj hz)
  simp [z, cmul, one] at this
  exact ZMod.neg_one_ne_one this
