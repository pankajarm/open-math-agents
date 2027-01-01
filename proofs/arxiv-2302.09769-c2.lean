import OMAStatements.S_arxiv_2302_09769_c2
import Mathlib

namespace WG00a

open OMA.S_arxiv_2302_09769_c2

lemma two_cancel (n : ℕ) (a b : ZMod (2 * n + 1)) (h : 2 * a = 2 * b) : a = b := by
  have hu : (2 : ZMod (2 * n + 1)) * ((n : ZMod (2 * n + 1)) + 1) = 1 := by
    have : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
    push_cast at this
    linear_combination this
  calc a = ((n : ZMod (2 * n + 1)) + 1) * (2 * a) := by linear_combination (-a) * hu
    _ = ((n : ZMod (2 * n + 1)) + 1) * (2 * b) := by rw [h]
    _ = b := by linear_combination b * hu

end WG00a

open WG00a OMA.S_arxiv_2302_09769_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09769_c2.main := by
  intro n _
  have hinj1 : ∀ x : ZMod (2 * n + 1), Function.Injective (tri x) := by
    intro x a b h
    simp only [tri] at h
    linear_combination -h
  have hinj2 : ∀ y : ZMod (2 * n + 1), Function.Injective (fun x => tri x y) := by
    intro y a b h
    simp only [tri] at h
    exact two_cancel n a b (by linear_combination h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
    congr 1
    simp only [tri]
    ring
  · intro x y z
    simp only [tri]
    ring
  · intro x
    simp only [tri]
    ring
  · intro x
    exact (Finite.injective_iff_bijective).1 (hinj1 x)
  · intro y
    exact (Finite.injective_iff_bijective).1 (hinj2 y)
  · intro x y h
    simp only [tri] at h
    exact two_cancel n x y (by linear_combination h)
  · apply (Finite.injective_iff_bijective).1
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [rr, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    exact Prod.ext rfl (hinj1 a h1)
  · intro i j k
    simp only [rr, tri, Prod.mk.injEq, and_true]
    ring
