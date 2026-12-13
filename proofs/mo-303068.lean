import OMAStatements.S_mo_303068
import Mathlib
-- Credit: @pankajarm

namespace X215w2D

open MvPolynomial

theorem rename_pd_zero {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (i : Fin 4)
    (hi : i.val < 2) : pderiv i (rename (Fin.natAdd 2 : Fin 2 → Fin 4) f) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename (Fin.natAdd 2 : Fin 2 → Fin 4) f h
  rw [Finset.mem_image] at this
  obtain ⟨j, _, hj⟩ := this
  have : (Fin.natAdd 2 j).val = i.val := by rw [hj]
  simp at this
  omega

theorem d0 {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (p : Fin 4 → k) :
    eval p (pderiv 0 (X 0 * X 1 + rename (Fin.natAdd 2 : Fin 2 → Fin 4) f)) = p 1 := by
  rw [map_add, rename_pd_zero f 0 (by decide), pderiv_mul]
  simp

theorem d1 {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (p : Fin 4 → k) :
    eval p (pderiv 1 (X 0 * X 1 + rename (Fin.natAdd 2 : Fin 2 → Fin 4) f)) = p 0 := by
  rw [map_add, rename_pd_zero f 1 (by decide), pderiv_mul]
  simp

theorem dj {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (p : Fin 4 → k) (j : Fin 2) :
    eval p (pderiv (Fin.natAdd 2 j) (X 0 * X 1 + rename (Fin.natAdd 2 : Fin 2 → Fin 4) f)) =
      eval (p ∘ Fin.natAdd 2) (pderiv j f) := by
  rw [map_add, pderiv_rename (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)), pderiv_mul]
  have h0 : (Fin.natAdd 2 j : Fin 4) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h1 : (Fin.natAdd 2 j : Fin 4) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [pderiv_X_of_ne (Ne.symm h0), pderiv_X_of_ne (Ne.symm h1)]
  simp [eval_rename]

theorem ev {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (p : Fin 4 → k) :
    eval p (X 0 * X 1 + rename (Fin.natAdd 2 : Fin 2 → Fin 4) f) =
      p 0 * p 1 + eval (p ∘ Fin.natAdd 2) f := by
  simp [eval_rename]

end X215w2D

open X215w2D in
theorem OMA.solution : type_of% @OMA.S_mo_303068.main := by
  intro k _ f p
  simp only []
  constructor
  · rintro ⟨hF, hd⟩
    have hp1 : p 1 = 0 := by rw [← d0 f p]; exact hd 0
    have hp0 : p 0 = 0 := by rw [← d1 f p]; exact hd 1
    refine ⟨hp0, hp1, ?_, fun j => ?_⟩
    · rw [ev, hp0, zero_mul, zero_add] at hF; exact hF
    · rw [← dj f p j]; exact hd _
  · rintro ⟨hp0, hp1, hf, hj⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [ev, hp0, zero_mul, zero_add]; exact hf
    · fin_cases i
      · show MvPolynomial.eval p (MvPolynomial.pderiv 0 _) = 0
        rw [d0]; exact hp1
      · show MvPolynomial.eval p (MvPolynomial.pderiv 1 _) = 0
        rw [d1]; exact hp0
      · have := dj f p 0
        rw [hj 0] at this
        exact this
      · have := dj f p 1
        rw [hj 1] at this
        exact this
