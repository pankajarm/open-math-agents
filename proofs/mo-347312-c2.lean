import OMAStatements.S_mo_347312_c2
import Mathlib

namespace Sol347312
open OMA.S_mo_347312_c2 MvPolynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

theorem aug_inc (s : Str0 k A) (p : MvPolynomial (Fin s.dim) k) : aug k A (inc k A s p) = s.alg p := by
  have : (aug k A).comp (inc k A s) = s.alg := by
    ext i
    simp [aug, inc]
  exact DFunLike.congr_fun this p

theorem aug_faces : (aug k A).comp (d0 k A) = (aug k A).comp (d1 k A) := by
  ext v
  simp only [AlgHom.comp_apply, d0, d1, aeval_X, aug_inc]
  exact (aug_inc ⟨v.1.dim, v.1.tgt.alg.comp v.1.map⟩ (X v.2)).symm

theorem d0s : (d0 k A).comp (s0 k A) = AlgHom.id k _ := by
  ext1 v
  simp [d0, s0, inc]

theorem d1s : (d1 k A).comp (s0 k A) = AlgHom.id k _ := by
  ext1 v
  simp [d1, s0, inc]

/-- joined by an element of `P_1` -/
def R (x y : P0 k A) : Prop := ∃ z : P1 k A, d1 k A z = x ∧ d0 k A z = y

theorem R.refl (x : P0 k A) : R x x :=
  ⟨s0 k A x, DFunLike.congr_fun d1s x, DFunLike.congr_fun d0s x⟩

theorem R.add {x y x' y' : P0 k A} (h : R x y) (h' : R x' y') : R (x + x') (y + y') := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z + z', by simp, by simp⟩

theorem R.mul {x y x' y' : P0 k A} (h : R x y) (h' : R x' y') : R (x * x') (y * y') := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨z', rfl, rfl⟩ := h'
  exact ⟨z * z', by simp, by simp⟩

theorem R.neg {x y : P0 k A} (h : R x y) : R (-x) (-y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨- z, by simp, by simp⟩

theorem R.trans {x y w : P0 k A} (h : R x y) (h' : R y w) : R x w := by
  have := (h.add h').add (R.refl y).neg
  simpa using this

theorem R.symm {x y : P0 k A} (h : R x y) : R y x := by
  have := (h.neg.add (R.refl x)).add (R.refl y)
  simpa using this

/-- the variable of the string `k[1] → A`, `X ↦ a` -/
noncomputable def u (a : A) : P0 k A := inc k A ⟨1, aeval (fun _ => a)⟩ (X 0)

theorem R_u (s : Str0 k A) (p : MvPolynomial (Fin s.dim) k) {a : A} (ha : s.alg p = a) :
    R (u a) (inc k A s p) := by
  subst ha
  refine ⟨X ⟨⟨1, s, aeval (fun _ => p)⟩, 0⟩, ?_, ?_⟩
  · have : s.alg.comp (aeval (fun _ : Fin 1 => p)) = aeval (fun _ => s.alg p) := by
      ext i; simp
    have key : ∀ f g : MvPolynomial (Fin 1) k →ₐ[k] A, f = g →
        inc k A ⟨1, f⟩ (X 0) = inc k A ⟨1, g⟩ (X 0) := by
      rintro f _ rfl; rfl
    simp only [d1, aeval_X]
    exact key _ _ this
  · simp [d0]

theorem R_main (x : P0 k A) : R x (u (aug k A x)) := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    have h := (R_u (⟨0, Algebra.ofId _ _ |>.comp (aeval (fun i => i.elim0))⟩ : Str0 k A) (C c) rfl).symm
    have e : aug k A (C c) = algebraMap k A c := (aug k A).commutes c
    rw [e]
    simpa [inc, Algebra.ofId_apply] using h
  | add x y hx hy =>
    refine (hx.add hy).trans ?_
    let s : Str0 k A := ⟨2, aeval ![aug k A x, aug k A y]⟩
    have h0 := R_u s (X 0) (a := aug k A x) (by simp [s])
    have h1 := R_u s (X 1) (a := aug k A y) (by simp [s])
    have h2 := R_u s (X 0 + X 1) (a := aug k A (x + y)) (by simp [s])
    refine (h0.add h1).trans ?_
    rw [← map_add]
    exact h2.symm
  | mul_X x v hx =>
    obtain ⟨t, i⟩ := v
    have hv : R (X ⟨t, i⟩ : P0 k A) (u (t.alg (X i))) := by
      have := (R_u t (X i) rfl).symm
      simpa [inc] using this
    refine (hx.mul hv).trans ?_
    let s : Str0 k A := ⟨2, aeval ![aug k A x, t.alg (X i)]⟩
    have h0 := R_u s (X 0) (a := aug k A x) (by simp [s])
    have h1 := R_u s (X 1) (a := t.alg (X i)) (by simp [s])
    have h2 := R_u s (X 0 * X 1) (a := aug k A (x * X ⟨t, i⟩)) (by simp [s, aug])
    refine (h0.mul h1).trans ?_
    rw [← map_mul]
    exact h2.symm

end Sol347312

open Sol347312
theorem OMA.solution : type_of% @OMA.S_mo_347312_c2.main := by
  intro k A _ _ _
  refine ⟨⟨fun a => ⟨u a, ?_⟩, aug_faces, d0s, d1s⟩, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · rw [u, aug_inc]; simp
  · have := (R_main y).symm
    rw [← h] at this
    exact (R_main x).trans this
  · rintro ⟨z, rfl, rfl⟩
    exact (DFunLike.congr_fun aug_faces z).symm
