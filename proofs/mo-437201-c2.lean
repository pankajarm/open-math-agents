import OMAStatements.S_mo_437201_c2
import Mathlib

namespace MO437201C2

open MvPolynomial OMA.S_mo_437201_c2

variable {k : Type} [Field k] {m r : ℕ} (g : Fin r → MvPolynomial (Fin m) k)

/-- Substitution `y_i ↦ g_i(x)`. -/
noncomputable def psi : Fin m ⊕ Fin r → MvPolynomial (Fin m ⊕ Fin r) k :=
  Sum.elim (fun j => X (Sum.inl j)) (fun i => rename Sum.inl (g i))

theorem X_sub_psi_mem (v : Fin m ⊕ Fin r) :
    X v - psi g v ∈ Ideal.span (Set.range (graphEqs g)) := by
  rcases v with j | i
  · simp [psi]
  · exact Ideal.subset_span ⟨i, rfl⟩

theorem sub_bind_mem (f : MvPolynomial (Fin m ⊕ Fin r) k) :
    f - bind₁ (psi g) f ∈ Ideal.span (Set.range (graphEqs g)) := by
  set I := Ideal.span (Set.range (graphEqs g))
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h : p + q - bind₁ (psi g) (p + q) = (p - bind₁ (psi g) p) + (q - bind₁ (psi g) q) := by
      rw [map_add]; ring
    rw [h]; exact I.add_mem hp hq
  | mul_X p v hp =>
    have h : p * X v - bind₁ (psi g) (p * X v) =
        (p - bind₁ (psi g) p) * X v + bind₁ (psi g) p * (X v - psi g v) := by
      rw [map_mul, bind₁_X_right]; ring
    rw [h]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (X_sub_psi_mem g v))

theorem eval_bind (p : Fin m ⊕ Fin r → k) (f : MvPolynomial (Fin m ⊕ Fin r) k) :
    eval p (bind₁ (psi g) f) =
      eval (Sum.elim (p ∘ Sum.inl) (fun i => eval (p ∘ Sum.inl) (g i))) f := by
  show eval₂Hom (RingHom.id k) p (bind₁ (psi g) f) = _
  rw [eval₂Hom_bind₁]
  have h : (fun v => eval₂Hom (RingHom.id k) p (psi g v)) =
      Sum.elim (p ∘ Sum.inl) (fun i => eval (p ∘ Sum.inl) (g i)) := by
    funext v
    rcases v with j | i
    · simp [psi]
    · show eval p (rename Sum.inl (g i)) = _
      rw [eval_rename]; rfl
  rw [h]
  rfl

theorem graph_mem (p : Fin m ⊕ Fin r → k) :
    Sum.elim (p ∘ Sum.inl) (fun i => eval (p ∘ Sum.inl) (g i)) ∈ graph g := by
  intro i
  simp only [Sum.elim_inr]
  congr 1

end MO437201C2

open MvPolynomial OMA.S_mo_437201_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_437201_c2.main := by
  intro k _ _ m r g
  refine ⟨?_, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · ext p
    simp only [Set.mem_setOf_eq, graphEqs, map_sub, eval_X, eval_rename, sub_eq_zero]
    rfl
  · have h0 : bind₁ (MO437201C2.psi g) f = 0 := by
      apply MvPolynomial.funext
      intro p
      rw [MO437201C2.eval_bind, map_zero]
      exact hf _ (MO437201C2.graph_mem g p)
    have := MO437201C2.sub_bind_mem g f
    rwa [h0, sub_zero] at this
  · intro p hp
    have hle : Ideal.span (Set.range (graphEqs g)) ≤ RingHom.ker (eval p) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, graphEqs, map_sub, eval_X, eval_rename]
      rw [hp i, sub_self]
    exact hle hf
