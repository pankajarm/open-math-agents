import OMAStatements.S_mo_383817_c2
import Mathlib

namespace P383817
open OMA.S_mo_383817_c2
open scoped TensorProduct

variable {k A B E : Type} [Field k] [CommRing A] [CommRing B] [Algebra k B] [Algebra A B] [AddCommGroup E] [Module A E]

noncomputable def nab (h : ∀ r : A, KaehlerDifferential.D k B (algebraMap A B r) = 0) :
    B ⊗[A] E →+ (B ⊗[A] E) ⊗[B] (Ω[B⁄k]) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c : B => AddMonoidHom.mk' (fun e : E => ((1 : B) ⊗ₜ[A] e) ⊗ₜ[B] KaehlerDifferential.D k B c)
        fun e e' => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
      fun c c' => by ext e; simp [TensorProduct.tmul_add])
    fun r c e => by
      change ((1 : B) ⊗ₜ[A] e) ⊗ₜ[B] KaehlerDifferential.D k B (r • c) = ((1 : B) ⊗ₜ[A] (r • e)) ⊗ₜ[B] KaehlerDifferential.D k B c
      rw [Algebra.smul_def, Derivation.leibniz, h, smul_zero, add_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Algebra.smul_def, mul_one]

theorem nab_tmul (h : ∀ r : A, KaehlerDifferential.D k B (algebraMap A B r) = 0) (c : B) (e : E) :
    nab (k := k) h (c ⊗ₜ[A] e) = ((1 : B) ⊗ₜ[A] e) ⊗ₜ[B] KaehlerDifferential.D k B c := rfl

theorem tm (c : B) (e : E) : c ⊗ₜ[A] e = c • ((1 : B) ⊗ₜ[A] e) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem canon (h : ∀ r : A, KaehlerDifferential.D k B (algebraMap A B r) = 0) : IsCanonical (nab (k := k) (E := E) h) := by
  refine ⟨fun c s => ?_, fun e => by rw [nab_tmul]; simp⟩
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul d e =>
    rw [TensorProduct.smul_tmul', nab_tmul, nab_tmul, smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, tm d e, TensorProduct.smul_tmul, add_comm]
  | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add, TensorProduct.add_tmul]; abel

theorem uniq {n n' : B ⊗[A] E →+ (B ⊗[A] E) ⊗[B] (Ω[B⁄k])} (h : IsCanonical n) (h' : IsCanonical n') : n = n' := by
  ext s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul d e => rw [tm, h.1, h'.1, h.2, h'.2]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem form {n : B ⊗[A] E →+ (B ⊗[A] E) ⊗[B] (Ω[B⁄k])} (h : IsCanonical n) (a : B ⊗[A] E) (a' : B ⊗[A] E →ₗ[B] B)
    (ι : Type) [Fintype ι] (b : Module.Basis ι A E) :
    contract a' (n a) = ∑ i, a' (1 ⊗ₜ[A] b i) • KaehlerDifferential.D k B ((b.baseChange B).repr a i) := by
  conv_lhs => rw [← (b.baseChange B).sum_repr a]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.1, Module.Basis.baseChange_apply, h.2, smul_zero, zero_add]
  simp [contract]

end P383817

theorem OMA.solution : type_of% @OMA.S_mo_383817_c2.main := by
  intro p _ k A B E _ _ _ _ _ _ _ _ σ hσ
  have h : ∀ r : A, KaehlerDifferential.D k B (algebraMap A B r) = 0 := by
    intro r
    rw [hσ, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
  exact ⟨⟨P383817.nab h, P383817.canon h, fun n hn => P383817.uniq hn (P383817.canon h)⟩,
    fun n hn a a' ι _ b => P383817.form hn a a' ι b⟩
