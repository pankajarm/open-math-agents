import OMAStatements.S_mo_254892
import Mathlib

namespace OMA.W2693b

noncomputable section

open SkewMonoidAlgebra

variable {A G M : Type} [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M]

abbrev Compat (p : Module A M × DistribMulAction G M) : Prop :=
  ∀ (g : G) (a : A) (m : M),
    @HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g
      (@HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) a m) =
    @HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) (g • a)
      (@HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g m)

def fwdA (P : Module (SkewMonoidAlgebra A G) M) : Module A M :=
  letI := P; Module.compHom M (singleOneRingHom (k := A) (G := G))

def fwdG (P : Module (SkewMonoidAlgebra A G) M) : DistribMulAction G M :=
  letI := P; DistribMulAction.compHom M (of A G)

theorem fwdA_smul (P : Module (SkewMonoidAlgebra A G) M) (a : A) (m : M) :
    (letI := fwdA P; a • m) = (letI := P; (single 1 a : SkewMonoidAlgebra A G) • m) := rfl

theorem fwdG_smul (P : Module (SkewMonoidAlgebra A G) M) (g : G) (m : M) :
    (letI := fwdG P; g • m) = (letI := P; (single g 1 : SkewMonoidAlgebra A G) • m) := rfl

theorem fwd_compat (P : Module (SkewMonoidAlgebra A G) M) : Compat (fwdA P, fwdG P) := by
  intro g a m
  change (letI := P; (single g 1 : SkewMonoidAlgebra A G) • ((single 1 a : SkewMonoidAlgebra A G) • m))
    = (letI := P; (single 1 (g • a) : SkewMonoidAlgebra A G) • ((single g 1 : SkewMonoidAlgebra A G) • m))
  letI := P
  rw [← mul_smul, ← mul_smul, single_mul_single, single_mul_single]
  simp

def bwdHom (p : Module A M × DistribMulAction G M) (h : Compat p) :
    SkewMonoidAlgebra A G →+* AddMonoid.End M :=
  letI := p.1; letI := p.2
  liftNCRingHom (Module.toAddMonoidEnd A M) (DistribMulAction.toAddMonoidEnd G M)
    (by
      intro x y
      ext m
      exact (h y x m).symm)

def bwd (p : Module A M × DistribMulAction G M) (h : Compat p) :
    Module (SkewMonoidAlgebra A G) M :=
  Module.compHom M (bwdHom p h)

theorem bwd_smul_single (p : Module A M × DistribMulAction G M) (h : Compat p) (g : G) (a : A)
    (m : M) : (letI := bwd p h; (single g a : SkewMonoidAlgebra A G) • m) =
      (letI := p.1; letI := p.2; a • (g • m)) := by
  change bwdHom p h (single g a) m = _
  simp [bwdHom, liftNCRingHom]
  rfl

def equiv : Module (SkewMonoidAlgebra A G) M ≃
    { p : Module A M × DistribMulAction G M // Compat p } where
  toFun P := ⟨(fwdA P, fwdG P), fwd_compat P⟩
  invFun p := bwd p.1 p.2
  left_inv P := by
    show bwd (fwdA P, fwdG P) (fwd_compat P) = P
    apply Module.ext'
    intro r m
    induction r using SkewMonoidAlgebra.induction_on with
    | zero =>
      exact (@zero_smul (SkewMonoidAlgebra A G) M _ _
          (by letI := bwd (fwdA P, fwdG P) (fwd_compat P); infer_instance) m).trans
        (@zero_smul (SkewMonoidAlgebra A G) M _ _ (by letI := P; infer_instance) m).symm
    | single g a =>
      rw [bwd_smul_single]
      change (letI := P; (single 1 a : SkewMonoidAlgebra A G) • ((single g 1 : SkewMonoidAlgebra A G) • m)) = _
      letI := P
      rw [← mul_smul, single_mul_single]
      simp
    | add x y hx hy =>
      exact ((@add_smul _ M _ _ (bwd (fwdA P, fwdG P) (fwd_compat P)) x y m).trans
        (by rw [hx, hy])).trans (@add_smul _ M _ _ P x y m).symm
  right_inv p := by
    obtain ⟨⟨pA, pG⟩, h⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · apply Module.ext'
      intro a m
      change (letI := bwd (pA, pG) h; (single 1 a : SkewMonoidAlgebra A G) • m) = _
      rw [bwd_smul_single]
      change (letI := pA; letI := pG; a • ((1 : G) • m)) = _
      letI := pA; letI := pG
      rw [one_smul]
    · ext g m
      change (letI := bwd (pA, pG) h; (single g 1 : SkewMonoidAlgebra A G) • m) = _
      rw [bwd_smul_single]
      change (letI := pA; letI := pG; (1 : A) • (g • m)) = _
      letI := pA; letI := pG
      rw [one_smul]
      rfl

theorem aux : ∀ (A G M : Type) [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M],
      (∀ (a b : A) (g h : G),
        SkewMonoidAlgebra.single g a * SkewMonoidAlgebra.single h b =
          SkewMonoidAlgebra.single (g * h) (a * g • b)) ∧
      Nonempty (Module (SkewMonoidAlgebra A G) M ≃
        { p : Module A M × DistribMulAction G M //
          ∀ (g : G) (a : A) (m : M),
            @HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g
              (@HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) a m) =
            @HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) (g • a)
              (@HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g m) }) := by
  intro A G M _ _ _ _
  exact ⟨fun a b g h => single_mul_single, ⟨equiv⟩⟩

end

end OMA.W2693b

theorem OMA.solution : type_of% @OMA.S_mo_254892.main := OMA.W2693b.aux
