import OMAStatements.S_mo_247923_c2
import Mathlib

namespace MO247923
open OMA.S_mo_247923_c2
variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- multiplication by a continuous matrix function -/
noncomputable def mulM (p : X → Matrix (Fin n) (Fin n) ℂ) (hp : Continuous p) (s : C(Pre X, Fin n → ℂ)) : C(Pre X, Fin n → ℂ) :=
  ⟨fun w => (p w.1).mulVec (s w), (hp.comp continuous_fst).matrix_mulVec s.continuous⟩

lemma split (p : X → Matrix (Fin n) (Fin n) ℂ) (hc : Continuous p) (hp : ∀ x, p x * p x = p x)
    (f f1 f2 : X → ℂ → Matrix (Fin n) (Fin n) ℂ) (h1 : ∀ x z, p x * f x z = f1 x z * p x)
    (h2 : ∀ x z, (1 - p x) * f x z = f2 x z * (1 - p x)) :
    Nonempty (sections 1 f ≃ₗ[funRing X] sections p f1 × sections (1 - p) f2) := by
  have hc' : Continuous (1 - p) := continuous_const.sub hc
  have hq : ∀ x, (1 - p x) * (1 - p x) = 1 - p x := fun x => by rw [mul_sub, mul_one, sub_mul, one_mul, hp]; simp
  have hpq : ∀ x, p x * (1 - p x) = 0 := fun x => by rw [mul_sub, mul_one, hp, sub_self]
  have hqp : ∀ x, (1 - p x) * p x = 0 := fun x => by rw [sub_mul, one_mul, hp, sub_self]
  let F : sections 1 f →ₗ[funRing X] sections p f1 × sections (1 - p) f2 :=
    { toFun := fun s => (⟨mulM p hc s.1, fun w => by
          change (p w.1).mulVec ((p w.1).mulVec (s.1 w)) = (p w.1).mulVec (s.1 w)
          rw [Matrix.mulVec_mulVec, hp], fun x z hz => by
          change (p x).mulVec (s.1 (x, true, z)) = (f1 x z).mulVec ((p x).mulVec (s.1 (x, false, z)))
          rw [s.2.2 x z hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1]⟩,
        ⟨mulM (1 - p) hc' s.1, fun w => by
          change (1 - p w.1).mulVec ((1 - p w.1).mulVec (s.1 w)) = (1 - p w.1).mulVec (s.1 w)
          rw [Matrix.mulVec_mulVec, hq], fun x z hz => by
          change (1 - p x).mulVec (s.1 (x, true, z)) = (f2 x z).mulVec ((1 - p x).mulVec (s.1 (x, false, z)))
          rw [s.2.2 x z hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2]⟩)
      map_add' := fun s t => by
        refine Prod.ext (Subtype.ext (ContinuousMap.ext fun w => ?_)) (Subtype.ext (ContinuousMap.ext fun w => ?_))
        · exact Matrix.mulVec_add (p w.1) (s.1 w) (t.1 w)
        · exact Matrix.mulVec_add (1 - p w.1) (s.1 w) (t.1 w)
      map_smul' := fun r s => by
        refine Prod.ext (Subtype.ext (ContinuousMap.ext fun w => ?_)) (Subtype.ext (ContinuousMap.ext fun w => ?_))
        · exact Matrix.mulVec_smul (p w.1) (r.1 w) (s.1 w)
        · exact Matrix.mulVec_smul (1 - p w.1) (r.1 w) (s.1 w) }
  have sum : ∀ x (v : Fin n → ℂ), (p x).mulVec v + (1 - p x).mulVec v = v := fun x v => by
    rw [← Matrix.add_mulVec]; simp
  refine ⟨LinearEquiv.ofBijective F ⟨fun s t h => ?_, fun ⟨a, b⟩ => ?_⟩⟩
  · apply Subtype.ext; ext1 w
    have e1 : (p w.1).mulVec (s.1 w) = (p w.1).mulVec (t.1 w) := congrArg (fun u => u.1.1 w) h
    have e2 : (1 - p w.1).mulVec (s.1 w) = (1 - p w.1).mulVec (t.1 w) := congrArg (fun u => u.2.1 w) h
    rw [← sum w.1 (s.1 w), e1, e2, sum]
  · have a1 : ∀ w : Pre X, (p w.1).mulVec (a.1 w) = a.1 w := a.2.1
    have b1 : ∀ w : Pre X, (1 - p w.1).mulVec (b.1 w) = b.1 w := b.2.1
    have pb : ∀ w : Pre X, (p w.1).mulVec (b.1 w) = 0 := fun w => by
      rw [← b1 w, Matrix.mulVec_mulVec, hpq, Matrix.zero_mulVec]
    have qa : ∀ w : Pre X, (1 - p w.1).mulVec (a.1 w) = 0 := fun w => by
      rw [← a1 w, Matrix.mulVec_mulVec, hqp, Matrix.zero_mulVec]
    refine ⟨⟨a.1 + b.1, fun w => Matrix.one_mulVec _, fun x z hz => ?_⟩, ?_⟩
    · change a.1 (x, true, z) + b.1 (x, true, z) = (f x z).mulVec (a.1 (x, false, z) + b.1 (x, false, z))
      have a1' : (p x).mulVec (a.1 (x, false, z)) = a.1 (x, false, z) := a1 (x, false, z)
      have b1' : (1 - p x).mulVec (b.1 (x, false, z)) = b.1 (x, false, z) := b1 (x, false, z)
      have pb' : (p x).mulVec (b.1 (x, false, z)) = 0 := pb (x, false, z)
      have qa' : (1 - p x).mulVec (a.1 (x, false, z)) = 0 := qa (x, false, z)
      rw [← sum x ((f x z).mulVec _), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_add (p x), Matrix.mulVec_add (1 - p x), a1', pb', qa', b1', add_zero, zero_add,
        a.2.2 x z hz, b.2.2 x z hz]
    · refine Prod.ext (Subtype.ext (ContinuousMap.ext fun w => ?_)) (Subtype.ext (ContinuousMap.ext fun w => ?_))
      · change (p w.1).mulVec (a.1 w + b.1 w) = a.1 w
        rw [Matrix.mulVec_add, a1, pb, add_zero]
      · change (1 - p w.1).mulVec (a.1 w + b.1 w) = b.1 w
        rw [Matrix.mulVec_add, qa, b1, zero_add]

end MO247923

open MO247923 OMA.S_mo_247923_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_247923_c2.main := by
  intro X _ _ _ n p hc hp _
  obtain ⟨e1⟩ := split p hc hp (bott p) gam 1
    (fun x z => by simp only [bott, gam, mul_add, Matrix.mul_smul, hp]; simp [sub_smul])
    (fun x z => by
      simp only [bott, mul_add, Matrix.mul_smul, sub_mul, hp, one_mul, sub_self, smul_zero, add_zero, mul_one]
      exact (one_mul _).symm)
  obtain ⟨e2⟩ := split p hc hp 1 1 1 (fun x z => by exact (mul_one _).trans (one_mul _).symm)
    (fun x z => by exact (mul_one _).trans (one_mul _).symm)
  refine ⟨⟨e1⟩, ⟨(e1.prodCongr (LinearEquiv.refl _ _)).trans ((LinearEquiv.prodAssoc _ _ _ _).trans
    ((LinearEquiv.refl _ _).prodCongr ((LinearEquiv.prodComm _ _ _).trans e2.symm)))⟩⟩
