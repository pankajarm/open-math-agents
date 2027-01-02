import OMAStatements.S_mo_202358_c2
import Mathlib

open CategoryTheory OMA.S_mo_202358_c2

namespace MO202358Stack

/-- The matrix-type representation attached to a point after a choice of basis. -/
noncomputable def rep {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A] {d : ℕ}
    (M : ModPt k A d) : A →ₐ[k] Module.End k (Fin d → k) :=
  ((Module.finBasisOfFinrankEq k M.V M.dim).equivFun.conjAlgEquiv k).toAlgHom.comp
    (Algebra.lsmul k k M.V)

theorem rep_apply {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A] {d : ℕ}
    (M : ModPt k A d) (a : A) (v : M.V) :
    rep M a ((Module.finBasisOfFinrankEq k M.V M.dim).equivFun v) =
      (Module.finBasisOfFinrankEq k M.V M.dim).equivFun (a • v) := by
  simp [rep, LinearEquiv.conjAlgEquiv_apply]

theorem iso_of_rep_eq {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A] {d : ℕ}
    (M N : ModPt k A d) (h : rep M = rep N) : Nonempty (M ≅ N) := by
  let eM := (Module.finBasisOfFinrankEq k M.V M.dim).equivFun
  let eN := (Module.finBasisOfFinrankEq k N.V N.dim).equivFun
  let e := eM.trans eN.symm
  let f : M.V ≃ₗ[A] N.V :=
    { e with
      map_smul' := by
        intro a v
        change eN.symm (eM (a • v)) = a • eN.symm (eM v)
        apply eN.injective
        rw [LinearEquiv.apply_symm_apply]
        have h1 := rep_apply M a v
        have h2 := rep_apply N a (eN.symm (eM v))
        change rep M a (eM v) = eM (a • v) at h1
        change rep N a (eN (eN.symm (eM v))) = eN (a • eN.symm (eM v)) at h2
        rw [← h1, ← h2, LinearEquiv.apply_symm_apply, h] }
  exact ⟨Groupoid.isoEquivHom M N |>.symm f⟩

theorem finite_algHom (k : Type) [Field k] [Finite k] (A B : Type) [Ring A] [Algebra k A]
    [hA : Algebra.FiniteType k A] [Ring B] [Algebra k B] [Finite B] : Finite (A →ₐ[k] B) := by
  obtain ⟨S, hS⟩ := hA.out
  refine Finite.of_injective (fun (f : A →ₐ[k] B) (s : S) => f s.1) ?_
  intro f g h
  refine AlgHom.ext_of_adjoin_eq_top hS ?_
  intro x hx
  exact congrFun h ⟨x, hx⟩

theorem finite_modPt (k : Type) [Field k] [Finite k] (A : Type) [Ring A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) : Finite (Pi0 (ModPt k A d)) := by
  have : Finite (Module.End k (Fin d → k)) :=
    Finite.of_injective (fun f : Module.End k (Fin d → k) => (f : (Fin d → k) → (Fin d → k)))
      DFunLike.coe_injective
  have := finite_algHom k A (Module.End k (Fin d → k))
  refine Finite.of_injective (fun q : Pi0 (ModPt k A d) => rep (Quotient.out q)) ?_
  intro p q h
  rw [← Quotient.out_eq p, ← Quotient.out_eq q]
  exact Quotient.sound (iso_of_rep_eq _ _ h)

/-- `k ^ d` with the variable acting as the scalar `c`. -/
noncomputable def scalarPt (k : Type) [Field k] (d : ℕ) (c : k) : ModPt k (Polynomial k) d where
  V := Module.AEval' (c • (LinearMap.id : (Fin d → k) →ₗ[k] (Fin d → k)))
  fin := Module.Finite.equiv (Module.AEval'.of (c • (LinearMap.id : (Fin d → k) →ₗ[k] (Fin d → k))))
  dim := by
    rw [← (Module.AEval'.of (c • (LinearMap.id : (Fin d → k) →ₗ[k] (Fin d → k)))).finrank_eq]
    simp

theorem X_smul_scalarPt (k : Type) [Field k] (d : ℕ) (c : k) (v : (scalarPt k d c).V) :
    (Polynomial.X : Polynomial k) • v = c • v := by
  obtain ⟨w, rfl⟩ := (Module.AEval'.of (c • (LinearMap.id : (Fin d → k) →ₗ[k] (Fin d → k)))).surjective v
  have := Module.AEval'.X_smul_of (c • (LinearMap.id : (Fin d → k) →ₗ[k] (Fin d → k))) w
  refine this.trans ?_
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  rfl

theorem scalarPt_inj (k : Type) [Field k] (d : ℕ) (hd : 1 ≤ d) (b c : k)
    (h : Nonempty (scalarPt k d b ≅ scalarPt k d c)) : b = c := by
  obtain ⟨i⟩ := h
  let f : (scalarPt k d b).V ≃ₗ[Polynomial k] (scalarPt k d c).V := i.hom
  have hpos : 0 < Module.finrank k (scalarPt k d b).V := by rw [(scalarPt k d b).dim]; exact hd
  have : Nontrivial (scalarPt k d b).V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : (scalarPt k d b).V)
  have h1 : f ((Polynomial.X : Polynomial k) • v) = (Polynomial.X : Polynomial k) • f v :=
    f.map_smul _ _
  have h2 : f (b • v) = b • f v := by
    rw [← algebraMap_smul (Polynomial k) b v, f.map_smul, algebraMap_smul]
  rw [X_smul_scalarPt, X_smul_scalarPt, h2] at h1
  have hfv : f v ≠ 0 := fun h0 => hv (f.map_eq_zero_iff.mp h0)
  exact smul_left_injective k hfv h1

theorem poly_iff (k : Type) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    Finite (Pi0 (ModPt k (Polynomial k) d)) ↔ Finite k := by
  constructor
  · intro _
    refine Finite.of_injective (β := Pi0 (ModPt k (Polynomial k) d))
      (fun c : k => (Quotient.mk _ (scalarPt k d c) : Pi0 (ModPt k (Polynomial k) d))) ?_
    intro b c h
    exact scalarPt_inj k d hd b c (Quotient.exact h)
  · intro _
    exact finite_modPt k (Polynomial k) d

theorem bmu_iso_iff (n : ℕ) (k : Type) [Field k] (x y : BMuPt n k) :
    Nonempty (x ≅ y) ↔ (QuotientGroup.mk x.a : kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range) =
      QuotientGroup.mk y.a := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨i⟩
    obtain ⟨u, hu⟩ : {u : kˣ // y.a = u ^ n * x.a} := i.hom
    exact ⟨u, by rw [hu, powMonoidHom_apply, mul_comm (u ^ n), inv_mul_cancel_left]⟩
  · rintro ⟨u, hu⟩
    rw [powMonoidHom_apply] at hu
    let f : x ⟶ y := (⟨u, by rw [hu, mul_comm, mul_inv_cancel_left]⟩ : {u : kˣ // y.a = u ^ n * x.a})
    exact ⟨(Groupoid.isoEquivHom x y).symm f⟩

noncomputable def bmuEquiv (n : ℕ) (k : Type) [Field k] :
    Pi0 (BMuPt n k) ≃ kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range :=
  Equiv.ofBijective
    (Quotient.lift (fun x : BMuPt n k => QuotientGroup.mk x.a) fun x y h => (bmu_iso_iff n k x y).mp h)
    ⟨by
      rintro ⟨x⟩ ⟨y⟩ h
      exact Quotient.sound ((bmu_iso_iff n k x y).mpr h), by
      intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨Quotient.mk _ ⟨a⟩, rfl⟩⟩

def autEquiv (n : ℕ) (k : Type) [Field k] (x : BMuPt n k) : Aut x ≃* rootsOfUnity n k where
  toFun i := ⟨i.hom.1, by
    rw [mem_rootsOfUnity]
    have h := i.hom.2
    exact (mul_eq_right.mp h.symm)⟩
  invFun u := (Groupoid.isoEquivHom x x).symm
    (⟨u.1, by rw [(mem_rootsOfUnity n u.1).mp u.2, one_mul]⟩ : {u : kˣ // x.a = u ^ n * x.a})
  left_inv i := by ext; rfl
  right_inv u := rfl
  map_mul' i j := rfl

theorem bmu_rat (n : ℕ) (hn : 2 ≤ n) : Infinite (Pi0 (BMuPt n ℚ)) := by
  let f : Nat.Primes → Pi0 (BMuPt n ℚ) := fun p =>
    Quotient.mk _ ⟨Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.ne_zero)⟩
  refine Infinite.of_injective f ?_
  intro p q h
  have h1 := Quotient.exact h
  obtain ⟨i⟩ := h1
  obtain ⟨u, hu⟩ := i.hom
  by_contra hpq
  have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hu' : (q.1 : ℚ) = (u : ℚ) ^ n * (p.1 : ℚ) := by
    have := congrArg (Units.val) hu
    simpa using this
  have := Fact.mk p.2
  have := Fact.mk q.2
  have h2 := congrArg (padicValRat p.1) hu'
  rw [padicValRat.mul (pow_ne_zero _ u.ne_zero) (Nat.cast_ne_zero.mpr p.2.ne_zero),
    padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat, padicValNat_self,
    padicValNat_primes hne] at h2
  have h3 : (n : ℤ) ∣ 1 := ⟨-padicValRat p.1 (u : ℚ), by push_cast at h2; linarith⟩
  have := Int.le_of_dvd one_pos h3
  omega

end MO202358Stack

theorem OMA.solution : type_of% @OMA.S_mo_202358_c2.main := by
  refine ⟨fun k _ _ A _ _ _ d => MO202358Stack.finite_modPt k A d,
    fun k _ d hd => MO202358Stack.poly_iff k d hd,
    fun k _ n _ => ⟨fun x => ⟨MO202358Stack.autEquiv n k x⟩, MO202358Stack.bmuEquiv n k, fun x => rfl⟩,
    fun n hn => MO202358Stack.bmu_rat n hn⟩
