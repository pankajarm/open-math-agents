import OMAStatements.S_mo_328405
import Mathlib

namespace W20u
open OMA.S_mo_328405
open scoped TensorProduct

section
variable {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L]

instance W20u_lr : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
instance W20u_la : LieAlgebra R (UniversalEnvelopingAlgebra R L) :=
  LieAlgebra.ofAssociativeAlgebra

theorem uind {C : UniversalEnvelopingAlgebra R L → Prop}
    (h0 : ∀ r : R, C (algebraMap R _ r)) (hι : ∀ x : L, C (UniversalEnvelopingAlgebra.ι R x))
    (hmul : ∀ a b, C a → C b → C (a * b)) (hadd : ∀ a b, C a → C b → C (a + b))
    (u : UniversalEnvelopingAlgebra R L) : C u := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact h0 r
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem hext {A : Type} [Ring A] [Algebra R A] (φ ψ : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (h : ∀ x : L, φ (UniversalEnvelopingAlgebra.ι R x) = ψ (UniversalEnvelopingAlgebra.ι R x)) :
    φ = ψ := by
  apply AlgHom.ext
  intro u
  exact uind (C := fun u => φ u = ψ u) (fun r => by rw [AlgHom.commutes, AlgHom.commutes]) h
    (fun a b ha hb => by rw [map_mul, map_mul, ha, hb])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb]) u

theorem dι (x : L) : diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) =
    UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R L) +
      (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x := by
  simp [diagCoproduct]

theorem eι (x : L) : counit R L (UniversalEnvelopingAlgebra.ι R x) = 0 := by
  simp [counit]

theorem comm_all (z : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L)
    (h : ∀ x : L, diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) * z =
      z * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x)) :
    ∀ u, diagCoproduct R L u * z = z * diagCoproduct R L u := by
  intro u
  refine uind (C := fun u => diagCoproduct R L u * z = z * diagCoproduct R L u) ?_ h ?_ ?_ u
  · intro r
    rw [AlgHom.commutes]
    exact Algebra.commutes r z
  · intro a b ha hb
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  · intro a b ha hb
    rw [map_add, add_mul, mul_add, ha, hb]

theorem p1 : Subalgebra.centralizer R
        (Set.range (fun x : L => diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x))) =
        diagCentralizer R L := by
  ext z
  simp only [diagCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  constructor
  · intro h u
    exact comm_all z (fun x => h x) u
  · intro h x
    exact h _

theorem cocomm : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
        diagCoproduct R L := by
  apply hext
  intro x
  rw [AlgHom.comp_apply, dι]
  simp only [AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, map_add,
    Algebra.TensorProduct.comm_tmul]
  exact add_comm _ _

theorem p2 :
      ((Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
        diagCoproduct R L) ∧
      ((Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (counit R L)
          (AlgHom.id R (UniversalEnvelopingAlgebra R L))).comp (diagCoproduct R L)) =
        AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
      ((Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
          (counit R L)).comp (diagCoproduct R L)) =
        AlgHom.id R (UniversalEnvelopingAlgebra R L)) ∧
      (∀ z, z ∈ diagCentralizer R L ↔
        Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L) z ∈ diagCentralizer R L) := by
  refine ⟨cocomm, ?_, ?_, ?_⟩
  · apply hext
    intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, dι]
    simp only [AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, map_add, Algebra.TensorProduct.map_tmul,
      eι, map_one, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul, zero_smul, one_smul, zero_add]
    simp
  · apply hext
    intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, dι]
    simp only [AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, map_add, Algebra.TensorProduct.map_tmul,
      eι, map_one, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul, zero_smul, one_smul, add_zero]
    simp
  · have hc : ∀ u, Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L) (diagCoproduct R L u) = diagCoproduct R L u := by
      intro u
      have := congrArg (fun φ => φ u) (cocomm (R := R) (L := L))
      simpa using this
    intro z
    simp only [diagCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    constructor
    · intro hz u
      rw [← hc u, ← map_mul, ← map_mul, hz u]
    · intro hz u
      have := hz u
      rw [← hc u, ← map_mul, ← map_mul] at this
      exact (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).injective this


theorem p3 (c : UniversalEnvelopingAlgebra R L)
    (hc : c ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
        Algebra.TensorProduct.includeLeft (S := R) c ∈
          Subalgebra.center R
            (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
        Algebra.TensorProduct.includeRight c ∈
          Subalgebra.center R
            (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) ∧
        Algebra.TensorProduct.includeLeft (S := R) c ∈ diagCentralizer R L ∧
        Algebra.TensorProduct.includeRight c ∈ diagCentralizer R L ∧
        diagCoproduct R L c ∈ diagCentralizer R L := by
  rw [Subalgebra.mem_center_iff] at hc
  have hL : Algebra.TensorProduct.includeLeft (S := R) c ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) := by
    rw [Subalgebra.mem_center_iff]
    intro g
    induction g using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hc a, mul_one, one_mul]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  have hR : Algebra.TensorProduct.includeRight c ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) := by
    rw [Subalgebra.mem_center_iff]
    intro g
    induction g using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hc b, mul_one, one_mul]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  refine ⟨hL, hR, ?_, ?_, ?_⟩
  · rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    intro g _
    exact Subalgebra.mem_center_iff.mp hL g
  · rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    intro g _
    exact Subalgebra.mem_center_iff.mp hR g
  · rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    rw [← map_mul, ← map_mul, hc u]

theorem key4 (x a b : L) :
    diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
        (UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) =
      (UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b) *
          diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) +
        (UniversalEnvelopingAlgebra.ι R ⁅x, a⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R b +
          UniversalEnvelopingAlgebra.ι R a ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, b⁆) := by
  rw [dι, LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem p4 (n : ℕ) (e f : Fin n → L)
    (hyp : ∀ x : L, ∑ i : Fin n,
        (UniversalEnvelopingAlgebra.ι R ⁅x, e i⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (f i) +
          UniversalEnvelopingAlgebra.ι R (e i) ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅x, f i⁆) = 0) :
        splitCasimir R L e f ∈ diagCentralizer R L ∧
        diagCoproduct R L (quadraticCasimir R L e f) =
          Algebra.TensorProduct.includeLeft (S := R) (quadraticCasimir R L e f) +
          Algebra.TensorProduct.includeRight (quadraticCasimir R L e f) +
          splitCasimir R L e f + splitCasimir R L f e := by
  constructor
  · rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    refine comm_all _ (fun x => ?_) u
    rw [splitCasimir, Finset.mul_sum, Finset.sum_mul]
    simp only [key4, Finset.sum_add_distrib, hyp x, add_zero]
  · simp only [quadraticCasimir, splitCasimir, map_sum, map_mul, dι,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    abel

theorem p6 (hab : ∀ x y : L, ⁅x, y⁆ = 0) : diagCentralizer R L = ⊤ := by
  have hιι : ∀ x y : L, UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y =
      UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
    intro x y
    have := (UniversalEnvelopingAlgebra.ι R).map_lie x y
    rw [hab, map_zero, LieRing.of_associative_ring_bracket] at this
    exact sub_eq_zero.mp this.symm
  have h1 : ∀ (x : L) (b : UniversalEnvelopingAlgebra R L),
      UniversalEnvelopingAlgebra.ι R x * b = b * UniversalEnvelopingAlgebra.ι R x := by
    intro x b
    refine uind (C := fun b => UniversalEnvelopingAlgebra.ι R x * b =
      b * UniversalEnvelopingAlgebra.ι R x) ?_ (hιι x) ?_ ?_ b
    · intro r; exact (Algebra.commutes r _).symm
    · intro a b ha hb; rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
    · intro a b ha hb; rw [mul_add, add_mul, ha, hb]
  have hcomm : ∀ a b : UniversalEnvelopingAlgebra R L, a * b = b * a := by
    intro a b
    refine uind (C := fun a => a * b = b * a) ?_ (fun x => h1 x b) ?_ ?_ a
    · intro r; exact Algebra.commutes r b
    · intro a1 a2 ha1 ha2; rw [mul_assoc, ha2, ← mul_assoc, ha1, mul_assoc]
    · intro a1 a2 ha1 ha2; rw [add_mul, mul_add, ha1, ha2]
  have hcomm2 : ∀ z w : UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L,
      z * w = w * z := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hcomm a c,
          hcomm b d]
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  rw [eq_top_iff]
  intro z _
  rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
  intro g _
  exact hcomm2 g z


theorem gen5 (h e f y : L)
    (hy : UniversalEnvelopingAlgebra.ι R ⁅y, h⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R h +
          UniversalEnvelopingAlgebra.ι R h ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅y, h⁆ +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅y, e⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R f +
            UniversalEnvelopingAlgebra.ι R e ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅y, f⁆) +
          (2 : R) • (UniversalEnvelopingAlgebra.ι R ⁅y, f⁆ ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R e +
            UniversalEnvelopingAlgebra.ι R f ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅y, e⁆) = 0) :
    diagCoproduct R L (UniversalEnvelopingAlgebra.ι R y) * sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R y) := by
  simp only [sl2SplitCasimir, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, key4]
  linear_combination (norm := module) hy

theorem p5 (h e f : L) (he : ⁅h, e⁆ = (2 : R) • e) (hf : ⁅h, f⁆ = -((2 : R) • f))
    (hef : ⁅e, f⁆ = h) (hspan : ∀ x : L, ∃ a b c : R, x = a • h + b • e + c • f) :
        sl2SplitCasimir R L h e f ∈ diagCentralizer R L ∧
        Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L) (sl2SplitCasimir R L h e f) =
          sl2SplitCasimir R L h e f ∧
        sl2QuadraticCasimir R L h e f ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L) ∧
        diagCoproduct R L (sl2QuadraticCasimir R L h e f) =
          Algebra.TensorProduct.includeLeft (S := R) (sl2QuadraticCasimir R L h e f) +
          Algebra.TensorProduct.includeRight (sl2QuadraticCasimir R L h e f) +
          (2 : R) • sl2SplitCasimir R L h e f := by
  have gH := gen5 (R := R) h e f h (by
    rw [lie_self, he, hf]
    simp only [map_zero, map_smul, map_neg, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, zero_add, add_zero, smul_zero]
    module)
  have gE := gen5 (R := R) h e f e (by
    rw [← lie_skew e h, lie_self, he, hef]
    simp only [map_zero, map_smul, map_neg, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, zero_add, add_zero, smul_zero]
    module)
  have gF := gen5 (R := R) h e f f (by
    rw [← lie_skew f h, ← lie_skew f e, lie_self, hf, hef]
    simp only [map_zero, map_smul, map_neg, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, zero_add, add_zero, smul_zero]
    module)
  have hcg : ∀ x : L, diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) *
      sl2SplitCasimir R L h e f =
      sl2SplitCasimir R L h e f * diagCoproduct R L (UniversalEnvelopingAlgebra.ι R x) := by
    intro x
    obtain ⟨a, b, c, rfl⟩ := hspan x
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, gH, gE, gF]
  have rHE : UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R e -
      UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R h =
      UniversalEnvelopingAlgebra.ι R e + UniversalEnvelopingAlgebra.ι R e := by
    have := (UniversalEnvelopingAlgebra.ι R).map_lie h e
    rw [he, map_smul, LieRing.of_associative_ring_bracket, two_smul] at this
    exact this.symm
  have rHF : UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R f -
      UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R h =
      -(UniversalEnvelopingAlgebra.ι R f + UniversalEnvelopingAlgebra.ι R f) := by
    have := (UniversalEnvelopingAlgebra.ι R).map_lie h f
    rw [hf, map_neg, map_smul, LieRing.of_associative_ring_bracket, two_smul] at this
    exact this.symm
  have rEF : UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f -
      UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e =
      UniversalEnvelopingAlgebra.ι R h := by
    have := (UniversalEnvelopingAlgebra.ι R).map_lie e f
    rw [hef, LieRing.of_associative_ring_bracket] at this
    exact this.symm
  have rEH : UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R h -
      UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R e =
      -(UniversalEnvelopingAlgebra.ι R e + UniversalEnvelopingAlgebra.ι R e) := by
    rw [← rHE]; abel
  have rFH : UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R h -
      UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R f =
      UniversalEnvelopingAlgebra.ι R f + UniversalEnvelopingAlgebra.ι R f := by
    rw [← neg_neg (UniversalEnvelopingAlgebra.ι R f + UniversalEnvelopingAlgebra.ι R f), ← rHF]
    abel
  have rFE : UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e -
      UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f =
      -UniversalEnvelopingAlgebra.ι R h := by
    rw [← rEF]; abel
  have hC : sl2QuadraticCasimir R L h e f =
      UniversalEnvelopingAlgebra.ι R h * UniversalEnvelopingAlgebra.ι R h +
      (UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f +
        UniversalEnvelopingAlgebra.ι R e * UniversalEnvelopingAlgebra.ι R f) +
      (UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e +
        UniversalEnvelopingAlgebra.ι R f * UniversalEnvelopingAlgebra.ι R e) := by
    simp only [sl2QuadraticCasimir, two_smul]
  have cH : UniversalEnvelopingAlgebra.ι R h * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R h := by
    rw [hC]
    generalize UniversalEnvelopingAlgebra.ι R h = H at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R e = E at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R f = F at rHE rHF rEF rEH rFH rFE ⊢
    have k : H * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * H =
        ((H * E - E * H) * F + E * (H * F - F * H)) + ((H * E - E * H) * F + E * (H * F - F * H)) +
        ((H * F - F * H) * E + F * (H * E - E * H)) + ((H * F - F * H) * E + F * (H * E - E * H)) := by
      noncomm_ring
    rw [rHE, rHF] at k
    have k2 : H * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * H = 0 := by
      rw [k]; noncomm_ring
    exact sub_eq_zero.mp k2
  have cE : UniversalEnvelopingAlgebra.ι R e * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R e := by
    rw [hC]
    generalize UniversalEnvelopingAlgebra.ι R h = H at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R e = E at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R f = F at rHE rHF rEF rEH rFH rFE ⊢
    have k : E * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * E =
        (E * H - H * E) * H + H * (E * H - H * E) + (E * (E * F - F * E) + E * (E * F - F * E)) +
        ((E * F - F * E) * E + (E * F - F * E) * E) := by
      noncomm_ring
    rw [rEH, rEF] at k
    have k2 : E * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * E = 0 := by
      rw [k]; noncomm_ring
    exact sub_eq_zero.mp k2
  have cF : UniversalEnvelopingAlgebra.ι R f * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * UniversalEnvelopingAlgebra.ι R f := by
    rw [hC]
    generalize UniversalEnvelopingAlgebra.ι R h = H at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R e = E at rHE rHF rEF rEH rFH rFE ⊢
    generalize UniversalEnvelopingAlgebra.ι R f = F at rHE rHF rEF rEH rFH rFE ⊢
    have k : F * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * F =
        (F * H - H * F) * H + H * (F * H - H * F) + ((F * E - E * F) * F + (F * E - E * F) * F) +
        (F * (F * E - E * F) + F * (F * E - E * F)) := by
      noncomm_ring
    rw [rFH, rFE] at k
    have k2 : F * (H * H + (E * F + E * F) + (F * E + F * E)) -
        (H * H + (E * F + E * F) + (F * E + F * E)) * F = 0 := by
      rw [k]; noncomm_ring
    exact sub_eq_zero.mp k2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    exact comm_all _ hcg u
  · simp only [sl2SplitCasimir, map_add, map_smul, Algebra.TensorProduct.comm_tmul]
    abel
  · rw [Subalgebra.mem_center_iff]
    intro g
    refine uind (C := fun g => g * sl2QuadraticCasimir R L h e f =
      sl2QuadraticCasimir R L h e f * g) ?_ ?_ ?_ ?_ g
    · intro r; exact Algebra.commutes r _
    · intro x
      obtain ⟨a, b, c, rfl⟩ := hspan x
      simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, cH, cE, cF]
    · intro a b ha hb
      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a b ha hb
      rw [add_mul, mul_add, ha, hb]
  · simp only [sl2QuadraticCasimir, sl2SplitCasimir, map_add, map_smul, map_mul, dι,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]
    module

end

end W20u

theorem OMA.solution : type_of% @OMA.S_mo_328405.main :=
  ⟨fun R _ L _ _ => W20u.p1, fun R _ L _ _ => W20u.p2,
    fun R _ L _ _ c hc => W20u.p3 c hc, fun R _ L _ _ n e f hyp => W20u.p4 n e f hyp,
    fun R _ L _ _ h e f he hf hef hs => W20u.p5 h e f he hf hef hs,
    fun R _ L _ _ hab => W20u.p6 hab⟩
