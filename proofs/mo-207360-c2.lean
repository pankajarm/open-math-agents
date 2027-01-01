import OMAStatements.S_mo_207360_c2
import Mathlib

namespace HeckeIndex

open Module OMA.S_mo_207360_c2 Matrix

variable {J S : Type} [CommRing S]

/-- A subalgebra of full rank has the same traces as the ambient algebra. -/
private lemma trace_sub {R A κ : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Fintype κ] [DecidableEq κ]
    (T : Subalgebra R A) (C : Basis κ R A) (b : Basis κ R T)
    (hP : (C.toMatrix fun i => (b i : A)).det ≠ 0) (x : T) :
    Algebra.trace R T x = Algebra.trace R A (x : A) := by
  set P := C.toMatrix fun i => (b i : A) with hPdef
  have hL : LinearMap.toMatrix b C T.val.toLinearMap = P := by
    ext i j
    simp [P, LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  have hc : T.val.toLinearMap ∘ₗ LinearMap.mulLeft R x
      = LinearMap.mulLeft R (x : A) ∘ₗ T.val.toLinearMap := by
    ext y; simp
  have hm := congrArg (LinearMap.toMatrix b C) hc
  rw [LinearMap.toMatrix_comp b b C, LinearMap.toMatrix_comp b C C, hL] at hm
  rw [Algebra.trace_apply, Algebra.trace_apply, LinearMap.trace_eq_matrix_trace R b,
    LinearMap.trace_eq_matrix_trace R C]
  change (LinearMap.toMatrix b b (LinearMap.mulLeft R x)).trace
    = (LinearMap.toMatrix C C (LinearMap.mulLeft R (x : A))).trace
  set M := LinearMap.toMatrix b b (LinearMap.mulLeft R x)
  set N := LinearMap.toMatrix C C (LinearMap.mulLeft R (x : A))
  apply mul_left_cancel₀ hP
  calc P.det * M.trace = (P.adjugate * (P * M)).trace := by
        rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, one_mul, trace_smul, smul_eq_mul]
    _ = (N * (P * P.adjugate)).trace := by
        rw [hm, trace_mul_comm, Matrix.mul_assoc]
    _ = P.det * N.trace := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]

private lemma discr_sub {R A κ : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Fintype κ] [DecidableEq κ]
    (T : Subalgebra R A) (C : Basis κ R A) (b : Basis κ R T)
    (hP : (C.toMatrix fun i => (b i : A)).det ≠ 0) :
    Algebra.discr R b = (C.toMatrix fun i => (b i : A)).det ^ 2 * Algebra.discr R C := by
  rw [← Algebra.discr_of_matrix_vecMul]
  have h1 : C ᵥ* (C.toMatrix fun i => (b i : A)).map (algebraMap R A) = fun i => (b i : A) := by
    ext j
    refine Eq.trans ?_ (C.sum_toMatrix_smul_self (fun i => (b i : A)) j)
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl
  rw [h1, Algebra.discr_def, Algebra.discr_def]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [trace_sub T C b hP]
  rfl

private lemma discr_prod [Module.Free ℤ S] [Module.Finite ℤ S] {r : ℕ} (c : Basis (Fin r) ℤ S) :
    Algebra.discr ℤ ((Basis.singleton Unit ℤ).prod c) = Algebra.discr ℤ c := by
  have h : Algebra.traceMatrix ℤ ((Basis.singleton Unit ℤ).prod c)
      = fromBlocks 1 0 0 (Algebra.traceMatrix ℤ c) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_prod_apply,
        Basis.prod_apply]
  rw [Algebra.discr_def, h, det_fromBlocks_zero₂₁, det_one, one_mul, Algebra.discr_def]

private lemma exists_lift (e : J → ℤ) (t : J → S) (ht : Algebra.adjoin ℤ (Set.range t) = ⊤)
    (s : S) : ∃ a : ℤ, (a, s) ∈ full e t := by
  have h : (full e t).map (AlgHom.snd ℤ ℤ S) = ⊤ := by
    rw [full, AlgHom.map_adjoin, ← ht, ← Set.range_comp]; rfl
  obtain ⟨⟨a, s'⟩, hx, rfl⟩ := (h ▸ Algebra.mem_top : s ∈ (full e t).map (AlgHom.snd ℤ ℤ S))
  exact ⟨a, hx⟩

/-- There is a universal congruence modulus `G`. -/
private lemma modulus (e : J → ℤ) (t : J → S) (ht : Algebra.adjoin ℤ (Set.range t) = ⊤) :
    ∃ (G : ℕ) (ψ : S →+* ZMod G), ((G : ℤ), (0 : S)) ∈ full e t ∧
      ∀ a s, (a, s) ∈ full e t ↔ (a : ZMod G) = ψ s := by
  let I : Ideal ℤ := Ideal.comap (RingHom.id ℤ)
    { carrier := {m | (m, (0 : S)) ∈ full e t}
      add_mem' := fun {a b} ha hb => by simpa using (full e t).add_mem ha hb
      zero_mem' := (full e t).zero_mem
      smul_mem' := fun c x hx => by simpa using (full e t).smul_mem hx c }
  have hI : ∀ m : ℤ, m ∈ I ↔ (m, (0 : S)) ∈ full e t := fun m => Iff.rfl
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have hG : ∀ m : ℤ, (m : ZMod g.natAbs) = 0 ↔ (m, (0 : S)) ∈ full e t := by
    intro m
    rw [← hI, hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natAbs_dvd]
  choose q hq using exists_lift e t ht
  have key : ∀ a s, (a, s) ∈ full e t → (a : ZMod g.natAbs) = (q s : ZMod g.natAbs) := by
    intro a s h
    have := (full e t).sub_mem h (hq s)
    rw [← sub_eq_zero, ← Int.cast_sub, hG]
    simpa using this
  let ψ : S →+* ZMod g.natAbs :=
    { toFun := fun s => (q s : ZMod g.natAbs)
      map_one' := by rw [← key 1 1 (full e t).one_mem]; simp
      map_zero' := by rw [← key 0 0 (full e t).zero_mem]; simp
      map_mul' := fun x y => by rw [← key _ _ ((full e t).mul_mem (hq x) (hq y))]; simp
      map_add' := fun x y => by rw [← key _ _ ((full e t).add_mem (hq x) (hq y))]; simp }
  refine ⟨g.natAbs, ψ, (hG _).mp (by rw [Int.cast_natCast, ZMod.natCast_self]), fun a s => ⟨key a s, fun h => ?_⟩⟩
  have h' : ((a - q s : ℤ) : ZMod g.natAbs) = 0 := by
    rw [Int.cast_sub, h]; exact sub_self _
  have := (full e t).add_mem ((hG _).mp h') (hq s)
  simpa using this

private lemma idx_eq (e : J → ℤ) (t : J → S) (G : ℕ) (ψ : S →+* ZMod G)
    (h : ∀ a s, (a, s) ∈ full e t ↔ (a : ZMod G) = ψ s) : idx e t = G := by
  let f : (ℤ × S) →ₗ[ℤ] ZMod G :=
    ((Int.castAddHom (ZMod G)).comp (AddMonoidHom.fst ℤ S)
      - ψ.toAddMonoidHom.comp (AddMonoidHom.snd ℤ S)).toIntLinearMap
  have hf : ∀ x, f x = (x.1 : ZMod G) - ψ x.2 := fun x => rfl
  have hk : LinearMap.ker f = Subalgebra.toSubmodule (full e t) := by
    ext ⟨a, s⟩
    rw [LinearMap.mem_ker, hf, sub_eq_zero, Subalgebra.mem_toSubmodule, h]
  have hs : Function.Surjective f := fun z => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(a, 0), by simp [hf]⟩
  rw [idx, ← hk, Nat.card_congr (f.quotKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

private lemma congr_mem (e : J → ℤ) (t : J → S) (p : ℕ) (φ : S →+* ZMod p)
    (h : ∀ n, φ (t n) = (e n : ZMod p)) : ∀ x ∈ full e t, (x.1 : ZMod p) = φ x.2 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact (h n).symm
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

private lemma discr_part [Module.Free ℤ S] [Module.Finite ℤ S] (e : J → ℤ) (t : J → S) (r : ℕ)
    (c : Basis (Fin r) ℤ S) (b : Basis (Fin (r + 1)) ℤ (full e t)) :
    idx e t ≠ 0 ∧ Algebra.discr ℤ b = (idx e t : ℤ) ^ 2 * Algebra.discr ℤ c := by
  let ε : Fin (r + 1) ≃ Unit ⊕ Fin r := Fintype.equivOfCardEq (by simp [add_comm])
  let C := (Basis.singleton Unit ℤ).prod c
  let b' := b.reindex ε
  have hdet : (C.toMatrix fun i => (b' i : ℤ × S)).det ≠ 0 := by
    have hli : LinearIndependent ℤ fun i => (b' i : ℤ × S) :=
      b'.linearIndependent.map' (Subalgebra.toSubmodule (full e t)).subtype
        (Submodule.ker_subtype _)
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv (funext (Fintype.linearIndependent_iff.mp hli v ?_))
    apply C.repr.injective
    ext i
    have := congrFun hv0 i
    simpa [mulVec, dotProduct, Basis.toMatrix_apply, mul_comm, -zsmul_eq_mul] using this
  have hi : (C.toMatrix fun i => (b' i : ℤ × S)).det.natAbs = idx e t := by
    have := Submodule.natAbs_det_basis_change C (Subalgebra.toSubmodule (full e t)) b'
    rwa [Basis.det_apply] at this
  refine ⟨by rw [← hi]; exact Int.natAbs_ne_zero.mpr hdet, ?_⟩
  have h1 := discr_sub (full e t) C b' hdet
  rw [show Algebra.discr ℤ C = Algebra.discr ℤ c from discr_prod c] at h1
  rw [← hi, Int.natCast_natAbs, sq_abs, ← h1, ← Algebra.discr_reindex ℤ b ε, ← Basis.coe_reindex]

end HeckeIndex

open HeckeIndex in
theorem OMA.solution : type_of% @OMA.S_mo_207360_c2.main := by
  intro J S _ _ _ e t ht
  refine ⟨discr_part e t, fun p _ => ?_⟩
  obtain ⟨G, ψ, hG, h⟩ := modulus e t ht
  rw [idx_eq e t G ψ h]
  constructor
  · intro hp
    refine ⟨(ZMod.castHom hp (ZMod p)).comp ψ, fun n => ?_⟩
    rw [RingHom.comp_apply, ← (h (e n) (t n)).mp (Algebra.subset_adjoin ⟨n, rfl⟩)]
    simp
  · rintro ⟨φ, hφ⟩
    have := congr_mem e t p φ hφ _ hG
    simpa [ZMod.natCast_eq_zero_iff] using this
