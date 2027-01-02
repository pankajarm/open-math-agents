import OMAStatements.S_mo_442716_c2
import Mathlib

namespace P442716
open OMA.S_mo_442716_c2 LaurentPolynomial

lemma hext {K R : Type} [Field K] [Semiring R] (f g : K[T;T⁻¹] →+* R) (h1 : ∀ a, f (C a) = g (C a))
    (h2 : f (T 1) = g (T 1)) : f = g := by
  let F : (K[T;T⁻¹] →+* R) → Multiplicative ℤ →* R := fun f =>
    { toFun := fun n => f (T n.toAdd), map_one' := map_one f,
      map_mul' := fun a b => (congrArg f (T_add a.toAdd b.toAdd)).trans (map_mul f _ _) }
  have hF : F f = F g := MonoidHom.ext_mint h2
  have hT : ∀ n : ℤ, f (T n) = g (T n) := fun n => DFunLike.congr_fun hF (Multiplicative.ofAdd n)
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => rw [map_mul, map_mul, h1, hT]

lemma root {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R] [Algebra K R] (x : R) (n : ℕ+)
    (h : x ^ (n : ℕ) = 1) : ∃ ζ : K, ζ ^ (n : ℕ) = 1 ∧ algebraMap K R ζ = x := by
  have hx : IsIntegral K x := ⟨Polynomial.X ^ (n : ℕ) - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C _ n.pos.ne', by simp [h]⟩
  obtain ⟨z, hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := integralClosure K R)).2 ⟨x, hx⟩
  have hz' : algebraMap K R z = x := congrArg Subtype.val hz
  refine ⟨z, (algebraMap K R).injective ?_, hz'⟩
  rw [map_pow, hz', h, map_one]

lemma pow_T {K : Type} [Field K] (k : ℕ+) (n : ℤ) : powMap K k (T n) = T (k * n) := by
  simp [powMap, T, -single_eq_C_mul_T]
lemma pow_C {K : Type} [Field K] (k : ℕ+) (a : K) : powMap K k (C a) = C a := (powMap K k).commutes a
lemma bc_T {K L : Type} [Field K] [Field L] (σ : K →+* L) (n : ℤ) : baseChange σ (T n) = T n := by
  simp [baseChange, T, -single_eq_C_mul_T]
lemma bc_C {K L : Type} [Field K] [Field L] (σ : K →+* L) (a : K) : baseChange σ (C a) = C (σ a) := by
  simp [baseChange, ← single_eq_C, -single_eq_C_mul_T]

noncomputable def sc {K : Type} [Field K] (ζ : Kˣ) : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹] :=
  AddMonoidAlgebra.lift K K[T;T⁻¹] ℤ
    { toFun := fun n => C ((ζ ^ n.toAdd : Kˣ) : K) * T n.toAdd
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, zpow_add, Units.val_mul, map_mul, T_add]; ring }

lemma sc_T {K : Type} [Field K] (ζ : Kˣ) (n : ℤ) : sc ζ (T n) = C ((ζ ^ n : Kˣ) : K) * T n := by
  simp [sc, T, -single_eq_C_mul_T]
lemma sc_C {K : Type} [Field K] (ζ : Kˣ) (a : K) : sc ζ (C a) = C a := (sc ζ).commutes a

lemma aext {K R : Type} [Field K] [Semiring R] [Algebra K R] (f g : K[T;T⁻¹] →ₐ[K] R) 
    (h2 : f (T 1) = g (T 1)) : f = g := by
  have := hext (f : K[T;T⁻¹] →+* R) g (fun a => (f.commutes a).trans (g.commutes a).symm) h2
  exact AlgHom.coe_ringHom_injective this

lemma sc_mul {K : Type} [Field K] (ζ η : Kˣ) : (sc ζ).comp (sc η) = sc (ζ * η) := by
  apply aext
  simp [sc_T, sc_C]; ring
lemma sc_one {K : Type} [Field K] : sc (1 : Kˣ) = AlgHom.id K _ := by
  apply aext; simp [sc_T]

noncomputable def scE {K : Type} [Field K] : Kˣ →* (K[T;T⁻¹] ≃ₐ[K] K[T;T⁻¹]) where
  toFun ζ := AlgEquiv.ofAlgHom (sc ζ) (sc ζ⁻¹) (by rw [sc_mul, mul_inv_cancel, sc_one])
    (by rw [sc_mul, inv_mul_cancel, sc_one])
  map_one' := by ext1 p; exact DFunLike.congr_fun sc_one p
  map_mul' a b := by ext1 p; exact (DFunLike.congr_fun (sc_mul a b) p).symm

lemma scE_apply {K : Type} [Field K] (ζ : Kˣ) (p) : scE ζ p = sc ζ p := rfl

lemma C_inj {K : Type} [Field K] : Function.Injective (C : K →+* K[T;T⁻¹]) := by
  intro a b h
  have := congrArg (fun r => r.coeff 0) h
  simpa using this

lemma scE_inj {K : Type} [Field K] : Function.Injective (scE (K := K)) := by
  intro a b h
  have := DFunLike.congr_fun h (T 1)
  rw [scE_apply, scE_apply, sc_T, sc_T] at this
  have := C_inj ((isUnit_T (R := K) 1).mul_right_cancel this)
  simpa using Units.ext this

lemma deck {K : Type} [Field K] [IsAlgClosed K] (n : ℕ+) (f : K[T;T⁻¹] ≃ₐ[K] K[T;T⁻¹])
    (h : ∀ p, f (powMap K n p) = powMap K n p) : ∃ ζ : Kˣ, ζ ^ (n : ℕ) = 1 ∧ f = scE ζ := by
  have h1 := h (T 1)
  rw [pow_T, mul_one] at h1
  have h2 : f (T 1) ^ (n : ℕ) = T n := by rw [← map_pow, T_pow, mul_one, h1]
  obtain ⟨z, hz, hz'⟩ := root (K := K) (f (T 1) * T (-1)) n (by
    rw [mul_pow, h2, T_pow, ← T_add]; simp)
  refine ⟨Units.ofPowEqOne z n hz n.pos.ne', Units.ext (by simpa using hz), ?_⟩
  have h3 : (f : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹]) = sc (Units.ofPowEqOne z n hz n.pos.ne') := by
    apply aext
    rw [sc_T]
    have : C z = f (T 1) * T (-1) := hz'
    show f (T 1) = _
    simp [this]
  ext1 p
  exact DFunLike.congr_fun h3 p

lemma deck' {K : Type} [Field K] (n : ℕ+) (ζ : Kˣ) (h : ζ ^ (n : ℕ) = 1) (p) :
    sc ζ (powMap K n p) = powMap K n p := by
  have : (sc ζ).comp (powMap K n) = powMap K n := by
    apply aext
    simp [pow_T, sc_T, h]
  exact DFunLike.congr_fun this p

lemma compat {K : Type} [Field K] (k : ℕ+) (ζ : Kˣ) (p) :
    sc ζ (powMap K k p) = powMap K k (sc (ζ ^ (k : ℕ)) p) := by
  have : (sc ζ).comp (powMap K k) = (powMap K k).comp (sc (ζ ^ (k : ℕ))) := by
    apply aext
    simp [pow_T, sc_T, pow_C, -map_pow]
  exact DFunLike.congr_fun this p

lemma bc_sc {K L : Type} [Field K] [Field L] (σ : K →+* L) (ζ : Kˣ) (p) :
    sc (Units.map (σ : K →* L) ζ) (baseChange σ p) = baseChange σ (sc ζ p) := by
  have : ((sc (Units.map (σ : K →* L) ζ) : L[T;T⁻¹] →+* L[T;T⁻¹])).comp (baseChange σ)
      = (baseChange σ).comp (sc ζ : K[T;T⁻¹] →+* K[T;T⁻¹]) := by
    apply hext
    · intro a; simp [bc_C, sc_C]
    · simp [bc_T, bc_C, sc_T]
  exact DFunLike.congr_fun this p

/-- Compatible systems of roots of unity. -/
def Tate (K : Type) [Field K] : Subgroup (ℕ+ → Kˣ) where
  carrier := {z | (∀ n, z n ^ (n : ℕ) = 1) ∧ ∀ m k : ℕ+, z (m * k) ^ (k : ℕ) = z m}
  mul_mem' ha hb := ⟨fun n => by simp [mul_pow, ha.1 n, hb.1 n], fun m k => by simp [mul_pow, ha.2 m k, hb.2 m k]⟩
  one_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
  inv_mem' ha := ⟨fun n => by simp [ha.1 n], fun m k => by simp [ha.2 m k]⟩

noncomputable def toK (K : Type) [Field K] : Tate K →* KummerGroup K where
  toFun z := ⟨fun n => scE (z.1 n), fun n p => deck' n _ (z.2.1 n) p, fun m k p => by
    have := compat k (z.1 (m * k)) p
    rw [z.2.2 m k] at this
    exact this⟩
  map_one' := by ext1; funext n; exact map_one scE
  map_mul' a b := by ext1; funext n; exact map_mul scE _ _

lemma pow_inj {K : Type} [Field K] (k : ℕ+) : Function.Injective (powMap K k) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  exact mul_left_cancel₀ (by exact_mod_cast k.pos.ne' : (k : ℤ) ≠ 0) h

lemma toK_bij (K : Type) [Field K] [IsAlgClosed K] : Function.Bijective (toK K) := by
  constructor
  · intro a b h
    ext1; funext n
    exact scE_inj (congrFun (congrArg Subtype.val h) n)
  · rintro ⟨φ, h1, h2⟩
    choose z hz hz' using fun n => deck n (φ n) (h1 n)
    refine ⟨⟨z, hz, fun m k => ?_⟩, Subtype.ext (funext fun n => (hz' n).symm)⟩
    apply scE_inj
    ext1 p
    apply pow_inj k
    rw [← hz' m, ← h2, hz' (m * k)]
    exact (compat k (z (m * k)) p).symm

noncomputable def tmap {K L : Type} [Field K] [Field L] (σ : K →+* L) : Tate K →* Tate L where
  toFun z := ⟨fun n => Units.map (σ : K →* L) (z.1 n), fun n => by rw [← map_pow, z.2.1 n, map_one],
    fun m k => by rw [← map_pow, z.2.2 m k]⟩
  map_one' := by ext1; funext n; exact map_one _
  map_mul' a b := by ext1; funext n; exact map_mul _ _ _

lemma tmap_bij {K L : Type} [Field K] [IsAlgClosed K] [Field L] (σ : K →+* L) : Function.Bijective (tmap σ) := by
  have inj : Function.Injective (Units.map (σ : K →* L)) := Units.map_injective σ.injective
  constructor
  · intro a b h
    ext1; funext n
    exact inj (congrFun (congrArg Subtype.val h) n)
  · rintro ⟨y, h1, h2⟩
    letI := σ.toAlgebra
    have : ∀ n, ∃ u : Kˣ, Units.map (σ : K →* L) u = y n := fun n => by
      obtain ⟨z, hz, hz'⟩ := root (K := K) ((y n : Lˣ) : L) n ((Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (h1 n)))
      exact ⟨Units.ofPowEqOne z n hz n.pos.ne', Units.ext hz'⟩
    choose z hz using this
    refine ⟨⟨z, fun n => inj ?_, fun m k => inj ?_⟩, Subtype.ext (funext hz)⟩
    · rw [map_pow, hz, h1, map_one]
    · rw [map_pow, hz, hz, h2]

lemma bc_inj {K L : Type} [Field K] [Field L] (σ : K →+* L) : Function.Injective (baseChange σ) := by
  intro p q h
  ext a
  apply σ.injective
  have := congrArg (fun r => r.coeff a) h
  simpa [baseChange] using this

lemma partA {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] (σ : K →+* L) :
    ∃ e : KummerGroup K ≃* KummerGroup L,
      (∀ φ n p, (e φ).1 n (baseChange σ p) = baseChange σ (φ.1 n p)) ∧ ∀ φ n, φ.1 n = 1 ↔ (e φ).1 n = 1 := by
  let a := MulEquiv.ofBijective _ (toK_bij K)
  let b := MulEquiv.ofBijective _ (toK_bij L)
  let c := MulEquiv.ofBijective _ (tmap_bij σ)
  refine ⟨a.symm.trans (c.trans b), fun φ n p => ?_, fun φ n => ?_⟩
  · obtain ⟨z, rfl⟩ := a.surjective φ
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact bc_sc σ (z.1 n) p
  · obtain ⟨z, rfl⟩ := a.surjective φ
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    show scE (z.1 n) = 1 ↔ scE (Units.map (σ : K →* L) (z.1 n)) = 1
    rw [map_eq_one_iff _ scE_inj, map_eq_one_iff _ scE_inj, 
      map_eq_one_iff _ (show Function.Injective (Units.map (σ : K →* L)) from Units.map_injective σ.injective)]

end P442716

open OMA.S_mo_442716_c2 P442716 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_442716_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _
    haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
      convert! AlgebraicClosure.isAlgebraic ℚ
    obtain ⟨e, -, he⟩ := partA (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := K)).toRingHom
    obtain ⟨f, -, hf⟩ := partA (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
    refine ⟨e.symm.trans f, fun φ n => ?_⟩
    rw [MulEquiv.trans_apply, ← hf, he, e.apply_symm_apply]
  · intro K L _ _ _ _ _ _ σ
    obtain ⟨e, he, -⟩ := partA σ
    exact ⟨e, he⟩
  · intro K _ _ _ n f
    constructor
    · intro h
      obtain ⟨ζ, h1, rfl⟩ := deck n f h
      exact ⟨ζ, (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val h1), by rw [scE_apply, sc_T, zpow_one]⟩
    · rintro ⟨z, hz, hf⟩ p
      have h3 : (f : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹]) = sc (Units.ofPowEqOne z n hz n.pos.ne') := by
        apply aext
        rw [sc_T]; simpa using hf
      have := deck' n (Units.ofPowEqOne z n hz n.pos.ne') (Units.ext (by simpa using hz)) p
      rw [← h3] at this
      exact this
