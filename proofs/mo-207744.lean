import OMAStatements.S_mo_207744

namespace OMA.S_mo_207744_Proof

open OMA.S_mo_207744 Polynomial

/-! ### Part 1a: `nodeMaximalIdeal k` is not cyclic -/

private lemma nodeMaximalIdeal_not_cyclic (k : Type) [Field k] :
    ¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u := by
  rintro ⟨⟨⟨⟨p, q⟩, hpq⟩, hm0⟩, hgen⟩
  have hu1_mem : (⟨(Polynomial.X, 0), by simp [nodalSubring]⟩ : nodalSubring k) ∈ nodeMaximalIdeal k := by
    change (Polynomial.X : Polynomial k).eval 0 = 0
    simp
  have hu2_mem : (⟨(0, Polynomial.X), by simp [nodalSubring]⟩ : nodalSubring k) ∈ nodeMaximalIdeal k := by
    change (0 : Polynomial k).eval 0 = 0
    simp
  obtain ⟨⟨⟨a1, b1⟩, hab1⟩, h1⟩ := hgen ⟨⟨(Polynomial.X, 0), by simp [nodalSubring]⟩, hu1_mem⟩
  obtain ⟨⟨⟨a2, b2⟩, hab2⟩, h2⟩ := hgen ⟨⟨(0, Polynomial.X), by simp [nodalSubring]⟩, hu2_mem⟩
  have h1a : a1 * p = Polynomial.X := by
    have := congrArg (fun x => x.1.1.1) h1
    exact this
  have h1b : b1 * q = 0 := by
    have := congrArg (fun x => x.1.1.2) h1
    exact this
  have h2b : b2 * q = Polynomial.X := by
    have := congrArg (fun x => x.1.1.2) h2
    exact this
  have ha1_ne : a1.eval 0 ≠ 0 := by
    intro ha10
    have hp0 : p.eval 0 = 0 := hm0
    have hcoeff : (a1 * p).coeff 1 = (Polynomial.X : Polynomial k).coeff 1 :=
      congrArg (fun f => f.coeff 1) h1a
    rw [Polynomial.coeff_X_one, Polynomial.coeff_mul] at hcoeff
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide)] at hcoeff
    simp only [Polynomial.coeff_zero_eq_eval_zero, ha10, hp0, zero_mul, mul_zero, add_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hb1_ne : b1 ≠ 0 := by
    intro hb10
    apply ha1_ne
    have : a1.eval 0 = b1.eval 0 := hab1
    rw [this, hb10, Polynomial.eval_zero]
  have hq0 : q = 0 := (mul_eq_zero.mp h1b).resolve_left hb1_ne
  rw [hq0, mul_zero] at h2b
  exact Polynomial.X_ne_zero h2b.symm

/-! ### Part 1b: Flat `k[t]`-module family smoothing `nodeMaximalIdeal k` to `nodalSubring k` -/

private lemma poly_divX_add {R : Type*} [CommRing R] (a b : Polynomial R) :
    (a + b).divX = a.divX + b.divX := by
  ext n; simp [Polynomial.coeff_divX]

private lemma poly_divX_X_mul {R : Type*} [CommRing R] (a : Polynomial R) :
    (Polynomial.X * a).divX = a := by
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

private lemma poly_divX_C {R : Type*} [CommRing R] (c : R) :
    (Polynomial.C c).divX = 0 := by
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_C]

private lemma poly_eq_C_eval_zero_add_X_mul_divX {R : Type*} [CommRing R] (p : Polynomial R) :
    p = Polynomial.C (p.eval 0) + Polynomial.X * p.divX := by
  ext n
  cases n with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]

private lemma poly_divX_mul {R : Type*} [CommRing R] (a b : Polynomial R) :
    (a * b).divX = a * b.divX + Polynomial.C (b.eval 0) * a.divX := by
  ext n
  have h : (Polynomial.X * (a * b).divX).coeff (n + 1) =
      (Polynomial.X * (a * b.divX + Polynomial.C (b.eval 0) * a.divX)).coeff (n + 1) := by
    have h1 : a * b = Polynomial.C (a.eval 0 * b.eval 0) +
        Polynomial.X * (a * b.divX + Polynomial.C (b.eval 0) * a.divX) := by
      calc a * b = a * (Polynomial.C (b.eval 0) + Polynomial.X * b.divX) := by
            rw [← poly_eq_C_eval_zero_add_X_mul_divX b]
        _ = Polynomial.C (b.eval 0) * a + Polynomial.X * (a * b.divX) := by ring
        _ = Polynomial.C (b.eval 0) * (Polynomial.C (a.eval 0) + Polynomial.X * a.divX) +
              Polynomial.X * (a * b.divX) := by
            rw [← poly_eq_C_eval_zero_add_X_mul_divX a]
        _ = Polynomial.C (a.eval 0 * b.eval 0) +
              Polynomial.X * (a * b.divX + Polynomial.C (b.eval 0) * a.divX) := by
            rw [map_mul]; ring
    have h2 : a * b = Polynomial.C (a.eval 0 * b.eval 0) + Polynomial.X * (a * b).divX := by
      rw [← Polynomial.eval_mul, ← poly_eq_C_eval_zero_add_X_mul_divX (a * b)]
    have h3 : (Polynomial.C (a.eval 0 * b.eval 0) + Polynomial.X * (a * b).divX).coeff (n + 1) =
        (Polynomial.C (a.eval 0 * b.eval 0) +
          Polynomial.X * (a * b.divX + Polynomial.C (b.eval 0) * a.divX)).coeff (n + 1) := by
      rw [← h2, ← h1]
    simpa [Polynomial.coeff_C] using h3
  simpa [Polynomial.coeff_X_mul] using h

private abbrev FamMod (k : Type) [Field k] :=
  Polynomial (Polynomial k) × Polynomial (Polynomial k)

private abbrev FibMod (k : Type) [Field k] (_ : k) :=
  Polynomial k × Polynomial k

private noncomputable instance instAddCommGroupFamMod (k : Type) [Field k] :
    AddCommGroup (FamMod k) :=
  inferInstanceAs (AddCommGroup (Polynomial (Polynomial k) × Polynomial (Polynomial k)))

private noncomputable instance instModulePolyFamMod (k : Type) [Field k] :
    Module (Polynomial k) (FamMod k) :=
  inferInstanceAs (Module (Polynomial k) (Polynomial (Polynomial k) × Polynomial (Polynomial k)))

private noncomputable instance instAddCommGroupFibMod (k : Type) [Field k] (c : k) :
    AddCommGroup (FibMod k c) :=
  inferInstanceAs (AddCommGroup (Polynomial k × Polynomial k))

private noncomputable instance instModuleNodalFamMod (k : Type) [Field k] :
    Module (nodalSubring k) (FamMod k) where
  smul r m :=
    (r.1.1.map Polynomial.C * m.1,
     r.1.2.map Polynomial.C * m.2 +
       Polynomial.C (Polynomial.X * m.1.eval 0) * r.1.2.divX.map Polynomial.C)
  one_smul m := by
    apply Prod.ext
    · change (1 : Polynomial k).map Polynomial.C * m.1 = m.1
      simp
    · change (1 : Polynomial k).map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * (1 : Polynomial k).divX.map Polynomial.C = m.2
      simp
  mul_smul r s m := by
    have hrs : s.1.1.eval 0 = s.1.2.eval 0 := s.2
    apply Prod.ext
    · change (r.1.1 * s.1.1).map Polynomial.C * m.1 =
        r.1.1.map Polynomial.C * (s.1.1.map Polynomial.C * m.1)
      simp [Polynomial.map_mul, mul_assoc]
    · change (r.1.2 * s.1.2).map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * (r.1.2 * s.1.2).divX.map Polynomial.C =
        r.1.2.map Polynomial.C * (s.1.2.map Polynomial.C * m.2 +
          Polynomial.C (Polynomial.X * m.1.eval 0) * s.1.2.divX.map Polynomial.C) +
        Polynomial.C (Polynomial.X * (s.1.1.map Polynomial.C * m.1).eval 0) *
          r.1.2.divX.map Polynomial.C
      rw [poly_divX_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul]
      have heval : (s.1.1.map (Polynomial.C : k →+* Polynomial k)).eval 0 =
          Polynomial.C (s.1.2.eval 0) := by
        rw [← hrs, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      rw [heval, map_mul, map_mul, map_mul]
      ring
  smul_zero r := by
    apply Prod.ext
    · change r.1.1.map Polynomial.C * 0 = 0; simp
    · change r.1.2.map Polynomial.C * 0 +
        Polynomial.C (Polynomial.X * (0 : Polynomial (Polynomial k)).eval 0) * r.1.2.divX.map Polynomial.C = 0
      simp
  smul_add r m n := by
    apply Prod.ext
    · change r.1.1.map Polynomial.C * (m.1 + n.1) =
        r.1.1.map Polynomial.C * m.1 + r.1.1.map Polynomial.C * n.1
      ring
    · change r.1.2.map Polynomial.C * (m.2 + n.2) +
        Polynomial.C (Polynomial.X * (m.1 + n.1).eval 0) * r.1.2.divX.map Polynomial.C =
        (r.1.2.map Polynomial.C * m.2 +
          Polynomial.C (Polynomial.X * m.1.eval 0) * r.1.2.divX.map Polynomial.C) +
        (r.1.2.map Polynomial.C * n.2 +
          Polynomial.C (Polynomial.X * n.1.eval 0) * r.1.2.divX.map Polynomial.C)
      simp only [Polynomial.eval_add, mul_add, map_add]
      ring
  add_smul r s m := by
    apply Prod.ext
    · change (r.1.1 + s.1.1).map Polynomial.C * m.1 =
        r.1.1.map Polynomial.C * m.1 + s.1.1.map Polynomial.C * m.1
      simp [Polynomial.map_add, add_mul]
    · change (r.1.2 + s.1.2).map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * (r.1.2 + s.1.2).divX.map Polynomial.C =
        (r.1.2.map Polynomial.C * m.2 +
          Polynomial.C (Polynomial.X * m.1.eval 0) * r.1.2.divX.map Polynomial.C) +
        (s.1.2.map Polynomial.C * m.2 +
          Polynomial.C (Polynomial.X * m.1.eval 0) * s.1.2.divX.map Polynomial.C)
      rw [poly_divX_add, Polynomial.map_add, Polynomial.map_add]
      ring
  zero_smul m := by
    apply Prod.ext
    · change (0 : Polynomial k).map Polynomial.C * m.1 = 0; simp
    · change (0 : Polynomial k).map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * (0 : Polynomial k).divX.map Polynomial.C = 0
      simp

private noncomputable instance instSMulCommClassFamMod (k : Type) [Field k] :
    SMulCommClass (Polynomial k) (nodalSubring k) (FamMod k) where
  smul_comm f r m := by
    apply Prod.ext
    · change f • (r.1.1.map Polynomial.C * m.1) = r.1.1.map Polynomial.C * (f • m.1)
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      ring
    · change f • (r.1.2.map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * r.1.2.divX.map Polynomial.C) =
        r.1.2.map Polynomial.C * (f • m.2) +
        Polynomial.C (Polynomial.X * (f • m.1).eval 0) *
          r.1.2.divX.map Polynomial.C
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
      ring

private noncomputable instance instModuleNodalFibMod (k : Type) [Field k] (c : k) :
    Module (nodalSubring k) (FibMod k c) where
  smul r m :=
    (r.1.1 * m.1, r.1.2 * m.2 + Polynomial.C (c * m.1.eval 0) * r.1.2.divX)
  one_smul m := by
    apply Prod.ext
    · change (1 : Polynomial k) * m.1 = m.1; simp
    · change (1 : Polynomial k) * m.2 + Polynomial.C (c * m.1.eval 0) * (1 : Polynomial k).divX = m.2
      simp
  mul_smul r s m := by
    have hrs : s.1.1.eval 0 = s.1.2.eval 0 := s.2
    apply Prod.ext
    · change (r.1.1 * s.1.1) * m.1 = r.1.1 * (s.1.1 * m.1); ring
    · change (r.1.2 * s.1.2) * m.2 + Polynomial.C (c * m.1.eval 0) * (r.1.2 * s.1.2).divX =
        r.1.2 * (s.1.2 * m.2 + Polynomial.C (c * m.1.eval 0) * s.1.2.divX) +
        Polynomial.C (c * (s.1.1 * m.1).eval 0) * r.1.2.divX
      rw [poly_divX_mul, Polynomial.eval_mul, hrs, map_mul, map_mul, map_mul]
      ring
  smul_zero r := by
    apply Prod.ext
    · change r.1.1 * 0 = 0; simp
    · change r.1.2 * 0 + Polynomial.C (c * (0 : Polynomial k).eval 0) * r.1.2.divX = 0; simp
  smul_add r m n := by
    apply Prod.ext
    · change r.1.1 * (m.1 + n.1) = r.1.1 * m.1 + r.1.1 * n.1; ring
    · change r.1.2 * (m.2 + n.2) + Polynomial.C (c * (m.1 + n.1).eval 0) * r.1.2.divX =
        (r.1.2 * m.2 + Polynomial.C (c * m.1.eval 0) * r.1.2.divX) +
        (r.1.2 * n.2 + Polynomial.C (c * n.1.eval 0) * r.1.2.divX)
      simp only [Polynomial.eval_add, mul_add, map_add]; ring
  add_smul r s m := by
    apply Prod.ext
    · change (r.1.1 + s.1.1) * m.1 = r.1.1 * m.1 + s.1.1 * m.1; ring
    · change (r.1.2 + s.1.2) * m.2 + Polynomial.C (c * m.1.eval 0) * (r.1.2 + s.1.2).divX =
        (r.1.2 * m.2 + Polynomial.C (c * m.1.eval 0) * r.1.2.divX) +
        (s.1.2 * m.2 + Polynomial.C (c * m.1.eval 0) * s.1.2.divX)
      rw [poly_divX_add]; ring
  zero_smul m := by
    apply Prod.ext
    · change (0 : Polynomial k) * m.1 = 0; simp
    · change (0 : Polynomial k) * m.2 + Polynomial.C (c * m.1.eval 0) * (0 : Polynomial k).divX = 0
      simp

private noncomputable def specMap (k : Type) [Field k] (c : k) :
    FamMod k →ₗ[nodalSubring k] FibMod k c where
  toFun m := (m.1.map (Polynomial.evalRingHom c), m.2.map (Polynomial.evalRingHom c))
  map_add' m n := by
    apply Prod.ext <;> simp [Polynomial.map_add]
  map_smul' r m := by
    apply Prod.ext
    · change (r.1.1.map Polynomial.C * m.1).map (Polynomial.evalRingHom c) =
        r.1.1 * m.1.map (Polynomial.evalRingHom c)
      rw [Polynomial.map_mul, Polynomial.map_map]
      have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id k := by
        ext x; simp
      rw [hcomp, Polynomial.map_id]
    · change (r.1.2.map Polynomial.C * m.2 +
        Polynomial.C (Polynomial.X * m.1.eval 0) * r.1.2.divX.map Polynomial.C).map
          (Polynomial.evalRingHom c) =
        r.1.2 * m.2.map (Polynomial.evalRingHom c) +
        Polynomial.C (c * (m.1.map (Polynomial.evalRingHom c)).eval 0) * r.1.2.divX
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_map, Polynomial.map_map]
      have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id k := by
        ext x; simp
      rw [hcomp, Polynomial.map_id, Polynomial.map_id]
      have heval : (m.1.map (Polynomial.evalRingHom c)).eval 0 =
          (Polynomial.evalRingHom c) (m.1.eval 0) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      rw [heval]
      simp

private lemma specMap_surjective (k : Type) [Field k] (c : k) :
    Function.Surjective (specMap k c) := by
  rintro ⟨p, q⟩
  refine ⟨(p.map Polynomial.C, q.map Polynomial.C), ?_⟩
  apply Prod.ext <;>
  · change (Polynomial.map (Polynomial.evalRingHom c) (Polynomial.map Polynomial.C _)) = _
    rw [Polynomial.map_map]
    have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id k := by
      ext x; simp
    rw [hcomp, Polynomial.map_id]

private lemma poly_map_eval_eq_zero_iff {k : Type} [Field k] (c : k)
    (P : Polynomial (Polynomial k)) :
    P.map (Polynomial.evalRingHom c) = 0 ↔
      ∃ Q : Polynomial (Polynomial k), Polynomial.C (Polynomial.X - Polynomial.C c) * Q = P := by
  constructor
  · intro h
    have hdvd : ∀ n : Nat, (Polynomial.X - Polynomial.C c) ∣ P.coeff n := by
      intro n
      have hcoeff : (P.coeff n).eval c = 0 := by
        have := congrArg (fun f => f.coeff n) h
        simpa [Polynomial.coeff_map] using this
      exact Polynomial.dvd_iff_isRoot.mpr hcoeff
    let q : Nat → Polynomial k := fun n => Classical.choose (hdvd n)
    have hq : ∀ n : Nat, (Polynomial.X - Polynomial.C c) * q n = P.coeff n :=
      fun n => (Classical.choose_spec (hdvd n)).symm
    refine ⟨P.sum (fun n _ => Polynomial.monomial n (q n)), ?_⟩
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_C_mul, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp [hq n]
      · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
      · intro h'; exact (h' hn).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [h0]
      · intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [Polynomial.coeff_monomial, hbn]
  · rintro ⟨Q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_C]
    simp

private lemma specMap_ker_iff (k : Type) [Field k] (c : k) (m : FamMod k) :
    specMap k c m = 0 ↔ ∃ n : FamMod k, (Polynomial.X - Polynomial.C c) • n = m := by
  constructor
  · intro h
    have h1 : m.1.map (Polynomial.evalRingHom c) = 0 := congrArg Prod.fst h
    have h2 : m.2.map (Polynomial.evalRingHom c) = 0 := congrArg Prod.snd h
    obtain ⟨n1, hn1⟩ := (poly_map_eval_eq_zero_iff c m.1).mp h1
    obtain ⟨n2, hn2⟩ := (poly_map_eval_eq_zero_iff c m.2).mp h2
    refine ⟨(n1, n2), Prod.ext ?_ ?_⟩
    · simpa [Polynomial.smul_eq_C_mul] using hn1
    · simpa [Polynomial.smul_eq_C_mul] using hn2
  · rintro ⟨n, rfl⟩
    apply Prod.ext
    · exact (poly_map_eval_eq_zero_iff c _).mpr ⟨n.1, (Polynomial.smul_eq_C_mul _).symm⟩
    · exact (poly_map_eval_eq_zero_iff c _).mpr ⟨n.2, (Polynomial.smul_eq_C_mul _).symm⟩

private noncomputable def fibZeroEquiv (k : Type) [Field k] :
    FibMod k 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k where
  toFun m := ⟨⟨(Polynomial.X * m.1, Polynomial.X * m.2), by simp [nodalSubring]⟩,
    by change (Polynomial.X * m.1).eval 0 = 0; simp⟩
  invFun u := (u.1.1.1.divX, u.1.1.2.divX)
  left_inv m := by
    apply Prod.ext <;> exact poly_divX_X_mul _
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change Polynomial.X * u.1.1.1.divX = u.1.1.1
      have h0 : u.1.1.1.eval 0 = 0 := u.2
      have := poly_eq_C_eval_zero_add_X_mul_divX u.1.1.1
      rw [h0, map_zero, zero_add] at this
      exact this.symm
    · change Polynomial.X * u.1.1.2.divX = u.1.1.2
      have h0 : u.1.1.2.eval 0 = 0 := by rw [← u.1.2]; exact u.2
      have := poly_eq_C_eval_zero_add_X_mul_divX u.1.1.2
      rw [h0, map_zero, zero_add] at this
      exact this.symm
  map_add' m n := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> (change Polynomial.X * (_ + _) = Polynomial.X * _ + Polynomial.X * _; ring)
  map_smul' r m := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change Polynomial.X * (r.1.1 * m.1) = r.1.1 * (Polynomial.X * m.1); ring
    · change Polynomial.X * (r.1.2 * m.2 + Polynomial.C (0 * m.1.eval 0) * r.1.2.divX) =
        r.1.2 * (Polynomial.X * m.2)
      simp only [zero_mul, map_zero, add_zero]
      ring

private noncomputable def fibNonzeroEquiv (k : Type) [Field k] (c : k) (hc : c ≠ 0) :
    nodalSubring k ≃ₗ[nodalSubring k] FibMod k c where
  toFun r := (r.1.1, Polynomial.C c * r.1.2.divX)
  invFun m := ⟨(m.1, Polynomial.C (m.1.eval 0) + Polynomial.X * (Polynomial.C c⁻¹ * m.2)),
    by simp [nodalSubring]⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Polynomial.C (r.1.1.eval 0) + Polynomial.X * (Polynomial.C c⁻¹ * (Polynomial.C c * r.1.2.divX)) = r.1.2
      rw [← mul_assoc (Polynomial.C c⁻¹), ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, r.2]
      exact (poly_eq_C_eval_zero_add_X_mul_divX r.1.2).symm
  right_inv m := by
    apply Prod.ext
    · rfl
    · dsimp only
      rw [poly_divX_add, poly_divX_C, zero_add, poly_divX_X_mul, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  map_add' r s := by
    apply Prod.ext
    · rfl
    · change Polynomial.C c * (r.1.2 + s.1.2).divX =
        Polynomial.C c * r.1.2.divX + Polynomial.C c * s.1.2.divX
      rw [poly_divX_add, mul_add]
  map_smul' r s := by
    apply Prod.ext
    · rfl
    · change Polynomial.C c * (r.1.2 * s.1.2).divX =
        r.1.2 * (Polynomial.C c * s.1.2.divX) + Polynomial.C (c * s.1.1.eval 0) * r.1.2.divX
      rw [poly_divX_mul, s.2, map_mul]
      ring

private lemma part1 (k : Type) [Field k] :
    (¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u) ∧
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Polynomial k) M)
      (_ : Module (nodalSubring k) M) (_ : SMulCommClass (Polynomial k) (nodalSubring k) M)
      (fiber : k → Type) (_ : ∀ c, AddCommGroup (fiber c))
      (_ : ∀ c, Module (nodalSubring k) (fiber c))
      (spec : ∀ c, M →ₗ[nodalSubring k] fiber c),
      Module.Flat (Polynomial k) M ∧
      (∀ c, Function.Surjective (spec c)) ∧
      (∀ c m, spec c m = 0 ↔ ∃ n : M, (Polynomial.X - Polynomial.C c) • n = m) ∧
      Nonempty (fiber 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k) ∧
      (∀ c : k, c ≠ 0 → Nonempty (nodalSubring k ≃ₗ[nodalSubring k] fiber c))) := by
  refine ⟨nodeMaximalIdeal_not_cyclic k,
    FamMod k, instAddCommGroupFamMod k, instModulePolyFamMod k,
    instModuleNodalFamMod k, instSMulCommClassFamMod k,
    FibMod k, instAddCommGroupFibMod k, instModuleNodalFibMod k,
    specMap k, ?_, specMap_surjective k, specMap_ker_iff k,
    ⟨fibZeroEquiv k⟩, fun c hc => ⟨fibNonzeroEquiv k c hc⟩⟩
  change Module.Flat (Polynomial k) (Polynomial (Polynomial k) × Polynomial (Polynomial k))
  infer_instance

/-! ### Part 2: Global generalized parabolic smoothing (Bhosle) -/

private lemma exists_finset_roots {k : Type} [Field k] :
    ∀ (d : Nat) (f : Polynomial k), f ≠ 0 → f.natDegree ≤ d →
      ∃ S : Finset k, S.card ≤ d ∧ ∀ t : k, f.eval t = 0 → t ∈ S := by
  classical
  intro d
  induction d with
  | zero =>
    intro f hf hd
    refine ⟨∅, by simp, fun t ht => ?_⟩
    exfalso
    have hdeg : f.natDegree = 0 := Nat.eq_zero_of_le_zero hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hf ht
    simp only [Polynomial.eval_C] at ht
    exact hf (by rw [ht, map_zero])
  | succ d ih =>
    intro f hf hd
    by_cases hroot : ∃ a : k, f.eval a = 0
    · obtain ⟨a, ha⟩ := hroot
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hg_ne : g ≠ 0 := by
        intro hg0; apply hf; rw [hg, hg0, mul_zero]
      have hdeg_eq : f.natDegree = 1 + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hg_ne,
          Polynomial.natDegree_X_sub_C]
      obtain ⟨S', hS'_card, hS'_mem⟩ := ih g hg_ne (by omega)
      refine ⟨insert a S', ?_, ?_⟩
      · calc (insert a S').card ≤ S'.card + 1 := Finset.card_insert_le a S'
          _ ≤ d + 1 := Nat.add_le_add_right hS'_card 1
      · intro t ht
        rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht
        rcases mul_eq_zero.mp ht with hta | hgt
        · rw [sub_eq_zero.mp hta]; exact Finset.mem_insert_self a S'
        · exact Finset.mem_insert_of_mem (hS'_mem t hgt)
    · refine ⟨∅, by simp, fun t ht => (hroot ⟨t, ht⟩).elim⟩

private lemma part2 (k : Type) [Field k] [Infinite k] (r : Nat)
    (A₁ A₂ : Matrix (Fin r) (Fin r) k) :
    ∃ (P₁ P₂ : Matrix (Fin r) (Fin r) (Polynomial k)) (S : Finset k),
      P₁.map (Polynomial.eval 0) = A₁ ∧
      P₂.map (Polynomial.eval 0) = A₂ ∧
      S.card ≤ 2 * r ∧
      (∀ t : k, t ∉ S →
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) ∧
      (∃ t : k,
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) := by
  classical
  let P₁ : Matrix (Fin r) (Fin r) (Polynomial k) := Matrix.scalar (Fin r) Polynomial.X + A₁.map Polynomial.C
  let P₂ : Matrix (Fin r) (Fin r) (Polynomial k) := Matrix.scalar (Fin r) Polynomial.X + A₂.map Polynomial.C
  have hP1_det : P₁.det = (-A₁).charpoly := by
    dsimp [P₁]
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, sub_eq_add_neg]
  have hP2_det : P₂.det = (-A₂).charpoly := by
    dsimp [P₂]
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, sub_eq_add_neg]
  have hP1_ne : P₁.det ≠ 0 := by
    rw [hP1_det]; exact (Matrix.charpoly_monic (-A₁)).ne_zero
  have hP2_ne : P₂.det ≠ 0 := by
    rw [hP2_det]; exact (Matrix.charpoly_monic (-A₂)).ne_zero
  have hP1_deg : P₁.det.natDegree ≤ r := by
    rw [hP1_det, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP2_deg : P₂.det.natDegree ≤ r := by
    rw [hP2_det, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨S₁, hS₁_card, hS₁_mem⟩ := exists_finset_roots r P₁.det hP1_ne hP1_deg
  obtain ⟨S₂, hS₂_card, hS₂_mem⟩ := exists_finset_roots r P₂.det hP2_ne hP2_deg
  let S : Finset k := S₁ ∪ S₂
  have hS_card : S.card ≤ 2 * r := by
    calc S.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ r + r := Nat.add_le_add hS₁_card hS₂_card
      _ = 2 * r := by omega
  have hloc : ∀ t : k, t ∉ S →
      IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t)) := by
    intro t ht
    have hd1 : (P₁.map (Polynomial.eval t)).det ≠ 0 := by
      rw [show P₁.map (Polynomial.eval t) = (Polynomial.evalRingHom t).mapMatrix P₁ from rfl,
        ← RingHom.map_det]
      intro h0
      exact ht (Finset.mem_union_left S₂ (hS₁_mem t h0))
    have hd2 : (P₂.map (Polynomial.eval t)).det ≠ 0 := by
      rw [show P₂.map (Polynomial.eval t) = (Polynomial.evalRingHom t).mapMatrix P₂ from rfl,
        ← RingHom.map_det]
      intro h0
      exact ht (Finset.mem_union_right S₁ (hS₂_mem t h0))
    exact ⟨isUnit_iff_ne_zero.mpr hd1, isUnit_iff_ne_zero.mpr hd2⟩
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset S
  refine ⟨P₁, P₂, S, ?_, ?_, hS_card, hloc, ⟨t0, hloc t0 ht0⟩⟩
  · ext i j; by_cases hij : i = j <;> simp [P₁, Matrix.diagonal, hij]
  · ext i j; by_cases hij : i = j <;> simp [P₂, Matrix.diagonal, hij]

end OMA.S_mo_207744_Proof

theorem OMA.solution : type_of% @OMA.S_mo_207744.main :=
  ⟨OMA.S_mo_207744_Proof.part1, OMA.S_mo_207744_Proof.part2⟩
