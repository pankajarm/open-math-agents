import OMAStatements.S_mo_424719
import Mathlib

namespace OMA.W3002.C

open Polynomial OMA.S_mo_424719

section General

variable {A : Type*} [CommRing A]

theorem smul_mk (s : A) (r : ℤ) (x : A) :
    r • (Ideal.Quotient.mk (Ideal.span ({s} : Set A)) x : Cut s) =
      Ideal.Quotient.mk (Ideal.span ({s} : Set A)) ((r : A) * x) := by
  rw [zsmul_eq_mul, map_mul, map_intCast]

theorem flat_iff_tf (s : A) :
    Module.Flat ℤ (Cut s) ↔ ∀ (r : ℤ) (m : Cut s), r • m = 0 → r = 0 ∨ m = 0 := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot,
    Module.isTorsionFree_iff_smul_eq_zero]

theorem tf_iff (s : A) :
    (∀ (r : ℤ) (m : Cut s), r • m = 0 → r = 0 ∨ m = 0) ↔
      ∀ q : ℕ, q.Prime → ∀ x : A, s ∣ (q : A) * x → s ∣ x := by
  constructor
  · intro h q hq x hx
    have h1 : ((q : ℤ)) • (Ideal.Quotient.mk (Ideal.span ({s} : Set A)) x : Cut s) = 0 := by
      rw [smul_mk, Ideal.Quotient.eq_zero_iff_dvd]
      simpa using hx
    rcases h _ _ h1 with h2 | h2
    · exact absurd h2 (by exact_mod_cast hq.ne_zero)
    · exact (Ideal.Quotient.eq_zero_iff_dvd _ _).1 h2
  · intro h r m hrm
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [smul_mk, Ideal.Quotient.eq_zero_iff_dvd] at hrm
    rw [Ideal.Quotient.eq_zero_iff_dvd]
    have key : ∀ n : ℕ, n ≠ 0 → ∀ y : A, s ∣ (n : A) * y → s ∣ y := by
      intro n
      induction n using Nat.recOnMul with
      | zero => intro h0; exact absurd rfl h0
      | one => intro _ y hy; simpa using hy
      | prime p hp => intro _ y hy; exact h p hp y hy
      | mul a b iha ihb =>
        intro hab y hy
        have ha : a ≠ 0 := left_ne_zero_of_mul hab
        have hb : b ≠ 0 := right_ne_zero_of_mul hab
        apply ihb hb
        apply iha ha
        rw [← mul_assoc, ← Nat.cast_mul]
        exact hy
    apply key r.natAbs (Int.natAbs_ne_zero.2 hr)
    rcases Int.natAbs_eq r with h' | h'
    · rw [h'] at hrm
      simpa using hrm
    · rw [h'] at hrm
      simpa [neg_mul, dvd_neg] using hrm

theorem flat_cut_iff (s : A) :
    Module.Flat ℤ (Cut s) ↔ ∀ q : ℕ, q.Prime → ∀ x : A, s ∣ (q : A) * x → s ∣ x := by
  rw [flat_iff_tf, tf_iff]

theorem reg_iff (s : A) (hs : RegularEquation s) (q : A) (hq : ∀ x : A, q * x = 0 → x = 0) :
    (∀ x : A, s ∣ q * x → s ∣ x) ↔
      RegularEquation (Ideal.Quotient.mk (Ideal.span ({q} : Set A)) s) := by
  constructor
  · intro h g hg
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd] at hg
    rw [Ideal.Quotient.eq_zero_iff_dvd]
    obtain ⟨w, hw⟩ := hg
    obtain ⟨z, hz⟩ := h w ⟨y, hw.symm⟩
    refine ⟨z, ?_⟩
    have h0 : s * (y - q * z) = 0 := by rw [mul_sub, hw, hz]; ring
    have := hs _ h0
    linear_combination this
  · intro h x hx
    obtain ⟨y, hy⟩ := hx
    have h1 : Ideal.Quotient.mk (Ideal.span ({q} : Set A)) s *
        Ideal.Quotient.mk (Ideal.span ({q} : Set A)) y = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd]
      exact ⟨x, hy.symm⟩
    have h2 := h _ h1
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h2
    obtain ⟨z, hz⟩ := h2
    refine ⟨z, ?_⟩
    have h0 : q * (x - s * z) = 0 := by rw [mul_sub, hy, hz]; ring
    have := hq _ h0
    linear_combination this

theorem flat_iff_rocf (s : A) (hs : RegularEquation s)
    (hA : ∀ q : ℕ, q.Prime → ∀ x : A, (q : A) * x = 0 → x = 0) :
    Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s := by
  rw [flat_cut_iff]
  unfold RegularOnClosedFibers
  exact forall_congr' fun q => imp_congr_right fun hq => reg_iff s hs (q : A) (hA q hq)

theorem reg_of_ne_zero [IsDomain A] (s : A) (hs : s ≠ 0) : RegularEquation s :=
  fun _ hg => (mul_eq_zero.1 hg).resolve_left hs

theorem tf_of_domain [IsDomain A] (q : A) (hq : q ≠ 0) (x : A) (h : q * x = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left hq

theorem not_flat_of (s t : A) (q : ℕ) (hq : q.Prime) (hst : s * t = (q : A)) (hs : ¬ IsUnit s) :
    ¬ Module.Flat ℤ (Cut s) := by
  rw [flat_cut_iff]
  intro h
  apply hs
  have h2 := h q hq 1 ⟨t, by rw [mul_one, hst]⟩
  exact isUnit_of_dvd_one h2

theorem flat_one : Module.Flat ℤ (Cut (1 : A)) := by
  rw [flat_cut_iff]
  intro _ _ x _
  exact one_dvd x

end General

theorem line_tf (q : ℕ) (hq : q.Prime) (x : Line) (h : (q : Line) * x = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hq.ne_zero)

theorem relprime (p : ℕ) (hp : p.Prime) : IsRelPrime (X : Line) (-(C (p : ℤ))) := by
  intro d hd1 hd2
  rw [dvd_neg] at hd2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hCp : (C (p : ℤ) : Line) ≠ 0 := C_ne_zero.2 hp0
  have hdeg : d.degree ≤ 0 := by
    have := Polynomial.degree_le_of_dvd hd2 hCp
    rwa [degree_C hp0] at this
  rw [eq_C_of_degree_le_zero hdeg] at hd1 ⊢
  apply IsUnit.map C
  rw [C_dvd_iff_dvd_coeff] at hd1
  have := hd1 1
  rw [coeff_X_one] at this
  exact isUnit_of_dvd_one this

theorem node_prime (p : ℕ) (hp : p.Prime) :
    (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane)).IsPrime := by
  have hirr : Irreducible (C (X : Line) * X - C (C (p : ℤ)) : Plane) := by
    rw [sub_eq_add_neg, ← C_neg]
    exact irreducible_C_mul_X_add_C X_ne_zero (relprime p hp)
  have hne : (C (X : Line) * X - C (C (p : ℤ)) : Plane) ≠ 0 := hirr.ne_zero
  exact (Ideal.span_singleton_prime hne).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr)

theorem node_domain (p : ℕ) (hp : p.Prime) : IsDomain (NodeChart p) := by
  have := node_prime p hp
  exact Ideal.Quotient.isDomain _

noncomputable def nodeHom (p : ℕ) {R : Type*} [CommRing R] (α β : R) (h : α * β = (p : R)) :
    NodeChart p →+* R :=
  Ideal.Quotient.lift _ (eval₂RingHom (eval₂RingHom (Int.castRingHom R) α) β) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp [h])

theorem nodeHom_mk (p : ℕ) {R : Type*} [CommRing R] (α β : R) (h : α * β = (p : R)) (f : Plane) :
    nodeHom p α β h (Ideal.Quotient.mk _ f) =
      eval₂ (eval₂RingHom (Int.castRingHom R) α) β f := by
  simp [nodeHom]

noncomputable abbrev uu (p : ℕ) : NodeChart p := Ideal.Quotient.mk _ (C (X : Line))
noncomputable abbrev vv (p : ℕ) : NodeChart p := Ideal.Quotient.mk _ (X : Plane)

theorem uv_eq (p : ℕ) : uu p * vv p = (p : NodeChart p) := by
  have h : Ideal.Quotient.mk (Ideal.span ({C (X : Line) * X - C (C (p : ℤ))} : Set Plane))
      (C (X : Line) * X - C (C (p : ℤ))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [map_sub, sub_eq_zero, map_mul] at h
  rw [h]
  simp

theorem node_tf (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : q.Prime) (x : NodeChart p)
    (h : (q : NodeChart p) * x = 0) : x = 0 := by
  have := node_domain p hp
  refine tf_of_domain _ ?_ x h
  intro h0
  have := congrArg (nodeHom p (p : ℤ) 1 (by simp)) h0
  simp only [map_natCast (nodeHom p (p : ℤ) 1 (by simp)) q, map_zero] at this
  exact hq.ne_zero (by exact_mod_cast this)

theorem uu_ne (p : ℕ) (hp : p.Prime) : uu p ≠ 0 := by
  intro h0
  have := congrArg (nodeHom p (p : ℤ) 1 (by simp)) h0
  rw [nodeHom_mk, map_zero] at this
  simp at this
  exact hp.ne_zero this

theorem vv_ne (p : ℕ) (hp : p.Prime) : vv p ≠ 0 := by
  intro h0
  have := congrArg (nodeHom p 1 (p : ℤ) (by simp)) h0
  rw [nodeHom_mk, map_zero] at this
  simp at this
  exact hp.ne_zero this

theorem not_unit_of_hom (p : ℕ) (hp : p.Prime) (s : NodeChart p)
    (hs : nodeHom p (0 : ZMod p) 0 (by simp) s = 0) : ¬ IsUnit s := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  intro hu
  have := hu.map (nodeHom p (0 : ZMod p) 0 (by simp))
  rw [hs] at this
  exact not_isUnit_zero this

theorem not_flat_u (p : ℕ) (hp : p.Prime) : ¬ Module.Flat ℤ (Cut (uu p)) :=
  not_flat_of (uu p) (vv p) p hp (uv_eq p) (not_unit_of_hom p hp _ (by rw [nodeHom_mk]; simp))

theorem not_flat_v (p : ℕ) (hp : p.Prime) : ¬ Module.Flat ℤ (Cut (vv p)) :=
  not_flat_of (vv p) (uu p) p hp ((mul_comm (vv p) (uu p)).trans (uv_eq p))
    (not_unit_of_hom p hp _ (by rw [nodeHom_mk]; simp))

theorem flat_X : Module.Flat ℤ (Cut (X : Line)) := by
  rw [flat_cut_iff]
  intro q hq x hx
  rcases (Polynomial.prime_X (R := ℤ)).2.2 _ _ hx with h | h
  · exfalso
    rw [Polynomial.X_dvd_iff] at h
    simp at h
    exact hq.ne_zero h
  · exact h

theorem e0_100 (p : ℕ) : eqOnZero p 1 0 0 = 1 := by simp [eqOnZero]
theorem e0_010 (p : ℕ) : eqOnZero p 0 1 0 = C (p : ℤ) * X ^ 2 := by simp [eqOnZero]
theorem e0_001 (p : ℕ) : eqOnZero p 0 0 1 = X := by simp [eqOnZero]
theorem e2_100 (p : ℕ) : eqOnTwo p 1 0 0 = uu p := by simp [eqOnTwo]
theorem e2_010 (p : ℕ) : eqOnTwo p 0 1 0 = vv p := by simp [eqOnTwo]
theorem e2_001 (p : ℕ) : eqOnTwo p 0 0 1 = 1 := by simp [eqOnTwo]

theorem reg_one {B : Type*} [CommRing B] : RegularEquation (1 : B) := fun g hg => by simpa using hg

theorem reg_pX2 (p : ℕ) (hp : p.Prime) : RegularEquation (C (p : ℤ) * X ^ 2 : Line) := by
  apply reg_of_ne_zero
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact mul_ne_zero (C_ne_zero.2 hp0) (pow_ne_zero _ X_ne_zero)

theorem aux : ∀ p : ℕ, p.Prime →
    (Effective p 1 0 0 ∧ ¬ FlatOverBase p 1 0 0) ∧
    (Effective p 0 1 0 ∧ ¬ FlatOverBase p 0 1 0) ∧
    (Effective p 0 0 1 ∧ FlatOverBase p 0 0 1) ∧
    (∀ a b c : ℤ, Effective p a b c →
      (FlatOverBase p a b c ↔
        RegularOnClosedFibers (eqOnZero p a b c) ∧
        RegularOnClosedFibers (eqOnOne p a b c) ∧
        RegularOnClosedFibers (eqOnTwo p a b c))) := by
  intro p hp
  have hD := node_domain p hp
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [e0_100]; exact reg_one
  · unfold eqOnOne; rw [e0_010]; exact reg_pX2 p hp
  · rw [e2_100]; exact reg_of_ne_zero _ (uu_ne p hp)
  · rintro ⟨-, -, h⟩
    rw [e2_100] at h
    exact not_flat_u p hp h
  · rw [e0_010]; exact reg_pX2 p hp
  · unfold eqOnOne; rw [e0_100]; exact reg_one
  · rw [e2_010]; exact reg_of_ne_zero _ (vv_ne p hp)
  · rintro ⟨-, -, h⟩
    rw [e2_010] at h
    exact not_flat_v p hp h
  · rw [e0_001]; exact reg_of_ne_zero _ X_ne_zero
  · unfold eqOnOne; rw [e0_001]; exact reg_of_ne_zero _ X_ne_zero
  · rw [e2_001]; exact reg_one
  · rw [e0_001]; exact flat_X
  · unfold eqOnOne; rw [e0_001]; exact flat_X
  · rw [e2_001]; exact flat_one
  · intro a b c ⟨h0, h1, h2⟩
    unfold FlatOverBase
    rw [flat_iff_rocf _ h0 line_tf, flat_iff_rocf _ h1 line_tf,
      flat_iff_rocf _ h2 (node_tf p hp)]

end OMA.W3002.C

theorem OMA.solution : type_of% @OMA.S_mo_424719.main := OMA.W3002.C.aux
