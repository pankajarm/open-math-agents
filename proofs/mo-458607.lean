import OMAStatements.S_mo_458607
import Mathlib

namespace OMA_H_S

variable {k V : Type} [Field k] [NeZero (2 : k)] [AddCommGroup V] [Module k V]

def refl' (B : LinearMap.BilinForm k V) (u : V) : V →ₗ[k] V :=
  LinearMap.id - ((2 / B u u) • (B u)).smulRight u

lemma refl_apply (B : LinearMap.BilinForm k V) (u x : V) :
    refl' B u x = x - (2 / B u u * B u x) • u := by
  simp [refl']

lemma refl_invol (B : LinearMap.BilinForm k V) (u : V) (hu : B u u ≠ 0) (x : V) :
    refl' B u (refl' B u x) = x := by
  have h : B u (refl' B u x) = - B u x := by
    rw [refl_apply]; simp; field_simp; ring
  rw [refl_apply B u (refl' B u x), h, refl_apply]
  rw [mul_neg, neg_smul]; abel

def reflE (B : LinearMap.BilinForm k V) (u : V) (hu : B u u ≠ 0) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinear (refl' B u) (refl' B u)
    (LinearMap.ext (refl_invol B u hu)) (LinearMap.ext (refl_invol B u hu))

lemma refl_isom (B : LinearMap.BilinForm k V) (hs : B.IsSymm) (u : V) (hu : B u u ≠ 0) (x y : V) :
    B (refl' B u x) (refl' B u y) = B x y := by
  have h : B x u = B u x := hs.eq x u
  simp [refl_apply, h]
  field_simp
  ring

lemma refl_det [FiniteDimensional k V] (B : LinearMap.BilinForm k V) (u : V) (hu : B u u ≠ 0) :
    LinearMap.det (refl' B u) = -1 := by
  have : refl' B u = LinearMap.transvection (-((2 / B u u) • (B u))) u := by
    ext x
    simp [refl_apply, LinearMap.transvection.apply, sub_eq_add_neg]
  rw [this, LinearMap.transvection.det]
  simp
  field_simp
  ring

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_458607.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro k V _ _ _ _ _ B hs hn hd c c2 hc hc2 ⟨v0, hv0⟩
    constructor
    · rintro ⟨e, he⟩
      set v : {v : V // B v v = c} := ⟨v0, hv0⟩ with hv
      set w : V := (e v : V) with hw
      have hww : B w w = c2 := (e v).2
      have key : ∃ t : k, w = t • v0 := by
        by_contra hcon
        push Not at hcon
        have hv00 : B v0 v0 ≠ 0 := by rw [hv0]; exact hc
        let a : k := B v0 w / c
        let p : V := w - a • v0
        have hp : p ≠ 0 := by
          intro h
          exact hcon a (sub_eq_zero.mp h)
        have hvp : B v0 p = 0 := by
          simp [p, a, hv0]; field_simp; ring
        have hpv : B p v0 = 0 := by rw [hs.eq p v0]; exact hvp
        -- find u orthogonal to v0, anisotropic, not orthogonal to p
        have : ∃ u : V, B v0 u = 0 ∧ B u u ≠ 0 ∧ B u p ≠ 0 := by
          by_cases hpp : B p p ≠ 0
          · exact ⟨p, hvp, hpp, hpp⟩
          push Not at hpp
          obtain ⟨z, hz⟩ : ∃ z, B p z ≠ 0 := by
            by_contra h
            push Not at h
            exact hp (hn.1 p h)
          let q : V := z - (B v0 z / c) • v0
          have hvq : B v0 q = 0 := by
            simp [q, hv0]; field_simp; ring
          have hpq : B p q ≠ 0 := by
            simp [q, hpv]; exact hz
          have hqp : B q p = B p q := hs.eq q p
          by_cases hqq : B q q ≠ 0
          · exact ⟨q, hvq, hqq, by rw [hqp]; exact hpq⟩
          push Not at hqq
          refine ⟨p + q, by simp [hvp, hvq], ?_, ?_⟩
          · have : B (p+q) (p+q) = 2 * B p q := by
              simp [hpp, hqq, hqp]; ring
            rw [this]
            exact mul_ne_zero (NeZero.ne 2) hpq
          · have : B (p+q) p = B p q := by
              simp [hpp, hqp]
            rw [this]; exact hpq
        obtain ⟨u, huv, huu, hup⟩ := this
        have huv' : B u v0 = 0 := by rw [hs.eq u v0]; exact huv
        have : ∃ r : V, B v0 r = 0 ∧ B u r = 0 ∧ B r r ≠ 0 := by
          let W : Submodule k V := LinearMap.ker (B v0) ⊓ LinearMap.ker (B u)
          by_contra h
          push Not at h
          have h1 : ∀ z ∈ W, B z z = 0 := fun z hz =>
              h z (by simpa using hz.1) (by simpa using hz.2)
          have hiso : ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
            intro x hx y hy
            have h2 := h1 (x+y) (W.add_mem hx hy)
            have h3 : B y x = B x y := hs.eq y x
            simp [h1 x hx, h1 y hy, h3] at h2
            have : (2:k) * B x y = 0 := by rw [two_mul]; exact h2
            exact (mul_eq_zero.mp this).resolve_left (NeZero.ne 2)
          have hWne : W ≠ ⊥ := by
            have : LinearMap.ker ((B v0).prod (B u)) ≠ ⊥ := by
              apply LinearMap.ker_ne_bot_of_finrank_lt
              simp; omega
            rwa [LinearMap.ker_prod] at this
          obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hWne
          apply hx0
          apply hn.1 x
          intro y
          have hxv : B x v0 = 0 := by rw [hs.eq x v0]; simpa using hx.1
          have hxu : B x u = 0 := by rw [hs.eq x u]; simpa using hx.2
          let y' : V := y - (B v0 y / c) • v0 - (B u y / B u u) • u
          have hy' : y' ∈ W := by
            have h1 : B v0 y' = 0 := by
              simp [y', hv0, huv]; field_simp; ring
            have h2 : B u y' = 0 := by
              simp [y', huv']; field_simp; ring
            exact ⟨by simpa using h1, by simpa using h2⟩
          have hy : y = y' + (B v0 y / c) • v0 + (B u y / B u u) • u := by
            simp only [y']; abel
          rw [hy]
          simp [hiso x hx y' hy', hxv, hxu]
        obtain ⟨r, hrv, hru, hrr⟩ := this
        let g : V ≃ₗ[k] V := (reflE B r hrr).trans (reflE B u huu)
        have hg : ∀ x, g x = refl' B u (refl' B r x) := fun x => rfl
        have hisom : ∀ x y, B (g x) (g y) = B x y := fun x y => by
          rw [hg, hg, refl_isom B hs u huu, refl_isom B hs r hrr]
        have hdet : LinearEquiv.det g = 1 := by
          apply Units.ext
          rw [LinearEquiv.coe_det]
          have : (g : V →ₗ[k] V) = refl' B u ∘ₗ refl' B r := rfl
          rw [this, LinearMap.det_comp, refl_det B u huu, refl_det B r hrr]
          simp
        have hrv' : B r v0 = 0 := by rw [hs.eq r v0]; exact hrv
        have hgv : g v0 = v0 := by
          rw [hg, refl_apply B r, hrv', mul_zero, zero_smul, sub_zero, refl_apply, huv', mul_zero, zero_smul, sub_zero]
        have hgw : g w = w := by
          have := he g hisom hdet v v (by show v0 = g v0; exact hgv.symm)
          exact this.symm
        have hgp : g p = p := by
          simp only [p, map_sub, map_smul, hgw, hgv]
        have h5 : refl' B r p = refl' B u p := by
          have := congrArg (refl' B u) hgp
          rwa [hg, refl_invol B u huu] at this
        rw [refl_apply, refl_apply] at h5
        have h6 := congrArg (B u) (sub_right_injective h5)
        simp only [map_smul, hru, smul_eq_mul, mul_zero] at h6
        exact (mul_ne_zero (mul_ne_zero (div_ne_zero (NeZero.ne 2) huu) hup) huu) h6.symm
      obtain ⟨t, ht⟩ := key
      refine ⟨t, ?_⟩
      rw [← hww, ht]; simp [hv0]; ring
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; apply hc2; rw [ht]; ring
      have h1 : ∀ v : V, B v v = c → B (t • v) (t • v) = c2 := by
        intro v hv; simp [hv, ht]; ring
      have h2 : ∀ v : V, B v v = c2 → B (t⁻¹ • v) (t⁻¹ • v) = c := by
        intro v hv; simp [hv, ht]; field_simp
      refine ⟨⟨fun v => ⟨t • v.1, h1 _ v.2⟩, fun v => ⟨t⁻¹ • v.1, h2 _ v.2⟩,
        fun v => Subtype.ext (inv_smul_smul₀ ht0 v.1),
        fun v => Subtype.ext (smul_inv_smul₀ ht0 v.1)⟩, ?_⟩
      intro g _ _ v w h
      show t • (w : V) = g (t • (v : V))
      rw [h, map_smul]
  · intro k _ _ c
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, y, z, h, rfl⟩
      exact ⟨z, by rw [← h]; ring⟩
    · rintro ⟨r, hr⟩
      exact ⟨0, 0, r, by rw [hr]; ring, rfl⟩
    · intro d hd hcd
      refine ⟨?_, ?_⟩
      · intro h
        have : (2:k) * d = 0 := by linear_combination h
        exact hd ((mul_eq_zero.mp this).resolve_left (NeZero.ne 2))
      · intro x y z
        constructor
        · rintro ⟨h, rfl⟩
          refine ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
          rw [← hcd, ← h]; ring
        · rintro ⟨rfl, h⟩
          refine ⟨?_, rfl⟩
          rw [hcd]; rcases h with rfl | rfl <;> ring
