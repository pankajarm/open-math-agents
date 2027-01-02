import OMAStatements.S_mo_132353_c2
import Mathlib

/-!
Evaluate a *-homomorphism on the basis `δ_h`; conversely exchange the finite sums. For (4) use the commutator of two elements.
-/

namespace TwistPush
open OMA.S_mo_132353_c2 Finset

section
variable {H G : Type} [Group H] [Fintype H] [DecidableEq H] [Group G] [Fintype G] [DecidableEq G]

lemma delta_apply (g x : G) : delta g x = if x = g then (1 : ℂ) else 0 := by simp [delta, Pi.single_apply]

lemma conv_delta (ω : G → G → Circle) (g h : G) (y z : ℂ) :
    conv ω (y • delta g) (z • delta h) = (y * z * ω g h) • delta (g * h) := by
  ext x
  simp only [conv, Pi.smul_apply, delta_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_eq_single g, sum_eq_single h]
  · by_cases hx : g * h = x
    · simp [hx]
    · simp [hx, Ne.symm hx]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma adj_delta (ω : G → G → Circle) (g : G) (z : ℂ) :
    adj ω (z • delta g) = (star z * star (ω g g⁻¹ : ℂ)) • delta g⁻¹ := by
  ext x
  simp only [adj, Pi.smul_apply, delta_apply, smul_eq_mul]
  by_cases hx : x = g⁻¹
  · subst hx; simp
  · have : x⁻¹ ≠ g := fun h => hx (by rw [← h, inv_inv])
    simp [hx, this]

lemma push_apply (φ : H →* G) (c : H → Circle) (a : H → ℂ) (g : G) :
    push φ c a g = ∑ h, if φ h = g then c h * a h else 0 := rfl

lemma push_delta (φ : H →* G) (c : H → Circle) (h : H) : push φ c (delta h) = (c h : ℂ) • delta (φ h) := by
  ext g
  rw [push_apply, sum_eq_single h]
  · simp [delta_apply, eq_comm]
  · intro b _ hb; simp [delta_apply, hb]
  · simp

lemma delta_ne (g : G) : (delta g : G → ℂ) ≠ 0 := fun h => by simpa [delta_apply] using congrFun h g

lemma smul_delta_inj {g : G} {y z : ℂ} (h : y • (delta g : G → ℂ) = z • delta g) : y = z := smul_left_injective ℂ (delta_ne g) h

lemma ext_delta {F F' : (H → ℂ) →ₗ[ℂ] (G → ℂ)} (h : ∀ x, F (delta x) = F' (delta x)) : F = F' := by
  refine (Pi.basisFun ℂ H).ext fun i => ?_
  simpa [Pi.basisFun_apply, delta] using h i

lemma grp1 {A : Type} [CommGroup A] (a b w : A) : b * (a * b * w)⁻¹ = a⁻¹ * w⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

lemma grp2 {A : Type} [CommGroup A] (x a b p q w : A) :
    x⁻¹ * (p * q * w) * (x⁻¹ * (a * b * w))⁻¹ = (p * a⁻¹) * (q * b⁻¹) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

lemma circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

/-- Twisted convolution as a bilinear map. -/
noncomputable def convB (ω : G → G → Circle) : (G → ℂ) →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  LinearMap.mk₂ ℂ (conv ω)
    (fun a a' b => by
      ext x; simp only [conv, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by split_ifs <;> ring)
    (fun r a b => by
      ext x; simp only [conv, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by split_ifs <;> ring)
    (fun a b b' => by
      ext x; simp only [conv, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by split_ifs <;> ring)
    (fun r a b => by
      ext x; simp only [conv, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by split_ifs <;> ring)

lemma one_of (φ : H →* G) {ω₁ : H → H → Circle} {ω₂ : G → G → Circle} (h1 : IsCocycle ω₁) (h2 : IsCocycle ω₂) {c : H → Circle}
    (hc : Oriented φ ω₁ ω₂ c) : c 1 = 1 := by
  have := hc 1 1
  rw [(h1.2 1).1, map_one, (h2.2 1).1, mul_one, mul_one, one_mul] at this
  exact (mul_eq_left.mp this.symm)

lemma push_star (φ : H →* G) {ω₁ : H → H → Circle} {ω₂ : G → G → Circle} (h1 : IsCocycle ω₁) (h2 : IsCocycle ω₂)
    {c : H → Circle} (hc : Oriented φ ω₁ ω₂ c) : IsStarHom ω₁ ω₂ (push φ c) := by
  refine ⟨?_, fun a b => ?_, fun a => ?_⟩
  · rw [push_delta, one_of φ h1 h2 hc, map_one]; simp
  · have key : (convB ω₁).compr₂ (push φ c) = (convB ω₂).compl₁₂ (push φ c) (push φ c) := by
      refine (Pi.basisFun ℂ H).ext fun h => (Pi.basisFun ℂ H).ext fun k => ?_
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      change push φ c (conv ω₁ (delta h) (delta k)) = conv ω₂ (push φ c (delta h)) (push φ c (delta k))
      have e := conv_delta ω₁ h k 1 1
      rw [one_smul, one_smul] at e
      rw [e, map_smul, push_delta, push_delta, push_delta, conv_delta, smul_smul, map_mul]
      congr 1
      have := congrArg (fun z : Circle => (z : ℂ)) (hc h k)
      simpa using this
    exact LinearMap.congr_fun (LinearMap.congr_fun key a) b
  · ext g
    simp only [adj, push_apply, star_sum, sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
    symm
    have hg : φ h⁻¹ = g ↔ φ h = g⁻¹ := by rw [map_inv, inv_eq_iff_eq_inv]
    simp only [Equiv.inv_apply]
    by_cases hh : φ h = g⁻¹
    · rw [if_pos (hg.mpr hh), if_pos hh, inv_inv]
      have e1 : g = φ h⁻¹ := (hg.mpr hh).symm
      have e2 := hc h h⁻¹
      rw [mul_inv_cancel, one_of φ h1 h2 hc, mul_one] at e2
      have e3 : c h⁻¹ * (ω₁ h h⁻¹)⁻¹ = (c h)⁻¹ * (ω₂ (φ h) (φ h⁻¹))⁻¹ := by rw [e2]; exact grp1 _ _ _
      have e4 := congrArg (fun z : Circle => (z : ℂ)) e3
      simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def] at e4
      rw [← hh, e1, star_mul']
      linear_combination star (a h) * e4
    · rw [if_neg (fun h' => hh (hg.mp h')), if_neg hh]; simp

lemma star_push (φ : H →* G) {ω₁ : H → H → Circle} {ω₂ : G → G → Circle} (h1 : IsCocycle ω₁) (h2 : IsCocycle ω₂)
    {F : (H → ℂ) →ₗ[ℂ] (G → ℂ)} (hF : IsStarHom ω₁ ω₂ F) (hz : ∀ h, ∃ z : ℂ, F (delta h) = z • delta (φ h)) :
    ∃ c, Oriented φ ω₁ ω₂ c ∧ F = push φ c := by
  choose z hz using hz
  have z1 : z 1 = 1 := by
    have := hz 1
    rw [hF.one, map_one] at this
    exact (smul_delta_inj (this.symm.trans (one_smul ℂ _).symm))
  have zm : ∀ h k, (ω₁ h k : ℂ) * z (h * k) = z h * z k * ω₂ (φ h) (φ k) := fun h k => by
    have e := conv_delta ω₁ h k 1 1
    rw [one_smul, one_smul] at e
    have := hF.mul (delta h) (delta k)
    rw [e, map_smul, hz, hz, hz, conv_delta, smul_smul, map_mul] at this
    have := smul_delta_inj this
    simpa using this
  have zs : ∀ h, star (ω₁ h h⁻¹ : ℂ) * z h⁻¹ = star (z h) * star (ω₂ (φ h) (φ h)⁻¹ : ℂ) := fun h => by
    have e := adj_delta ω₁ h 1
    rw [one_smul] at e
    have := hF.adj (delta h)
    rw [e, map_smul, hz, hz, adj_delta, smul_smul, map_inv] at this
    have := smul_delta_inj this
    simpa using this
  have zn : ∀ h, z h * star (z h) = 1 := fun h => by
    have a1 := zm h h⁻¹
    rw [mul_inv_cancel, z1, map_inv] at a1
    have a2 := zs h
    have a3 := circle_mul_star (ω₁ h h⁻¹)
    have a4 := circle_mul_star (ω₂ (φ h) (φ h)⁻¹)
    linear_combination (-(z h * star (z h))) * a4 - z h * (ω₂ (φ h) (φ h)⁻¹ : ℂ) * a2 - star (ω₁ h h⁻¹ : ℂ) * a1 + a3
  have zc : ∀ h, z h ∈ Submonoid.unitSphere ℂ := fun h => by
    have := zn h
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    have h3 : ‖z h‖ ^ 2 = 1 := by exact_mod_cast this
    exact mem_sphere_zero_iff_norm.mpr ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3)
  have zd : ∀ h, ∃ c : Circle, (c : ℂ) = z h := fun h => ⟨⟨z h, zc h⟩, rfl⟩
  choose c hc using zd
  refine ⟨c, fun h k => Circle.ext ?_, ext_delta fun h => ?_⟩
  · simpa only [Circle.coe_mul, hc] using zm h k
  · rw [hz, push_delta, hc]

lemma torsor (φ : H →* G) {ω₁ : H → H → Circle} {ω₂ : G → G → Circle} {c : H → Circle} (hc : Oriented φ ω₁ ω₂ c)
    (c' : H → Circle) : Oriented φ ω₁ ω₂ c' ↔ ∃ χ : H →* Circle, ∀ h, c' h = χ h * c h := by
  constructor
  · intro hc'
    have hm : ∀ h k, c' (h * k) * (c (h * k))⁻¹ = (c' h * (c h)⁻¹) * (c' k * (c k)⁻¹) := fun h k => by
      have e1 := hc h k
      have e2 := hc' h k
      have e3 : c (h * k) = (ω₁ h k)⁻¹ * (c h * c k * ω₂ (φ h) (φ k)) := by rw [← e1]; group
      have e4 : c' (h * k) = (ω₁ h k)⁻¹ * (c' h * c' k * ω₂ (φ h) (φ k)) := by rw [← e2]; group
      rw [e3, e4]
      exact grp2 _ _ _ _ _ _
    exact ⟨MonoidHom.mk' (fun h => c' h * (c h)⁻¹) hm, fun h => by simp⟩
  · rintro ⟨χ, hχ⟩ h k
    rw [hχ, hχ, hχ, map_mul]
    have e1 := hc h k
    calc _ = χ h * χ k * (ω₁ h k * c (h * k)) := by ac_rfl
      _ = _ := by rw [e1]; ac_rfl

end

lemma comp_push (K H G : Type) [Group K] [Fintype K] [Group H] [Fintype H] [DecidableEq H] [Group G] [DecidableEq G]
    (φ : K →* H) (ψ : H →* G) (c : K → Circle) (d : H → Circle) :
    push ψ d ∘ₗ push φ c = push (ψ.comp φ) (fun k => c k * d (φ k)) := by
  refine LinearMap.ext fun a => funext fun g => ?_
  change ∑ h, (if ψ h = g then (d h : ℂ) * ∑ k, (if φ k = h then (c k : ℂ) * a k else 0) else 0) =
    ∑ k, if ψ (φ k) = g then ((c k * d (φ k) : Circle) : ℂ) * a k else 0
  calc _ = ∑ h, ∑ k, if φ k = h then (if ψ h = g then (d h : ℂ) * ((c k : ℂ) * a k) else 0) else 0 := by
        refine sum_congr rfl fun h _ => ?_
        by_cases hh : ψ h = g <;> simp [hh, mul_sum]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_ite_eq, if_pos (mem_univ _), Circle.coe_mul]
        split_ifs <;> ring

/-- The sign cocycle on `(ℤ/2)²`. -/
noncomputable def sg (x y : Multiplicative (ZMod 2 × ZMod 2)) : Circle :=
  if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd y).2 = 1 then Circle.exp Real.pi else 1

lemma exp_pi_sq : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
  apply Circle.ext; rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]; simp

lemma exp_pi_ne : Circle.exp Real.pi ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) h
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  norm_num at this

lemma two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma sg_cocycle : IsCocycle sg := by
  constructor
  · rintro ⟨g1, g2⟩ ⟨h1, h2⟩ ⟨k1, k2⟩
    change sg (Multiplicative.ofAdd (g1, g2)) (Multiplicative.ofAdd (h1, h2)) *
      sg (Multiplicative.ofAdd (g1 + h1, g2 + h2)) (Multiplicative.ofAdd (k1, k2)) =
      sg (Multiplicative.ofAdd (h1, h2)) (Multiplicative.ofAdd (k1, k2)) *
      sg (Multiplicative.ofAdd (g1, g2)) (Multiplicative.ofAdd (h1 + k1, h2 + k2))
    have t : (1 : ZMod 2) + 1 = 0 := by decide
    rcases two_cases g1 with rfl | rfl <;> rcases two_cases h1 with rfl | rfl <;> rcases two_cases h2 with rfl | rfl <;>
      rcases two_cases k2 with rfl | rfl <;> simp [sg, t, exp_pi_sq]
  · rintro ⟨g1, g2⟩
    change sg (Multiplicative.ofAdd (0, 0)) (Multiplicative.ofAdd (g1, g2)) = 1 ∧
      sg (Multiplicative.ofAdd (g1, g2)) (Multiplicative.ofAdd (0, 0)) = 1
    simp [sg]

end TwistPush

open OMA.S_mo_132353_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132353_c2.main := by
  refine ⟨?_, ?_, TwistPush.sg, TwistPush.sg_cocycle, ?_⟩
  · intro H G _ _ _ _ _ _ φ ω₁ ω₂ h1 h2
    refine ⟨fun F => ⟨fun h => TwistPush.star_push φ h1 h2 h.1 h.2, ?_⟩, fun c hc c' => TwistPush.torsor φ hc c'⟩
    rintro ⟨c, hc, rfl⟩
    exact ⟨TwistPush.push_star φ h1 h2 hc, fun h => ⟨c h, TwistPush.push_delta φ c h⟩⟩
  · intro K H G _ _ _ _ _ _ _ φ ψ ω₁ ω₂ ω₃ c d hc hd
    refine ⟨TwistPush.comp_push K H G φ ψ c d, fun h k => ?_⟩
    have e1 := hc h k
    have e2 := hd (φ h) (φ k)
    rw [← map_mul] at e2
    change ω₁ h k * (c (h * k) * d (φ (h * k))) = c h * d (φ h) * (c k * d (φ k)) * ω₃ (ψ (φ h)) (ψ (φ k))
    calc _ = (ω₁ h k * c (h * k)) * d (φ (h * k)) := by ac_rfl
      _ = c h * c k * (ω₂ (φ h) (φ k) * d (φ (h * k))) := by rw [e1]; ac_rfl
      _ = _ := by rw [e2]; ac_rfl
  · rintro ⟨c, hc⟩
    have e1 := hc (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
    have e2 := hc (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
    rw [mul_comm (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))] at e2
    have s1 : TwistPush.sg (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = Circle.exp Real.pi := by simp [TwistPush.sg]
    have s2 : TwistPush.sg (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) = 1 := by simp [TwistPush.sg]
    rw [s1] at e1
    rw [s2] at e2
    refine TwistPush.exp_pi_ne (mul_right_cancel (b := c (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) *
      Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))) ?_)
    rw [e1, e2]
    simp only [mul_one]
    exact mul_comm _ _
