import OMAStatements.S_mo_72311
import Mathlib

namespace OMA_H_S
open OMA.S_mo_72311 Module

theorem scalar {V : Type*} [AddCommGroup V] [Module ℂ V] (S : V →ₗ[ℂ] V)
    (h : ∀ (M : End ℂ V) v, S (M v) = M (S v)) : ∃ z : ℂ, ∀ v, S v = z • v := by
  by_cases hV : ∀ v : V, v = 0
  · exact ⟨0, fun v => by rw [hV v]; simp⟩
  · push Not at hV
    obtain ⟨v0, hv0⟩ := hV
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv0
    refine ⟨f (S v0), fun v => ?_⟩
    have := h (f.smulRight v) v0
    simpa [hf] using this

theorem impl {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : End ℂ V ≃ₐ[ℂ] End ℂ W) : ∃ T : V ≃ₗ[ℂ] W, ∀ M v, T (M v) = φ M (T v) := by
  by_cases hV : ∀ v : V, v = 0
  · have h10 : (1 : End ℂ V) = 0 := LinearMap.ext fun v => by rw [hV v]; simp
    have hW : ∀ w : W, w = 0 := fun w => by
      have := congrArg φ h10
      rw [map_one, map_zero] at this
      simpa using LinearMap.congr_fun this w
    have : Subsingleton V := ⟨fun a b => by rw [hV a, hV b]⟩
    have : Subsingleton W := ⟨fun a b => by rw [hW a, hW b]⟩
    exact ⟨LinearEquiv.ofSubsingleton V W, fun M v => Subsingleton.elim _ _⟩
  · push Not at hV
    obtain ⟨v0, hv0⟩ := hV
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv0
    let e : End ℂ V := f.smulRight v0
    have he : e * e = e := LinearMap.ext fun v => by simp [e, hf]
    have he0 : e ≠ 0 := fun h => hv0 (by simpa [e, hf] using LinearMap.congr_fun h v0)
    have hφ : φ e ≠ 0 := fun h => he0 (φ.injective (by rw [h, map_zero]))
    obtain ⟨u, hu⟩ : ∃ u, φ e u ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    let w0 := φ e u
    have hw : φ e w0 = w0 := by
      have := LinearMap.congr_fun (congrArg φ he) u
      rwa [map_mul] at this
    let T : V →ₗ[ℂ] W :=
      { toFun := fun v => φ (f.smulRight v) w0
        map_add' := fun a b => by
          have : f.smulRight (a + b) = f.smulRight a + f.smulRight b :=
            LinearMap.ext fun x => by simp [smul_add]
          rw [this, map_add]; rfl
        map_smul' := fun r a => by
          have : f.smulRight (r • a) = r • f.smulRight a :=
            LinearMap.ext fun x => by simp [smul_comm r]
          rw [this, map_smul]; rfl }
    have hT : ∀ M v, T (M v) = φ M (T v) := fun M v => by
      have : f.smulRight (M v) = M * f.smulRight v := LinearMap.ext fun x => by simp
      change φ (f.smulRight (M v)) w0 = φ M (φ (f.smulRight v) w0)
      rw [this, map_mul]; rfl
    have hT0 : T v0 = w0 := hw
    have inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra h
      obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ h
      have := hT (g.smulRight v0) v
      rw [hv, map_zero] at this
      simp [hg, hT0] at this
      exact hu this
    have surj : Function.Surjective T := fun w => by
      obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ (show w0 ≠ 0 from hu)
      refine ⟨φ.symm (g.smulRight w) v0, ?_⟩
      rw [hT, hT0, φ.apply_symm_apply]
      simp [hg]
    exact ⟨LinearEquiv.ofBijective T ⟨inj, surj⟩, hT⟩

theorem core {Γ ι V W : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (act : Γ → ι → ι) (χ : Γ → ι → ℂ) (X : ι → End ℂ V) (Y : ι → End ℂ W)
    (ρ : Γ → V ≃ₗ[ℂ] V) (σ : Γ → W ≃ₗ[ℂ] W) (T : V ≃ₗ[ℂ] W)
    (hT : ∀ i v, T (X i v) = Y i (T v))
    (hX : ∀ S : V →ₗ[ℂ] V, (∀ i v, S (X i v) = X i (S v)) → ∃ z : ℂ, ∀ v, S v = z • v)
    (h1 : Covariant act χ X ρ) (h2 : Covariant act χ Y σ) : NaturallyIso X Y ρ σ := by
  have eq : ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ ∀ v, T (ρ γ v) = s • σ γ (T v) := by
    intro γ
    by_cases hV : ∀ v : V, v = 0
    · exact ⟨1, one_ne_zero, fun v => by rw [hV v]; simp⟩
    let R : V →ₗ[ℂ] V := ((ρ γ).trans (T.trans ((σ γ).symm.trans T.symm))).toLinearMap
    have hR : ∀ v, σ γ (T (R v)) = T (ρ γ v) := fun v => by simp [R]
    obtain ⟨z, hz⟩ := hX R (fun i v => by
      apply T.injective
      apply (σ γ).injective
      rw [hR, h1, map_smul, hT, hT, h2, hR])
    refine ⟨z, ?_, fun v => by rw [← hR, hz, map_smul, map_smul]⟩
    intro h0
    apply hV
    intro v
    have := hR v
    rw [hz, h0, zero_smul, map_zero, map_zero] at this
    exact (ρ γ).injective (T.injective (by simpa using this.symm))
  refine ⟨T, hT, ?_, eq, ?_⟩
  · intro T' hT'
    obtain ⟨z, hz⟩ := hX (T.symm.toLinearMap.comp T') (fun i v => by
      apply T.injective
      simp [hT, hT'])
    refine ⟨z, fun v => ?_⟩
    have := congrArg T (hz v)
    simpa using this
  · intro hρ hσ hP γ v
    by_cases hV : ∀ v : V, v = 0
    · rw [hV v]; simp
    push Not at hV
    obtain ⟨v0, hv0⟩ := hV
    choose s hs0 hs using eq
    have ne : ∀ γ, σ γ (T v0) ≠ 0 := fun γ h => hv0 (T.injective ((σ γ).injective (by simpa using h)))
    have mul : ∀ a b, s (a * b) = s a * s b := fun a b => by
      apply smul_left_injective ℂ (ne (a * b))
      change s (a * b) • σ (a * b) (T v0) = (s a * s b) • σ (a * b) (T v0)
      rw [← hs, hρ, hs, hs, map_smul, smul_smul, hσ, mul_comm]
    let F : Γ →* ℂˣ := MonoidHom.mk' (fun g => Units.mk0 (s g) (hs0 g))
      (fun a b => Units.ext (mul a b))
    have : commutator Γ ≤ F.ker := Abelianization.commutator_subset_ker F
    rw [hP.commutator_eq_top] at this
    have : F γ = 1 := this (Subgroup.mem_top γ)
    have : s γ = 1 := congrArg Units.val this
    rw [hs, this, one_smul]

theorem span {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Finite E]
    (c : E → E → ℂ) (hc : ∀ a b, c a b ≠ 0) (hn : ∀ a, a ≠ 0 → ∃ b, c a b ≠ c b a)
    (U : E → End ℂ V) (h : IsHeisenberg c U) (hd : finrank ℂ V ^ 2 = Nat.card E) :
    ∃ B : Basis E ℂ (End ℂ V), ⇑B = U := by
  classical
  have := Fintype.ofFinite E
  have hpos : 0 < finrank ℂ V := by
    have : 0 < Nat.card E := Nat.card_pos
    rcases Nat.eq_zero_or_pos (finrank ℂ V) with h0 | h0
    · rw [h0, Nat.card_eq_fintype_card] at hd; have := Fintype.card_pos (α := E); simp at hd; omega
    · exact h0
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos hpos
  have tr : ∀ a, a ≠ 0 → LinearMap.trace ℂ V (U a) = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := hn a ha
    have k1 : U b * U (-b) = c b (-b) • 1 := by rw [h.mul, add_neg_cancel, h.zero]
    have k2 : U (-b) * U b = c b (-b) • 1 := by
      have : ((c b (-b))⁻¹ • U (-b)) * U b = 1 := by
        apply mul_eq_one_comm.mp
        rw [mul_smul_comm, k1, smul_smul, inv_mul_cancel₀ (hc _ _), one_smul]
      rw [smul_mul_assoc] at this
      rw [← this, smul_smul, mul_inv_cancel₀ (hc _ _), one_smul]
    have comm : U b * U a = (c b a / c a b) • (U a * U b) := by
      rw [h.mul, h.mul, smul_smul, div_mul_cancel₀ _ (hc _ _), add_comm]
    have t := LinearMap.trace_mul_comm ℂ (U b) (U a * U (-b))
    rw [← mul_assoc, comm, smul_mul_assoc, mul_assoc, mul_assoc, k1, k2] at t
    simp only [mul_smul_comm, mul_one, map_smul, smul_eq_mul] at t
    have : (c b a / c a b - 1) * (c b (-b) * LinearMap.trace ℂ V (U a)) = 0 := by
      linear_combination t
    rcases mul_eq_zero.mp this with h' | h'
    · rw [sub_eq_zero, div_eq_one_iff_eq (hc _ _)] at h'
      exact absurd h'.symm hb
    · exact (mul_eq_zero.mp h').resolve_left (hc _ _)
  have li : LinearIndependent ℂ U := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := congrArg (fun M => LinearMap.trace ℂ V (M * U (-b))) hg
    simp only [Finset.sum_mul, smul_mul_assoc, h.mul, map_sum, map_smul, zero_mul, map_zero,
      smul_eq_mul] at this
    rw [Finset.sum_eq_single b] at this
    · rw [add_neg_cancel, h.zero, LinearMap.trace_one] at this
      simpa [hc, hpos.ne'] using this
    · intro a _ hab
      rw [tr (a + -b) (by rwa [← sub_eq_add_neg, sub_ne_zero])]
      simp
    · simp
  have card : Fintype.card E = finrank ℂ (End ℂ V) := by
    rw [Module.finrank_linearMap, ← pow_two, hd, Nat.card_eq_fintype_card]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li card,
    coe_basisOfLinearIndependentOfCardEqFinrank li card⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_72311.main := by
  refine ⟨?_, ?_⟩
  · intro Γ V W A _ _ _ _ _ _ _ p q hp hq hk act χ ρ σ h1 h2
    have hk' : RingHom.ker p = RingHom.ker q := by
      ext a; simp [RingHom.mem_ker, hk]
    let φ : Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ W :=
      (Ideal.quotientKerAlgEquivOfSurjective hp).symm.trans
        ((Ideal.quotientEquivAlgOfEq ℂ hk').trans (Ideal.quotientKerAlgEquivOfSurjective hq))
    have hφ : ∀ a, φ (p a) = q a := fun a => by
      have : (Ideal.quotientKerAlgEquivOfSurjective hp).symm (p a) = Ideal.Quotient.mk _ a := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      simp only [φ, AlgEquiv.trans_apply, this]
      rfl
    obtain ⟨T, hT⟩ := OMA_H_S.impl φ
    refine OMA_H_S.core act χ p q ρ σ T (fun a v => by rw [hT, hφ]) (fun S hS => ?_) h1 h2
    exact OMA_H_S.scalar S (fun M v => by
      obtain ⟨a, rfl⟩ := hp M
      exact hS a v)
  · intro Γ V W E _ _ _ _ _ _ _ c hc hn X Y hX hY dV dW act χ ρ σ h1 h2
    obtain ⟨B, hB⟩ := OMA_H_S.span c hc hn X hX dV
    obtain ⟨C, hC⟩ := OMA_H_S.span c hc hn Y hY dW
    let L : Module.End ℂ V ≃ₗ[ℂ] Module.End ℂ W := B.equiv C (Equiv.refl E)
    have hL : ∀ a, L (X a) = Y a := fun a => by
      rw [← hB, ← hC]; simp [L]
    have one : L 1 = 1 := by rw [← hX.zero, hL, hY.zero]
    have mul : ∀ M N, L (M * N) = L M * L N := by
      have : (LinearMap.mul ℂ (Module.End ℂ V)).compr₂ L.toLinearMap =
          (LinearMap.mul ℂ (Module.End ℂ W)).compl₁₂ L.toLinearMap L.toLinearMap := by
        refine B.ext fun a => B.ext fun b => ?_
        simp [hB, hX.mul, hY.mul, hL]
      intro M N
      exact LinearMap.congr_fun (LinearMap.congr_fun this M) N
    obtain ⟨T, hT⟩ := OMA_H_S.impl (AlgEquiv.ofLinearEquiv L one mul)
    refine OMA_H_S.core act χ X Y ρ σ T (fun a v => by rw [hT]; simp [hL]) (fun S hS => ?_) h1 h2
    refine OMA_H_S.scalar S (fun M v => ?_)
    have : S.comp M = M.comp S := by
      have hM : M ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
      induction hM using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hB]; exact LinearMap.ext (hS a)
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
      | smul r x _ hx => rw [LinearMap.comp_smul, LinearMap.smul_comp, hx]
    exact LinearMap.congr_fun this v
