import OMAStatements.S_mo_491958
import Mathlib

namespace W224M491958

theorem step {S F G H : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup G]
    [Module S G] [AddCommGroup H] [Module S H]
    (h4 : (4:S) = 0) (hF : ∀ m : F, (2:S) • m = 0 → ∃ m', m = (2:S) • m')
    (g : F →ₗ[S] G) (h : G →ₗ[S] H) (hex : Function.Exact g h)
    (hb : ∃ b : G, h b = 0 ∧ (2:S) • b = 0 ∧ ∀ b', h b' = 0 → b ≠ (2:S) • b') :
    ∃ a : F, g a = 0 ∧ (2:S) • a = 0 ∧ ∀ a', g a' = 0 → a ≠ (2:S) • a' := by
  obtain ⟨b, hb0, hb2, hbn⟩ := hb
  obtain ⟨f, rfl⟩ := (hex b).1 hb0
  refine ⟨(2:S) • f, by rw [map_smul, hb2], ?_, ?_⟩
  · rw [smul_smul, show (2:S) * 2 = 4 by norm_num, h4, zero_smul]
  · intro a' ha' heq
    have h0 : (2:S) • (f - a') = 0 := by rw [smul_sub, heq, sub_self]
    obtain ⟨f'', hf''⟩ := hF _ h0
    apply hbn (g f'') ((hex _).2 ⟨f'', rfl⟩)
    calc g f = g (f - a') := by rw [map_sub, ha', sub_zero]
      _ = _ := by rw [hf'', map_smul]

theorem flatQ {S F : Type*} [CommRing S] [AddCommGroup F] [Module S F] [Module.Flat S F]
    (hS : ∀ s : S, (2:S) * s = 0 → ∃ t, s = 2 * t) (h4 : (4:S) = 0) :
    ∀ m : F, (2:S) • m = 0 → ∃ m', m = (2:S) • m' := by
  intro m hm
  have hex : Function.Exact ((2:S) • LinearMap.id : S →ₗ[S] S) ((2:S) • LinearMap.id : S →ₗ[S] S) := by
    intro y
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Set.mem_range]
    constructor
    · intro hy
      obtain ⟨t, rfl⟩ := hS y hy
      exact ⟨t, rfl⟩
    · rintro ⟨x, rfl⟩
      rw [← mul_assoc, show (2:S) * 2 = 4 by norm_num, h4, zero_mul]
  have h2 := Module.Flat.lTensor_exact F hex
  have hz : (LinearMap.lTensor F ((2:S) • LinearMap.id : S →ₗ[S] S)) (m ⊗ₜ[S] (1:S)) = 0 := by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul', hm, TensorProduct.zero_tmul]
  obtain ⟨t, ht⟩ := (h2 _).1 hz
  refine ⟨TensorProduct.rid S F t, ?_⟩
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply] at ht
  have := congrArg (TensorProduct.rid S F) ht
  rw [map_smul, TensorProduct.rid_tmul, one_smul] at this
  exact this.symm

instance w224fact : Fact (1 < 4) := ⟨by norm_num⟩

instance w224loc0 : IsLocalRing (ZMod 4) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (by decide)

instance w224noeth.{u} : IsNoetherianRing (ULift.{u} (ZMod 4)) :=
  isNoetherianRing_of_ringEquiv (ZMod 4) ULift.ringEquiv.symm

instance w224loc.{u} : IsLocalRing (ULift.{u} (ZMod 4)) :=
  IsLocalRing.of_surjective' (ULift.ringEquiv.symm : ZMod 4 ≃+* _).toRingHom
    (RingEquiv.surjective _)

theorem key.{u, w} (S : Type w) [CommRing S] [Algebra (ULift.{u} (ZMod 4)) S]
    (hinj : Function.Injective (algebraMap (ULift.{u} (ZMod 4)) S))
    (hne : (IsLocalRing.maximalIdeal (ULift.{u} (ZMod 4))).map
      (algebraMap (ULift.{u} (ZMod 4)) S) ≠ ⊤)
    (φ : (S ⧸ (IsLocalRing.maximalIdeal (ULift.{u} (ZMod 4))).map
      (algebraMap (ULift.{u} (ZMod 4)) S)) ≃+* IsLocalRing.ResidueField (ULift.{u} (ZMod 4)))
    (hff : OMA.S_mo_491958.HasFiniteFlatDimension S (S ⧸ (IsLocalRing.maximalIdeal
      (ULift.{u} (ZMod 4))).map (algebraMap (ULift.{u} (ZMod 4)) S))) : False := by
  set mS := (IsLocalRing.maximalIdeal (ULift.{u} (ZMod 4))).map
    (algebraMap (ULift.{u} (ZMod 4)) S) with hmS
  have hd : ∀ y : ULift.{u} (ZMod 4), ¬ IsUnit y → ∃ z, y = 2 * z := by
    intro y hy
    have key : ∀ y : ZMod 4, ¬ IsUnit y → ∃ z, y = 2 * z := by decide
    obtain ⟨z, hz⟩ := key y.down (fun h => hy (IsUnit.map (ULift.ringEquiv (R := ZMod 4)).symm h))
    exact ⟨ULift.up z, ULift.ext _ _ (by simpa using hz)⟩
  have h2R : (2 : ULift.{u} (ZMod 4)) ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h' := IsUnit.map (ULift.ringEquiv (R := ZMod 4)) h
    have hn : ¬ IsUnit (2 : ZMod 4) := by decide
    exact hn h'
  have hA2 : algebraMap (ULift.{u} (ZMod 4)) S 2 = 2 := by
    rw [show (2:ULift.{u} (ZMod 4)) = 1 + 1 from ULift.ext _ _ (by decide), map_add, map_one]
    norm_num
  have hA4 : algebraMap (ULift.{u} (ZMod 4)) S 4 = 4 := by
    rw [show (4:ULift.{u} (ZMod 4)) = 2 * 2 from ULift.ext _ _ (by decide), map_mul, hA2]
    norm_num
  have h2 : (2:S) ∈ mS := by
    have := Ideal.mem_map_of_mem (algebraMap (ULift.{u} (ZMod 4)) S) h2R
    rwa [hA2] at this
  have h4R : (4 : ULift.{u} (ZMod 4)) = 0 := ULift.ext _ _ (by decide)
  have h4 : (4:S) = 0 := by
    have := congrArg (algebraMap (ULift.{u} (ZMod 4)) S) h4R
    rwa [hA4, map_zero] at this
  have h2ne : (2:S) ≠ 0 := by
    intro h
    have h' : algebraMap (ULift.{u} (ZMod 4)) S 2 = algebraMap (ULift.{u} (ZMod 4)) S 0 := by
      rw [hA2, map_zero, h]
    have h'' := congrArg ULift.down (hinj h')
    revert h''
    decide
  have hle : ∀ s ∈ mS, ∃ t, s = t * 2 := by
    have hsub : mS ≤ Ideal.span {(2:S)} := by
      rw [hmS, Ideal.map_le_iff_le_comap]
      intro y hy
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
      obtain ⟨z, rfl⟩ := hd y hy
      rw [Ideal.mem_comap, map_mul, Ideal.mem_span_singleton']
      exact ⟨algebraMap _ S z, by rw [hA2, mul_comm]⟩
    intro s hs
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hsub hs)
    exact ⟨a, ha.symm⟩
  have hS : ∀ s : S, (2:S) * s = 0 → ∃ t, s = 2 * t := by
    intro s hsu
    by_cases hs : s ∈ mS
    · obtain ⟨t, ht⟩ := hle s hs
      exact ⟨t, by rw [ht, mul_comm]⟩
    exfalso
    have hq : Ideal.Quotient.mk mS s ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hφ : φ (Ideal.Quotient.mk mS s) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff φ φ.injective]
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (φ.symm (φ (Ideal.Quotient.mk mS s))⁻¹)
    have hone : Ideal.Quotient.mk mS (s * u - 1) = 0 := by
      apply φ.injective
      rw [map_sub, map_mul, hu, map_one, map_sub, map_mul, RingEquiv.apply_symm_apply,
        mul_inv_cancel₀ hφ, map_one, sub_self, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem] at hone
    obtain ⟨w, hw⟩ := hle _ hone
    apply h2ne
    linear_combination (-2) * hw + u * hsu - w * h4
  have htors : ∀ b : S ⧸ mS, (2:S) • b = 0 := by
    intro b
    induction b using Submodule.Quotient.induction_on with
    | H a =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact mS.mul_mem_right a h2
  obtain ⟨C, ε, n, hsurj, hex0, hex, hflat, hzero⟩ := hff
  have hQ : ∀ i, ∀ m : C.X i, (2:S) • m = 0 → ∃ m', m = (2:S) • m' := by
    intro i
    haveI := hflat i
    exact flatQ hS h4
  have base : ∃ b : S ⧸ mS, (0 : (S ⧸ mS) →ₗ[S] (S ⧸ mS)) b = 0 ∧ (2:S) • b = 0 ∧
      ∀ b', (0 : (S ⧸ mS) →ₗ[S] (S ⧸ mS)) b' = 0 → b ≠ (2:S) • b' := by
    refine ⟨Submodule.Quotient.mk 1, rfl, htors _, fun b' _ h => ?_⟩
    rw [htors, Submodule.Quotient.mk_eq_zero] at h
    exact hne ((Ideal.eq_top_iff_one _).2 h)
  have l0 := step h4 (hQ 0) ε 0 (fun y => ⟨fun _ => hsurj y, fun _ => rfl⟩) base
  have l1 : ∀ i, ∃ a : C.X (i+1), (C.d (i+1) i).hom a = 0 ∧ (2:S) • a = 0 ∧
      ∀ a', (C.d (i+1) i).hom a' = 0 → a ≠ (2:S) • a' := by
    intro i
    induction i with
    | zero => exact step h4 (hQ 1) _ _ hex0 l0
    | succ i ih => exact step h4 (hQ (i+2)) _ _ (hex i) ih
  obtain ⟨a, -, -, ha⟩ := l1 n
  have : Subsingleton (C.X (n+1)) :=
    ModuleCat.isZero_iff_subsingleton.1 (hzero (n+1) (by omega))
  exact ha 0 (map_zero _) (Subsingleton.elim _ _)

end W224M491958

open W224M491958 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491958.main) := by
  intro hmain
  obtain ⟨S, _, _, hinj, hne, -, ⟨φ⟩, hff⟩ := hmain (ULift (ZMod 4))
  exact key S hinj hne φ hff
