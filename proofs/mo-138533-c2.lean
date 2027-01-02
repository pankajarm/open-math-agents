import OMAStatements.S_mo_138533_c2
import Mathlib

namespace P138533
open OMA.S_mo_138533_c2 Module.End

variable {W V V' : Type} [Group W] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

def Lm (a : Module.End ℂ V) : Module.End ℂ (V' →ₗ[ℂ] V) where
  toFun T := a ∘ₗ T
  map_add' x y := by rw [LinearMap.comp_add]
  map_smul' c x := by rw [LinearMap.comp_smul]; rfl

def Rm (b : Module.End ℂ V') : Module.End ℂ (V' →ₗ[ℂ] V) where
  toFun T := T ∘ₗ b
  map_add' x y := by rw [LinearMap.add_comp]
  map_smul' c x := by rw [LinearMap.smul_comp]; rfl

lemma Lm_ss [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {a : Module.End ℂ V} (ha : a.IsSemisimple) :
    (Lm a : Module.End ℂ (V' →ₗ[ℂ] V)).IsSemisimple := by
  let φ : Module.End ℂ V →ₐ[ℂ] Module.End ℂ (V' →ₗ[ℂ] V) :=
    AlgHom.ofLinearMap { toFun := Lm, map_add' := fun x y => by ext; rfl, map_smul' := fun x y => by ext; rfl }
      (by ext; rfl) (fun x y => by ext; rfl)
  refine isSemisimple_of_squarefree_aeval_eq_zero ha.minpoly_squarefree ?_
  have := Polynomial.aeval_algHom_apply φ a (minpoly ℂ a)
  rw [minpoly.aeval, map_zero] at this
  exact this

lemma Rm_ss [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {b : Module.End ℂ V'} (hb : b.IsSemisimple) :
    (Rm b : Module.End ℂ (V' →ₗ[ℂ] V)).IsSemisimple := by
  refine isSemisimple_of_squarefree_aeval_eq_zero hb.minpoly_squarefree ?_
  have key : ∀ p : Polynomial ℂ, Polynomial.aeval (Rm b : Module.End ℂ (V' →ₗ[ℂ] V)) p = Rm (Polynomial.aeval b p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]; ext; simp [Rm]
    | monomial n c =>
      have hpow : ∀ n : ℕ, (Rm b : Module.End ℂ (V' →ₗ[ℂ] V)) ^ n = Rm (b ^ n) := by
        intro n
        induction n with
        | zero => ext; rfl
        | succ n ih => rw [pow_succ, ih, pow_succ']; ext; rfl
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow]
      ext T v
      simp [Rm, Module.algebraMap_end_apply]
  rw [key, minpoly.aeval]; ext; simp [Rm]

lemma act_ss [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] (ρ : Representation ℂ W V) (ρ' : Representation ℂ W V')
    (w : W) (h : Module.End.IsSemisimple (ρ w)) (h' : Module.End.IsSemisimple (ρ' w)) : (act ρ ρ' w).IsSemisimple := by
  have hinv : Module.End.IsSemisimple (ρ' w⁻¹) := by
    rw [isSemisimple_iff] at h' ⊢
    intro p hp
    have hmem : p ∈ invtSubmodule (ρ' w) := by
      rw [mem_invtSubmodule] at hp ⊢
      have h1 : p.map (ρ' w⁻¹) ≤ p := Submodule.map_le_iff_le_comap.2 hp
      have hinj : Function.Injective (ρ' w⁻¹) := by
        intro a b hab
        have := congrArg (ρ' w) hab
        simpa [← Module.End.mul_apply, ← map_mul] using this
      have h2 : p.map (ρ' w⁻¹) = p := Submodule.eq_of_le_of_finrank_eq h1 ((Submodule.equivMapOfInjective _ hinj p).finrank_eq.symm)
      intro v hv
      rw [← h2] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      simpa [← Module.End.mul_apply, ← map_mul] using hu
    obtain ⟨q, hq, hpq⟩ := h' p hmem
    refine ⟨q, ?_, hpq⟩
    rw [mem_invtSubmodule] at hq ⊢
    have h1 : q.map (ρ' w) ≤ q := Submodule.map_le_iff_le_comap.2 hq
    have hinj : Function.Injective (ρ' w) := by
      intro a b hab
      have := congrArg (ρ' w⁻¹) hab
      simpa [← Module.End.mul_apply, ← map_mul] using this
    have h2 : q.map (ρ' w) = q := Submodule.eq_of_le_of_finrank_eq h1 ((Submodule.equivMapOfInjective _ hinj q).finrank_eq.symm)
    intro v hv
    rw [← h2] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simpa [← Module.End.mul_apply, ← map_mul] using hu
  have h1 : act ρ ρ' w = Lm (ρ w) * Rm (ρ' w⁻¹) := by ext; rfl
  rw [h1]
  exact (Lm_ss h).mul_of_commute (by ext; rfl) (Rm_ss hinv)

lemma part1 {I : Subgroup W} [I.Normal] {Fr : W} (hW : ∀ w : W, ∃ m : ℤ, ∃ i ∈ I, w = Fr ^ m * i)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] (ρ : Representation ℂ W V) (ρ' : Representation ℂ W V')
    (h : Module.End.IsSemisimple (ρ Fr)) (h' : Module.End.IsSemisimple (ρ' Fr)) :
    poleOrder ρ ρ' I Fr = Module.finrank ℂ (homOn ρ ρ' Set.univ) := by
  have hss : (frob ρ ρ' I Fr).IsSemisimple := (act_ss ρ ρ' Fr h h').restrict _
  rw [poleOrder, ← LinearMap.finrank_maxGenEigenspace_eq, hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  have hmap : ((frob ρ ρ' I Fr).eigenspace 1).map (homOn ρ ρ' I).subtype = homOn ρ ρ' Set.univ := by
    ext T
    constructor
    · rintro ⟨⟨T, hT⟩, hE, rfl⟩
      have hE' : ρ Fr ∘ₗ T ∘ₗ ρ' Fr⁻¹ = T := by
        have := congrArg Subtype.val (mem_eigenspace_iff.1 hE)
        simpa [frob, act] using this
      have hFr : ρ Fr ∘ₗ T = T ∘ₗ ρ' Fr := by
        conv_rhs => rw [← hE']
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
        have : ρ' Fr⁻¹ ∘ₗ ρ' Fr = LinearMap.id := by
          change ρ' Fr⁻¹ * ρ' Fr = 1
          rw [← map_mul]; simp
        rw [this]; rfl
      let S : Subgroup W :=
        { carrier := {w | ρ w ∘ₗ T = T ∘ₗ ρ' w}
          one_mem' := by ext; simp
          mul_mem' := fun {a b} ha hb => by
            change ρ a ∘ₗ T = T ∘ₗ ρ' a at ha
            change ρ b ∘ₗ T = T ∘ₗ ρ' b at hb
            change ρ (a * b) ∘ₗ T = T ∘ₗ ρ' (a * b)
            rw [map_mul, map_mul]
            change ρ a ∘ₗ (ρ b ∘ₗ T) = (T ∘ₗ ρ' a) ∘ₗ ρ' b
            rw [hb, ← ha]; rfl
          inv_mem' := fun {a} ha => by
            change ρ a ∘ₗ T = T ∘ₗ ρ' a at ha
            change ρ a⁻¹ ∘ₗ T = T ∘ₗ ρ' a⁻¹
            ext v
            have h1 := LinearMap.congr_fun ha (ρ' a⁻¹ v)
            have h2 : ρ' a (ρ' a⁻¹ v) = v := by rw [← Module.End.mul_apply, ← map_mul]; simp
            simp only [LinearMap.comp_apply, h2] at h1
            simp only [LinearMap.comp_apply]
            rw [← h1, ← Module.End.mul_apply, ← map_mul]; simp }
      intro w _
      obtain ⟨m, i, hi, rfl⟩ := hW w
      have h1 : Fr ∈ S := hFr
      have h2 : i ∈ S := hT i hi
      exact S.mul_mem (S.zpow_mem h1 m) h2
    · intro hT
      refine ⟨⟨T, fun w _ => hT w (Set.mem_univ w)⟩, ?_, rfl⟩
      refine mem_eigenspace_iff.2 (Subtype.ext ?_)
      have h1 : ρ Fr ∘ₗ T ∘ₗ ρ' Fr⁻¹ = T := by
        rw [← LinearMap.comp_assoc, hT Fr (Set.mem_univ _)]
        change T ∘ₗ (ρ' Fr * ρ' Fr⁻¹) = T
        rw [← map_mul]; simp; rfl
      simpa [frob, act] using h1
  rw [← hmap, Submodule.finrank_map_subtype_eq]

lemma part2 [FiniteDimensional ℂ V] (ρ : Representation ℂ W V)
    (hs : ∀ U, Stable ρ U → ∃ U', Stable ρ U' ∧ IsCompl U U') :
    Module.finrank ℂ (homOn ρ ρ Set.univ) = 1 ↔ Nontrivial V ∧ ∀ U, Stable ρ U → U = ⊥ ∨ U = ⊤ := by
  have hid : (LinearMap.id : V →ₗ[ℂ] V) ∈ homOn ρ ρ Set.univ := fun w _ => rfl
  constructor
  · intro h1
    have hV : Nontrivial V := by
      by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      have : Module.finrank ℂ (homOn ρ ρ Set.univ) = 0 := Module.finrank_zero_of_subsingleton
      omega
    refine ⟨hV, fun U hU => ?_⟩
    have hne : (⟨LinearMap.id, hid⟩ : homOn ρ ρ Set.univ) ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (LinearMap.congr_fun (congrArg Subtype.val h) v)
    obtain ⟨U', hU', hc⟩ := hs U hU
    let P : V →ₗ[ℂ] V := U.subtype ∘ₗ Submodule.projectionOnto U U' hc
    have hPU : ∀ u ∈ U, P u = u := fun u hu => by
      simp only [P, LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨u, hu⟩)
    have hPU' : ∀ u ∈ U', P u = 0 := fun u hu => by
      simp only [P, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [(Submodule.projectionOnto_apply_eq_zero_iff hc).2 hu]; rfl
    have hP : P ∈ homOn ρ ρ Set.univ := by
      intro w _
      ext v
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ U ⊔ U')
      simp only [LinearMap.comp_apply, map_add, hPU a ha, hPU' b hb, hPU _ (hU w a ha), hPU' _ (hU' w b hb), map_zero]
    obtain ⟨c, hcP⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨P, hP⟩
    have hcv : ∀ v, c • v = P v := fun v => LinearMap.congr_fun (congrArg Subtype.val hcP) v
    by_cases h0 : c = 0
    · left
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [← hPU u hu, ← hcv, h0, zero_smul]
    · right
      have : U' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        have := hcv u
        rw [hPU' u hu] at this
        exact (smul_eq_zero.1 this).resolve_left h0
      have h2 := hc.sup_eq_top
      rwa [this, sup_bot_eq] at h2
  · rintro ⟨hV, hirr⟩
    have hne : (⟨LinearMap.id, hid⟩ : homOn ρ ρ Set.univ) ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (LinearMap.congr_fun (congrArg Subtype.val h) v)
    refine (finrank_eq_one_iff_of_nonzero' _ hne).2 ?_
    rintro ⟨T, hT⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    have hst : Stable ρ (Module.End.eigenspace T μ) := by
      intro w v hv
      rw [mem_eigenspace_iff] at hv ⊢
      have := LinearMap.congr_fun (hT w (Set.mem_univ w)) v
      simp only [LinearMap.comp_apply] at this
      rw [← this, hv, map_smul]
    have htop := (hirr _ hst).resolve_left hμ
    refine ⟨μ, Subtype.ext (LinearMap.ext fun v => ?_)⟩
    have : v ∈ Module.End.eigenspace T μ := htop ▸ Submodule.mem_top
    exact (mem_eigenspace_iff.1 this).symm

end P138533

open P138533 in
theorem OMA.solution : type_of% @OMA.S_mo_138533_c2.main := by
  intro W _ I _ Fr hW
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h h'
    exact part1 hW ρ ρ' h h'
  · intro V _ _ _ ρ h hs
    rw [part1 hW ρ ρ h h]
    exact part2 ρ hs
