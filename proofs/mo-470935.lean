import OMAStatements.S_mo_470935
import Mathlib

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935 in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  obtain ⟨g, rfl⟩ := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).surjective F
  have henc : ∀ f : V →ₗ[k] W, encodedFunctor f = SingleObj.mapHom _ _ g ↔
      (TrivSqZeroExt.map f).toMonoidHom = g := by
    intro f
    rw [encodedFunctor]
    exact (SingleObj.mapHom _ _).injective.eq_iff
  unfold preservesStructure
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hadd, halg, hfst⟩
    have hinl : ∀ r : k, g (inl r) = inl r := by
      intro r
      have := halg r
      rwa [algebraMap_eq_inl, algebraMap_eq_inl] at this
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := fun v w => by
          show (g (inr (v + w))).snd = (g (inr v)).snd + (g (inr w)).snd
          rw [inr_add, hadd, snd_add]
        map_smul' := fun r v => by
          rw [← inl_mul_inr, map_mul, hinl, snd_mul, fst_inl, snd_inl, smul_zero, add_zero]
          rfl }
    have hf : (TrivSqZeroExt.map f).toMonoidHom = g := by
      refine MonoidHom.ext fun x => ?_
      show TrivSqZeroExt.map f x = g x
      ext
      · rw [fst_map]
        exact (hfst x).symm
      · rw [snd_map]
        conv_rhs => rw [← inl_fst_add_inr_snd_eq x, hadd, hinl]
        rw [snd_add, snd_inl, zero_add]
        rfl
    refine ⟨f, (henc f).mpr hf, fun f' hf' => ?_⟩
    have h2 := (henc f').mp hf'
    rw [← hf] at h2
    ext v
    have := congrArg snd (DFunLike.congr_fun h2 (inr v))
    change (TrivSqZeroExt.map f' (inr v)).snd = (TrivSqZeroExt.map f (inr v)).snd at this
    rwa [snd_map, snd_map, snd_inr] at this
  · rintro ⟨f, hf, -⟩
    have h := (henc f).mp hf
    subst h
    refine ⟨fun x y => map_add (TrivSqZeroExt.map f) x y, fun r => (TrivSqZeroExt.map f).commutes r,
      fun x => fst_map f x⟩
