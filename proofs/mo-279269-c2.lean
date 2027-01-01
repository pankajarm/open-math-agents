import OMAStatements.S_mo_279269_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

open OMA.S_mo_279269_c2

private lemma relation {K : Type} [Field K] (p : K × K) :
    morph p ↔ p.1 = 0 ∨ p.2 = 0 := by
  constructor
  · intro h
    let m : K × K →ₗ[K] K × K →ₗ[K] K × K :=
      { toFun := fun x =>
          { toFun := sample x
            map_add' := by intro y z; apply Prod.ext <;> simp [sample,mul_add]
            map_smul' := by intro c y; apply Prod.ext <;> simp [sample] <;> ring }
        map_add' := by
          intro x y
          apply LinearMap.ext
          intro z
          apply Prod.ext <;> simp [sample,add_mul]
        map_smul' := by
          intro c x
          apply LinearMap.ext
          intro z
          apply Prod.ext <;> simp [sample,mul_assoc] }
    have a : assoc (sample (K := K)) := by
      intro x y z
      simp [sample,mul_assoc]
    have b : assoc (mix p sample) := h (K × K) m a
    have e := congrArg Prod.snd (b (1,0) (1,0) (0,1))
    simp [mix,sample] at e
    exact e
  · intro h V _ _ m a x y z
    rcases h with h | h
    · simp [mix,h,LinearMap.smul_apply]
      exact congrArg (fun w => p.2 • p.2 • w) (a z y x).symm
    · simp [mix,h,LinearMap.smul_apply]
      exact congrArg (fun w => p.1 • p.1 • w) (a x y z)

theorem OMA.solution : type_of% @OMA.S_mo_279269_c2.main := by
  intro K _ p
  refine ⟨relation p,?_,?_,?_⟩
  · constructor
    · rintro ⟨h,q,_,e,_⟩
      have top := congrArg Prod.fst e
      rcases (relation p).mp h with a | a
      · refine ⟨p.2,?_,Or.inr (Prod.ext a rfl)⟩
        intro b
        simp [sub,a,b] at top
      · refine ⟨p.1,?_,Or.inl (Prod.ext rfl a)⟩
        intro b
        simp [sub,a,b] at top
    · rintro ⟨a,h,rfl|rfl⟩
      · refine ⟨(relation _).mpr (Or.inr rfl),(a⁻¹,0),
          (relation _).mpr (Or.inr rfl),?_,?_⟩ <;> simp [sub,h]
      · refine ⟨(relation _).mpr (Or.inl rfl),(0,a⁻¹),
          (relation _).mpr (Or.inl rfl),?_,?_⟩ <;> simp [sub,h]
  · intro q V _ _ m
    funext x y
    simp only [mix,sub,smul_add,smul_smul,add_smul]
    abel
  · intro q h
    apply Prod.ext
    · have a := congrArg Prod.snd (congrFun (congrFun h (0,1)) (1,0))
      simpa [mix,sample] using a
    · have a := congrArg Prod.snd (congrFun (congrFun h (1,0)) (0,1))
      simpa [mix,sample] using a
