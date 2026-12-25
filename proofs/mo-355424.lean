import OMAStatements.S_mo_355424
import Mathlib

namespace OMA_H_S
open Cardinal Ordinal OMA.S_mo_355424

lemma one (ι : Type) [LinearOrder ι] (f : ι → W → W) (hf : StrongChain f) :
    (∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a)) ∧
      Cardinal.mk ι ≤ continuum := by
  have inj : ∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a) := by
    intro A hA i j h
    have key : ∀ i j : ι, i < j → (∀ a ∈ A, f i a = f j a) → False := by
      intro i j hij he
      apply hA
      refine (hf i j hij).subset fun a ha => ?_
      simp [he a ha]
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact (key i j h1 fun a ha => congrFun h ⟨a, ha⟩).elim
    · exact h1
    · exact (key j i h1 fun a ha => (congrFun h ⟨a, ha⟩).symm).elim
  refine ⟨inj, ?_⟩
  have hW : Cardinal.mk W = aleph 1 := by simp [W]
  have : Infinite W := by
    rw [Cardinal.infinite_iff, hW]
    exact aleph0_le_aleph 1
  let e := Infinite.natEmbedding W
  have hA : (Set.range e).Infinite := Set.infinite_range_of_injective e.injective
  have h2 := Cardinal.mk_le_of_injective (inj _ hA)
  rw [← Cardinal.power_def, Cardinal.mk_range_eq e e.injective, Cardinal.mk_nat, hW] at h2
  refine h2.trans ?_
  have : aleph 1 ≤ (continuum : Cardinal.{0}) := aleph_one_le_continuum
  exact (power_le_power_right this).trans continuum_power_aleph0.le

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_355424.main := by
  refine ⟨fun ι _ f hf => OMA_H_S.one ι f hf, fun f hf => ?_, ⟨fun i _ => i, ?_⟩⟩
  · have := (OMA_H_S.one _ f hf).2
    rwa [Cardinal.mk_ord_toType] at this
  · intro i j hij
    simp [hij]
