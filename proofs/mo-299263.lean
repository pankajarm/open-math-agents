import OMAStatements.S_mo_299263
import Mathlib

-- Credit: @pankajarm
open scoped InnerProductSpace

namespace OMA.S_mo_299263

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma projKill299 (A : Submodule ℂ E) [A.HasOrthogonalProjection] {a : E} (ha : a ∈ A) :
    Aᗮ.starProjection a = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal A ha

lemma projZeroMem299 (A : Submodule ℂ E) [A.HasOrthogonalProjection] {a : E}
    (ha : Aᗮ.starProjection a = 0) : a ∈ A := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at ha
  exact ha

lemma reduce299 (A B : Submodule ℂ E) [A.HasOrthogonalProjection] [(A ⊓ B).HasOrthogonalProjection]
    {b : E} (hb : b ∈ B) :
    b - (A ⊓ B).starProjection b ∈ B ⊓ (A ⊓ B)ᗮ ∧
      Aᗮ.starProjection (b - (A ⊓ B).starProjection b) = Aᗮ.starProjection b := by
  have hm := (A ⊓ B).starProjection_apply_mem b
  refine ⟨⟨B.sub_mem hb (Submodule.mem_inf.mp hm).2,
    Submodule.sub_starProjection_mem_orthogonal _⟩, ?_⟩
  rw [map_sub, projKill299 A (Submodule.mem_inf.mp hm).1, sub_zero]

lemma inj299 (A B : Submodule ℂ E) [A.HasOrthogonalProjection] {d : E}
    (hd : d ∈ B ⊓ (A ⊓ B)ᗮ) (h0 : Aᗮ.starProjection d = 0) : d = 0 := by
  have hdA := projZeroMem299 A h0
  have h1 : d ∈ A ⊓ B := ⟨hdA, hd.1⟩
  have h2 := hd.2
  have := (Submodule.inf_orthogonal_eq_bot (A ⊓ B)).le ⟨h1, h2⟩
  simpa using this

end OMA.S_mo_299263

open OMA.S_mo_299263 in
theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  have : CompleteSpace A := hA.completeSpace_coe
  have hAB : IsClosed ((A ⊓ B : Submodule ℂ E) : Set E) := by
    rw [Submodule.coe_inf]; exact hA.inter hB
  have : CompleteSpace (A ⊓ B : Submodule ℂ E) := hAB.completeSpace_coe
  set C : Submodule ℂ E := B ⊓ (A ⊓ B)ᗮ with hC
  have hCc : IsClosed (C : Set E) := by
    rw [hC, Submodule.coe_inf]; exact hB.inter (Submodule.isClosed_orthogonal _)
  have : CompleteSpace C := hCc.completeSpace_coe
  set P := Aᗮ.starProjection with hP
  constructor
  · intro hS
    set F : Submodule ℂ E := (A ⊔ B) ⊓ Aᗮ with hF
    have hFc : IsClosed (F : Set E) := by
      rw [hF, Submodule.coe_inf]; exact hS.inter (Submodule.isClosed_orthogonal _)
    have : CompleteSpace F := hFc.completeSpace_coe
    have hmap : ∀ c : C, P c ∈ F := by
      intro c
      refine ⟨?_, Submodule.starProjection_apply_mem _ _⟩
      rw [hP, Submodule.starProjection_orthogonal_val]
      exact (A ⊔ B).sub_mem (Submodule.mem_sup_right c.2.1)
        (Submodule.mem_sup_left (A.starProjection_apply_mem _))
    let Q : C →L[ℂ] F := (P.comp C.subtypeL).codRestrict F hmap
    have hsurj : Function.Surjective Q := by
      rintro ⟨y, hyS, hyA⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hyS
      obtain ⟨hc, hPc⟩ := reduce299 A B hb
      refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
      show P (b - (A ⊓ B).starProjection b) = a + b
      rw [hPc]
      have : P (a + b) = a + b := Submodule.starProjection_eq_self_iff.mpr hyA
      rw [map_add, projKill299 A ha, zero_add] at this
      exact this
    obtain ⟨K, hK, hpre⟩ := Q.exists_preimage_norm_le hsurj
    refine ⟨K, hK, fun v hvB hvO => ?_⟩
    have hv : v ∈ C := ⟨hvB, hvO⟩
    obtain ⟨x, hx, hxn⟩ := hpre (Q ⟨v, hv⟩)
    have hxv : (x : E) = v := by
      have hd : (x : E) - v ∈ C := C.sub_mem x.2 hv
      have h0 : P ((x : E) - v) = 0 := by
        have h := congrArg Subtype.val hx
        rw [map_sub]
        exact sub_eq_zero.mpr h
      exact sub_eq_zero.mp (inj299 A B hd h0)
    have e1 : ‖x‖ = ‖v‖ := by rw [← hxv]; rfl
    have e2 : ‖Q ⟨v, hv⟩‖ = ‖P v‖ := rfl
    rw [← e1, ← e2]; exact hxn
  · rintro ⟨c, hc, hbd⟩
    let f : C →L[ℂ] E := P.comp C.subtypeL
    have hanti : AntilipschitzWith (Real.toNNReal c) f := by
      refine f.antilipschitz_of_bound fun x => ?_
      rw [Real.coe_toNNReal _ hc.le]
      exact hbd x x.2.1 x.2.2
    have hR := hanti.isClosed_range f.uniformContinuous
    have hset : ((A ⊔ B : Submodule ℂ E) : Set E) = P ⁻¹' Set.range f := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨hcb, hPc⟩ := reduce299 A B hb
        refine ⟨⟨_, hcb⟩, ?_⟩
        show P (b - (A ⊓ B).starProjection b) = P (a + b)
        rw [hPc, map_add, projKill299 A ha, zero_add]
      · rintro ⟨x, hx⟩
        have h0 : P (z - x) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hx.symm
        have hzA := projZeroMem299 A h0
        have : z = (z - x) + x := by abel
        rw [SetLike.mem_coe, this]
        exact Submodule.add_mem_sup hzA x.2.1
    rw [hset]
    exact hR.preimage P.continuous
