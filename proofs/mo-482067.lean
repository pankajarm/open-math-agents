import OMAStatements.S_mo_482067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G L ι _ _ n ρ σ χ htw H
    constructor
    · exact Subgroup.normal_iInf_normal (fun i => inferInstance)
    · intro h hh i
      have : χ i h = 1 := (Subgroup.mem_iInf.mp hh) i
      rw [htw i h, this, Units.val_one, one_smul]
  · intro L ι _ σ
    refine ⟨{ carrier := {x : L | ∀ i : ι, σ i x = x}
              mul_mem' := fun ha hb i => by rw [map_mul, ha i, hb i]
              one_mem' := fun i => map_one _
              add_mem' := fun ha hb i => by rw [map_add, ha i, hb i]
              zero_mem' := fun i => map_zero _
              neg_mem' := fun ha i => by rw [map_neg, ha i]
              inv_mem' := fun x hx i => by rw [map_inv₀, hx i] }, rfl⟩
  · intro G L _ _ k χ hfin H
    let f : G →* (∀ i : Fin k, (χ i).range) := Pi.monoidHom (fun i => (χ i).rangeRestrict)
    have hker : f.ker = H := by
      ext g
      simp only [H, Subgroup.mem_iInf, MonoidHom.mem_ker]
      constructor
      · intro hg i
        exact congrArg Subtype.val (congrFun hg i)
      · intro hg
        funext i
        exact Subtype.ext (hg i)
    rw [← hker, ← Nat.card_pi, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
    exact Subgroup.card_subgroup_dvd_card f.range
  · intro L _ n σ A B c d hA hB
    have h : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := σ.toRingHom)
    rw [h, hA, hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
