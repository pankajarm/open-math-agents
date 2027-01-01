import OMAStatements.S_mo_179003_c2
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_179003_c2.main := by
  intro p _ a ha G S V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ f z hρ hf coc center sign
  have e1 : f 1 = 0 := by simpa using coc 1 1
  let v := a • f z
  let H : Subgroup G := {
    carrier := {g | f g = v - ρ g • v}
    one_mem' := by simp [e1]
    mul_mem' := by
      intro g h hg hh
      change f g = _ at hg
      change f h = _ at hh
      change f (g*h) = _
      rw [coc,hg,hh,map_mul,mul_smul,smul_sub]
      abel
    inv_mem' := by
      intro g hg
      change f g = _ at hg
      have e := coc g⁻¹ g
      rw [inv_mul_cancel,e1,hg,smul_sub,map_inv,inv_smul_smul] at e
      change f g⁻¹ = v - ρ g⁻¹ • v
      rw [map_inv,eq_sub_iff_add_eq,← sub_eq_zero,add_sub_assoc]
      exact e.symm
  }
  have closed : IsClosed (f '' (ρ.ker : Set G)) := by
    have hk : IsClosed (ρ.ker : Set G) := isClosed_eq hρ continuous_const
    exact (hk.isCompact.image hf).isClosed
  have half (k : G) (hk : ρ k = 1) : a • f k ∈ f '' (ρ.ker : Set G) := by
    refine DenseRange.induction_on (p := fun b : ℤ_[p] => b • f k ∈ f '' (ρ.ker : Set G))
      PadicInt.denseRange_natCast a (closed.preimage (continuous_id.smul continuous_const)) ?_
    intro n
    refine ⟨k^n,by change ρ (k^n) = 1; simp [hk],?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    induction n with
    | zero => simp [e1]
    | succ n ih => rw [pow_succ,coc,ih,map_pow,hk,one_pow,one_smul,add_smul,one_smul]
  refine ⟨H,v,isClosed_eq hf (continuous_const.sub (hρ.smul continuous_const)),?_,fun _ h => h⟩
  apply le_antisymm
  · rintro _ ⟨g,_,rfl⟩
    exact ⟨g,rfl⟩
  · rintro _ ⟨g,rfl⟩
    let k := g*z*(z*g)⁻¹
    have hk : ρ k = 1 := by simp [k,center g]
    obtain ⟨h,hh,he⟩ := half k hk
    change ρ h = 1 at hh
    have ek := coc k (z*g)
    rw [show k*(z*g) = g*z by unfold k; rw [mul_assoc,inv_mul_cancel,mul_one],hk,one_smul,coc g z,coc z g,sign] at ek
    have fk : f k = (f g + f g) + (ρ g • f z - f z) := by
      rw [eq_sub_iff_add_eq.mpr ek.symm]
      abel
    have twice : a • (f g + f g) = f g := by rw [smul_add,← add_smul,ha,one_smul]
    rw [fk,smul_add,twice,smul_sub,← smul_comm (ρ g) a] at he
    have proj : ρ (h⁻¹*g) = ρ g := by simp [hh]
    refine ⟨h⁻¹*g,?_,proj⟩
    change f (h⁻¹*g) = v - ρ (h⁻¹*g) • v
    have e := coc h (h⁻¹*g)
    rw [mul_inv_cancel_left,hh,one_smul,he] at e
    rw [proj,eq_sub_iff_add_eq]
    unfold v
    rw [eq_sub_iff_add_eq.mpr (show f (h⁻¹*g) + (f g + (ρ g • a • f z - a • f z)) = f g by rw [add_comm]; exact e.symm)]
    abel
