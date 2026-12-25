import OMAStatements.S_mo_18765

namespace OMA.S_mo_18765.Sol5

def act : DistribMulAction (Multiplicative ℤ) (ℤ × ℤ × ℤ) where
  smul σ m := (m.1 + Multiplicative.toAdd σ * m.2.2, m.2.1, m.2.2)
  one_smul m := by
    show (m.1 + Multiplicative.toAdd (1 : Multiplicative ℤ) * m.2.2, m.2.1, m.2.2) = m
    simp
  mul_smul x y m := by
    show (m.1 + Multiplicative.toAdd (x * y) * m.2.2, m.2.1, m.2.2) =
      ((m.1 + Multiplicative.toAdd y * m.2.2) + Multiplicative.toAdd x * m.2.2, m.2.1, m.2.2)
    rw [toAdd_mul]
    ext <;> simp; ring
  smul_zero σ := by
    show ((0:ℤ) + Multiplicative.toAdd σ * 0, (0:ℤ), (0:ℤ)) = 0
    simp
  smul_add σ a b := by
    show ((a + b).1 + Multiplicative.toAdd σ * (a + b).2.2, (a+b).2.1, (a+b).2.2) =
      (a.1 + Multiplicative.toAdd σ * a.2.2, a.2.1, a.2.2) + (b.1 + Multiplicative.toAdd σ * b.2.2, b.2.1, b.2.2)
    ext <;> simp; ring

theorem act_smul (σ : Multiplicative ℤ) (m : ℤ × ℤ × ℤ) :
    @SMul.smul _ _ act.toSMul σ m = (m.1 + Multiplicative.toAdd σ * m.2.2, m.2.1, m.2.2) := rfl

theorem mem_inv (m : ℤ × ℤ × ℤ) :
    m ∈ @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ act ↔ m.2.2 = 0 := by
  show (∀ σ : Multiplicative ℤ, @SMul.smul _ _ act.toSMul σ m = m) ↔ _
  simp only [act_smul]
  constructor
  · intro h
    have := congrArg Prod.fst (h (Multiplicative.ofAdd 1))
    simpa using this
  · intro h σ
    ext <;> simp [h]

def phi : (ℤ × ℤ × ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun m => 2 * m.2.1 + m.2.2) (by intro a b; simp; ring)

def ff : ℤ →+ ℤ := zmultiplesHom ℤ 2

theorem ff_apply (n : ℤ) : ff n = 2 * n := by
  simp [ff, mul_comm]

theorem ff_range : ff.range = AddSubgroup.zmultiples ((2:ℕ):ℤ) := by
  ext x
  simp [AddSubgroup.mem_zmultiples_iff, ff_apply, mul_comm]

def psik : @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ act →+ ℤ :=
  AddMonoidHom.mk' (fun m => m.1.2.1) (by intro a b; rfl)

end OMA.S_mo_18765.Sol5

open OMA.S_mo_18765 OMA.S_mo_18765.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_18765.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N P _ _ _ φ f hf
    constructor
    · rintro ⟨ψ, rfl⟩
      ext m
      simp
    · intro h
      have hm : ∀ m, φ m ∈ f.range := by
        intro m
        have := DFunLike.congr_fun h m
        simpa [QuotientAddGroup.eq_zero_iff] using this
      refine ⟨((AddMonoidHom.ofInjective hf).symm : f.range →+ P).comp (φ.codRestrict f.range hm), ?_⟩
      ext m
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_coe]
      have := AddMonoidHom.apply_ofInjective_symm hf (φ.codRestrict f.range hm m)
      rw [this]
      rfl
  · intro I M N P _ _ _ _ _ φ f htriv ⟨ψk, hk⟩
    let g : M →+ inertiaInv I M := (AddMonoidHom.id M).codRestrict (inertiaInv I M) (fun m σ => htriv σ m)
    refine ⟨ψk.comp g, ?_⟩
    ext m
    have := DFunLike.congr_fun hk (g m)
    exact this
  · refine ⟨act, phi, ff, ?_, ?_, ?_, ?_, mem_inv, ?_, ?_, ?_⟩
    · intro σ m
      rw [act_smul]
      simp [phi]
    · intro a b h
      rw [ff_apply, ff_apply] at h
      omega
    · rw [ff_range]
      exact Finite.of_equiv _ (Int.quotientZMultiplesNatEquivZMod 2).toEquiv.symm
    · rw [ff_range, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv]
      simp
    · refine ⟨psik, ?_, ?_, ?_⟩
      · intro n
        exact ⟨⟨(0, n, 0), (mem_inv _).2 rfl⟩, rfl⟩
      · ext ⟨m, hm⟩
        have h0 := (mem_inv m).1 hm
        simp [psik, phi, ff_apply, h0]
      · intro ψ' h
        ext ⟨m, hm⟩
        have h0 := (mem_inv m).1 hm
        have := DFunLike.congr_fun h ⟨m, hm⟩
        simp [phi, ff_apply, h0] at this
        simp [psik]
        omega
    · rintro ⟨ψ, hψ⟩
      have := DFunLike.congr_fun hψ (0, 0, 1)
      simp [phi, ff_apply] at this
      omega
    · intro h
      have := DFunLike.congr_fun h (0, 0, 1)
      simp [phi, QuotientAddGroup.eq_zero_iff, ff_range, AddSubgroup.mem_zmultiples_iff] at this
      obtain ⟨k, hk⟩ := this
      omega
