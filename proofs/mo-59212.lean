import OMAStatements.S_mo_59212

namespace OMA.S_mo_59212.Sol1

open AddMonoidAlgebra

theorem tt : t ℚ * t ℚ = 1 := by
  unfold t
  rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  rfl

noncomputable def sgn : Multiplicative (ZMod 2) →* ℚ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro a b
    induction a using Multiplicative.rec with
    | ofAdd a => induction b using Multiplicative.rec with
      | ofAdd b => fin_cases a <;> fin_cases b <;> simp <;> rfl

noncomputable def chi : K ℚ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (ZMod 2) sgn

noncomputable def rk : K ℚ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (ZMod 2) 1

theorem chi_t : chi (t ℚ) = -1 := by
  unfold chi t
  rw [AddMonoidAlgebra.lift_single]
  simp [sgn]

theorem rk_t : rk (t ℚ) = 1 := by
  unfold rk t
  rw [AddMonoidAlgebra.lift_single]
  simp

end OMA.S_mo_59212.Sol1

open OMA.S_mo_59212 OMA.S_mo_59212.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_59212.main := by
  refine ⟨⟨tt, ⟨rk, by simp [rk_t]⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro n h
    have := congrArg chi h
    rw [map_pow, map_sub, chi_t, map_one, map_zero] at this
    norm_num at this
  · set a : OMA.S_mo_59212.K ℚ := algebraMap ℚ _ (1/2) with ha
    have h2 : 2 * a ^ 2 = a := by
      rw [ha, ← map_pow, ← map_ofNat (algebraMap ℚ (OMA.S_mo_59212.K ℚ)) 2, ← map_mul]
      norm_num
    refine ⟨a * (1 + t ℚ), ?_, ?_, ?_⟩
    · linear_combination (a ^ 2) * tt + (1 + t ℚ) * h2
    · intro h
      have := congrArg rk h
      rw [map_mul, map_add, rk_t, ha, AlgHom.commutes] at this
      norm_num at this
    · intro h
      have := congrArg chi h
      rw [map_mul, map_add, chi_t, ha, AlgHom.commutes] at this
      norm_num at this
  · intro k G V W _ _ _ _ _ _ _ _ ρ σ f hf hs w hw
    obtain ⟨v0, rfl⟩ := hs w
    refine ⟨(⅟(Fintype.card G : k)) • ∑ g : G, ρ g v0, ?_, ?_⟩
    · intro h
      rw [map_smul, map_sum]
      congr 1
      simp_rw [← Module.End.mul_apply, ← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
    · rw [map_smul, map_sum]
      simp_rw [hf, hw]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        invOf_mul_self, one_smul]
  · refine ⟨AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _, ?_, ?_, ?_⟩
    · intro x
      exact ⟨(x, 0), by simp⟩
    · intro v
      simp [add_comm]
    · rintro ⟨a, b⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      simp at h1
      subst h1
      fin_cases b <;> rfl
