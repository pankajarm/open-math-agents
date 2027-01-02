import OMAStatements.S_mo_510950_c2
import Mathlib

namespace W4_mo_510950

open OMA.S_mo_510950_c2
open scoped MatrixGroups

theorem im_I (g : SL(2, ℤ)) : (g • UpperHalfPlane.I).im ≠ 2 := by
  intro h
  rw [ModularGroup.im_smul_eq_div_normSq] at h
  have h1 : Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I) =
      (((g 1 0) ^ 2 + (g 1 1) ^ 2 : ℤ) : ℝ) := by
    simp [UpperHalfPlane.denom, Complex.normSq_apply]
    ring
  rw [h1, UpperHalfPlane.I_im] at h
  set m : ℤ := (g 1 0) ^ 2 + (g 1 1) ^ 2
  have hm : (m : ℝ) ≠ 0 := by
    intro e; rw [e] at h; norm_num at h
  rw [div_eq_iff hm] at h
  have : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

theorem nontriv : Nontrivial Y1 := by
  refine ⟨Quotient.mk _ ⟨2 * Complex.I, by simp⟩, Quotient.mk _ UpperHalfPlane.I, ?_⟩
  intro h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  apply im_I g
  change g • UpperHalfPlane.I = _ at hg
  rw [hg]
  change (2 * Complex.I).im = 2
  simp

theorem index_ge (N : ℕ) (hN : 1 ≤ N) : N ≤ (CongruenceSubgroup.Gamma N).index := by
  have : NeZero N := ⟨by omega⟩
  let f : Fin N → SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N :=
    fun j => QuotientGroup.mk (ModularGroup.T ^ (j : ℤ))
  have hf : Function.Injective f := by
    intro i j h
    have h1 := QuotientGroup.eq.mp h
    rw [← zpow_neg, ← zpow_add, CongruenceSubgroup.Gamma_mem] at h1
    have h2 := h1.2.1
    rw [ModularGroup.coe_T_zpow] at h2
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h2
    have hi := i.2
    have hj := j.2
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
    ext; omega
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.index] using this

theorem idx (N : ℕ) : (ShGroup N).index = (CongruenceSubgroup.Gamma N).index := by
  rw [ShGroup, Subgroup.index_prod, Subgroup.index_top, mul_one]

end W4_mo_510950

theorem OMA.solution : type_of% @OMA.S_mo_510950_c2.main := by
  refine ⟨W4_mo_510950.nontriv, ?_, ?_⟩
  · intro M
    have h := W4_mo_510950.index_ge (M + 1) (by omega)
    refine ⟨M + 1, by omega, ⟨?_⟩, ?_⟩
    · rw [W4_mo_510950.idx]; omega
    · rw [W4_mo_510950.idx]; omega
  · intro N z₀
    let i : OMA.S_mo_510950_c2.Y1 → OMA.S_mo_510950_c2.Sh N :=
      Quotient.lift (fun z => Quot.mk _ (z₀, z)) (by
        intro a b h
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
        exact (Quot.sound ⟨(1, g), ⟨one_mem _, Subgroup.mem_top _⟩, one_smul _ _, hg⟩).symm)
    let p : OMA.S_mo_510950_c2.Sh N → OMA.S_mo_510950_c2.Y1 :=
      Quot.lift (fun q => Quotient.mk _ q.2) (by
        rintro a b ⟨g, -, -, hg⟩
        apply Quotient.sound
        exact (MulAction.orbitRel_apply.mpr ⟨g.2⁻¹, by
          change g.2⁻¹ • b.2 = a.2
          rw [← hg, inv_smul_smul]⟩))
    have hi : Continuous i := Continuous.quotient_lift
      (continuous_quot_mk.comp (Continuous.prodMk continuous_const continuous_id)) _
    have hp : Continuous p := continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_snd)
    have hl : Function.LeftInverse p i := by
      intro y
      induction y using Quotient.inductionOn with
      | h z => rfl
    exact ⟨i, p, hi, hp, fun z => rfl, fun w z => rfl, hl, hl.isEmbedding hp hi⟩
