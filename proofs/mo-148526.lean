import OMAStatements.S_mo_148526
import Mathlib
-- Credit: @pankajarm
-- Proof: linear Cauchy-Davenport via a Dyson-type transform (A,B) -> (A+B, A meet B)
-- after normalizing 1 in A and 1 in B; stabilizers are scalars since k is algebraically closed.
open Module

namespace OMA148526x

theorem finrank_map_mulLeft {k K : Type} [Field k] [Field K] [Algebra k K]
    (c : K) (hc : c ≠ 0) (A : Submodule k K) :
    finrank k (A.map (LinearMap.mulLeft k c)) = finrank k A :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ hc) A)).symm

theorem fd_mul {k K : Type} [Field k] [Field K] [Algebra k K]
    (A B : Submodule k K) [FiniteDimensional k A] [FiniteDimensional k B] :
    FiniteDimensional k (A * B : Submodule k K) := by
  exact (Submodule.fg_iff_finiteDimensional _).1
    (Submodule.FG.mul ((Submodule.fg_iff_finiteDimensional A).2 inferInstance)
    ((Submodule.fg_iff_finiteDimensional B).2 inferInstance))

theorem mapmul_le {k K : Type} [Field k] [Field K] [Algebra k K]
    (c : K) (A B : Submodule k K) :
    A.map (LinearMap.mulLeft k c) * B ≤ (A * B).map (LinearMap.mulLeft k c) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
  refine Submodule.mem_map.2 ⟨a * y, Submodule.mul_mem_mul ha hy, ?_⟩
  simp [mul_assoc]

theorem scalar_of_stab {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (A : Submodule k K) [FiniteDimensional k A] (h1 : (1 : K) ∈ A) (b : K)
    (hb : ∀ a ∈ A, b * a ∈ A) : b ∈ Submodule.span k {(1 : K)} := by
  let f : Module.End k A :=
    { toFun := fun a => ⟨b * a, hb a a.2⟩
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun c x => by ext; simp }
  have : Nontrivial A := ⟨⟨⟨1, h1⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : (v : K) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have := hv.apply_eq_smul
  have h2 : b * (v : K) = algebraMap k K c * v := by
    have := congrArg Subtype.val this
    simpa [f, Algebra.smul_def] using this
  have hb' : b = algebraMap k K c := mul_right_cancel₀ hv0 h2
  rw [hb', Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem key {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (n : ℕ) :
    ∀ A B : Submodule k K, FiniteDimensional k A → FiniteDimensional k B →
      finrank k B ≤ n → (1 : K) ∈ A → (1 : K) ∈ B →
      finrank k A + finrank k B ≤ finrank k (A * B : Submodule k K) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hA hB hn h1A h1B
  have := fd_mul A B
  have hAle : A ≤ A * B := by
    intro a ha
    simpa using Submodule.mul_mem_mul ha h1B
  have hdA : finrank k A ≤ finrank k (A * B : Submodule k K) := Submodule.finrank_mono hAle
  by_cases h : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ A
  · have hBle : B ≤ Submodule.span k {(1 : K)} := by
      intro b hb
      exact scalar_of_stab A h1A b (fun a ha => by rw [mul_comm]; exact h a ha b hb)
    have : finrank k B ≤ 1 := by
      have := Submodule.finrank_mono hBle
      have h2 := finrank_span_le_card (R := k) ({(1 : K)} : Set K)
      simp at h2
      omega
    omega
  · push Not at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hab
    set A' := A.map (LinearMap.mulLeft k a⁻¹) with hA'
    have : FiniteDimensional k A' := inferInstance
    have h1A' : (1 : K) ∈ A' :=
      Submodule.mem_map.2 ⟨a, ha, by simp [ha0]⟩
    have hbA' : b ∉ A' := by
      intro hm
      obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hm
      apply hab
      have : x = a * b := by
        simp at hxe
        rw [← hxe]; field_simp
      rw [← this]; exact hx
    have hlt : A' ⊓ B < B := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro heq
      apply hbA'
      have : b ∈ A' ⊓ B := by rw [heq]; exact hb
      exact this.1
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    have h1 : (1 : K) ∈ A' ⊔ B := Submodule.mem_sup_left h1A'
    have h2 : (1 : K) ∈ A' ⊓ B := ⟨h1A', h1B⟩
    have IH := ih (finrank k (A' ⊓ B : Submodule k K)) (by omega) (A' ⊔ B) (A' ⊓ B)
      inferInstance inferInstance le_rfl h1 h2
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A' B
    have hle1 : (A' ⊔ B) * (A' ⊓ B) ≤ A' * B := by
      rw [Submodule.sup_mul]
      refine sup_le (mul_le_mul' (le_refl _) inf_le_right) ?_
      calc B * (A' ⊓ B) ≤ B * A' := mul_le_mul' (le_refl _) inf_le_left
        _ = A' * B := mul_comm _ _
    have := fd_mul A' B
    have := fd_mul (A' ⊔ B) (A' ⊓ B)
    have hle2 := Submodule.finrank_mono hle1
    have hle3 : finrank k (A' * B : Submodule k K) ≤ finrank k (A * B : Submodule k K) := by
      have := Submodule.finrank_mono (mapmul_le a⁻¹ A B)
      rw [finrank_map_mulLeft _ (inv_ne_zero ha0)] at this
      exact this
    have hA'eq : finrank k A' = finrank k A := finrank_map_mulLeft _ (inv_ne_zero ha0) A
    omega

theorem kneser {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (A B : Submodule k K) [FiniteDimensional k A] [FiniteDimensional k B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    finrank k A + finrank k B ≤ finrank k (A * B : Submodule k K) + 1 := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
  have := key (finrank k (B.map (LinearMap.mulLeft k b⁻¹)))
    (A.map (LinearMap.mulLeft k a⁻¹)) (B.map (LinearMap.mulLeft k b⁻¹)) inferInstance
    inferInstance le_rfl (Submodule.mem_map.2 ⟨a, ha, by simp [ha0]⟩)
    (Submodule.mem_map.2 ⟨b, hb, by simp [hb0]⟩)
  rw [finrank_map_mulLeft _ (inv_ne_zero ha0), finrank_map_mulLeft _ (inv_ne_zero hb0)] at this
  have := fd_mul A B
  have h1 := mapmul_le a⁻¹ A (B.map (LinearMap.mulLeft k b⁻¹))
  have h2 : A * B.map (LinearMap.mulLeft k b⁻¹) ≤ (A * B).map (LinearMap.mulLeft k b⁻¹) := by
    rw [mul_comm, mul_comm A B]; exact mapmul_le b⁻¹ B A
  have h3 := Submodule.map_mono (f := LinearMap.mulLeft k a⁻¹) h2
  have h4 : ((A * B).map (LinearMap.mulLeft k b⁻¹)).map (LinearMap.mulLeft k a⁻¹) =
      (A * B).map (LinearMap.mulLeft k (a⁻¹ * b⁻¹)) := by
    rw [← Submodule.map_comp]
    congr 1
    ext x; simp
  have : FiniteDimensional k ((A * B).map (LinearMap.mulLeft k (a⁻¹ * b⁻¹))) := inferInstance
  have h5 := Submodule.finrank_mono (h1.trans (h3.trans h4.le))
  rw [finrank_map_mulLeft _ (mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero hb0))] at h5
  omega

end OMA148526x

theorem OMA.solution : type_of% @OMA.S_mo_148526.main := by
  intro k K _ _ _ _ V W _ _ hV hVW
  have h := OMA148526x.kneser V V hV hV
  have hq := Submodule.finrank_quotient_add_finrank ((V * V).submoduleOf W)
  have he : finrank k ((V * V).submoduleOf W) = finrank k (V * V : Submodule k K) :=
    (Submodule.submoduleOfEquivOfLe hVW).finrank_eq
  omega
