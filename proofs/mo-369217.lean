import OMAStatements.S_mo_369217
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_369217

open Finset

theorem haar_comp_aux {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂]
    [Field k] [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (f : Q₁ → k) :
    haarAvg (f ∘ π) = haarAvg f := by
  classical
  have hfib : ∀ y : Q₁, (univ.filter (fun x : Q₂ => π x = y)).card
      = (univ.filter (fun x : Q₂ => π x = 1)).card := fun y =>
    MonoidHom.card_fiber_eq_of_mem_range π (hπ y) (hπ 1)
  set c := (univ.filter (fun x : Q₂ => π x = 1)).card with hc
  have hc0 : (c : k) ≠ 0 := by
    have : 0 < c := Finset.card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast this.ne'
  have hsum : ∑ x : Q₂, f (π x) = (c : k) * ∑ y : Q₁, f y := by
    rw [← Finset.sum_fiberwise' univ π f, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_const, hfib y, nsmul_eq_mul]
  have hcard : (Fintype.card Q₂ : k) = (Fintype.card Q₁ : k) * c := by
    have h1 := Finset.sum_fiberwise' (univ : Finset Q₂) π (fun _ => (1 : k))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfib, Finset.card_univ] at h1
    rw [← h1, mul_comm]
  have hQ1 : (Fintype.card Q₁ : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold haarAvg
  simp only [Function.comp]
  rw [hsum, hcard]
  field_simp

theorem conv_eq_haar {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ : Q → k) (x : Q) :
    groupConv f₁ f₂ x = haarAvg (fun y => f₁ y * f₂ (y⁻¹ * x)) := rfl

theorem conv_class_comm {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ : Q → k)
    (h : IsClassFn f₁) : groupConv f₁ f₂ = groupConv f₂ f₁ := by
  funext x
  simp only [groupConv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight x * Equiv.inv Q) _ _ (fun y => ?_)
  simp only [Equiv.Perm.coe_mul, Function.comp, Equiv.coe_mulRight, Equiv.inv_apply]
  rw [show (y⁻¹ * x)⁻¹ * x = x⁻¹ * y * x⁻¹⁻¹ by group, h x⁻¹ y, mul_comm]

theorem conv_left {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ := by
  funext x
  simp only [groupConv, leftReg]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun y => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem conv_right {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) := by
  funext x
  simp only [groupConv, rightReg, mul_assoc]

theorem conv_smul {Q k : Type} [Group Q] [Fintype Q] [Field k] (a b : k) (f₁ f₂ : Q → k) :
    groupConv (plancherelIdem a f₁) (plancherelIdem b f₂) = fun x => a * b * groupConv f₁ f₂ x := by
  funext x
  simp only [groupConv, plancherelIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

theorem conv_assoc {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  funext x
  simp only [groupConv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ (fun y => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  ring

theorem part1 (G k : Type) [Group G] [Field k] :
    (∃ S : Subalgebra k (G → k), ∀ f : G → k, f ∈ S ↔ IsLocallyConstant f) ∧
      (∀ (h : G) (f : G → k), IsLocallyConstant f →
        IsLocallyConstant (leftReg h f) ∧ IsLocallyConstant (rightReg h f)) ∧
      (∀ (x y : G) (f : G → k),
        leftReg x (rightReg y f) = rightReg y (leftReg x f) ∧
        leftReg (x * y) f = leftReg x (leftReg y f) ∧
        rightReg (x * y) f = rightReg x (rightReg y f)) := by
  have hbin : ∀ (op : k → k → k) (f g : G → k), IsLocallyConstant f → IsLocallyConstant g →
      IsLocallyConstant (fun x => op (f x) (g x)) := by
    rintro op f g ⟨N₁, hN₁, hF₁, h₁⟩ ⟨N₂, hN₂, hF₂, h₂⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := N₁)
    have := Subgroup.finiteIndex_of_finite_quotient (H := N₂)
    refine ⟨N₁ ⊓ N₂, Subgroup.normal_inf_normal N₁ N₂, inferInstance, fun x n hn => ?_⟩
    show op (f (x * n)) (g (x * n)) = op (f x) (g x)
    rw [h₁ x n hn.1, h₂ x n hn.2]
  have hconst : ∀ c : k, IsLocallyConstant (fun _ : G => c) := fun c =>
    ⟨⊤, inferInstance, inferInstance, fun _ _ _ => rfl⟩
  refine ⟨⟨{ carrier := {f | IsLocallyConstant f},
              mul_mem' := fun ha hb => hbin (fun a b => a * b) _ _ ha hb,
              one_mem' := hconst 1,
              add_mem' := fun ha hb => hbin (fun a b => a + b) _ _ ha hb,
              zero_mem' := hconst 0,
              algebraMap_mem' := fun c => hconst _ }, fun f => Iff.rfl⟩, ?_, ?_⟩
  · rintro h f ⟨N, hN, hF, hf⟩
    refine ⟨⟨N, hN, hF, fun g n hn => ?_⟩, ⟨N, hN, hF, fun g n hn => ?_⟩⟩
    · simp only [leftReg]; rw [← mul_assoc, hf _ n hn]
    · simp only [rightReg]
      have := hf (g * h) (h⁻¹ * n * h) (by simpa using hN.conj_mem n hn h⁻¹)
      rw [← this]; congr 1; group
  · intro x y f
    refine ⟨?_, ?_, ?_⟩ <;> funext g <;> simp [leftReg, rightReg, mul_assoc]

theorem part3 (Q k : Type) [Group Q] [Fintype Q] [Field k] [CharZero k] (h : Q) (f : Q → k) :
      haarAvg (fun _ : Q => (1 : k)) = 1 ∧
      haarAvg (leftReg h f) = haarAvg f ∧
      haarAvg (rightReg h f) = haarAvg f ∧
      haarAvg (fun x : Q => f x⁻¹) = haarAvg f := by
  have hQ : (Fintype.card Q : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [haarAvg, hQ]
  · simp only [haarAvg, leftReg]; congr 1; exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) f
  · simp only [haarAvg, rightReg]; congr 1; exact Equiv.sum_comp (Equiv.mulRight h) f
  · simp only [haarAvg]; congr 1; exact Equiv.sum_comp (Equiv.inv Q) f

theorem part4 (Q k : Type) [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
      (h : Q) (f₁ f₂ f₃ : Q → k) :
      groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) ∧
      groupConv convUnit f₁ = f₁ ∧
      groupConv f₁ convUnit = f₁ ∧
      leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ ∧
      rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) ∧
      (IsClassFn f₁ → groupConv f₁ f₂ = groupConv f₂ f₁) := by
  have hQ : (Fintype.card Q : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨conv_assoc _ _ _, ?_, ?_, conv_left _ _ _, conv_right _ _ _,
    fun hc => conv_class_comm _ _ hc⟩
  · funext x
    simp only [groupConv, convUnit, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, inv_one, one_mul]
    field_simp
  · funext x
    simp only [groupConv, convUnit, inv_mul_eq_one, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    field_simp

theorem part5 (Q k : Type) [Group Q] [Fintype Q] [Field k] (d : k) (χ : Q → k) :
      d ≠ 0 → IsClassFn χ → groupConv χ χ = d⁻¹ • χ →
      groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ ∧
      (∀ f : Q → k, groupConv (plancherelIdem d χ) f = groupConv f (plancherelIdem d χ)) ∧
      (∀ (h : Q) (f : Q → k),
        leftReg h (groupConv (plancherelIdem d χ) f) =
          groupConv (plancherelIdem d χ) (leftReg h f) ∧
        rightReg h (groupConv (plancherelIdem d χ) f) =
          groupConv (plancherelIdem d χ) (rightReg h f)) ∧
      (∀ (d' : k) (ψ : Q → k), groupConv χ ψ = 0 →
        groupConv (plancherelIdem d χ) (plancherelIdem d' ψ) = 0) := by
  intro hd hχ hsq
  have hcl : IsClassFn (plancherelIdem d χ) := fun h x => by simp [plancherelIdem, hχ h x]
  refine ⟨?_, fun f => conv_class_comm _ _ hcl, fun h f => ⟨?_, conv_right _ _ _⟩, ?_⟩
  · rw [conv_smul, hsq]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, plancherelIdem]
    field_simp
  · rw [conv_class_comm _ _ hcl, conv_class_comm _ (leftReg h f) hcl, conv_left]
  · intro d' ψ h0
    rw [conv_smul, h0]
    funext x
    simp

theorem part6 (Q k ι : Type) [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
      [Fintype ι] (d : ι → k) (χ : ι → Q → k) :
      (∑ i : ι, plancherelIdem (d i) (χ i)) = convUnit →
      (∀ f : Q → k, f 1 = ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹)) ∧
      ((∀ i : ι, χ i 1 = d i) → (∑ i : ι, d i * d i) = (Fintype.card Q : k)) := by
  intro hs
  have hQ : (Fintype.card Q : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpt : ∀ y : Q, ∑ i : ι, d i * χ i y = convUnit y := fun y => by
    rw [← hs, Finset.sum_apply]; rfl
  refine ⟨fun f => ?_, fun h1 => ?_⟩
  · have : ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹)
        = (Fintype.card Q : k)⁻¹ * ∑ y : Q, (∑ i : ι, d i * χ i y) * f y⁻¹ := by
      simp only [haarAvg, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => ?_))
      ring
    rw [this]
    simp only [hpt, convUnit, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      inv_one]
    field_simp
  · have := hpt 1
    simp only [convUnit, h1] at this
    simpa using this

theorem part7 (Q₁ Q₂ k : Type) [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂]
      [Field k] [CharZero k] (π : Q₂ →* Q₁) :
      Function.Surjective π →
      (∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π) ∧
      (∀ (d : k) (χ : Q₁ → k),
        groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ →
        groupConv (plancherelIdem d (χ ∘ π)) (plancherelIdem d (χ ∘ π)) =
          plancherelIdem d (χ ∘ π) ∧ (χ ∘ π) 1 = χ 1) := by
  intro hπ
  have hinf : ∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π := by
    intro f₁ f₂
    funext x
    rw [conv_eq_haar, Function.comp_apply, conv_eq_haar,
      ← haar_comp_aux π hπ (fun y => f₁ y * f₂ (y⁻¹ * π x))]
    congr 1
    funext y
    simp
  refine ⟨hinf, fun d χ he => ⟨?_, by simp⟩⟩
  have e1 : plancherelIdem d (χ ∘ π) = plancherelIdem d χ ∘ π := rfl
  rw [e1, hinf, he]

theorem all_aux : type_of% @main := by
  refine ⟨fun G k _ _ => part1 G k, fun Q₁ Q₂ k _ _ _ _ _ _ π hπ f => haar_comp_aux π hπ f,
    fun Q k _ _ _ _ h f => part3 Q k h f,
    fun Q k _ _ _ _ _ h f₁ f₂ f₃ => part4 Q k h f₁ f₂ f₃,
    fun Q k _ _ _ d χ => part5 Q k d χ,
    fun Q k ι _ _ _ _ _ _ d χ => part6 Q k ι d χ,
    fun Q₁ Q₂ k _ _ _ _ _ _ π => part7 Q₁ Q₂ k π⟩

end OMA.S_mo_369217

theorem OMA.solution : type_of% @OMA.S_mo_369217.main := OMA.S_mo_369217.all_aux
