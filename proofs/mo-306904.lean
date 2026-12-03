import OMAStatements.S_mo_306904
import Mathlib

namespace OMA.W269

open Equiv

theorem L1 {β γ : Type} (σ : Perm β) (τ : Perm γ) (h : β → γ)
    (hh : ∀ u, τ.SameCycle (h u) (h (σ u))) {u v : β} (huv : σ.SameCycle u v) :
    τ.SameCycle (h u) (h v) := by
  obtain ⟨k, rfl⟩ := huv
  induction k using Int.induction_on with
  | zero => simpa using Perm.SameCycle.refl τ (h u)
  | succ k ih =>
    have e : (σ ^ ((k:ℤ) + 1)) u = σ ((σ ^ (k:ℤ)) u) := by
      rw [add_comm, zpow_add, zpow_one]; rfl
    rw [e]; exact ih.trans (hh _)
  | pred k ih =>
    have e : (σ ^ (-(k:ℤ) - 1)) u = σ⁻¹ ((σ ^ (-(k:ℤ))) u) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [e]
    have := hh (σ⁻¹ ((σ ^ (-(k:ℤ))) u))
    rw [show σ (σ⁻¹ ((σ ^ (-(k:ℤ))) u)) = (σ ^ (-(k:ℤ))) u from σ.apply_symm_apply _] at this
    exact ih.trans this.symm

noncomputable def nc {α : Type} (σ : Perm α) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid σ))

theorem nc_none {α : Type} [Finite α] [DecidableEq α] (τ : Perm α) :
    nc (Equiv.optionCongr τ) = nc τ + 1 := by
  classical
  have hF : Finite (Quotient (Perm.SameCycle.setoid τ)) := Quotient.finite _
  unfold nc
  rw [← Finite.card_option]
  symm
  let σ' : Perm (Option α) := Equiv.optionCongr τ
  have hs : ∀ b, σ'.SameCycle (some b) (some (τ b)) := by
    intro b
    have : some (τ b) = σ' (some b) := by simp [σ']
    rw [this]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  let f : Option (Quotient (Perm.SameCycle.setoid τ)) → Quotient (Perm.SameCycle.setoid σ') :=
    fun o => o.elim (Quotient.mk _ none)
      (Quotient.map some (fun b c hbc => L1 τ σ' some hs hbc))
  apply Nat.card_eq_of_bijective f
  constructor
  · have hiso : ∀ u v, σ'.SameCycle u v → u.isSome = v.isSome := by
      intro u v huv
      have := L1 σ' (1 : Perm Bool) (fun u => u.isSome)
        (fun u => by cases u <;> simp [σ']) huv
      obtain ⟨k, hk⟩ := this
      simpa using hk
    have hgd : ∀ b c d : α, σ'.SameCycle (some b) (some c) → τ.SameCycle b c := by
      intro b c d hbc
      have := L1 σ' τ (fun u => u.getD d) (fun u => by
        cases u with
        | none => simpa [σ'] using Perm.SameCycle.refl τ d
        | some e => simp only [σ', Equiv.optionCongr_apply, Option.map_some, Option.getD_some]
                    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)) hbc
      simpa using this
    intro o1 o2 h12
    rcases o1 with _ | q1 <;> rcases o2 with _ | q2
    · rfl
    · induction q2 using Quotient.inductionOn with
      | h c =>
        have := hiso _ _ (Quotient.exact h12)
        simp at this
    · induction q1 using Quotient.inductionOn with
      | h c =>
        have := hiso _ _ (Quotient.exact h12)
        simp at this
    · induction q1 using Quotient.inductionOn with
      | h b =>
      induction q2 using Quotient.inductionOn with
      | h c =>
        have := Quotient.exact h12
        exact congrArg some (Quotient.sound (hgd b c b this))
  · intro q
    induction q using Quotient.inductionOn with
    | h u =>
      cases u with
      | none => exact ⟨none, rfl⟩
      | some b => exact ⟨some (Quotient.mk _ b), rfl⟩

theorem nc_some {α : Type} [Finite α] [DecidableEq α] (τ : Perm α) (a : α) :
    nc (Equiv.swap none (some a) * Equiv.optionCongr τ) = nc τ := by
  classical
  unfold nc
  symm
  set σ' := Equiv.swap none (some a) * Equiv.optionCongr τ with hσ'
  have h2 : ∀ b, σ' (some b) = if τ b = a then none else some (τ b) := by
    intro b
    by_cases hb : τ b = a
    · simp [σ', hb]
    · simp only [σ', Perm.coe_mul, Function.comp_apply, Equiv.optionCongr_apply, Option.map_some, hb,
        if_false]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hb)]
  have h1 : σ' none = some a := by simp [σ']
  have hs : ∀ b, σ'.SameCycle (some b) (some (τ b)) := by
    intro b
    by_cases hb : τ b = a
    · have : some (τ b) = σ' (σ' (some b)) := by rw [h2, if_pos hb, h1, hb]
      rw [this]
      exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    · have : some (τ b) = σ' (some b) := by rw [h2, if_neg hb]
      rw [this]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  let g : Option α → α := fun u => u.getD a
  have hg : ∀ u, τ.SameCycle (g u) (g (σ' u)) := by
    intro u
    cases u with
    | none => rw [h1]; exact Perm.SameCycle.refl _ _
    | some b =>
      rw [h2]
      by_cases hb : τ b = a
      · simp only [g, hb, if_true, Option.getD_none, Option.getD_some]
        rw [← hb]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · simp only [g, hb, if_false, Option.getD_some]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hu : ∀ u, σ'.SameCycle u (some (g u)) := by
    intro u
    cases u with
    | none => simp only [g, Option.getD_none]; rw [← h1]
              exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    | some b => exact Perm.SameCycle.refl _ _
  let f : Quotient (Perm.SameCycle.setoid σ') → Quotient (Perm.SameCycle.setoid τ) :=
    Quotient.map g (fun u v huv => L1 σ' τ g hg huv)
  apply (Nat.card_eq_of_bijective f _).symm
  constructor
  · intro q1 q2 h12
    induction q1 using Quotient.inductionOn with
    | h u =>
    induction q2 using Quotient.inductionOn with
    | h v =>
      have := Quotient.exact h12
      apply Quotient.sound
      exact ((hu u).trans (L1 τ σ' some hs this)).trans (hu v).symm
  · intro q
    induction q using Quotient.inductionOn with
    | h b => exact ⟨Quotient.mk _ (some b), rfl⟩


theorem nc_conj {α β : Type} (e : α ≃ β) (σ : Perm α) : nc (e.permCongr σ) = nc σ := by
  unfold nc
  set σ'' := e.permCongr σ
  have hap : ∀ u, σ'' (e u) = e (σ u) := by intro u; simp [σ'', Equiv.permCongr_apply]
  have hh : ∀ u, σ''.SameCycle (e u) (e (σ u)) := by
    intro u; rw [← hap]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hh' : ∀ w, σ.SameCycle (e.symm w) (e.symm (σ'' w)) := by
    intro w
    have : e.symm (σ'' w) = σ (e.symm w) := by simp [σ'', Equiv.permCongr_apply]
    rw [this]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  let f : Quotient (Perm.SameCycle.setoid σ) → Quotient (Perm.SameCycle.setoid σ'') :=
    Quotient.map e (fun u v huv => L1 σ σ'' e hh huv)
  apply (Nat.card_eq_of_bijective f _).symm
  constructor
  · intro q1 q2 h12
    induction q1 using Quotient.inductionOn with
    | h u =>
    induction q2 using Quotient.inductionOn with
    | h v =>
      have := L1 σ'' σ e.symm hh' (Quotient.exact h12)
      simp only [Equiv.symm_apply_apply] at this
      exact Quotient.sound this
  · intro q
    induction q using Quotient.inductionOn with
    | h y => exact ⟨Quotient.mk _ (e.symm y), by simp [f]⟩

theorem S_equiv {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (z : ℝ) :
    ∑ σ : Perm α, z ^ nc σ = ∑ σ : Perm β, z ^ nc σ :=
  Fintype.sum_equiv (e.permCongr) _ _ (fun σ => by rw [nc_conj])

theorem S_option {α : Type} [Fintype α] [DecidableEq α] (z : ℝ) :
    ∑ σ : Perm (Option α), z ^ nc σ = (z + Fintype.card α) * ∑ σ : Perm α, z ^ nc σ := by
  rw [← (Perm.decomposeOption).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Perm.decomposeOption_symm_apply, Equiv.swap_self]
  have h0 : ∀ τ : Perm α, nc ((Equiv.refl (Option α)) * Equiv.optionCongr τ) = nc τ + 1 := by
    intro τ
    rw [show (Equiv.refl (Option α)) * Equiv.optionCongr τ = (Equiv.optionCongr τ : Perm (Option α))
      from one_mul _]
    exact nc_none τ
  simp only [h0, nc_some, pow_succ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_comm z]

theorem S_fin (z : ℝ) : ∀ n : ℕ, ∑ σ : Perm (Fin n), z ^ nc σ = ∏ i : Fin n, (z + i) := by
  intro n
  induction n with
  | zero =>
    have : nc (1 : Perm (Fin 0)) = 0 := by
      unfold nc
      have : IsEmpty (Quotient (Perm.SameCycle.setoid (1 : Perm (Fin 0)))) :=
        ⟨fun q => Quotient.inductionOn q (fun x => x.elim0)⟩
      exact Nat.card_of_isEmpty
    simp [this]
  | succ n ih =>
    rw [S_equiv (finSuccEquiv n), S_option, ih, Fin.prod_univ_castSucc]
    simp [Fintype.card_fin]
    ring


open OMA.S_mo_306904 in
theorem card_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = nc σ := by
  classical
  simp only [mergedParts, Multiset.card_map, Finset.card_val, Finset.card_univ, nc]
  exact @Fintype.card_eq_nat_card _ (Fintype.ofFinite _)


open OMA.S_mo_306904 in
theorem merged_part {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∃ b : Nat.Partition (∑ i, a i), b.parts = mergedParts a σ := by
  classical
  refine ⟨⟨mergedParts a σ, ?_, ?_⟩, rfl⟩
  · intro x hx
    simp only [mergedParts, Multiset.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    induction c using Quotient.inductionOn with
    | h i0 =>
      refine lt_of_lt_of_le (ha i0) ?_
      refine le_trans (le_of_eq (if_pos rfl).symm) (Finset.single_le_sum
        (f := fun i => if Quotient.mk (Perm.SameCycle.setoid σ) i =
          Quotient.mk (Perm.SameCycle.setoid σ) i0 then a i else 0)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i0))
  · simp only [mergedParts]
    rw [← Finset.sum_eq_multiset_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp

open OMA.S_mo_306904 in
theorem key {m : ℕ} (a : Fin m → ℕ) (z : ℝ) (_hz : 0 < z) (b : Multiset ℕ) :
    |coefficient a b| * z ^ b.card =
      (∑ σ : Perm (Fin m), if mergedParts a σ = b then z ^ nc σ else 0) / labelingFactor a := by
  have hL : (0:ℝ) < labelingFactor a := by
    have : 0 < labelingFactor a := Finset.prod_pos (fun j _ => Nat.factorial_pos _)
    exact_mod_cast this
  simp only [coefficient]
  have hs : (∑ σ : Perm (Fin m), if mergedParts a σ = b then
      (-1 : ℝ) ^ (m - Nat.card (Cycles σ)) else 0) =
      (-1 : ℝ) ^ (m - b.card) * ∑ σ : Perm (Fin m), if mergedParts a σ = b then (1:ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h : mergedParts a σ = b
    · rw [if_pos h, if_pos h, ← h, card_merged, mul_one]; rfl
    · rw [if_neg h, if_neg h, mul_zero]
  rw [hs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Finset.sum_nonneg (fun σ _ => by split_ifs <;> norm_num)), abs_of_pos hL,
    div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases h : mergedParts a σ = b
  · rw [if_pos h, if_pos h, one_mul, ← h, card_merged]
  · rw [if_neg h, if_neg h, zero_mul]

open OMA.S_mo_306904 in
theorem final : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  rw [Finset.sum_congr rfl (fun b _ => key a z hz b.parts), ← Finset.sum_div, Finset.sum_comm,
    ← S_fin z m]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  obtain ⟨b0, hb0⟩ := merged_part a ha σ
  rw [Finset.sum_eq_single b0]
  · rw [if_pos hb0.symm]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Nat.Partition.ext (h.symm.trans hb0.symm))
  · intro h; exact absurd (Finset.mem_univ b0) h

end OMA.W269

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := OMA.W269.final
