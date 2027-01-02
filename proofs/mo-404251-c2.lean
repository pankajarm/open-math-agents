import OMAStatements.S_mo_404251_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_404251_c2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def diff (b : F) : V F
  | none => -1
  | some t => if t = b then 1 else 0

private theorem constants (v : V F) :
    aug (center v) ∧ (aug v → center v = v) ∧
    (center v = 0 ↔ ∃ c : ℂ, ∀ x, v x = c) ∧
    ∀ e : Equiv.Perm (Option F), center (v ∘ e) = center v ∘ e := by
  have hc : (Fintype.card (Option F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have hc' : (Fintype.card F : ℂ) + 1 ≠ 0 := by simpa using hc
  unfold aug
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [center, Finset.sum_sub_distrib, nsmul_eq_mul]
    field_simp <;> simp
  · intro h
    funext x
    simp [center, h]
  · constructor
    · intro h
      exact ⟨_, fun x => sub_eq_zero.mp (congrFun h x)⟩
    · rintro ⟨c, h⟩
      funext x
      simp [center, h, nsmul_eq_mul]
      field_simp <;> simp
  · intro e
    funext x
    simp [center, Equiv.sum_comp]

theorem OMA.solution : type_of% @OMA.S_mo_404251_c2.main := by
  intro F hF hfin hdec
  refine ⟨⟨diff 0, ?_, ?_⟩, constants, ?_⟩
  · simp [aug, Fintype.sum_option, diff]
  · intro h
    have := congrFun h none
    simp [diff] at this
  intro W hW hT hJ hx
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ W, v none ≠ 0 := by
    obtain ⟨z, hz, hz0⟩ := hx
    by_cases h : z none = 0
    · have ex : ∃ b, z (some b) ≠ 0 := by
        by_contra! hh
        apply hz0
        funext x
        cases x
        · exact h
        · exact hh _
      obtain ⟨b, hb⟩ := ex
      exact ⟨_, hJ _ (hT z hz b), by simpa [weyl, translate] using hb⟩
    · exact ⟨z, hz, h⟩
  let w : V F := ∑ b : F, v ∘ translate b
  have hw : w ∈ W := W.sum_mem fun b _ => hT v hv b
  have winf : w none = Fintype.card F * v none := by
    simp [w, Finset.sum_apply, translate, nsmul_eq_mul]
  have wfin (t : F) : w (some t) = -v none := by
    have ht := hW v hv
    rw [aug, Fintype.sum_option] at ht
    have es : (∑ b, v (some (t + b))) = ∑ b, v (some b) :=
      Equiv.sum_comp (Equiv.addLeft t) (fun b => v (some b))
    simp only [w, Finset.sum_apply, Function.comp_apply, translate, Option.map_some]
    rw [es]
    exact eq_neg_of_add_eq_zero_right ht
  let a := ((Fintype.card F : ℂ) + 1) * v none
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (Fintype.card F)) hv0
  have hd : a • diff (0 : F) = w ∘ weyl - w := by
    funext x
    cases x with
    | none =>
      simp [weyl, diff, winf, wfin, a]
      ring
    | some t =>
      by_cases h : t = 0
      · simp [h, weyl, diff, winf, wfin, a]
        ring
      · simp [weyl, diff, wfin, h]
  have hd0 : diff (0 : F) ∈ W := by
    have hm : a • diff (0 : F) ∈ W := hd.symm ▸ W.sub_mem (hJ _ hw) hw
    simpa [smul_smul, ha] using W.smul_mem a⁻¹ hm
  have hdb (b : F) : diff b ∈ W := by
    have he : diff b = diff 0 ∘ translate (-b) := by
      funext x
      cases x <;> simp [diff, translate, ← sub_eq_add_neg, sub_eq_zero]
    rw [he]
    exact hT _ hd0 _
  intro y hy
  have rep : y = ∑ b : F, y (some b) • diff b := by
    funext x
    cases x with
    | none =>
      rw [aug, Fintype.sum_option] at hy
      simpa [Finset.sum_apply, diff] using eq_neg_of_add_eq_zero_left hy
    | some t => simp [Finset.sum_apply, diff]
  rw [rep]
  exact W.sum_mem fun b _ => W.smul_mem _ (hdb b)
