import OMAStatements.S_mo_353561_c2
import Mathlib

namespace Dih353561

open DihedralGroup

theorem rpow {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup n) V) (v : V) (ζ : ℂ) (hv : ρ (r 1) v = ζ • v) :
    ∀ k : ℕ, ρ (r (k : ZMod n)) v = ζ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have : (r ((k + 1 : ℕ) : ZMod n) : DihedralGroup n) = r 1 * r (k : ZMod n) := by
      rw [r_mul_r]; push_cast; ring_nf
    rw [this, map_mul, Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

end Dih353561

open DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_353561_c2.main := by
  intro n _ V _ _ _ ρ hirr
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subrepresentation.ext (Subsingleton.elim _ _))
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue (ρ (r 1))
  obtain ⟨v, hv⟩ := hζ.exists_hasEigenvector
  have hv1 : ρ (r 1) v = ζ • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hrk := Dih353561.rpow ρ v ζ hv1
  have hri : ∀ i : ZMod n, ∃ c : ℂ, ρ (r i) v = c • v := fun i =>
    ⟨ζ ^ i.val, by rw [← hrk, ZMod.natCast_zmod_val]⟩
  have hzn : ζ ^ n = 1 := by
    have := hrk n
    rw [ZMod.natCast_self, ← one_def, map_one, Module.End.one_apply] at this
    have h2 : (ζ ^ n - 1) • v = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv0
  set w := ρ (sr 0) v with hw
  have mul_ap : ∀ (g h : DihedralGroup n) (x : V), ρ (g * h) x = ρ g (ρ h x) := fun g h x => by
    rw [map_mul, Module.End.mul_apply]
  set W := Submodule.span ℂ ({v, w} : Set V) with hW
  have vW : v ∈ W := Submodule.subset_span (by simp)
  have wW : w ∈ W := Submodule.subset_span (by simp)
  have inv : ∀ (g : DihedralGroup n) ⦃x : V⦄, x ∈ W → ρ g x ∈ W := by
    intro g x hx
    have hS : ({v, w} : Set V) ⊆ W.comap (ρ g) := by
      intro y hy
      rcases hy with rfl | rfl
      · show ρ g y ∈ W
        rcases g with i | i
        · obtain ⟨c, hc⟩ := hri i
          rw [hc]; exact W.smul_mem c vW
        · rw [show (sr i : DihedralGroup n) = sr 0 * r i by rw [sr_mul_r, zero_add], mul_ap]
          obtain ⟨c, hc⟩ := hri i
          rw [hc, map_smul]; exact W.smul_mem c wW
      · show ρ g (ρ (sr 0) v) ∈ W
        rw [← mul_ap]
        rcases g with i | i
        · rw [r_mul_sr, show (sr (0 - i) : DihedralGroup n) = sr 0 * r (-i) by rw [sr_mul_r]; ring_nf,
            mul_ap]
          obtain ⟨c, hc⟩ := hri (-i)
          rw [hc, map_smul]; exact W.smul_mem c wW
        · rw [sr_mul_sr]
          obtain ⟨c, hc⟩ := hri (0 - i)
          rw [hc]; exact W.smul_mem c vW
    exact (Submodule.span_le.mpr hS) hx
  have hWtop : W = ⊤ := by
    let S : Subrepresentation ρ := ⟨W, inv⟩
    rcases hirr.eq_bot_or_eq_top S with h | h
    · exfalso
      have : v ∈ (S.toSubmodule) := vW
      rw [h] at this
      exact hv0 ((Submodule.mem_bot ℂ).mp this)
    · exact congrArg Subrepresentation.toSubmodule h
  refine ⟨v, ζ, hv0, hzn, hv1, ?_, ?_, hWtop, ?_⟩
  · rw [← mul_ap, r_mul_sr, show (sr (0 - 1) : DihedralGroup n) = sr 0 * r ((n - 1 : ℕ) : ZMod n) by
      rw [sr_mul_r]
      congr 1
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), ZMod.natCast_self]
      push_cast; ring, mul_ap, hrk, map_smul]
  · rw [← mul_ap, sr_mul_sr, sub_zero, ← one_def, map_one, Module.End.one_apply]
  · have hr : Set.range ![v, w] = ({v, w} : Set V) := by
      ext x; simp [eq_comm]; exact or_comm
    have := finrank_range_le_card (R := ℂ) ![v, w]
    rw [hr, Set.finrank, ← hW, hWtop, finrank_top] at this
    simpa using this
