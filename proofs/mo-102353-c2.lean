import OMAStatements.S_mo_102353_c2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_102353_c2
open Representation Finset

private lemma centralTerm {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (g : G) (hg : g ∈ Subgroup.center G) :
    ρ.character g * ρ.character g⁻¹ = (Module.finrank ℂ V : ℂ)^2 := by
  let A : IntertwiningMap ρ ρ := ⟨ρ g, by
    intro h
    change ρ g * ρ h = ρ h * ρ g
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hg h)]⟩
  obtain ⟨c,hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective A
  have hgc : ρ g = c • (1 : Module.End ℂ V) :=
    congrArg IntertwiningMap.toLinearMap hc.symm
  have hmul (x : G) : ρ.character (g*x) = c * ρ.character x := by
    unfold Representation.character
    rw [map_mul, hgc, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  have h1 := hmul 1
  have h2 := hmul g⁻¹
  rw [mul_one, char_one] at h1
  rw [mul_inv_cancel, char_one] at h2
  rw [h1, mul_comm c, mul_assoc, ← h2, sq]

theorem OMA.solution : type_of% @OMA.S_mo_102353_c2.main := by
  classical
  intro n hn H _ hi
  let := Fintype.ofFinite H
  let ρ := defining H
  let : ρ.IsIrreducible := hi
  have hpos : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hpos
  let f : H → ℝ := fun g => Complex.normSq (ρ.character g)
  have htr (g : H) : ρ.character g = g.val.val.trace := Matrix.trace_toLin'_eq _
  have hf (g : H) : (f g : ℂ) = ρ.character g * ρ.character g⁻¹ := by
    have hx : ρ.character g⁻¹ = star (ρ.character g) := by
      rw [htr, htr]
      exact Matrix.trace_conjTranspose _
    rw [hx]
    exact (Complex.mul_conj _).symm
  have hsum : ∑ g, f g = (Nat.card H : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [hf]
    have h := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
    rw [IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at h
    have he := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) h
    simpa only [mul_inv_cancel_left₀ hpos, mul_one] using he
  have centerSum : ∑ g : H with g ∈ Subgroup.center H, f g =
      (Nat.card (Subgroup.center H) : ℝ) * (n:ℝ)^2 := by
    have he (g : H) (hg : g ∈ Subgroup.center H) : f g = (n:ℝ)^2 := by
      apply Complex.ofReal_injective
      rw [hf, centralTerm ρ g hg, Module.finrank_pi, Fintype.card_fin,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [Finset.sum_congr rfl (fun g hg => he g (Finset.mem_filter.mp hg).2),
      Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype (fun g : H => g ∈ Subgroup.center H)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun g : H => g ∈ Subgroup.center H),
    centerSum] at hsum
  have hle : Nat.card (Subgroup.center H) * n^2 ≤ Nat.card H := by
    have hle' := (le_add_of_nonneg_right
      (Finset.sum_nonneg (s := {g : H | g ∉ Subgroup.center H}) (f := f)
        fun _ _ => Complex.normSq_nonneg _)).trans hsum.le
    exact_mod_cast hle'
  refine ⟨hle, ?_, fun C hC => Nat.le_of_mul_le_mul_right (hle.trans hC) (pow_pos hn _)⟩
  have hz : (Nat.card (Subgroup.center H) : ℝ) * (n:ℝ)^2 = (Nat.card H : ℝ) ↔
      ∑ g : H with g ∉ Subgroup.center H, f g = 0 := by
    rw [← hsum, eq_comm, add_eq_left]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun g _ => show 0 ≤ f g from Complex.normSq_nonneg _)] at hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Complex.normSq_eq_zero, htr] at hz
  exact_mod_cast hz
