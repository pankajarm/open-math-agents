import OMAStatements.S_mse_1141526_c2
import Mathlib

namespace V1Mse1141526

open OMA.S_mse_1141526_c2

theorem wordLength_le_one {G : Type} [Group G] (S : Finset G) (g : G) (hg : g ∈ S) :
    wordLength S g ≤ 1 :=
  Nat.sInf_le ⟨[g], rfl, by simp [hg], by simp⟩

def genZ : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1}

theorem len_bound (l : List (Multiplicative ℤ)) (hl : ∀ s ∈ l, s ∈ genZ ∨ s⁻¹ ∈ genZ) :
    (l.prod.toAdd).natAbs ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have ih' := ih (fun s hs => hl s (by simp [hs]))
    have ha1 : a.toAdd = 1 ∨ a.toAdd = -1 := by
      rcases ha with h | h
      · left; simp [genZ] at h; rw [h]; rfl
      · right; simp [genZ] at h
        have : a = (Multiplicative.ofAdd 1)⁻¹ := by rw [← h, inv_inv]
        rw [this]; rfl
    rw [List.prod_cons, toAdd_mul, List.length_cons]
    rcases ha1 with h | h <;> rw [h] <;> omega

theorem wordLength_Z (g : Multiplicative ℤ) : wordLength genZ g = g.toAdd.natAbs := by
  have hmem : g.toAdd.natAbs ∈ {n : ℕ | ∃ l : List (Multiplicative ℤ), l.length = n ∧
      (∀ s ∈ l, s ∈ genZ ∨ s⁻¹ ∈ genZ) ∧ l.prod = g} := by
    by_cases h0 : 0 ≤ g.toAdd
    · refine ⟨List.replicate g.toAdd.natAbs (Multiplicative.ofAdd 1), by simp, ?_, ?_⟩
      · intro s hs; left; rw [List.eq_of_mem_replicate hs]; simp [genZ]
      · rw [List.prod_replicate]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.natCast_natAbs, abs_of_nonneg h0]; ring
    · refine ⟨List.replicate g.toAdd.natAbs (Multiplicative.ofAdd (-1)), by simp, ?_, ?_⟩
      · intro s hs; right; rw [List.eq_of_mem_replicate hs]; simp [genZ]
      · rw [List.prod_replicate]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.natCast_natAbs, abs_of_neg (by omega)]; ring
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro n ⟨l, hl, hS, hp⟩
  rw [← hl, ← hp]; exact len_bound l hS

theorem dist_Z (g h : Multiplicative ℤ) :
    wordDist genZ g h = |(h.toAdd : ℝ) - g.toAdd| := by
  rw [wordDist, wordLength_Z, toAdd_mul, toAdd_inv, Nat.cast_natAbs]
  push_cast; ring_nf

theorem four_point (a b c d : ℝ) :
    min ((|a - b| + |a - d| - |d - b|) / 2) ((|a - c| + |a - d| - |d - c|) / 2) ≤
      (|a - b| + |a - c| - |c - b|) / 2 := by
  rw [min_le_iff]
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a - d) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (d - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (a - c) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (d - c) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  rcases abs_cases (c - b) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
  rw [h1, h2, h3, h4, h5, h6] <;>
  (by_contra hc; rw [not_or, not_le, not_le] at hc; linarith [hc.1, hc.2])

noncomputable def actZ : MulAction (Multiplicative ℤ) ℝ where
  smul g x := x + (g.toAdd : ℝ)
  one_smul x := by show x + ((1 : Multiplicative ℤ).toAdd : ℝ) = x; simp
  mul_smul g h x := by
    show x + ((g * h).toAdd : ℝ) = (x + (h.toAdd : ℝ)) + (g.toAdd : ℝ)
    rw [toAdd_mul]; push_cast; ring

end V1Mse1141526

open V1Mse1141526 OMA.S_mse_1141526_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_1141526_c2.main := by
  refine ⟨fun G _ _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := Fintype.ofFinite G
    refine ⟨Finset.univ, by simp, 2, fun w x y z => ?_⟩
    have hb : ∀ g h : G, 0 ≤ wordDist Finset.univ g h ∧ wordDist Finset.univ g h ≤ 1 := by
      intro g h
      refine ⟨Nat.cast_nonneg _, ?_⟩
      unfold wordDist; exact_mod_cast wordLength_le_one _ _ (Finset.mem_univ _)
    have := hb x w; have := hb y w; have := hb x y; have := hb x z; have := hb z w
    unfold gromovProduct
    have hm := min_le_left ((wordDist Finset.univ x w + wordDist Finset.univ z w -
      wordDist Finset.univ x z) / 2) ((wordDist Finset.univ y w + wordDist Finset.univ z w -
      wordDist Finset.univ y z) / 2)
    linarith
  · refine ⟨PUnit, inferInstance, inferInstance, ⟨inferInstance, fun x y => ⟨x, fun z => ?_⟩⟩,
      fun g => ?_, fun x => ⟨1, one_pos, Set.toFinite _⟩, Set.univ, isCompact_univ,
      fun x => ⟨1, Set.mem_univ _⟩⟩
    · simp
    · exact Isometry.of_dist_eq (fun x y => by simp)
  · refine ⟨genZ, ?_, 0, fun w x y z => ?_⟩
    · rw [eq_top_iff]; intro g _
      have : g = Multiplicative.ofAdd 1 ^ g.toAdd := by
        apply Multiplicative.toAdd.injective; rw [toAdd_zpow]; simp
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [genZ])) _
    · unfold gromovProduct
      simp only [dist_Z, sub_zero]
      exact four_point _ _ _ _
  · let _ := actZ
    have hs : ∀ (g : Multiplicative ℤ) (x : ℝ), g • x = x + (g.toAdd : ℝ) := fun _ _ => rfl
    refine ⟨ℝ, inferInstance, actZ, ⟨inferInstance, fun x y => ⟨(x + y) / 2, fun z => ?_⟩⟩,
      fun g => ?_, fun x => ⟨1, one_pos, ?_⟩, Set.Icc 0 1, isCompact_Icc, fun x => ?_⟩
    · simp only [Real.dist_eq, sq_abs]; nlinarith [sq_nonneg (x - y)]
    · exact Isometry.of_dist_eq (fun a b => by rw [hs, hs, Real.dist_eq, Real.dist_eq]; ring_nf)
    · apply ((Set.finite_Icc (-1 : ℤ) 1).image Multiplicative.ofAdd).subset
      rintro g ⟨y, hy, hgy⟩
      rw [hs, Metric.mem_ball, Real.dist_eq, abs_lt] at hgy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      refine ⟨g.toAdd, ?_, rfl⟩
      have h1 : ((g.toAdd : ℤ) : ℝ) < 2 := by linarith
      have h2 : (-2 : ℝ) < ((g.toAdd : ℤ) : ℝ) := by linarith
      have h1' : g.toAdd < 2 := by exact_mod_cast h1
      have h2' : -2 < g.toAdd := by exact_mod_cast h2
      exact ⟨by omega, by omega⟩
    · refine ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩
      rw [hs, toAdd_ofAdd]
      have := Int.fract_nonneg x; have := Int.fract_lt_one x
      rw [Int.fract] at *
      push_cast
      exact ⟨by linarith, by linarith⟩
