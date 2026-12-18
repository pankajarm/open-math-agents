import OMAStatements.S_mo_60219
import Mathlib
-- Credit: @pankajarm

namespace OMA.X60219

open OMA.S_mo_60219

theorem subsets_fin2 (I : Finset (Fin 2)) :
    I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  revert I; decide

theorem not_dvd_small (q : ℕ) (z : ℤ) (hz : z ≠ 0) (hq : z.natAbs < q) : ¬ (q : ℤ) ∣ z := by
  intro h
  rw [Int.natCast_dvd] at h
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) h
  omega

theorem disproof' : ¬ (∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ,
          SumNoVanish x → (∀ i, IsSUnit S (x i)) →
            C ^ (-((n : ℝ) ^ k)) * Height S x ^ (1 - δ) < SumNorm S x) := by
  rintro ⟨C, k, δ, hC, hk, hδ, hδ1, H⟩
  set M : ℕ := ⌈C ^ (1 / (1 - δ))⌉₊ + 2 with hM
  have hM2 : 2 ≤ M := by omega
  set S : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime with hS
  set x : Fin 2 → ℚ := ![(M : ℤ), (1 - (M : ℤ) : ℤ)] with hx
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hx0 : x 0 = ((M : ℤ) : ℚ) := rfl
  have hx1 : x 1 = ((1 - (M : ℤ) : ℤ) : ℚ) := rfl
  have hsum : (∑ i ∈ Finset.univ, x i) = 1 := by
    rw [Fin.sum_univ_two, hx0, hx1]; push_cast; ring
  have hnv : SumNoVanish x := by
    intro I hI
    rcases subsets_fin2 I with h | h | h | h
    · subst h; simp at hI
    · subst h; rw [Finset.sum_singleton, hx0]; norm_cast
    · subst h; rw [Finset.sum_singleton, hx1]
      have : (1 : ℤ) - (M : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    · subst h
      have : (∑ i ∈ ({0, 1} : Finset (Fin 2)), x i) = ∑ i ∈ Finset.univ, x i := rfl
      rw [this, hsum]; norm_num
  have hunit : ∀ i, IsSUnit S (x i) := by
    intro i q hq hqS
    have : Fact q.Prime := ⟨hq⟩
    have hqM : M < q := by
      by_contra hcon
      exact hqS (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩)
    fin_cases i
    · show padicNorm q (x 0) = 1
      rw [hx0, padicNorm.int_eq_one_iff]
      exact not_dvd_small q _ (by omega) (by omega)
    · show padicNorm q (x 1) = 1
      rw [hx1, padicNorm.int_eq_one_iff]
      exact not_dvd_small q _ (by omega) (by omega)
  have hN : SumNorm S x = 1 := by
    unfold SumNorm
    rw [hsum]; simp
  have hHt : (M : ℝ) ≤ Height S x := by
    unfold Height
    have h1 : (M : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i => |(x i : ℝ)| := by
      refine le_trans ?_ (Finset.le_sup' (fun i => |(x i : ℝ)|) (Finset.mem_univ 0))
      simp [hx0]
    have h2 : (1 : ℝ) ≤ ∏ p ∈ S, (Finset.univ.sup' Finset.univ_nonempty
        fun i => (padicNorm p (x i) : ℝ)) := by
      have : (∏ p ∈ S, (1 : ℝ)) = 1 := Finset.prod_const_one
      rw [← this]
      apply Finset.prod_le_prod
      · intros; norm_num
      · intro p hp
        have hpp := hSp p hp
        have : Fact p.Prime := ⟨hpp⟩
        by_cases hd : (p : ℤ) ∣ (M : ℤ)
        · refine le_trans ?_ (Finset.le_sup' (fun i => (padicNorm p (x i) : ℝ))
            (Finset.mem_univ 1))
          have : padicNorm p (x 1) = 1 := by
            rw [hx1, padicNorm.int_eq_one_iff]
            intro h2
            have h3 : (p : ℤ) ∣ 1 := by
              have := dvd_add h2 hd
              simpa using this
            have := Int.eq_one_of_dvd_one (by positivity) h3
            norm_cast at this
            exact hpp.one_lt.ne' this
          simp [this]
        · refine le_trans ?_ (Finset.le_sup' (fun i => (padicNorm p (x i) : ℝ))
            (Finset.mem_univ 0))
          have : padicNorm p (x 0) = 1 := by
            rw [hx0, padicNorm.int_eq_one_iff]; exact hd
          simp [this]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  have key := H S hSp 1 le_rfl x hnv hunit
  rw [hN] at key
  simp only [Nat.cast_one, Real.one_rpow, Real.rpow_neg_one] at key
  have hpos : 0 < 1 - δ := by linarith
  have hc1 : C ^ (1 / (1 - δ)) ≤ (M : ℝ) := by
    have := Nat.le_ceil (C ^ (1 / (1 - δ)))
    have h2 : ((⌈C ^ (1 / (1 - δ))⌉₊ : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [hM]; push_cast; linarith
    linarith
  have hc2 : C ≤ Height S x ^ (1 - δ) := by
    have e : C = (C ^ (1 / (1 - δ))) ^ (1 - δ) := by
      rw [← Real.rpow_mul hC.le, one_div_mul_cancel hpos.ne', Real.rpow_one]
    calc C = (C ^ (1 / (1 - δ))) ^ (1 - δ) := e
      _ ≤ Height S x ^ (1 - δ) :=
        Real.rpow_le_rpow (by positivity) (le_trans hc1 hHt) hpos.le
  have : 1 ≤ C⁻¹ * Height S x ^ (1 - δ) := by
    rw [le_inv_mul_iff₀ hC]; linarith
  linarith

end OMA.X60219

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60219.main) := OMA.X60219.disproof'
