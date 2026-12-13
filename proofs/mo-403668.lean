import OMAStatements.S_mo_403668
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_403668

noncomputable def x214w8_rk {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => x k < x j)).card

theorem x214w8_rk_lt {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : x214w8_rk x j < n := by
  have h : Finset.univ.filter (fun k => x k < x j) ⊂ Finset.univ :=
    Finset.filter_ssubset.mpr ⟨j, Finset.mem_univ _, lt_irrefl _⟩
  simpa [x214w8_rk] using Finset.card_lt_card h

theorem x214w8_rk_mono {n : ℕ} (x : Fin n → ℝ) (j j' : Fin n) (h : x j < x j') :
    x214w8_rk x j < x214w8_rk x j' := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [h], by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h

theorem x214w8_rk_inj {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    Function.Injective (x214w8_rk x) := by
  intro j j' h
  rcases lt_trichotomy (x j) (x j') with h1 | h1 | h1
  · exact absurd h (x214w8_rk_mono x j j' h1).ne
  · exact hx h1
  · exact absurd h (x214w8_rk_mono x j' j h1).ne'

noncomputable def x214w8_rf {n : ℕ} (x : Fin n → ℝ) : Fin n → Fin n := fun j => ⟨x214w8_rk x j, x214w8_rk_lt x j⟩

theorem x214w8_rf_inj {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    Function.Injective (x214w8_rf x) := by
  intro j j' h
  apply x214w8_rk_inj x hx
  have := congrArg Fin.val h
  exact this

noncomputable def x214w8_A {n : ℕ} (x : Config n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if x214w8_rk x.1 j = (i : ℕ) then 1 else 0

noncomputable def x214w8_P {n : ℕ} (x : Config n) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (x214w8_rf x.1)
      (Finite.injective_iff_bijective.mp (x214w8_rf_inj x.1 x.2))).symm

theorem x214w8_A_eq {n : ℕ} (x : Config n) :
    x214w8_A x = Equiv.Perm.permMatrix ℂ (x214w8_P x) := by
  unfold x214w8_P
  ext i j
  simp only [x214w8_A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, Equiv.ofBijective_apply]
  have : (i = x214w8_rf x.1 j) ↔ x214w8_rk x.1 j = (i : ℕ) := by
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h.symm
  by_cases h : x214w8_rk x.1 j = (i : ℕ)
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

theorem x214w8_rk_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    x214w8_rk (fun i => x (σ⁻¹ i)) j = x214w8_rk x (σ⁻¹ j) := by
  unfold x214w8_rk
  apply Finset.card_bij (fun k _ => σ⁻¹ k)
  · intro k hk
    simpa using hk
  · intro a _ b _ h
    exact (σ⁻¹).injective h
  · intro b hb
    refine ⟨σ b, ?_, ?_⟩
    · simpa using hb
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_403668.main := by
  intro n _
  refine ⟨x214w8_A, ?_, ?_, ?_⟩
  · intro x
    rw [x214w8_A_eq, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (x214w8_P x)) with h | h <;>
      rw [h] <;> simp
  · intro σ x
    funext i j
    simp only [x214w8_A]
    rw [x214w8_rk_perm]
  · intro x
    refine ⟨{y | ∀ i j, x.1 i < x.1 j → y.1 i < y.1 j}, ?_, ?_, ?_⟩
    · have : {y : Config n | ∀ i j, x.1 i < x.1 j → y.1 i < y.1 j} =
          ⋂ i, ⋂ j, {y : Config n | x.1 i < x.1 j → y.1 i < y.1 j} := by
        ext y; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases hij : x.1 i < x.1 j
      · simp only [hij, true_implies]
        exact isOpen_lt ((continuous_apply i).comp continuous_subtype_val)
          ((continuous_apply j).comp continuous_subtype_val)
      · simp [hij]
    · intro i j h; exact h
    · intro y hy
      funext i j
      simp only [x214w8_A]
      have : x214w8_rk y.1 j = x214w8_rk x.1 j := by
        unfold x214w8_rk
        congr 1
        apply Finset.filter_congr
        intro k _
        constructor
        · intro hk
          rcases lt_trichotomy (x.1 k) (x.1 j) with h1 | h1 | h1
          · exact h1
          · exact absurd (x.2 h1 ▸ hk) (lt_irrefl _)
          · exact absurd (hy j k h1) (not_lt.mpr hk.le)
        · exact hy k j
      rw [this]
