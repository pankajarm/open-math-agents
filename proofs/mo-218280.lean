import OMAStatements.S_mo_218280
import Mathlib

namespace OMA.W261

open OMA.S_mo_218280

def bnd (ρ : LevelDistance) (n : ℕ) : ℕ :=
  (Finset.univ : Finset ({p : DyckWord // p.semilength = n} × {p : DyckWord // p.semilength = n})).sup
    (fun pq => ρ.dist pq.1.1 pq.2.1)

lemma le_bnd (ρ : LevelDistance) (x z : DyckWord) (hxz : x.semilength = z.semilength) :
    ρ.dist x z ≤ bnd ρ x.semilength := by
  unfold bnd
  exact Finset.le_sup (f := fun pq : {p : DyckWord // p.semilength = x.semilength} ×
      {p : DyckWord // p.semilength = x.semilength} => ρ.dist pq.1.1 pq.2.1)
    (Finset.mem_univ (⟨⟨x, rfl⟩, ⟨z, hxz.symm⟩⟩ :
      {p : DyckWord // p.semilength = x.semilength} × {p : DyckWord // p.semilength = x.semilength}))

noncomputable def pen (x : DyckWord) : ℝ := 1 / ((depth x : ℝ) + 1)

lemma pen_pos (x : DyckWord) : 0 < pen x := by unfold pen; positivity

lemma pen_le_one (x : DyckWord) : pen x ≤ 1 := by
  unfold pen
  rw [div_le_one (by positivity)]
  have : (0:ℝ) ≤ depth x := Nat.cast_nonneg _
  linarith

lemma pen_lt (y z : DyckWord) (h : depth z < depth y) : pen y < pen z := by
  unfold pen
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (depth z : ℝ) < depth y := by exact_mod_cast h
  linarith

noncomputable def dd (ρ : LevelDistance) (x y : DyckWord) : ℝ :=
  if x.semilength = y.semilength then (ρ.dist x y : ℝ)
  else (bnd ρ x.semilength : ℝ) + (bnd ρ y.semilength : ℝ) + pen x + pen y

lemma one_le_of_ne (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength = y.semilength)
    (hne : x ≠ y) : (1:ℝ) ≤ ρ.dist x y := by
  have : ρ.dist x y ≠ 0 := fun h0 => hne (ρ.eq_of_zero x y h h0)
  have : 1 ≤ ρ.dist x y := Nat.one_le_iff_ne_zero.mpr this
  exact_mod_cast this

lemma pen_tri (ρ : LevelDistance) (x y : DyckWord) (h : x.semilength = y.semilength) :
    pen x ≤ (ρ.dist x y : ℝ) + pen y := by
  by_cases hxy : x = y
  · subst hxy; rw [ρ.self]; simp
  · have := one_le_of_ne ρ x y h hxy
    have := pen_le_one x
    have := pen_pos y
    linarith

end OMA.W261

open OMA.S_mo_218280 OMA.W261 in
theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  have hB : ∀ n, (0:ℝ) ≤ (bnd ρ n : ℝ) := fun n => Nat.cast_nonneg _
  have h6 : ∀ x y z : DyckWord, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      depth z < depth y → dd ρ x y < dd ρ x z := by
    intro x y z hxy hyz hd
    have hxz : x.semilength ≠ z.semilength := hyz ▸ hxy
    simp only [dd, if_neg hxz, hyz]
    have := pen_lt y z hd
    linarith
  refine ⟨dd ρ, ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
  · intro x y
    unfold dd
    split_ifs
    · exact Nat.cast_nonneg _
    · have := pen_pos x; have := pen_pos y; have := hB x.semilength; have := hB y.semilength
      linarith
  · intro x y
    constructor
    · intro h0
      unfold dd at h0
      split_ifs at h0 with hl
      · exact ρ.eq_of_zero x y hl (by exact_mod_cast h0)
      · have := pen_pos x; have := pen_pos y; have := hB x.semilength; have := hB y.semilength
        linarith
    · rintro rfl
      simp [dd, ρ.self]
  · intro x y
    unfold dd
    by_cases hl : x.semilength = y.semilength
    · rw [if_pos hl, if_pos hl.symm, ρ.symm x y hl]
    · rw [if_neg hl, if_neg (Ne.symm hl)]
      ring
  · intro x y z
    have px := pen_pos x; have py := pen_pos y; have pz := pen_pos z
    have bx := hB x.semilength; have b_y := hB y.semilength; have bz := hB z.semilength
    unfold dd
    by_cases hxy : x.semilength = y.semilength <;> by_cases hyz : y.semilength = z.semilength
    · have hxz : x.semilength = z.semilength := hxy.trans hyz
      rw [if_pos hxz, if_pos hxy, if_pos hyz]
      exact_mod_cast ρ.triangle x y z hxy hyz
    · have hxz : x.semilength ≠ z.semilength := fun h => hyz (hxy.symm.trans h)
      rw [if_neg hxz, if_pos hxy, if_neg hyz, hxy]
      have := pen_tri ρ x y hxy
      linarith
    · have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
      rw [if_neg hxz, if_neg hxy, if_pos hyz, hyz]
      have := pen_tri ρ z y hyz.symm
      have := ρ.symm y z hyz
      have : (ρ.dist z y : ℝ) = ρ.dist y z := by exact_mod_cast this.symm
      linarith
    · by_cases hxz : x.semilength = z.semilength
      · rw [if_pos hxz, if_neg hxy, if_neg hyz]
        have := le_bnd ρ x z hxz
        have : (ρ.dist x z : ℝ) ≤ bnd ρ x.semilength := by exact_mod_cast this
        rw [← hxz]
        linarith
      · rw [if_neg hxz, if_neg hxy, if_neg hyz]
        linarith
  · intro x y h
    simp [dd, h]
  · have hs : singlePair.semilength = 1 := by simp [singlePair]
    have hn : nestedTriple.semilength = 3 := by simp [nestedTriple, singlePair]
    have hf : flatTriple.semilength = 3 := by simp [flatTriple, singlePair]
    have hd : depth flatTriple < depth nestedTriple := by decide
    exact h6 _ _ _ (by rw [hs, hn]; decide) (by rw [hn, hf]) hd
