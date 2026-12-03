import OMAStatements.S_mo_392341
import Mathlib

theorem OMA.W289.part1 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hne : ∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) :
    (∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B) ↔
      ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0 := by
  constructor
  · rintro ⟨B, hB⟩ ⟨d, hd0, hd⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd0
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x0 hx0 j)
    set t : ℤ := B + |x0 j| + 1 with ht_def
    have ht : 0 ≤ t := by have := abs_nonneg (x0 j); omega
    have hfeas : ∀ i, (∑ k, A i k * (x0 k + t * d k)) ≤ b i := by
      intro i
      have e : (∑ k, A i k * (x0 k + t * d k)) = (∑ k, A i k * x0 k) + t * ∑ k, A i k * d k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      nlinarith [hx0 i, hd i]
    have h1 := hB (fun k => x0 k + t * d k) hfeas j
    have h2 := abs_sub (x0 j + t * d j) (x0 j)
    have h3 : |x0 j + t * d j - x0 j| = t * |d j| := by
      rw [show x0 j + t * d j - x0 j = t * d j by ring, abs_mul, abs_of_nonneg ht]
    have h4 : 1 ≤ |d j| := Int.one_le_abs (by simpa using hj)
    nlinarith
  · intro hnd
    by_contra hB
    push Not at hB
    have hinf : {x : Fin n → ℤ | ∀ i, (∑ j, A i j * x j) ≤ b i}.Infinite := by
      intro hfin
      obtain ⟨B, hB'⟩ := (hfin.image (fun x => ∑ j, |x j|)).bddAbove
      obtain ⟨x, hx, j, hj⟩ := hB B
      have h1 := hB' ⟨x, hx, rfl⟩
      have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ j)
      simp only at h1
      linarith
    let f := hinf.natEmbedding
    let s : (Fin n → ℤ) → (Fin m → ℕ) := fun x i => (b i - ∑ j, A i j * x j).toNat
    obtain ⟨k, l, hkl, hle⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)) (fun k => s (f k).1)
    apply hnd ⟨(f l).1 - (f k).1, ?_, ?_⟩
    · intro h
      have : (f l).1 = (f k).1 := sub_eq_zero.mp h
      exact hkl.ne (f.injective (Subtype.ext this)).symm
    · intro i
      have h1 := hle i
      have hk := (f k).2 i
      have hl := (f l).2 i
      simp only [s] at h1
      have e : (∑ j, A i j * ((f l).1 - (f k).1) j) =
          (∑ j, A i j * (f l).1 j) - ∑ j, A i j * (f k).1 j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_sub]
      rw [e]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨fun m n A b hne => OMA.W289.part1 m n A b hne, fun B => ?_⟩
  refine ⟨Matrix.of fun i _ => if i = 0 then 1 else -1, ![|B| + 1, -(|B| + 1)],
    fun _ => |B| + 1, fun y => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext j
    fin_cases j
    simp
    omega
  · subst h
    intro i
    fin_cases i <;> simp
  · show B < |(|B| + 1)|
    have := abs_nonneg B
    have := le_abs_self B
    rw [abs_of_nonneg (by omega)]
    omega
