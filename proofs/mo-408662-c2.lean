import OMAStatements.S_mo_408662_c2
import Mathlib

namespace W408662

open Matrix Polynomial Finset
open scoped BigOperators ComplexConjugate
open OMA.S_mo_408662_c2

/-- The finite Fourier sum of a sample sequence. -/
noncomputable def transform (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range n, c j * z ^ j

/- The next three lemmas (spectrum of the Gram matrix of a cyclic Hankel matrix) follow the proof
of Genbox, upstream PR 33046, for the first clause of the former edition. -/

theorem periodic_pow {w : ℂ} {n : ℕ} (h : w ^ n = 1) (k : ℕ) :
    w ^ (k % n) = w ^ k := by
  calc
    w ^ (k % n) = w ^ (k % n) * (w ^ n) ^ (k / n) := by simp [h]
    _ = w ^ k := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Reindexing a Hankel row by cyclic translation conjugates the Fourier vector. -/
theorem row_transform {n : ℕ} [NeZero n] (c : ℕ → ℂ) (i : Fin n)
    (w : ℂ) (hw : w ^ n = 1) :
    (∑ j : Fin n, c (i + j).val * w ^ j.val) =
      conj (w ^ i.val) * transform n c w := by
  have hwn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (NeZero.ne n)
  have hi : conj (w ^ i.val) * w ^ i.val = 1 := by
    rw [Complex.conj_mul', norm_pow, hwn]
    simp
  calc
    _ = ∑ j : Fin n, conj (w ^ i.val) * (c (i + j).val * w ^ (i + j).val) := by
      apply Finset.sum_congr rfl
      intro j _
      have hpow : w ^ (i + j).val = w ^ i.val * w ^ j.val := by
        change w ^ ((i.val + j.val) % n) = _
        rw [periodic_pow hw, pow_add]
      rw [hpow]
      calc
        _ = (conj (w ^ i.val) * w ^ i.val) * (c (i + j).val * w ^ j.val) := by rw [hi, one_mul]
        _ = _ := by ring
    _ = conj (w ^ i.val) * ∑ j : Fin n, c j.val * w ^ j.val := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
    _ = _ := by
      unfold transform
      exact congrArg (fun v => conj (w ^ i.val) * v)
        (Fin.sum_univ_eq_sum_range (fun j => c j * w ^ j) n)

theorem gram_spectrum (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ n) :
    ((hankel n c)ᴴ * hankel n c).charpoly =
      ∏ i : Fin n, (X - C ((‖transform n c (ζ ^ i.val)‖ ^ 2 : ℝ) : ℂ)) := by
  let : NeZero n := ⟨hn.ne'⟩
  let w (j : Fin n) : ℂ := ζ ^ j.val
  let H := hankel n c
  let V := (vandermonde w)ᵀ
  let W : Matrix (Fin n) (Fin n) ℂ := .of fun i j => conj (w j ^ i.val)
  let T (j : Fin n) : ℂ := transform n c (w j)
  let D (j : Fin n) : ℂ := (‖T j‖ ^ 2 : ℝ)
  have hw (j : Fin n) : w j ^ n = 1 := by
    rw [show w j = ζ ^ j.val from rfl, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hV : H * V = W * diagonal T := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact row_transform c i (w j) (hw j)
  have hW : Hᴴ * W = V * diagonal (fun j => conj (T j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hrow := congrArg (starRingEnd ℂ) (row_transform c i (w j) (hw j))
    simp only [map_sum, map_mul, starRingEnd_apply,
      star_star] at hrow
    simpa only [H, W, V, T, conjTranspose_apply, hankel, Matrix.of_apply, transpose_apply,
      vandermonde, starRingEnd_apply, add_comm] using hrow
  have hD : diagonal (fun j => conj (T j)) * diagonal T = diagonal D := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    simpa only [D, Complex.ofReal_pow] using Complex.conj_mul' (T j)
  have hgram : (Hᴴ * H) * V = V * diagonal D := by
    rw [mul_assoc, hV, ← mul_assoc, hW, mul_assoc, hD]
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j h
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr hunit
  have hconj : Hᴴ * H = V * diagonal D * V⁻¹ := by
    rw [← hgram]
    exact (V.mul_nonsing_inv_cancel_right (Hᴴ * H) hunit).symm
  change (Hᴴ * H).charpoly = _
  rw [hconj, ← hU, charpoly_units_conj, charpoly_diagonal]


theorem sum_pair {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

/-- Comparison of the fine transform with `(1 + z)` times the coarse one. -/
theorem core (N : ℕ) (y : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ)
    (hy : ∀ i < N, ‖y (2 * i) - y (2 * i + 1)‖ ≤ δ) :
    |‖∑ j ∈ range (2 * N), y j * z ^ j‖ -
      ‖1 + z‖ * ‖∑ i ∈ range N, y (2 * i + 1) * (z ^ 2) ^ i‖| ≤ N * δ := by
  set B : ℂ := ∑ i ∈ range N, y (2 * i + 1) * (z ^ 2) ^ i with hB
  set D : ℂ := ∑ i ∈ range N, (y (2 * i) - y (2 * i + 1)) * (z ^ 2) ^ i with hD
  have key : ∑ j ∈ range (2 * N), y j * z ^ j = (1 + z) * B + D := by
    rw [sum_pair, hB, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_mul]
    ring
  have hDn : ‖D‖ ≤ N * δ := by
    rw [hD]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range N, ‖(y (2 * i) - y (2 * i + 1)) * (z ^ 2) ^ i‖
        ≤ ∑ _i ∈ range N, δ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_pow, mul_one]
          exact hy i (Finset.mem_range.mp hi)
      _ = N * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [key, ← norm_mul]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]
  exact hDn

theorem root_sq (N : ℕ) (hN : 0 < N) : root (2 * N) ^ 2 = root N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold root
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem norm_root (n : ℕ) : ‖root n‖ = 1 := by
  unfold root
  have : 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem sv_eq (n : ℕ) (T : ℝ) (C : ℝ → ℂ) (k : ℕ) :
    sv n T C k = ‖transform n (samples n T C) (root n ^ k)‖ := by
  unfold sv transform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul]

theorem part1 (N : ℕ) (hN : 0 < N) (T : ℝ) (C : ℝ → ℂ) :
    ((hankel N (samples N T C)).conjTranspose * hankel N (samples N T C)).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (((sv N T C k.val) ^ 2 : ℝ) : ℂ)) := by
  have h := gram_spectrum N hN (samples N T C) (root N) (Complex.isPrimitiveRoot_exp N hN.ne')
  rw [h]
  apply Finset.prod_congr rfl
  intro k _
  rw [sv_eq]

theorem part2 (N : ℕ) (hN : 0 < N) (T : ℝ) (hT : 0 < T) (C : ℝ → ℂ) (L : ℝ)
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖C s - C t‖ ≤ L * |s - t|)
    (k : ℕ) :
    |sv (2 * N) T C k - ‖1 + root (2 * N) ^ k‖ * sv N T C k| ≤ L * T / 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz : ‖root (2 * N) ^ k‖ = 1 := by rw [norm_pow, norm_root, one_pow]
  have hodd : ∀ i, samples (2 * N) T C (2 * i + 1) = samples N T C i := by
    intro i
    unfold samples
    congr 1
    push_cast
    field_simp
    ring
  have hy : ∀ i < N, ‖samples (2 * N) T C (2 * i) - samples (2 * N) T C (2 * i + 1)‖
      ≤ L * (T / (2 * N)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    unfold samples
    push_cast
    have h2N : (0 : ℝ) < 2 * N := by positivity
    have hs : (2 * (i : ℝ) + 1) * T / (2 * N) ∈ Set.Icc (0 : ℝ) T := by
      constructor
      · positivity
      · rw [div_le_iff₀ h2N]
        nlinarith
    have ht : (2 * (i : ℝ) + 1 + 1) * T / (2 * N) ∈ Set.Icc (0 : ℝ) T := by
      constructor
      · positivity
      · rw [div_le_iff₀ h2N]
        nlinarith
    have h := hC _ hs _ ht
    have habs : |(2 * (i : ℝ) + 1) * T / (2 * N) - (2 * (i : ℝ) + 1 + 1) * T / (2 * N)|
        = T / (2 * N) := by
      have : (2 * (i : ℝ) + 1) * T / (2 * N) - (2 * (i : ℝ) + 1 + 1) * T / (2 * N)
          = -(T / (2 * N)) := by
        field_simp
        ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    rw [habs] at h
    exact h
  have hcore := core N (samples (2 * N) T C) (root (2 * N) ^ k) hz (L * (T / (2 * N))) hy
  have h1 : sv (2 * N) T C k = ‖∑ j ∈ range (2 * N), samples (2 * N) T C j * (root (2 * N) ^ k) ^ j‖ := by
    rw [sv_eq]
    rfl
  have h2 : sv N T C k = ‖∑ i ∈ range N, samples (2 * N) T C (2 * i + 1) * ((root (2 * N) ^ k) ^ 2) ^ i‖ := by
    rw [sv_eq]
    unfold transform
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hodd, ← root_sq N hN]
    ring
  rw [h1, h2]
  refine hcore.trans (le_of_eq ?_)
  field_simp

theorem sum_succ (n : ℕ) : ∑ j ∈ range n, ((j : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sv_linear (n : ℕ) (hn : 0 < n) (T : ℝ) (hT : 0 < T) :
    sv n T (fun t => (t : ℂ)) 0 = (n + 1) * T / 2 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold sv samples
  have : ∑ j ∈ range n, (((((j : ℝ) + 1) * T / (n : ℝ) : ℝ) : ℂ)) * root n ^ (0 * j)
      = (((n + 1) * T / 2 : ℝ) : ℂ) := by
    simp only [zero_mul, pow_zero, mul_one]
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_mul, sum_succ]
    field_simp
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end W408662

open W408662 OMA.S_mo_408662_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_408662_c2.main := by
  intro N hN T hT
  refine ⟨fun C => part1 N hN T C, fun C L hC k => part2 N hN T hT C L hC k, ?_⟩
  rw [sv_linear (2 * N) (by omega) T hT, sv_linear N hN T hT]
  push_cast
  ring
