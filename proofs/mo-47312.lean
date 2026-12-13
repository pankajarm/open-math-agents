import OMAStatements.S_mo_47312
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2D

open Matrix
open scoped ComplexOrder

variable {n m : ℕ}

noncomputable def qf {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) : ℂ :=
  star x ⬝ᵥ (M *ᵥ x)

theorem qf_im {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.IsHermitian) (x : Fin k → ℂ) :
    (qf M x).im = 0 := hM.im_star_dotProduct_mulVec_self x

theorem qf_one_nonneg {k : ℕ} (x : Fin k → ℂ) : 0 ≤ (qf 1 x).re :=
  (Complex.nonneg_iff.1 (PosSemidef.one.dotProduct_mulVec_nonneg x)).1

theorem qf_one_pos {k : ℕ} (x : Fin k → ℂ) (hx : x ≠ 0) : 0 < (qf 1 x).re :=
  (Complex.pos_iff.1 (PosDef.one.dotProduct_mulVec_pos hx)).1

theorem qf_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) (t : ℝ) :
    qf M ((t : ℂ) • x) = ((t ^ 2 : ℝ) : ℂ) * qf M x := by
  simp only [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem qf_sub_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) (c : ℝ) :
    qf (M - (c : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) x = qf M x - (c : ℂ) * qf 1 x := by
  simp only [qf, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem kron_mulVec {k l : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin l) (Fin l) ℂ)
    (v : Fin k → ℂ) (w : Fin l → ℂ) :
    kroneckerMap (· * ·) A B *ᵥ (fun p : Fin k × Fin l => v p.1 * w p.2) =
      fun p => (A *ᵥ v) p.1 * (B *ᵥ w) p.2 := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem kron_dot {k l : ℕ} (v x : Fin k → ℂ) (w y : Fin l → ℂ) :
    star (fun p : Fin k × Fin l => v p.1 * w p.2) ⬝ᵥ (fun p => x p.1 * y p.2) =
      (star v ⬝ᵥ x) * (star w ⬝ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply, star_mul']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem kron_qf (A : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin n → ℂ) (w : Fin m → ℂ) :
    star (fun p : Fin n × Fin m => v p.1 * w p.2) ⬝ᵥ
      ((kroneckerMap (· * ·) A (1 : Matrix (Fin m) (Fin m) ℂ) +
        kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) C) *ᵥ
          (fun p : Fin n × Fin m => v p.1 * w p.2)) =
      qf A v * qf 1 w + qf 1 v * qf C w := by
  rw [add_mulVec, dotProduct_add, kron_mulVec, kron_mulVec, kron_dot, kron_dot]
  rfl

theorem psd_of_rayleigh {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.IsHermitian) (c : ℝ)
    (h : ∀ u : Fin k → ℂ, (qf 1 u).re = 1 → c ≤ (qf M u).re) :
    (M - (c : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
  have hH : (M - (c : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).IsHermitian := by
    refine hM.sub ?_
    ext i j
    simp [Matrix.one_apply]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  change 0 ≤ qf _ x
  rw [qf_sub_smul, Complex.nonneg_iff]
  have hi := qf_im hM x
  have hi1 := qf_im isHermitian_one x
  refine ⟨?_, ?_⟩
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hi1,
      mul_zero, sub_zero]
    by_cases hx : x = 0
    · subst hx; simp [qf]
    have hN := qf_one_pos x hx
    set N := (qf 1 x).re
    set t : ℝ := (Real.sqrt N)⁻¹
    have ht2 : t ^ 2 * N = 1 := by
      simp only [t, inv_pow, Real.sq_sqrt hN.le]; field_simp
    have h1 : (qf 1 ((t : ℂ) • x)).re = 1 := by
      rw [qf_smul, Complex.re_ofReal_mul]; exact ht2
    have h2 := h ((t : ℂ) • x) h1
    rw [qf_smul, Complex.re_ofReal_mul] at h2
    have : c * N ≤ t ^ 2 * (qf M x).re * N := mul_le_mul_of_nonneg_right h2 hN.le
    have h3 : t ^ 2 * (qf M x).re * N = (qf M x).re := by rw [mul_right_comm, ht2, one_mul]
    linarith
  · simp [Complex.mul_im, hi, hi1]

theorem solution' : type_of% @OMA.S_mo_47312.main := by
  intro n m hn hm A C hA hC hP
  have hK : ∀ v w, 0 ≤ (qf A v).re * (qf 1 w).re + (qf 1 v).re * (qf C w).re := by
    intro v w
    have := (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg
      (fun p : Fin n × Fin m => v p.1 * w p.2))).1
    rw [kron_qf] at this
    simpa [Complex.add_re, Complex.mul_re, qf_im hA, qf_im hC, qf_im isHermitian_one] using this
  have he : ∀ {k : ℕ} (hk : 1 ≤ k), (qf 1 (Pi.single (⟨0, hk⟩ : Fin k) (1 : ℂ))).re = 1 := by
    intro k hk
    simp only [qf, one_mulVec, dotProduct, Pi.single_apply]
    simp
  set S : Set ℝ := {r | ∃ v, (qf 1 v).re = 1 ∧ r = (qf A v).re}
  have hbdd : BddBelow S := by
    refine ⟨-(qf C (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ))).re, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have := hK v (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ))
    rw [he hm, hv] at this
    linarith
  have hne : S.Nonempty := ⟨_, Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ), he hn, rfl⟩
  set lam := sInf S
  have hA' := psd_of_rayleigh hA lam fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have hC' := psd_of_rayleigh hC (-lam) fun u hu => by
    have : -(qf C u).re ≤ lam := by
      apply le_csInf hne
      rintro r ⟨v, hv, rfl⟩
      have := hK v u
      rw [hv, hu] at this
      linarith
    linarith
  refine ⟨_, _, hA', hC', ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> ring

end OMA.X213W2D

theorem OMA.solution : type_of% @OMA.S_mo_47312.main := OMA.X213W2D.solution'
