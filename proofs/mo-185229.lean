import OMAStatements.S_mo_185229
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_185229

theorem dvd6' (n : ℤ) : (6:ℤ) ∣ (n-1)*n*(n+1) := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n-1)*n*(n+1)) 6).mp (by
    push_cast
    generalize (n : ZMod 6) = z
    revert z; decide)
  exact_mod_cast this

theorem dvd24' (n : ℤ) : (24:ℤ) ∣ (n-1)*n*(n+1)*(n+2) := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n-1)*n*(n+1)*(n+2)) 24).mp (by
    push_cast
    generalize (n : ZMod 24) = z
    revert z; decide)
  exact_mod_cast this

theorem dvd4' (n : ℤ) : (4:ℤ) ∣ n*n*(n*n-5) := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n*n*(n*n-5)) 4).mp (by
    push_cast
    generalize (n : ZMod 4) = z
    revert z; decide)
  exact_mod_cast this

theorem dvdM (S : SurfaceHRRData) : (2:ℤ) ∣ S.L2 - S.LK := by
  obtain ⟨m, hm⟩ := S.wu_parity
  exact ⟨m, hm⟩

theorem dvdX (c : ℤ) : (2:ℤ) ∣ c * (c + 1) :=
  even_iff_two_dvd.mp (Int.even_mul_succ_self c)

theorem univ_q (S : SurfaceHRRData) (n : ℤ) : (universalChi S n : ℚ) =
    ((chiL S * (chiL S + 1) / 2 : ℤ) : ℚ) - (n:ℚ)^2 * (((S.L2:ℚ) - S.LK)/2)
    + ((n:ℚ)-1)*n*(n+1)/6 * S.LK - ((n:ℚ)-1)*n*(n+1)*(n+2)/24 * S.K2
    + (n:ℚ)^2*((n:ℚ)^2-5)/4 * S.chiO := by
  have e3 := Int.ediv_mul_cancel (dvd6' n)
  have e4 := Int.ediv_mul_cancel (dvd24' n)
  have e5 := Int.ediv_mul_cancel (dvd4' n)
  have eM := Int.ediv_mul_cancel (dvdM S)
  unfold universalChi
  generalize (n-1)*n*(n+1)/6 = A at e3 ⊢
  generalize (n-1)*n*(n+1)*(n+2)/24 = B at e4 ⊢
  generalize n*n*(n*n-5)/4 = C at e5 ⊢
  generalize (S.L2 - S.LK)/2 = M at eM ⊢
  generalize chiL S * (chiL S + 1) / 2 = X
  qify at e3 e4 e5 eM
  push_cast
  linear_combination (-(n:ℚ)^2/2)*eM + ((S.LK:ℚ)/6)*e3 - ((S.K2:ℚ)/24)*e4 + ((S.chiO:ℚ)/4)*e5

theorem sum_one (n : ℕ) : sumNat n (fun _ => 1) = n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih]

theorem sum_id (n : ℕ) : sumNat n (fun j => (j:ℚ)) = (n:ℚ)*((n:ℚ)-1)/2 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih]; push_cast; ring

theorem sum_poly (n : ℕ) (A C R : ℚ) :
    sumNat n (fun j => ((j:ℚ)*(j:ℚ)*A + 2*(j:ℚ)*(R - j)*C)/2) =
      A/2 * (((n:ℚ)-1)*n*(2*n-1)/6) + C*(R*n*((n:ℚ)-1)/2 - ((n:ℚ)-1)*n*(2*n-1)/6) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih]; push_cast; ring

theorem sum_congr' (n : ℕ) (f g : ℕ → ℚ) (h : ∀ j < n, f j = g j) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem chSym_rk (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).rk = (r:ℚ) + 1 := by
  simp only [chSymOmega, sum_one]; push_cast; ring

theorem chSym_c1L (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).c1L = 0 := rfl

theorem chSym_c1K (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).c1K = ((r:ℚ)+1)*(r:ℚ)/2 := by
  simp only [chSymOmega, sum_id]; push_cast; ring

theorem chSym_ch2 (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).ch2 =
      ((S.K2:ℚ) - 2*S.c2)/2 * (((r:ℚ))*(r+1)*(2*r+1)/6)
        + (S.c2:ℚ)*((r:ℚ)*(r+1)*(r:ℚ)/2 - ((r:ℚ))*(r+1)*(2*r+1)/6) := by
  simp only [chSymOmega]
  rw [sum_congr' (r+1) _
    (fun j => ((j:ℚ)*(j:ℚ)*((S.K2:ℚ) - 2*S.c2) + 2*(j:ℚ)*((r:ℚ) - j)*(S.c2:ℚ))/2)
    (fun j hj => by rw [Nat.cast_sub (by omega)]), sum_poly]
  push_cast; ring

theorem noeQ (S : SurfaceHRRData) : (S.c2:ℚ) = 12*S.chiO - S.K2 := by
  have := S.noether; qify at this; linarith

theorem univ_jump (S : SurfaceHRRData) (k : ℤ) :
    ((universalChi S k - universalChi S (k-2) : ℤ) : ℚ) = chiExcep S k := by
  push_cast
  rw [univ_q, univ_q]
  rcases le_or_gt k 0 with hk | hk
  · obtain ⟨r, rfl⟩ := Int.exists_eq_neg_ofNat hk
    have : (-(-(r:ℤ))).toNat = r := by simp
    simp only [chiExcep, hk, if_true, this, hrrSurface, chMul, tdSurface, chLine,
      chSym_rk, chSym_c1L, chSym_c1K, chSym_ch2, noeQ]
    push_cast
    ring
  · rcases (show k = 1 ∨ 2 ≤ k by omega) with h1 | h2
    · subst h1
      simp only [chiExcep]
      norm_num
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r:ℤ) + 2 := ⟨(k-2).toNat, by omega⟩
      have e1 : ¬ ((r:ℤ) + 2 ≤ 0) := by omega
      have e2 : ¬ ((r:ℤ) + 2 = 1) := by omega
      have e3 : ((r:ℤ) + 2 - 2).toNat = r := by simp
      simp only [chiExcep, e1, e2, if_false, e3, hrrSurface, chMul, tdSurface, chLine,
        chSym_rk, chSym_c1L, chSym_c1K, chSym_ch2, noeQ]
      push_cast
      ring

end OMA.S_mo_185229

namespace OMA.S_mo_185229

theorem univ_zero (S : SurfaceHRRData) :
    universalChi S 0 = (chiL S * (chiL S + 1)) / 2 := by
  unfold universalChi; norm_num

theorem univ_negone (S : SurfaceHRRData) :
    universalChi S (-1) = (chiL S * (chiL S - 1)) / 2 := by
  have h : chiL S * (chiL S - 1) = chiL S * (chiL S + 1) + (-chiL S) * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold universalChi
  norm_num
  unfold chiL
  ring

def univSys (S : SurfaceHRRData) : HilbertTwoSystem S where
  chiHilb := universalChi S
  chi_zero := univ_zero S
  chi_neg_one := univ_negone S
  equiv_jump := univ_jump S

theorem uniq (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    H.chiHilb n = universalChi S n := by
  have hD : ∀ k : ℤ, H.chiHilb k - universalChi S k
      = H.chiHilb (k-2) - universalChi S (k-2) := by
    intro k
    have h1 := H.equiv_jump k
    rw [← univ_jump S k] at h1
    have h2 : H.chiHilb k - H.chiHilb (k-2) = universalChi S k - universalChi S (k-2) := by
      exact_mod_cast h1
    linarith
  have P : ∀ t : ℤ, H.chiHilb t - universalChi S t = 0 ∧
      H.chiHilb (t-1) - universalChi S (t-1) = 0 := by
    intro t
    induction t using Int.induction_on with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [H.chi_zero, univ_zero]; ring
      · norm_num; rw [H.chi_neg_one, univ_negone]; ring
    | succ i ih =>
      refine ⟨?_, ?_⟩
      · rw [hD]; have := ih.2; rw [show (i:ℤ) + 1 - 2 = i - 1 by ring]; exact this
      · rw [show (i:ℤ) + 1 - 1 = i by ring]; exact ih.1
    | pred i ih =>
      refine ⟨ih.2, ?_⟩
      have := hD (-(i:ℤ))
      rw [show -(i:ℤ) - 1 - 1 = -(i:ℤ) - 2 by ring, ← this]
      exact ih.1
  linarith [(P n).1]

theorem univ24 (S : SurfaceHRRData) (n : ℤ) :
    24 * universalChi S n =
          12 * chiL S * (chiL S + 1)
          - 12 * n * n * (S.L2 - S.LK)
          + 4 * n * (n * n - 1) * S.LK
          - (n - 1) * n * (n + 1) * (n + 2) * S.K2
          + 6 * n * n * (n * n - 5) * S.chiO := by
  have e3 := Int.ediv_mul_cancel (dvd6' n)
  have e4 := Int.ediv_mul_cancel (dvd24' n)
  have e5 := Int.ediv_mul_cancel (dvd4' n)
  have eM := Int.ediv_mul_cancel (dvdM S)
  have eX := Int.ediv_mul_cancel (dvdX (chiL S))
  unfold universalChi
  generalize (n-1)*n*(n+1)/6 = A at e3 ⊢
  generalize (n-1)*n*(n+1)*(n+2)/24 = B at e4 ⊢
  generalize n*n*(n*n-5)/4 = C at e5 ⊢
  generalize (S.L2 - S.LK)/2 = M at eM ⊢
  generalize chiL S * (chiL S + 1) / 2 = X at eX ⊢
  linear_combination 12*eX - 12*n*n*eM + 4*S.LK*e3 - S.K2*e4 + 6*S.chiO*e5

theorem chiL_eq (S : SurfaceHRRData) : 2 * chiL S = S.L2 - S.LK + 2 * S.chiO := by
  have eM := Int.ediv_mul_cancel (dvdM S)
  unfold chiL; linarith

theorem part1 : ∀ a b : Nat,
      let chi : Int := (a : Int) - (b : Int)
      let invChi : Int := ((a : Int) * ((a : Int) + 1)) / 2 + ((b : Int) * ((b : Int) - 1)) / 2 - (a : Int) * (b : Int)
      let antiChi : Int := ((a : Int) * ((a : Int) - 1)) / 2 + ((b : Int) * ((b : Int) + 1)) / 2 - (a : Int) * (b : Int)
      invChi = (chi * (chi + 1)) / 2 ∧
      antiChi = (chi * (chi - 1)) / 2 ∧
      invChi + antiChi = chi * chi := by
  intro a b
  intro chi invChi antiChi
  have ha := Int.ediv_mul_cancel (dvdX (a:ℤ))
  have hb := Int.ediv_mul_cancel (dvdX ((b:ℤ)-1))
  have ha' := Int.ediv_mul_cancel (dvdX ((a:ℤ)-1))
  have hb' := Int.ediv_mul_cancel (dvdX (b:ℤ))
  simp only [sub_add_cancel] at hb ha'
  have hb2 : (b:ℤ) * ((b:ℤ) - 1) = ((b:ℤ) - 1) * (b:ℤ) := by ring
  have ha2 : (a:ℤ) * ((a:ℤ) - 1) = ((a:ℤ) - 1) * (a:ℤ) := by ring
  have i1 : invChi = (chi * (chi + 1)) / 2 := by
    have : chi * (chi + 1) = invChi * 2 := by
      simp only [chi, invChi]
      rw [hb2]
      linear_combination -ha - hb
    rw [this, Int.mul_ediv_cancel _ two_ne_zero]
  have i2 : antiChi = (chi * (chi - 1)) / 2 := by
    have : chi * (chi - 1) = antiChi * 2 := by
      simp only [chi, antiChi]
      rw [ha2]
      linear_combination -ha' - hb'
    rw [this, Int.mul_ediv_cancel _ two_ne_zero]
  refine ⟨i1, i2, ?_⟩
  simp only [invChi, antiChi, chi]
  rw [ha2, hb2]
  linarith

end OMA.S_mo_185229

open OMA.S_mo_185229 in
theorem OMA.solution : type_of% @OMA.S_mo_185229.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro S
    refine ⟨⟨univSys S⟩, fun H n => ⟨uniq S H n, ?_⟩⟩
    rw [uniq S H n]; exact univ24 S n
  · intro S
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := S.wu_parity
      exact ⟨⟨S.chiO, S.K2, S.c2, S.noether, S.K2 - 2 * S.LK + S.L2, S.K2 - S.LK,
        ⟨m, by linarith⟩⟩, rfl, rfl, rfl, rfl⟩
    · intro H
      have h := H.equiv_jump 1
      simp only [chiExcep] at h
      norm_num at h
      exact_mod_cast (sub_eq_zero.mp (by exact_mod_cast h))
    · intro T H HT h1 h2 h3 h4 n
      rw [uniq S H n, uniq T HT (-n)]
      have a1 := univ24 S n
      have a2 := univ24 T (-n)
      have c1 := chiL_eq S
      have c2 := chiL_eq T
      rw [h1, h3, h4] at c2
      have hc : chiL T = chiL S := by linarith
      rw [hc, h1, h2, h3, h4] at a2
      have : 24 * universalChi S n = 24 * universalChi T (-n) := by
        rw [a1, a2]; ring
      linarith
  · refine ⟨?_, ?_⟩
    · intro S H dS n h1 h2
      rw [uniq S H n, univ24, h1, h2]; ring
    · intro d
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self d)
        exact ⟨⟨1, 9, 3, by norm_num, d * d, -3 * d, ⟨m + d, by linarith⟩⟩,
          rfl, rfl, rfl, rfl⟩
      · intro S H h1 h2 h3 h4
        have gen : ∀ n : ℤ, 8 * H.chiHilb n =
            (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
          intro n
          have a := univ24 S n
          have c := chiL_eq S
          simp only [h1, h2, h3, h4] at a c
          rw [uniq S H n]
          have : 3 * (8 * universalChi S n) = 3 * ((d + n + 1) * (d + n + 2) *
              (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4)) := by
            linear_combination a + (3 * (2 * chiL S + (d * d + 3 * d + 2) + 2)) * c
          linarith
        refine ⟨gen, ?_, ?_, ?_⟩
        · have := gen (-d)
          have e : (d + 1) * (d + 2) = H.chiHilb (-d) * 2 := by linarith
          rw [e, Int.mul_ediv_cancel _ two_ne_zero]
        · have := gen (-d - 1)
          have : 8 * H.chiHilb (-d-1) = 0 := by rw [this]; ring
          linarith
        · have := gen (-d - 2)
          have : 8 * H.chiHilb (-d-2) = 0 := by rw [this]; ring
          linarith
  · refine ⟨?_, ?_⟩
    · intro S H n h1 h2 h3
      intro q
      obtain ⟨m, hm⟩ := S.wu_parity
      rw [h3, sub_zero] at hm
      have a := univ24 S n
      have c := chiL_eq S
      simp only [h1, h2, h3] at a c
      rw [← uniq S H n] at a
      have hq : q = 2 * (m - n * n) := by simp only [q]; rw [hm]; ring
      have hc : chiL S = m + 2 := by linarith
      rw [hc, hm] at a
      have e8 : 8 * H.chiHilb n = (q + 6) * (q + 4) := by
        rw [hq]
        have : 3 * (8 * H.chiHilb n) = 3 * ((2 * (m - n * n) + 6) * (2 * (m - n * n) + 4)) := by
          linear_combination a
        linarith
      refine ⟨e8, ?_⟩
      have hq2 : q / 2 = m - n * n := by rw [hq, Int.mul_ediv_cancel_left _ two_ne_zero]
      rw [hq2]
      have e : (m - n * n + 3) * (m - n * n + 2) = H.chiHilb n * 2 := by
        rw [hq] at e8; linarith
      rw [e, Int.mul_ediv_cancel _ two_ne_zero]
    · intro S H n h1 h2 h3
      obtain ⟨m, hm⟩ := S.wu_parity
      rw [h3, sub_zero] at hm
      have a := univ24 S n
      have c := chiL_eq S
      simp only [h1, h2, h3] at a c
      rw [← uniq S H n] at a
      have hc : chiL S = m := by linarith
      rw [hc, hm] at a
      rw [hm]
      have : 3 * (8 * H.chiHilb n) = 3 * (2 * m * (2 * m - 4 * n * n + 2)) := by
        linear_combination a
      linarith
