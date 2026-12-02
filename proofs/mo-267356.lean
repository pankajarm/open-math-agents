import OMAStatements.S_mo_267356
import Mathlib

theorem OMA.S267356.im_mob (a b c d : ℝ) (h : 0 < a * d - b * c) {z : ℂ} (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hne : (c * z + d : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp at h1 h2
    rcases h1 with h1 | h1
    · subst h1
      simp at h2
      subst h2
      simp at h
    · linarith
  have hpos : 0 < Complex.normSq (c * z + d) := Complex.normSq_pos.mpr hne
  have key : ((a * z + b) / (c * z + d)).im = (a * d - b * c) * z.im / Complex.normSq (c * z + d) := by
    rw [Complex.div_im]
    simp
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos h hz) hpos

theorem OMA.S267356.ne_of_im {c : ℝ} (hc : c ≠ 0) (d : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (c * z + d : ℂ) ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  simp at h1
  rcases h1 with h1 | h1
  · exact hc h1
  · linarith


open OMA.S267356 in
theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 8) with hζ
  have hz5 : Complex.exp (10 * Real.pi * Complex.I / 8) = ζ ^ 5 := by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz2 : Complex.exp (4 * Real.pi * Complex.I / 8) = ζ ^ 2 := by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz3 : Complex.exp (6 * Real.pi * Complex.I / 8) = ζ ^ 3 := by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz8 : ζ ^ 8 = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    rw [show ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I by
      push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have h4 : (4 * z + 1) ≠ 0 := by
    have := ne_of_im (c := 4) (by norm_num) 1 hz; push_cast at this; exact this
  have im3 : 0 < (3 * z).im := by simp; linarith
  have imd3 : 0 < (z / 3).im := by simp; linarith
  constructor
  · unfold OMA.S_mo_267356.heckeG
    rw [hz5, hz2, hz3]
    have e1 : f (3 * (z + 1)) = ζ ^ 3 * f (3 * z) := by
      have a := hT (3 * z) im3
      have b := hT (3 * z + 1) (by simp; linarith)
      have c := hT (3 * z + 1 + 1) (by simp; linarith)
      rw [show 3 * (z + 1) = 3 * z + 1 + 1 + 1 by ring, c, b, a]; ring
    have e2 : f ((z + 1 + 2) / 3) = ζ * f (z / 3) := by
      rw [show (z + 1 + 2) / 3 = z / 3 + 1 by ring]; exact hT _ imd3
    rw [e1, e2, show (z + 1 + 1) / 3 = (z + 2) / 3 by ring]
    linear_combination (-f ((z + 1) / 3)) * hz8
  · unfold OMA.S_mo_267356.heckeG
    rw [hz5, hz2, hz3]
    have n1 : (z * 4 + 1) ≠ 0 := by
      have := ne_of_im (c := 4) (by norm_num) (1) hz; push_cast at this
      convert this using 1; ring
    have n2 : (z * 4 - 1) ≠ 0 := by
      have := ne_of_im (c := 4) (by norm_num) (-1) hz; push_cast at this
      convert this using 1; ring
    have n3 : (z * 4 + 3) ≠ 0 := by
      have := ne_of_im (c := 4) (by norm_num) (3) hz; push_cast at this
      convert this using 1; ring
    have n4 : (z * 8 + 3) ≠ 0 := by
      have := ne_of_im (c := 8) (by norm_num) (3) hz; push_cast at this
      convert this using 1; ring
    have n5 : (z * 8 + 1) ≠ 0 := by
      have := ne_of_im (c := 8) (by norm_num) (1) hz; push_cast at this
      convert this using 1; ring
    have n6 : (z * 12 + 3) ≠ 0 := by
      have := ne_of_im (c := 12) (by norm_num) (3) hz; push_cast at this
      convert this using 1; ring
    have iv0 : 0 < (-(z + 1) / (4 * z + 1)).im := by
      have := im_mob (-1) (-1) (4) (1) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have t0 : (-(z + 1) / (4 * z + 1)) + 1 = 3 * (z / (4 * z + 1)) := by
      first | (field_simp; ring) | field_simp
    have r0 : (-(z + 1) / (4 * z + 1)) / (4 * (-(z + 1) / (4 * z + 1)) + 1) = (z + 1) / 3 := by
      rw [show 4 * (-(z + 1) / (4 * z + 1)) + 1 = -3 / (4 * z + 1) by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have j0 : f (3 * (z / (4 * z + 1))) = f ((z + 1) / 3) := by
      have a := hT _ iv0
      have b := hR _ iv0
      rw [t0] at a; rw [r0] at b; rw [a, b]
    have ip1 : 0 < (z / (4 * z + 3)).im := by
      have := im_mob (1) (0) (4) (3) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have ip2 : 0 < (z / (8 * z + 3)).im := by
      have := im_mob (1) (0) (8) (3) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have rp0 : (z / 3) / (4 * (z / 3) + 1) = z / (4 * z + 3) := by
      rw [show 4 * (z / 3) + 1 = (4 * z + 3) / 3 by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have rp1 : (z / (4 * z + 3)) / (4 * (z / (4 * z + 3)) + 1) = z / (8 * z + 3) := by
      rw [show 4 * (z / (4 * z + 3)) + 1 = (8 * z + 3) / (4 * z + 3) by
        have h' : 4 * z + 3 ≠ 0 := by rw [mul_comm]; exact n3
        rw [mul_div_assoc', div_add_one h']; congr 1; ring]
      first | (field_simp; ring) | field_simp
    have rp2 : (z / (8 * z + 3)) / (4 * (z / (8 * z + 3)) + 1) = (z / (4 * z + 1)) / 3 := by
      rw [show 4 * (z / (8 * z + 3)) + 1 = (12 * z + 3) / (8 * z + 3) by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have j1 : f ((z / (4 * z + 1)) / 3) = ζ ^ 3 * f (z / 3) := by
      have a := hR _ imd3
      have b := hR _ ip1
      have c := hR _ ip2
      rw [rp0] at a; rw [rp1] at b; rw [rp2] at c; rw [c, b, a]; ring
    have ix1 : 0 < ((z - 1) / 3).im := by
      have := im_mob (1) (-1) (0) (3) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have ix3 : 0 < (-3 * z / (4 * z - 1)).im := by
      have := im_mob (-3) (0) (4) (-1) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have ix5 : 0 < (-(5 * z + 1) / (8 * z + 1)).im := by
      have := im_mob (-5) (-1) (8) (1) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have tx1 : ((z - 1) / 3) + 1 = (z + 2) / 3 := by
      first | (field_simp; ring) | field_simp
    have rx1 : ((z - 1) / 3) / (4 * ((z - 1) / 3) + 1) = (z - 1) / (4 * z - 1) := by
      rw [show 4 * ((z - 1) / 3) + 1 = (4 * z - 1) / 3 by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have tx3 : (-3 * z / (4 * z - 1)) + 1 = (z - 1) / (4 * z - 1) := by
      first | (field_simp; ring) | field_simp
    have rx3 : (-3 * z / (4 * z - 1)) / (4 * (-3 * z / (4 * z - 1)) + 1) = 3 * z / (8 * z + 1) := by
      rw [show 4 * (-3 * z / (4 * z - 1)) + 1 = -(8 * z + 1) / (4 * z - 1) by
        have h' : 4 * z - 1 ≠ 0 := by rw [mul_comm]; exact n2
        rw [mul_div_assoc', div_add_one h', neg_div]; congr 1; ring]
      first | (field_simp; ring) | field_simp
    have tx5 : (-(5 * z + 1) / (8 * z + 1)) + 1 = 3 * z / (8 * z + 1) := by
      first | (field_simp; ring) | field_simp
    have rx5 : (-(5 * z + 1) / (8 * z + 1)) / (4 * (-(5 * z + 1) / (8 * z + 1)) + 1) = ((z / (4 * z + 1)) + 1) / 3 := by
      rw [show 4 * (-(5 * z + 1) / (8 * z + 1)) + 1 = -(12 * z + 3) / (8 * z + 1) by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have j2 : f (((z / (4 * z + 1)) + 1) / 3) = f ((z + 2) / 3) := by
      have a := hT _ ix1
      have b := hR _ ix1
      have c := hT _ ix3
      have d := hR _ ix3
      have e := hT _ ix5
      have g := hR _ ix5
      rw [tx1] at a; rw [rx1] at b; rw [tx3] at c; rw [rx3] at d; rw [tx5] at e; rw [rx5] at g
      rw [g, ← e, d, ← c, b, ← a]
    have iy2 : 0 < (-(3 * z + 1) / (12 * z + 3)).im := by
      have := im_mob (-3) (-1) (12) (3) (by norm_num) hz; push_cast at this
      convert this using 2; ring
    have ry2 : (-(3 * z + 1) / (12 * z + 3)) / (4 * (-(3 * z + 1) / (12 * z + 3)) + 1) = 3 * z + 1 := by
      rw [show 4 * (-(3 * z + 1) / (12 * z + 3)) + 1 = -1 / (12 * z + 3) by first | (field_simp; ring) | field_simp]
      first | (field_simp; ring) | field_simp
    have ty2 : (-(3 * z + 1) / (12 * z + 3)) + 1 = ((z / (4 * z + 1)) + 2) / 3 := by
      first | (field_simp; ring) | field_simp
    have j3 : f (((z / (4 * z + 1)) + 2) / 3) = ζ * f (3 * z) := by
      have a := hT _ im3
      have b := hR _ iy2
      have c := hT _ iy2
      rw [ry2] at b; rw [ty2] at c
      rw [c, ← b, a]
    rw [j0, j1, j2, j3]
    linear_combination (-f ((z + 1) / 3)) * hz8
