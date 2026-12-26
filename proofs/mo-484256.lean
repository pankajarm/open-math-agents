import OMAStatements.S_mo_484256
import Mathlib

namespace OMA_H_S
open OMA.S_mo_484256 Real Polynomial

theorem fin (d n : ℕ) : Finite {v : Fin d → ℤ // squareNorm v = n} := by
  have h : {v : Fin d → ℤ | squareNorm v = n} ⊆
      Set.pi Set.univ (fun _ => Set.Icc (-(n:ℤ)) n) := by
    intro v hv i _
    have h1 : (v i).natAbs ^ 2 ≤ n := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun i => (v i).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : (v i).natAbs ≤ n := le_trans (Nat.le_self_pow two_ne_zero _) h1
    have h3 : ((v i).natAbs : ℤ) ≤ (n:ℤ) := by exact_mod_cast h2
    rw [Int.natCast_natAbs] at h3
    rw [Set.mem_Icc]
    exact abs_le.1 h3
  exact ((Set.Finite.pi (fun _ => Set.finite_Icc _ _)).subset h).to_subtype

theorem sg : Summable gauss := by
  have h : Summable (fun n : ℕ => Real.exp (-π * n)) := by
    have : Summable (fun n : ℕ => (Real.exp (-π))^n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith [pi_pos]))
    refine this.congr fun n => ?_
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Summable (fun n : ℕ => gauss n) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h
    unfold gauss
    apply Real.exp_le_exp.2
    have : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    push_cast
    nlinarith [pi_pos]
  refine Summable.of_nat_of_neg h2 (h2.congr fun n => ?_)
  unfold gauss
  push_cast
  ring_nf

theorem prodsum (d : ℕ) : HasSum (fun v : Fin d → ℤ => ∏ i, gauss (v i)) (theta^d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have h1 : HasSum gauss theta := sg.hasSum
    have hs : Summable (fun p : ℤ × (Fin d → ℤ) => gauss p.1 * ∏ i, gauss (p.2 i)) :=
      Summable.mul_of_nonneg (f := gauss) (g := fun v : Fin d → ℤ => ∏ i, gauss (v i)) sg ih.summable
        (fun n => by unfold gauss; positivity)
        (fun v => Finset.prod_nonneg fun i _ => by unfold gauss; positivity)
    have h2 := HasSum.mul h1 ih hs
    rw [pow_succ']
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).hasSum_iff]
    refine h2.congr_fun fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem ser (d : ℕ) : HasSum (series d) (theta^d) := by
  have h := (Equiv.sigmaFiberEquiv (squareNorm (d := d))).hasSum_iff.2 (prodsum d)
  refine h.sigma fun n => ?_
  have := fin d n
  have := Fintype.ofFinite {v : Fin d → ℤ // squareNorm v = n}
  have e : ∀ v : {v : Fin d → ℤ // squareNorm v = n},
      (∏ i, gauss (v.1 i)) = Real.exp (-π * n) := by
    intro v
    unfold gauss
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    have := congrArg (Nat.cast : ℕ → ℝ) v.2
    rw [← this]
    unfold squareNorm
    push_cast [Nat.cast_natAbs]
    simp [sq_abs]
  have h3 := hasSum_fintype (fun v : {v : Fin d → ℤ // squareNorm v = n} => ∏ i, gauss (v.1 i))
  have h4 : (∑ v : {v : Fin d → ℤ // squareNorm v = n}, ∏ i, gauss (v.1 i)) = series d n := by
    simp only [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold series repCount
    rw [Nat.card_eq_fintype_card]
  rw [h4] at h3
  exact h3

theorem glo : 16/5 ≤ Real.Gamma (1/4) := by
  have h := Real.convexOn_log_Gamma.2 (show (5/4:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (9/4:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (0:ℝ) ≤ 1/4 by norm_num) (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have e1 : (1/4:ℝ) • (5/4:ℝ) + (3/4:ℝ) • (9/4:ℝ) = 2 := by norm_num
  rw [e1] at h
  simp only [Function.comp, smul_eq_mul, Real.Gamma_two, Real.log_one] at h
  have e2 : Real.Gamma (9/4) = 5/4 * Real.Gamma (5/4) := by
    rw [show (9/4:ℝ) = 5/4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have p : 0 < Real.Gamma (5/4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [e2, Real.log_mul (by norm_num) p.ne'] at h
  have h5 : Real.log (4/5) ≤ Real.log (Real.Gamma (5/4)) := by
    have : Real.log (4/5) = - Real.log (5/4) := by
      rw [← Real.log_inv]; norm_num
    have : 0 ≤ Real.log (5/4) := Real.log_nonneg (by norm_num)
    linarith
  have h6 := (Real.log_le_log_iff (by norm_num) p).1 h5
  have e3 : Real.Gamma (5/4) = 1/4 * Real.Gamma (1/4) := by
    rw [show (5/4:ℝ) = 1/4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  linarith

theorem gup : Real.Gamma (1/4) ≤ 4 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (0:ℝ) ≤ 3/4 by norm_num) (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have e1 : (3/4:ℝ) • (1:ℝ) + (1/4:ℝ) • (2:ℝ) = 5/4 := by norm_num
  rw [e1] at h
  simp only [smul_eq_mul, Real.Gamma_two, Real.Gamma_one] at h
  have e3 : Real.Gamma (5/4) = 1/4 * Real.Gamma (1/4) := by
    rw [show (5/4:ℝ) = 1/4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  linarith

end OMA_H_S

open OMA.S_mo_484256 Real Polynomial OMA_H_S in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_484256.main := by
  show Claim
  refine ⟨fin, ser, ?_⟩
  set g := Real.Gamma (1/4) with hg
  set s := Real.sqrt 2 with hsdef
  set q := π ^ (1/4 : ℝ) with hqdef
  have hq : 0 < q := Real.rpow_pos_of_pos pi_pos _
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hq4 : q^4 = π := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    norm_num
  have h34 : π ^ (3/4 : ℝ) = q^3 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    norm_num
  have h154 : π ^ (15/4 : ℝ) = q^15 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    norm_num
  set t := g / (s * q^3) with ht
  have g1 : 16/5 ≤ g := glo
  have g2 : g ≤ 4 := gup
  have gp : 0 < g := by linarith
  have tp : 0 < t := by positivity
  have hB : B = π * (1 - t/2) := by
    unfold B
    rw [h34, ← hg, ← hsdef, ht]
    ring
  have hA : A = π^3/16 * t^9 - (3*π/8) * t := by
    unfold A
    rw [h154, ← hg, ← hsdef, ht, ← hq4]
    have s9 : s^9 = 16 * s := by
      rw [show s^9 = (s^2)^4 * s by ring, hs2]; ring
    rw [div_pow, mul_pow, s9]
    field_simp
    ring
  have Ap : 0 < A := by
    unfold A
    rw [← hg, ← hsdef, h154]
    have h1 : 96*π^4 < g^8 := by
      have a : π^4 ≤ (3.1416:ℝ)^4 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4
      have b : (16/5:ℝ)^8 ≤ g^8 := pow_le_pow_left₀ (by norm_num) g1 8
      norm_num at a b
      linarith
    have : 0 < g^8 - 96*π^4 := by linarith
    positivity
  have t2 : t < 2 := by
    rw [ht, div_lt_iff₀ (by positivity)]
    have a : 1.4 ≤ s := by
      rw [hsdef]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have b : 2 ≤ q^3 := by
      have : (13/10:ℝ) ≤ q := by
        apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq.le
        rw [hq4]
        have := pi_gt_three
        norm_num
        linarith
      have := pow_le_pow_left₀ (by norm_num) this 3
      norm_num at this
      linarith
    nlinarith [mul_le_mul a b (by norm_num) hs.le]
  have Bp : 0 < B := by
    rw [hB]; exact mul_pos pi_pos (by linarith)
  have Blt : B < π := by
    rw [hB]; nlinarith [pi_pos, mul_pos pi_pos tp]
  clear_value t q s g
  have root : ∀ x : ℝ, B < x → (128 * (x-B)^9 = (4*A + 3*(x-B))*x^6 ↔ x = π) := by
    have key : 128 * (π-B)^9 = (4*A + 3*(π-B))*π^6 := by
      rw [hA, hB]; ring
    have mono : ∀ x y : ℝ, B < x → x < y → 128 * (x-B)^9 = (4*A + 3*(x-B))*x^6 →
        128 * (y-B)^9 = (4*A + 3*(y-B))*y^6 → False := by
      intro x y hx hxy e1 e2
      have x0 : 0 < x := Bp.trans hx
      have y0 : 0 < y := x0.trans hxy
      have u0 : 0 < x - B := by linarith
      have v0 : 0 < y - B := by linarith
      set φ : ℝ → ℝ := fun z => 128 * ((z-B)/z)^6 * (z-B)^2 with hφ
      have eq : ∀ z, 0 < z → 128 * (z-B)^9 = (4*A + 3*(z-B))*z^6 →
          (z-B) * (φ z - 3) = 4*A := by
        intro z z0 e
        have : (z-B) * φ z = 4*A + 3*(z-B) := by
          simp only [hφ]
          rw [div_pow]
          field_simp
          linear_combination e
        linear_combination this
      have h1 := eq x x0 e1
      have h2 := eq y y0 e2
      have r : (x-B)/x ≤ (y-B)/y := by
        rw [div_le_div_iff₀ x0 y0]
        nlinarith
      have hlt : φ x < φ y := by
        simp only [hφ]
        have a : ((x-B)/x)^6 ≤ ((y-B)/y)^6 := pow_le_pow_left₀ (div_nonneg u0.le x0.le) r 6
        have b : (x-B)^2 < (y-B)^2 := by nlinarith
        have c : 0 < ((y-B)/y)^6 := pow_pos (div_pos v0 y0) 6
        calc 128 * ((x-B)/x)^6 * (x-B)^2 ≤ 128 * ((y-B)/y)^6 * (x-B)^2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ < 128 * ((y-B)/y)^6 * (y-B)^2 := mul_lt_mul_of_pos_left b (by positivity)
      have p1 : 0 < φ x - 3 := by
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos u0.le (not_lt.1 hc)
        linarith
      have : (x-B) * (φ x - 3) < (y-B) * (φ y - 3) :=
        mul_lt_mul'' (by linarith) (by linarith) u0.le p1.le
      linarith
    intro x hx
    constructor
    · intro e
      rcases lt_trichotomy x π with h | h | h
      · exact (mono x π hx h e key).elim
      · exact h
      · exact (mono π x Blt h key e).elim
    · rintro rfl
      exact key
  refine ⟨?_, Ap, Bp, Blt, root, ?_⟩
  · intro hθ
    have hθ' : theta = t := by
      rw [ht, ← h34, hg, hsdef]; exact hθ
    have e : ∀ d, thetaSeries d = t^d := fun d => by
      unfold thetaSeries
      rw [(ser d).tsum_eq, hθ']
    refine ⟨?_, ?_⟩
    · rw [e, e, pow_one]; exact hA
    · rw [e, pow_one]; exact hB
  · intro K
    let L := algebraicClosure K ℝ
    have m : ∀ z : ℝ, z ∈ L ↔ IsAlgebraic K z := fun z => mem_algebraicClosure_iff
    have rt : ∀ (z : ℝ) (n : ℕ), 0 < n → z^n ∈ L → z ∈ L := fun z n hn h =>
      (m z).2 (IsAlgebraic.of_pow hn ((m _).1 h))
    have nat : ∀ n : ℕ, (n:ℝ) ∈ L := fun n => natCast_mem L n
    have h2 : (2:ℝ) ∈ L := by exact_mod_cast nat 2
    have h3 : (3:ℝ) ∈ L := by exact_mod_cast nat 3
    have h4 : (4:ℝ) ∈ L := by exact_mod_cast nat 4
    have h8 : (8:ℝ) ∈ L := by exact_mod_cast nat 8
    have h16 : (16:ℝ) ∈ L := by exact_mod_cast nat 16
    rw [← m, ← m, ← m, ← m]
    constructor
    · rintro ⟨ha, hb⟩
      have hpi : π ∈ L := by
        let a : L := ⟨A, ha⟩
        let b : L := ⟨B, hb⟩
        have ha0 : a ≠ 0 := fun h => Ap.ne' (congrArg Subtype.val h)
        have hb0 : b ≠ 0 := fun h => Bp.ne' (congrArg Subtype.val h)
        let P : L[X] := 128 * (X - C b)^9 - (4 * C a + 3 * (X - C b)) * X^6
        have hP : P ≠ 0 := by
          intro h
          have := congrArg (Polynomial.eval b) h
          simp [P] at this
          rcases this with h | h
          · exact ha0 h
          · exact hb0 h
        have halg : IsAlgebraic L π := by
          refine ⟨P, hP, ?_⟩
          have k := (root π Blt).2 rfl
          simp only [P, map_sub, map_mul, map_add, map_pow, aeval_X, aeval_C, map_ofNat]
          change 128 * (π - B)^9 - (4 * A + 3 * (π - B)) * π^6 = 0
          rw [k]; ring
        exact (m π).2 (halg.restrictScalars K)
      have htL : t ∈ L := by
        have : t = 2 * (π - B) / π := by
          rw [hB]; field_simp; ring
        rw [this]
        exact div_mem (mul_mem h2 (sub_mem hpi hb)) hpi
      refine ⟨hpi, rt g 4 (by norm_num) ?_⟩
      have : g^4 = t^4 * 4 * π^3 := by
        have e : g = t * s * q^3 := by rw [ht]; field_simp
        rw [e, ← hq4, mul_pow, mul_pow, show s^4 = 4 by
          rw [show s^4 = (s^2)^2 by ring, hs2]; norm_num]
        ring
      rw [this]
      exact mul_mem (mul_mem (pow_mem htL _) h4) (pow_mem hpi _)
    · rintro ⟨hpi, hgL⟩
      have hsL : s ∈ L := rt s 2 (by norm_num) (by rw [hs2]; exact h2)
      have hqL : q ∈ L := rt q 4 (by norm_num) (by rw [hq4]; exact hpi)
      have htL : t ∈ L := by
        rw [ht]; exact div_mem hgL (mul_mem hsL (pow_mem hqL _))
      constructor
      · rw [hA]
        exact sub_mem (mul_mem (div_mem (pow_mem hpi _) h16) (pow_mem htL _))
          (mul_mem (div_mem (mul_mem h3 hpi) h8) htL)
      · rw [hB]
        exact mul_mem hpi (sub_mem (one_mem _) (div_mem htL h2))
