import OMAStatements.S_oeis_a386251_c2
import Mathlib

/-! Proof of oeis-a386251-c2. Part (iii) is the disproof on upstream main (PR #241825 by
@bigdegenenergy), copied with renamed namespaces. Parts (i) and (ii) are parity and
modulo 8 arguments on the coordinates of the segments. -/

namespace DiagWalkC2

open OMA.S_oeis_a386251_c2

variable {n p : ℕ}

def V (v : Fin 10 → ℤ) (t : ℤ) : Fin (10+p) → ℤ := Fin.append v fun _ => t

theorem E {v : Fin n → ℤ} (h : IsDiag v) : ∑ i, v i^2 = (segLen v : ℤ)^2 := by
  have ⟨L,h⟩ := h.2.1
  have : ∑ i, (v i).natAbs^2 = L^2 := by
    zify
    simpa
  simp [segLen, this, h, Nat.sqrt_eq']

theorem D (h : p = 39960) (v : Fin 10 → ℤ) (t : ℤ) (a : t = 1 ∨ t = -1) (b : ∀ i, v i ≠ 0) (c : ∑ i, v i^2 = 40) : IsDiag (V (p := p) v t) ∧ segLen (V (p := p) v t) = 200 := by
  have s : ∑ i, V (p := p) v t i^2 = 200^2 := by
    obtain rfl | rfl := a <;> simp [V, Fin.sum_univ_add, c, h]
  have k : IsDiag (V (p := p) v t) := by
    refine ⟨Fin.addCases (by simpa [V]) (by simp [V]; omega), ⟨200, s⟩, ?_⟩
    have i : Fin p := ⟨0, by omega⟩
    rw [← Finset.normalize_gcd, normalize_eq_one]
    refine isUnit_of_dvd_unit (Finset.gcd_dvd (Finset.mem_univ (Fin.natAdd 10 i))) ?_
    obtain rfl | rfl := a <;> simp [V]
  have := E k
  exact ⟨k, by zify; nlinarith⟩

theorem C {v w : Fin n → ℤ} : SegCongr v w → ∑ i, |w i|^3 = ∑ i, |v i|^3 := fun ⟨s,h⟩ => by
  simp only [h]
  exact Equiv.sum_comp s fun i => |v i|^3

-- a segment twice as long as the other two forces them to be equal
theorem T {v w z : Fin n → ℤ} (h : ∀ i, v i+w i+z i = 0) (a : IsDiag v) (b : IsDiag w) (c : IsDiag z) (k : ¬SegCongr v w) (x : 200 ≤ segLen v) (y : 200 ≤ segLen w) (m : segLen v+segLen w+segLen z ≤ 800) : segLen z < 400 := by
  by_contra! u
  have : ∑ i, (v i-w i)^2 = 2*∑ i, v i^2+2*∑ i, w i^2-∑ i, z i^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr! 1 with i
    rw [show z i = -(v i+w i) by linarith [h i]]
    ring
  refine k ⟨1, fun i => ?_⟩
  have t := Finset.single_le_sum (fun i _ => sq_nonneg (v i-w i)) (Finset.mem_univ i)
  rw [this, E a, E b, E c, show segLen v = 200 by omega, show segLen w = 200 by omega, show segLen z = 400 by omega] at t
  norm_num at t
  exact congrArg abs (show w i = v i by linarith)

set_option maxHeartbeats 0 in
theorem partIII : ¬ (∀ n : ℕ, 6 ≤ n →
      ∃ w : List (Fin n → ℤ), IsClosedWalk n w ∧ w.length = 3 ∧
        ∀ w' : List (Fin n → ℤ), IsClosedWalk n w' → totalLen w ≤ totalLen w') := by
  intro h
  obtain ⟨p,e⟩ : ∃ p, p = 39960 := ⟨_, rfl⟩
  have ⟨l,⟨_,A,B,S⟩,q,m⟩ := h (10+p) (by omega)
  obtain ⟨v,w,z,rfl⟩ := List.length_eq_three.1 q
  have a := D e ![1,1,1,1,1,1,1,2,2,5] (-1) (by simp) (by decide) (by decide)
  have b := D e ![-1,-1,1,2,3,3,3,1,1,-2] (-1) (by simp) (by decide) (by decide)
  have c := D e ![2,2,-4,-1,-2,-2,-2,-1,-1,-1] 1 (by simp) (by decide) (by decide)
  have d := D e ![-2,-2,2,-2,-2,-2,-2,-2,-2,-2] 1 (by simp) (by decide) (by decide)
  have m := m [_,_,_,_] ⟨by simp, by simpa using ⟨a.1,b.1,c.1,d.1⟩, by
    simp
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> intro h <;> have := C h <;> simp [V, Fin.sum_univ_add, Fin.sum_univ_succ] at this, by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [V]
    fin_cases i <;> rfl⟩
  simp [totalLen, a, b, c, d] at m A B
  have S i : v i+w i+z i = 0 := by simpa [add_assoc] using congrFun S i
  have k {v : Fin (10+p) → ℤ} (h : IsDiag v) : 200 ≤ segLen v := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => v i^2) 1 fun i _ => Int.one_le_abs (h.1 i) |> fun h => by nlinarith [sq_abs (v i)]
    simp [E h, e] at this
    by_contra! h
    nlinarith
  have x := k A.1
  have y := k A.2.1
  have u := k A.2.2
  have o := Finset.card_nsmul_le_sum Finset.univ (fun i => v i^2+w i^2+z i^2) 6 fun i _ => by
    obtain a | a := lt_or_gt_of_ne (A.1.1 i) <;> obtain b | b := lt_or_gt_of_ne (A.2.1.1 i) <;> obtain c | c := lt_or_gt_of_ne (A.2.2.1 i) <;> nlinarith [S i]
  simp [Finset.sum_add_distrib, E A.1, E A.2.1, E A.2.2, e] at o
  have := T S A.1 A.2.1 A.2.2 B.1.1 x y (by omega)
  have := T (fun i => by linarith [S i]) A.1 A.2.2 A.2.1 B.1.2 x u (by omega)
  have := T (fun i => by linarith [S i]) A.2.1 A.2.2 A.1 B.2 y u (by omega)
  zify at *
  nlinarith

/-! Part (i): parity of the total length. -/

theorem segParity {v : Fin n → ℤ} (h : IsDiag v) : Even ((segLen v : ℤ) - ∑ i, v i) := by
  have h1 : Even ((segLen v : ℤ)^2 - ∑ i, v i) := by
    rw [← E h, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ (fun i _ => ?_)
    rw [show v i ^ 2 - v i = v i * (v i - 1) by ring]
    exact Int.even_mul_pred_self (v i)
  have h2 : Even ((segLen v : ℤ)^2 - (segLen v : ℤ)) := by
    rw [show (segLen v : ℤ) ^ 2 - (segLen v : ℤ) = (segLen v : ℤ) * ((segLen v : ℤ) - 1) by ring]
    exact Int.even_mul_pred_self _
  obtain ⟨r, hr⟩ := h1.sub h2
  exact ⟨r, by linarith⟩

theorem listParity : ∀ w : List (Fin n → ℤ), (∀ v ∈ w, IsDiag v) →
    Even ((totalLen w : ℤ) - ∑ i, w.sum i)
  | [], _ => by simp [totalLen]
  | v :: w, h => by
    have hv := segParity (h v (List.mem_cons_self))
    have hw := listParity w (fun u hu => h u (List.mem_cons_of_mem v hu))
    have hT : (totalLen (v :: w) : ℤ) = segLen v + totalLen w := by
      simp [totalLen]
    have hS : ∑ i, (v :: w).sum i = ∑ i, v i + ∑ i, w.sum i := by
      rw [List.sum_cons, ← Finset.sum_add_distrib]
      rfl
    rw [hT, hS]
    obtain ⟨r, hr⟩ := hv.add hw
    exact ⟨r, by linarith⟩

theorem partI : ∀ n : ℕ, ∀ w : List (Fin n → ℤ), IsClosedWalk n w → Even (totalLen w) := by
  intro n w hw
  have := listParity w hw.2.1
  rw [hw.2.2.2] at this
  simpa [Int.even_coe_nat] using this

/-! Part (ii): no 3-segment closed walk in dimension below 6. -/

theorem sq_mod8 (x : ℤ) : x ^ 2 % 8 = x % 2 + 4 * ((x ^ 2 % 8 - x % 2) / 4) ∧
    0 ≤ (x ^ 2 % 8 - x % 2) / 4 ∧ (x ^ 2 % 8 - x % 2) / 4 + x % 2 ≤ 1 := by
  have h8 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  have h2 : x % 2 = (x % 8) % 2 := by omega
  rw [h8, h2]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h7 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  generalize x % 8 = r at *
  interval_cases r <;> norm_num

theorem L_mod8 (L : ℤ) : L ^ 2 % 8 = 0 ∨ L ^ 2 % 8 = 1 ∨ L ^ 2 % 8 = 4 := by
  have h8 : L ^ 2 % 8 = (L % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  rw [h8]
  have h0 : 0 ≤ L % 8 := Int.emod_nonneg L (by norm_num)
  have h7 : L % 8 < 8 := Int.emod_lt_of_pos L (by norm_num)
  generalize L % 8 = r at *
  interval_cases r <;> norm_num

/-- The number k of odd coordinates of an allowed segment, and the facts modulo 8. -/
theorem segCount {v : Fin n → ℤ} (h : IsDiag v) :
    ∃ W : ℤ, 0 ≤ W ∧ 1 ≤ ∑ i, v i % 2 ∧ (∑ i, v i % 2) + W ≤ n ∧
      (((∑ i, v i % 2) + 4 * W) % 8 = 0 ∨ ((∑ i, v i % 2) + 4 * W) % 8 = 1 ∨
        ((∑ i, v i % 2) + 4 * W) % 8 = 4) := by
  refine ⟨∑ i, (v i ^ 2 % 8 - v i % 2) / 4, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => (sq_mod8 (v i)).2.1)
  · by_contra hk
    push Not at hk
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ v i % 2 := fun i _ => Int.emod_nonneg _ (by norm_num)
    have h0 : ∑ i, v i % 2 = 0 := le_antisymm (by omega) (Finset.sum_nonneg hnn)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have hd : (2 : ℤ) ∣ Finset.univ.gcd v :=
      Finset.dvd_gcd (fun i _ => Int.dvd_of_emod_eq_zero (h0 i (Finset.mem_univ i)))
    rw [h.2.2] at hd
    omega
  · rw [← Finset.sum_add_distrib]
    have : ∑ i : Fin n, ((v i % 2) + (v i ^ 2 % 8 - v i % 2) / 4) ≤ ∑ _i : Fin n, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => by have := (sq_mod8 (v i)).2.2; omega)
    simpa using this
  · have hs : (segLen v : ℤ) ^ 2 % 8 = (∑ i, v i ^ 2 % 8) % 8 := by
      rw [← E h, Finset.sum_int_mod]
    have he : ∑ i, v i ^ 2 % 8 = (∑ i, v i % 2) + 4 * ∑ i, (v i ^ 2 % 8 - v i % 2) / 4 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (sq_mod8 (v i)).1)
    rw [← he, ← hs]
    exact L_mod8 _

theorem coord3 (x y z : ℤ) (h : x + y + z = 0) :
    x % 2 = x % 2 * (y % 2) + x % 2 * (z % 2) ∧
    y % 2 = x % 2 * (y % 2) + y % 2 * (z % 2) ∧
    z % 2 = x % 2 * (z % 2) + y % 2 * (z % 2) ∧
    x % 2 * (y % 2) + x % 2 * (z % 2) + y % 2 * (z % 2) ≤ 1 := by
  have hz : z % 2 = (- x - y) % 2 := by rw [show z = -x - y by omega]
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
  · have : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z
    rw [hx, hy]
    rcases this with h3 | h3 <;> rw [h3] <;> omega

theorem k14 (k W n : ℤ) (h0 : 0 ≤ W) (h1 : 1 ≤ k) (h2 : k + W ≤ n) (hn : n ≤ 5)
    (h3 : (k + 4 * W) % 8 = 0 ∨ (k + 4 * W) % 8 = 1 ∨ (k + 4 * W) % 8 = 4) : k = 1 ∨ k = 4 := by
  omega

theorem pmnn {n : ℕ} (a b : Fin n → ℤ) : 0 ≤ ∑ i, a i % 2 * (b i % 2) :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (Int.emod_nonneg _ (by norm_num)) (Int.emod_nonneg _ (by norm_num)))

theorem partII : ∀ n : ℕ, n < 6 → ∀ w : List (Fin n → ℤ), IsClosedWalk n w → w.length ≠ 3 := by
  intro n hn w hw hl
  obtain ⟨u, v, z, rfl⟩ := List.length_eq_three.1 hl
  obtain ⟨_, A, _, S⟩ := hw
  have hu : IsDiag u := A u (by simp)
  have hv : IsDiag v := A v (by simp)
  have hz : IsDiag z := A z (by simp)
  have S3 i : u i + v i + z i = 0 := by simpa [add_assoc] using congrFun S i
  obtain ⟨Wu, hWu0, hku, hWu, hmu⟩ := segCount hu
  obtain ⟨Wv, hWv0, hkv, hWv, hmv⟩ := segCount hv
  obtain ⟨Wz, hWz0, hkz, hWz, hmz⟩ := segCount hz
  have eu : ∑ i, u i % 2 = ∑ i, u i % 2 * (v i % 2) + ∑ i, u i % 2 * (z i % 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (coord3 _ _ _ (S3 i)).1)
  have ev : ∑ i, v i % 2 = ∑ i, u i % 2 * (v i % 2) + ∑ i, v i % 2 * (z i % 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (coord3 _ _ _ (S3 i)).2.1)
  have ez : ∑ i, z i % 2 = ∑ i, u i % 2 * (z i % 2) + ∑ i, v i % 2 * (z i % 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (coord3 _ _ _ (S3 i)).2.2.1)
  have etot : ∑ i, u i % 2 * (v i % 2) + ∑ i, u i % 2 * (z i % 2) + ∑ i, v i % 2 * (z i % 2) ≤ n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : ∑ i : Fin n, (u i % 2 * (v i % 2) + u i % 2 * (z i % 2) + v i % 2 * (z i % 2)) ≤
        ∑ _i : Fin n, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => (coord3 _ _ _ (S3 i)).2.2.2)
    simpa using this
  have hn' : (n : ℤ) ≤ 5 := by omega
  have ku := k14 _ _ _ hWu0 hku hWu hn' hmu
  have kv := k14 _ _ _ hWv0 hkv hWv hn' hmv
  have kz := k14 _ _ _ hWz0 hkz hWz hn' hmz
  have n1 := pmnn u v
  have n2 := pmnn u z
  have n3 := pmnn v z
  rw [eu] at ku
  rw [ev] at kv
  rw [ez] at kz
  generalize ∑ i, u i % 2 * (v i % 2) = X at *
  generalize ∑ i, u i % 2 * (z i % 2) = Y at *
  generalize ∑ i, v i % 2 * (z i % 2) = Z at *
  omega

end DiagWalkC2

theorem OMA.solution : type_of% @OMA.S_oeis_a386251_c2.main :=
  ⟨DiagWalkC2.partI, DiagWalkC2.partII, DiagWalkC2.partIII⟩
