import OMAStatements.S_oeis_a192379_c2

/-!
Part (i) is the proof on upstream main of the former edition (proofs/oeis-a192379.lean),
with the namespace renamed. Part (ii) compares coefficients: from X^5 on they vanish by (i),
and below that they are fixed by a(1..4) = 1, 0, 5, 8.
-/

open Polynomial OMA.S_oeis_a192379_c2 in
theorem OMA.S_oeis_a192379_c2.rec_part : ∀ n : ℕ, 4 < n →
    a n = 2 * a (n - 1) + 6 * a (n - 2) - 2 * a (n - 3) - a (n - 4) := by
  rintro (_|_|_|_|m) h <;> try omega
  have E : p (m+4) %ₘ (X^2-X-1)=((2:ℤ) • p (m+3)+(6:ℤ) • p (m+2)-(2:ℤ) • p (m+1)-p m) %ₘ (X^2-X-1) := by
    apply modByMonic_eq_of_dvd_sub (by monicity!)
    refine ⟨(4*X+2)*(pq m).1+(X^2+5*X+7)*(pq m).2,?_⟩
    simp [p,pq,zsmul_eq_mul];ring
  have L := congr(($E).coeff 0)
  simp only [sub_modByMonic,add_modByMonic,smul_modByMonic,coeff_add,coeff_sub,coeff_smul,smul_eq_mul] at L
  exact L

open Polynomial OMA.S_oeis_a192379_c2 in
theorem OMA.S_oeis_a192379_c2.small (n : ℕ) (r : ℤ[X]) (hr : r.degree < 2)
    (h : (X ^ 2 - X - 1 : ℤ[X]) ∣ p n - r) : a n = r.coeff 0 := by
  have m : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  unfold a
  rw [modByMonic_eq_of_dvd_sub m h, (modByMonic_eq_self_iff m).2]
  rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
  exact hr

open Polynomial OMA.S_oeis_a192379_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192379_c2.main := by
  refine ⟨OMA.S_oeis_a192379_c2.rec_part, ?_⟩
  have a1 : a 1 = 1 := by
    rw [OMA.S_oeis_a192379_c2.small 1 1 (by compute_degree!) ⟨0, by simp [p, pq]⟩]; simp
  have a2 : a 2 = 0 := by
    rw [OMA.S_oeis_a192379_c2.small 2 (C 2 * X) (by compute_degree!) ⟨0, by simp [p, pq]; ring⟩]
    simp
  have a3 : a 3 = 5 := by
    rw [OMA.S_oeis_a192379_c2.small 3 (C 4 * X + C 5) (by compute_degree!)
      ⟨3, by simp [p, pq]; ring⟩]
    simp
  have a4 : a 4 = 8 := by
    rw [OMA.S_oeis_a192379_c2.small 4 (C 20 * X + C 8) (by compute_degree!)
      ⟨4 * X + 8, by simp [p, pq]; ring⟩]
    simp
  have R := OMA.S_oeis_a192379_c2.rec_part
  ext n
  set c := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hc
  have e : c * (1 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
          PowerSeries.X ^ 4) =
      c - PowerSeries.C (2 : ℤ) * (c * PowerSeries.X ^ 1)
        - PowerSeries.C (6 : ℤ) * (c * PowerSeries.X ^ 2)
        + PowerSeries.C (2 : ℤ) * (c * PowerSeries.X ^ 3)
        + c * PowerSeries.X ^ 4 := by
    rw [show PowerSeries.C (2 : ℤ) = 2 from map_ofNat _ 2,
      show PowerSeries.C (6 : ℤ) = 6 from map_ofNat _ 6]; ring
  have f : (PowerSeries.X * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℤ) =
      PowerSeries.X ^ 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [show PowerSeries.C (2 : ℤ) = 2 from map_ofNat _ 2]; ring
  rw [e, f]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    hc, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  have t2 : ∀ k, PowerSeries.coeff k (2 : PowerSeries ℤ) = if k = 0 then 2 else 0 := fun k => by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C]
  have t0 : PowerSeries.constantCoeff (2 : PowerSeries ℤ) = 2 := map_ofNat _ 2
  rcases n with _|_|_|_|_|n
  · simp [t0]
  · simp [a1, t2]
  · simp [a1, a2, t2]
  · simp [a1, a2, a3, t2]
  · simp [a1, a2, a3, a4, t2]
  · have := R (n + 5) (by omega)
    simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
      show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega] at this
    have h1 : n + 1 + 1 + 1 + 1 + 1 = n + 5 := by omega
    rw [h1]
    simp only [show ¬ (n + 5 = 0) by omega, show 1 ≤ n + 5 by omega, show 2 ≤ n + 5 by omega,
      show 3 ≤ n + 5 by omega, show 4 ≤ n + 5 by omega, show n + 5 - 1 = n + 4 by omega,
      show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega,
      show n + 5 - 4 = n + 1 by omega, show ¬ (n + 4 = 0) by omega, show ¬ (n + 3 = 0) by omega,
      show ¬ (n + 2 = 0) by omega, show ¬ (n + 1 = 0) by omega, show ¬ (n + 5 = 1) by omega,
      show ¬ (n + 5 = 2) by omega, show ¬ (n + 5 = 3) by omega, if_true, if_false]
    rw [this]; simp [t2]; ring
