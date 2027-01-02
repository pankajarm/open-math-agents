import OMAStatements.S_mo_362628_c2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Data.Finite.Prod

open OMA.S_mo_362628_c2

private theorem estimate {m B n : ℕ} (hB : B > 0) (hn : n > 0)
    (hm : marked m B n) : rad n ^ m ≤ B^m * n := by
  have aux (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      (∏ ℓ ∈ s, ℓ^m) ∣ B^m * n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ℓ s hl ih =>
      have hl' := hs (Finset.mem_insert_self ℓ s)
      have hs' : s ⊆ n.primeFactors := fun i hi => hs (Finset.mem_insert_of_mem hi)
      have hd : ℓ^m ∣ B^m * n := by
        by_cases hb : ℓ ∣ B
        · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb m) _
        · exact dvd_mul_of_dvd_right (hm ℓ hl' hb) _
      rw [Finset.prod_insert hl]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hd (ih hs')
      apply Nat.coprime_prod_right_iff.mpr
      intro i hi
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl')
        (Nat.prime_of_mem_primeFactors (hs' hi))).mpr
          (fun e => hl (e.symm ▸ hi))).pow m m
  unfold rad
  rw [← Finset.prod_pow]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hB) hn) (aux _ (fun _ hx => hx))

theorem OMA.solution : type_of% @OMA.S_mo_362628_c2.main := by
  intro p q r B _ _ _ hB
  let N := p*q*r
  let R := q*r + p*r + p*q
  let D (x : ℕ × ℕ) := rad x.1 * rad x.2 * rad (x.1+x.2)
  have bound (x : ℕ × ℕ) (hx : x ∈ points p q r B) :
      D x ^ N ≤ (B^N)^3 * (x.1+x.2)^R := by
    obtain ⟨ha,hb,_,h₁,h₂,h₃⟩ := hx
    have step (n m t : ℕ) (hn : 0 < n) (hle : n ≤ x.1+x.2)
        (hm : marked m B n) (he : m*t = N) :
        rad n ^ N ≤ B^N * (x.1+x.2)^t := by
      have e := Nat.pow_le_pow_left (estimate hB hn hm) t
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, he] at e
      exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))
    unfold D
    rw [Nat.mul_pow, Nat.mul_pow]
    apply (Nat.mul_le_mul (Nat.mul_le_mul
      (step _ _ (q*r) ha (by omega) h₁ (by unfold N; ring))
      (step _ _ (p*r) hb (by omega) h₂ (by unfold N; ring)))
      (step _ _ (p*q) (by omega) le_rfl h₃ (by unfold N; ring))).trans
    unfold R
    rw [Nat.pow_add, Nat.pow_add]
    exact le_of_eq (by ring)
  refine ⟨bound, ?_⟩
  intro hR habc
  change R < N at hR
  obtain ⟨C,hC⟩ := habc N (by omega)
  let H := C^N * ((B^N)^3)^(N+1)
  have ht (x : ℕ × ℕ) (hx : x ∈ points p q r B) : x.1+x.2 ≤ H := by
    let c := x.1 + x.2
    have hc : 0 < c := Nat.add_pos_left hx.1 _
    have hd : R*(N+1)+1 ≤ N*N := by
      have e := Nat.mul_le_mul_right (N+1) (show R+1 ≤ N by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add N, Nat.mul_one] at e
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hc : 0 < c^(R*(N+1)))
    have e : c^N ≤ C * (D x)^(N+1) := hC _ _ hx.1 hx.2.1 hx.2.2.1
    calc
      c * c^(R*(N+1)) = c^(R*(N+1)+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ c^(N*N) := Nat.pow_le_pow_right hc hd
      _ = (c^N)^N := Nat.pow_mul _ _ _
      _ ≤ (C * D x ^ (N+1)) ^ N := Nat.pow_le_pow_left e _
      _ = C^N * (D x ^ N)^(N+1) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (N+1), Nat.pow_mul (D x)]
      _ ≤ C^N * ((B^N)^3 * c^R)^(N+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound x hx) _)
      _ = H * c^(R*(N+1)) := by
        unfold H
        rw [Nat.mul_pow _ (c^R), ← Nat.pow_mul c, Nat.mul_assoc]
  refine ⟨⟨H,ht⟩, ((Set.finite_Iic H).prod (Set.finite_Iic H)).subset ?_⟩
  intro x hx
  have h := ht x hx
  exact ⟨show x.1 ≤ H by omega, show x.2 ≤ H by omega⟩
