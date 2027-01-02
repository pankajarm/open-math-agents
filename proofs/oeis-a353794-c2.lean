import OMAStatements.S_oeis_a353794_c2
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a353794_c2

private theorem shifted_bound {p r : ℕ} (hp : p.Prime)
    (hr : r ∈ (successorPrime p + 1).primeFactorsList) : r ≤ p := by
  have hq : p + 1 ≤ successorPrime p ∧ (successorPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have h₂ := hp.two_le
  have ho := hq.2.eq_two_or_odd
  have hrp := Nat.prime_of_mem_primeFactorsList hr
  have hro := hrp.eq_two_or_odd
  have hrle := Nat.le_of_mem_primeFactorsList hr
  by_contra h
  have hqr : successorPrime p ≤ r :=
    Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨by omega, hrp⟩
  have heq : r = successorPrime p := by omega
  have hd := Nat.dvd_of_mem_primeFactorsList hr
  rw [heq] at hd
  have hone := (Nat.dvd_add_right (dvd_refl (successorPrime p))).mp hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hone
  omega

private theorem excludes_larger {p P : ℕ} (hp : p.Prime) (hP : P.Prime) (hle : p ≤ P) :
    ¬ P ∣ A353791 (successorPrime p + 1) := by
  apply hP.prime.not_dvd_prod
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have hr₂ := (Nat.prime_of_mem_primeFactorsList hr).two_le
  have hrp := shifted_bound hp hr
  have hb := Nat.findGreatest_le (P := Nat.Prime) (r - 1)
  intro hd
  rcases hP.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega : 0 < r - 1) h
    omega
  · unfold predecessorPrime at h
    have := Nat.le_of_dvd (by omega : 0 < max 1 (Nat.findGreatest Nat.Prime (r - 1))) h
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a353794_c2.main := by
  intro n hn h
  obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have ha' := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mpr ⟨ha,had⟩
  let P := Nat.findGreatest (fun t => t ∈ n.primeFactorsList) n
  have hm : P ∈ n.primeFactorsList :=
    Nat.findGreatest_spec (P := fun t => t ∈ n.primeFactorsList)
      (Nat.le_of_mem_primeFactorsList ha') ha'
  have hP := Nat.prime_of_mem_primeFactorsList hm
  have hex : ¬ P ∣ A353794Squarefree n h := by
    apply hP.prime.not_dvd_prod
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact excludes_larger (Nat.prime_of_mem_primeFactorsList hp) hP
      (Nat.le_findGreatest (P := fun t => t ∈ n.primeFactorsList)
        (Nat.le_of_mem_primeFactorsList hp) hp)
  have hnd : ¬ n ∣ A353794Squarefree n h :=
    fun hd => hex (dvd_trans (Nat.dvd_of_mem_primeFactorsList hm) hd)
  exact ⟨hnd, fun hd => hnd (dvd_trans (dvd_mul_right n _) hd)⟩
