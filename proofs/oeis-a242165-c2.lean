import OMAStatements.S_oeis_a242165_c2

open OMA.S_oeis_a242165_c2

private theorem notPower {a t : Nat} (ha : 1 < a) (ht : 1 < t) (eq : 2*t = a+1)
    (q e : Nat) (primeq : prime q) : a*t ≠ q^e := by
  intro bad
  have split (x : Nat) (hx : 1 < x) (d : x ∣ a*t) : q ∣ x := by
    rcases primeq.2 _ (Nat.gcd_dvd_right x q) with one|same
    · have c : Nat.Coprime x q := one
      rw [bad] at d
      have := (c.pow_right e).eq_one_of_dvd d
      omega
    · rw [← same]
      exact Nat.gcd_dvd_left _ _
  have aq := split a ha (Nat.dvd_mul_right _ _)
  have tq := split t ht (Nat.dvd_mul_left _ _)
  have both : q ∣ a+1 := eq ▸ Nat.dvd_mul_left_of_dvd tq 2
  have one : q ∣ 1 := (Nat.dvd_add_right aq).mp both
  exact (Nat.ne_of_gt primeq.1) (Nat.eq_one_of_dvd_one one)

private theorem oddPower {a : Nat} (h : a%2 = 1) (e : Nat) : a^e%2 = 1 := by
  rw [Nat.pow_mod,h,Nat.one_pow]

private theorem fdEven {z : Nat} (f : fd z) (hz : 2 < z) (he : z%2 = 0) :
    z%4 = 0 := by
  obtain ⟨p,j,pr,rfl⟩ := f
  have hp : p%2 = 0 := by
    by_cases h : p%2 = 1
    · have := oddPower h (2^j)
      omega
    omega
  have p2 : p = 2 := by
    rcases pr.2 2 (Nat.dvd_of_mod_eq_zero hp) with h|h
    · omega
    exact h.symm
  subst p
  have ge : 2 ≤ 2^j := by
    by_cases h : 2^j = 1
    · rw [h] at hz
      simp at hz
    have : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
    omega
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ge)

theorem OMA.solution : type_of% @OMA.S_oeis_a242165_c2.main := by
  classical
  intro p j pp odd a n
  have ge : 2 < a := by
    have h := Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) :
      0 < (2:Nat)^(j+1))) p
    have := pp.1
    unfold a
    omega
  have four : a%4 = 1 := by
    have h := oddPower odd (2^j)
    have m : (p^(2^j))%4 = 1 ∨ (p^(2^j))%4 = 3 := by omega
    unfold a
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mod]
    rcases m with e|e <;> rw [e] <;> decide
  let t := (a+1)/2
  have ht : 1 < t := by unfold t; omega
  have eq : 2*t = a+1 := by unfold t; omega
  have nodiv : ∀ q e, prime q → n ≠ q^e := notPower (by omega : 1 < a) ht eq
  have low : a ≤ n := Nat.le_mul_of_pos_right a (by omega : 0 < t)
  have hn : n%2 = 1 := by
    change (a*t)%2 = 1
    rw [Nat.mul_mod, show a%2 = 1 by omega, show t%2 = 1 by omega]
  have witness : works n (n-a) := by
    have scale : 2*n = a*a+a := by
      change 2*(a*t) = _
      rw [Nat.mul_left_comm,eq,Nat.mul_add,Nat.mul_one]
    refine ⟨by omega, ⟨p,j+1,pp, ?_⟩, p,j+1+1,pp, ?_⟩
    · change n-(n-a) = a
      omega
    · rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two]
      change n+(n-a) = a*a
      omega
  have even (r) (hr : r ≤ n-a) (w : works n r) : r%2 = 0 := by
    by_cases good : r%2 = 0
    · exact good
    have x := fdEven w.2.1 (by omega) (by omega)
    have y := fdEven w.2.2 (by omega) (by omega)
    omega
  have ex : ∃ k, works n k := ⟨_,witness⟩
  have wk := Nat.find_spec ex
  have min := Nat.find_min' ex witness
  refine ⟨nodiv,witness,even,Nat.find ex,wk,?_,even _ min wk,min,fun r => Nat.find_min' ex⟩
  apply Nat.pos_of_ne_zero
  intro e
  obtain ⟨q,i,hq,h⟩ := wk.2.2
  rw [e,Nat.add_zero] at h
  exact nodiv q _ hq h
