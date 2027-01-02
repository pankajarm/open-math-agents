import OMAStatements.S_mo_455114_c2

open OMA.S_mo_455114_c2

namespace ArithmeticCalculation

variable {S : Finset ℕ} {ℓ p : ℕ} {Pic Br T : Type} {H : ℕ → Type}
  [AddCommGroup Pic] [AddCommGroup Br] [AddCommGroup T] [∀ n, AddCommGroup (H n)]
  (X : ArithmeticOpen S ℓ Pic Br T H)

include X in
private lemma picZero (c : Pic) : c = 0 := by
  obtain ⟨s,a,hs,rfl⟩ := X.generate c
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨prime,notMem⟩ := hs q hq
  have h := X.principal q prime.pos
  rw [prime.primeFactors,Finset.sum_singleton,if_neg notMem,prime.factorization_self,
    one_smul] at h
  rw [h,smul_zero]

private lemma kummerInjective (n : ℕ) : Function.Injective (X.brauer n) := by
  intro x y h
  have h0 : X.brauer n (x-y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨c,hc⟩ := (X.kummer n _).mp h0
  rw [picZero X c,map_zero,map_zero] at hc
  exact sub_eq_zero.mp hc.symm

private lemma denominator (hl : Nat.Prime ℓ) (n : ℕ) :
    addOrderOf (fraction ℓ n) = ℓ^n := by
  exact AddCircle.addOrderOf_period_div (pow_pos hl.pos n)

private lemma transition (hl : Nat.Prime ℓ) (n : ℕ) :
    ℓ • fraction ℓ (n+1) = fraction ℓ n := by
  have h : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  unfold fraction
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

private lemma liftInvariants (hl : ℓ ∈ S) (hp : p ∈ S) (n : ℕ) :
    ∃ b, X.inv b = localValues ℓ p n ∧ X.realPlace b = 0 := by
  apply X.reciprocity
  · intro q hq
    have h1 : q ≠ ℓ := fun e => hq (e.symm ▸ hl)
    have h2 : q ≠ p := fun e => hq (e.symm ▸ hp)
    simp [localValues,h1,h2]
  · simp
  · simp [localValues,Finset.sum_sub_distrib,hl,hp]

private lemma towerStep (hl : Nat.Prime ℓ) (p n : ℕ) :
    ℓ • localValues ℓ p (n+1) = localValues ℓ p n := by
  funext q
  simp only [Pi.smul_apply,localValues,smul_sub]
  split_ifs <;> simp [transition hl]

private lemma killed (hl : Nat.Prime ℓ) (p n : ℕ) :
    (ℓ^n : ℕ) • localValues ℓ p n = 0 := by
  have h : (ℓ^n : ℕ) • fraction ℓ n = 0 := by
    rw [← denominator hl n,addOrderOf_nsmul_eq_zero]
  funext q
  simp only [Pi.smul_apply,localValues,smul_sub]
  split_ifs <;> simp [h]

private lemma exactOrder (hl : Nat.Prime ℓ) (hne : ℓ ≠ p) (n : ℕ) (z : H n)
    (hv : X.inv (X.brauer n z) = localValues ℓ p n) :
    addOrderOf z = ℓ^n := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply kummerInjective X n
    rw [map_nsmul,map_zero]
    exact (X.image n _).mpr ⟨z,rfl⟩
  · rw [← denominator hl n]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    have h := congrArg (fun x => X.inv (X.brauer n x) ℓ) (addOrderOf_nsmul_eq_zero z)
    simpa only [map_nsmul,map_zero,hv,Pi.smul_apply,Pi.zero_apply,localValues,↓reduceIte,if_neg hne,sub_zero] using h

end ArithmeticCalculation

open ArithmeticCalculation in
theorem OMA.solution : type_of% @OMA.S_mo_455114_c2.main := by
  intro S primes ℓ p hl hp hne Pic Br T H _ _ _ _ X
  have hprime := primes ℓ hl
  choose b hb hb' using liftInvariants X hl hp
  have annihilated : ∀ n, (ℓ^n : ℕ) • b n = 0 := by
    intro n
    apply X.detect
    · rw [map_nsmul,hb,killed hprime,map_zero]
    · rw [map_nsmul,hb',smul_zero,map_zero]
  have lifts : ∀ n, ∃ x, X.brauer n x = b n :=
    fun n => (X.image n _).mp (annihilated n)
  choose x hx using lifts
  have compatible : ∀ n, X.reduce n (x (n+1)) = x n := by
    intro n
    apply kummerInjective X n
    rw [X.natural,hx,hx]
    apply X.detect
    · rw [map_nsmul,hb,hb,towerStep hprime]
    · rw [map_nsmul,hb',hb',smul_zero]
  obtain ⟨t,ht⟩ := X.milnor x compatible
  have hv (n : ℕ) : X.inv (X.brauer n (X.proj n t)) = localValues ℓ p n := by
    rw [ht,hx,hb]
  have ho (n : ℕ) := exactOrder X hprime hne n (X.proj n t) (hv n)
  refine ⟨picZero X,t, fun n => ⟨hv n,?_,ho n⟩,?_⟩
  · rw [ht,hx,hb']
  · intro m hm
    have hmt : m • t ≠ 0 := by
      intro h
      have hdiv : addOrderOf (X.proj m t) ∣ m :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,h,map_zero])
      rw [ho] at hdiv
      have hlt : m < ℓ^m := lt_of_lt_of_le m.lt_two_pow_self (Nat.pow_le_pow_left hprime.two_le _)
      exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hm hdiv)
    exact ⟨hmt,fun c => by rw [picZero X c,map_zero]; exact Ne.symm hmt⟩
