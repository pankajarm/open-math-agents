import OMAStatements.S_mo_426437

open OMA.S_mo_426437

theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  refine ⟨0, 0, 1, by norm_num, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : (0 : FiniteDivisor) = finitePrincipal f := by
    have := congrArg Prod.fst hf
    simpa [principal] using this
  have h2 : (-1 : ℝ) = -Real.log (|(f.val : ℝ)| ^ 2) := by
    have := congrArg Prod.snd hf
    simpa only [Prod.snd_sub, principal, zero_sub] using this
  have hlog : Real.log (|(f.val : ℝ)| ^ 2) = 1 := by linarith
  have hnum_ne : f.val.num.natAbs ≠ 0 := by
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr f.ne_zero)
  have hden_ne : f.val.den ≠ 0 := f.val.den_nz
  have hcop : Nat.Coprime f.val.num.natAbs f.val.den := f.val.reduced
  have hpf : ∀ p : ℕ, p.Prime →
      f.val.num.natAbs.factorization p = f.val.den.factorization p := by
    intro p hp
    have h0 := congrArg (fun d : FiniteDivisor => d ⟨p, hp⟩) h1
    simp only [Finsupp.coe_zero, Pi.zero_apply, finitePrincipal,
      Finsupp.comapDomain_apply, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.mapRange_apply] at h0
    omega
  have hnum_one : f.val.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpos : 0 < f.val.num.natAbs.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hnum_ne hdvd
    have hpos' : 0 < f.val.den.factorization p := by
      rw [← hpf p hp]; exact hpos
    have hdvd' : p ∣ f.val.den := Nat.dvd_of_factorization_pos hpos'.ne'
    have hpdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd hdvd'
    exact hp.not_dvd_one hpdvd1
  have hden_one : f.val.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpos : 0 < f.val.den.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hden_ne hdvd
    have hpos' : 0 < f.val.num.natAbs.factorization p := by
      rw [hpf p hp]; exact hpos
    have hdvd' : p ∣ f.val.num.natAbs := Nat.dvd_of_factorization_pos hpos'.ne'
    have hpdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd' hdvd
    exact hp.not_dvd_one hpdvd1
  have habs : |(f.val : ℝ)| = 1 := by
    have hq : f.val = 1 ∨ f.val = -1 := by
      have hdiv := Rat.num_div_den f.val
      rcases Int.natAbs_eq_iff.mp hnum_one with hnum | hnum
      · left; rw [← hdiv, hnum, hden_one]; norm_num
      · right; rw [← hdiv, hnum, hden_one]; norm_num
    rcases hq with hq | hq <;> simp [hq]
  rw [habs] at hlog
  norm_num at hlog
