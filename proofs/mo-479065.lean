import OMAStatements.S_mo_479065

theorem OMA.solution : type_of% @OMA.S_mo_479065.main := by
  intro p n hp hpn
  constructor
  · rintro ⟨j, _, hj, _⟩
    omega
  · intro h4
    refine ⟨n / 2, by omega, by omega, ?_⟩
    intro hd
    have h1 : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show n / 2 ≤ n by omega)]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
    rw [hp.dvd_factorial] at h1
    omega
