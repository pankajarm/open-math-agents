import OMAStatements.S_mo_151489
import Mathlib

theorem OMA.W245.t6 :
    let F : PowerSeries ℂ := PowerSeries.mk fun n => if n.Prime then 1 else 0
    ¬ ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ) := by
  intro F
  rintro ⟨P, Q, hQ0, hQF⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun n => if n.Prime then 1 else 0 := ⟨_, rfl⟩
  have hF : F = PowerSeries.mk f := by rw [hf]
  have hfP : ∀ n, f n = if n.Prime then 1 else 0 := by intro n; rw [hf]
  have hfeq : ∀ x y, f x = f y → (x.Prime ↔ y.Prime) := by
    intro x y h
    by_cases hx : x.Prime <;> by_cases hy : y.Prime <;> simp [hfP, hx, hy] at h ⊢
  rw [hF] at hQF
  set d := Q.natDegree with hd
  set M := d + P.natDegree + 1 with hM
  have hrec : ∀ m, M ≤ m → Q.coeff 0 * f m
      = -∑ i ∈ Finset.range d, Q.coeff (i+1) * f (m - (i+1)) := by
    intro m hm
    have h1 := congrArg (PowerSeries.coeff m) hQF
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h1
    have h2 : ∑ k ∈ Finset.range (m+1), Q.coeff k * f (m - k)
        = ∑ k ∈ Finset.range (d+1), Q.coeff k * f (m - k) := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      · intro x _ hx
        simp only [Finset.mem_range, not_lt] at hx
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [h2, Finset.sum_range_succ'] at h1
    simp only [Nat.sub_zero] at h1
    linear_combination h1
  have hdet : ∀ m m', M ≤ m → M ≤ m' →
      (∀ j, 1 ≤ j → j ≤ d → f (m - j) = f (m' - j)) → f m = f m' := by
    intro m m' hm hm' hj
    have e1 := hrec m hm
    have e2 := hrec m' hm'
    have : Q.coeff 0 * f m = Q.coeff 0 * f m' := by
      rw [e1, e2]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [hj (i+1) (by omega) (by omega)]
    exact mul_left_cancel₀ hQ0 this
  let W : ℕ → Fin d → Bool := fun n i => decide (Nat.Prime (n + i))
  have key : ∀ a b, a < b → W (M + a) = W (M + b) → False := by
    intro a b hab hW
    have hper : ∀ k, f (M+a+k) = f (M+b+k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < d
        · have h3 := congrFun hW ⟨k, hk⟩
          simp only [W, decide_eq_decide] at h3
          rw [hfP, hfP]
          by_cases h1 : Nat.Prime (M + a + k)
          · have h4 : Nat.Prime (M + b + k) := h3.mp h1
            simp [h1, h4]
          · have h4 : ¬ Nat.Prime (M + b + k) := fun h => h1 (h3.mpr h)
            simp [h1, h4]
        · apply hdet _ _ (by omega) (by omega)
          intro j hj1 hj2
          have := ih (k - j) (by omega)
          rw [show M + a + k - j = M + a + (k - j) by omega,
            show M + b + k - j = M + b + (k - j) by omega]
          exact this
    have hT : ∀ n, M + a ≤ n → (n.Prime ↔ (n + (b - a)).Prime) := by
      intro n hn
      have := hfeq _ _ (hper (n - (M + a)))
      rw [show M + a + (n - (M + a)) = n by omega,
        show M + b + (n - (M + a)) = n + (b - a) by omega] at this
      exact this
    have hTj : ∀ j n, M + a ≤ n → (n.Prime ↔ (n + j * (b - a)).Prime) := by
      intro j
      induction j with
      | zero => intro n _; simp
      | succ j ih =>
        intro n hn
        rw [ih n hn, hT (n + j * (b - a)) (by omega)]
        rw [show n + j * (b - a) + (b - a) = n + (j + 1) * (b - a) by ring]
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (M + a + 2)
    have h5 := (hTj p p (by omega)).mp hp
    rw [show p + p * (b - a) = p * (1 + (b - a)) by ring, Nat.prime_mul_iff] at h5
    have := hp.two_le
    rcases h5 with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => W (M + k))
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := OMA.W245.t6
