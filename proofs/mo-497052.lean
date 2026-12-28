import OMAStatements.S_mo_497052

namespace MO497052

open Real Filter Topology MeasureTheory OMA.S_mo_497052

/-- Generic sign function `±1` for an arithmetic function `a : ℕ → ℕ`. -/
noncomputable def signFn (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if (a n : ℝ) < Real.log (Real.log (n : ℝ)) + c then -1 else 1

/-- Generic harmonic partial sum `∑_{n=2}^x signFn a c n / n`. -/
noncomputable def harmSum (a : ℕ → ℕ) (c : ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 x, signFn a c n / (n : ℝ)

/-- Real Dirichlet series `∑_{n=2}^∞ signFn a c n / n^{1 + δ}`. -/
noncomputable def dirichletSign (a : ℕ → ℕ) (c δ : ℝ) : ℝ :=
  ∑' n : ℕ, if 2 ≤ n then signFn a c n / (n : ℝ) ^ (1 + δ) else 0

/-- Constant-threshold real Dirichlet series `∑_{n=1}^∞ (1 - 2 · 1_{a(n) ≤ k}) / n^{1 + α}`. -/
noncomputable def constThreshSum (a : ℕ → ℕ) (k : ℕ) (α : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then (if a n ≤ k then (-1 : ℝ) else 1) / (n : ℝ) ^ (1 + α) else 0

/-- Characteristic Dirichlet series `∑_{n=1}^∞ exp(i θ a(n)) / n^{1 + α}` for real `α > 0`. -/
noncomputable def charDirichlet (a : ℕ → ℕ) (θ α : ℝ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n then
    Complex.exp (((θ * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
  else 0

/-- Real zeta at `1 + α` (`α > 0`). -/
noncomputable def realZeta (α : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + α) else 0

/-- Smooth Euler-factor hypothesis for an arithmetic function `a : ℕ → ℕ` with real shift `C_a`. -/
def HasGoodEulerFactor (a : ℕ → ℕ) (C_a : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 / 4 →
      ∃ G : ℝ → ℂ,
        ContinuousOn G (Set.Icc (-Real.pi) Real.pi) ∧
        (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
          charDirichlet a θ α =
            Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.log (realZeta α) : ℝ) : ℂ)) * G θ) ∧
        (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M) ∧
        (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
          ‖G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)‖ ≤ M * (θ ^ 2 + α)) ∧
        (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
          |(G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|))

/-- Block weight `W(j, v) = exp(-exp(j - v)) - exp(-exp(j + 1 - v))` for `j : ℤ`, `v : ℝ`. -/
noncomputable def blockWeight (j : ℤ) (v : ℝ) : ℝ :=
  Real.exp (-Real.exp ((j : ℝ) - v)) - Real.exp (-Real.exp ((j : ℝ) + 1 - v))

/-- Sawtooth limit function `Ψ(v)` in telescoping form. -/
noncomputable def psiFunc (v : ℝ) : ℝ :=
  v - (∑' j : ℕ, Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - v)))
    + (∑' m : ℕ, (1 - Real.exp (-Real.exp (-((m : ℝ)) - v))))

end MO497052


namespace MO497052

namespace Part1

open Real Filter Topology

/-! ### Section 1: Bounds on `realZeta` and prime series -/

lemma realZeta_term_eq {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + α) else 0) = ((n : ℝ) ^ (1 + α))⁻¹ := by
  by_cases hn : 1 ≤ n
  · simp [hn, one_div]
  · have hn0 : n = 0 := by omega
    subst hn0
    have hne : (1 + α : ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow hne]

lemma realZeta_eq_tsum_inv {α : ℝ} (hα : 0 < α) :
    realZeta α = ∑' n : ℕ, ((n : ℝ) ^ (1 + α))⁻¹ := by
  unfold realZeta
  congr 1
  ext n
  exact realZeta_term_eq hα n

lemma summable_inv_rpow {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹) :=
  Real.summable_nat_rpow_inv.mpr (by linarith)

lemma inv_rpow_step_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ ≤
      ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α ∧
    ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α ≤ ((n : ℝ) ^ (1 + α))⁻¹ := by
  let a : ℝ := (n : ℝ)
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast Nat.lt_succ_self n
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  let g : ℝ → ℝ := fun x => -(x ^ (-α)) / α
  let g' : ℝ → ℝ := fun x => (x ^ (1 + α))⁻¹
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro x hx
    have hxpos : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact (((Real.continuousAt_rpow_const x (-α) (Or.inl hxpos)).neg).div_const α).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
    have h2 : HasDerivAt g (-((-α) * x ^ (-α - 1)) / α) x := (h1.neg).div_const α
    have heq : -((-α) * x ^ (-α - 1)) / α = g' x := by
      have hαne : α ≠ 0 := ne_of_gt hα
      have hexp : -α - 1 = -(1 + α) := by ring
      dsimp [g']
      rw [hexp, Real.rpow_neg hxpos.le]
      field_simp [hαne]
    rwa [heq] at h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hcont hderiv
  have hslope_eq : (g b - g a) / (b - a) = (a ^ (-α) - b ^ (-α)) / α := by
    dsimp [g]
    rw [hba, div_one]
    ring
  rw [hslope_eq] at hslope
  have hcpos : 0 < c := lt_trans ha hc.1
  have h1a : 0 ≤ 1 + α := by linarith
  have hpow1 : a ^ (1 + α) ≤ c ^ (1 + α) := Real.rpow_le_rpow ha.le hc.1.le h1a
  have hpow2 : c ^ (1 + α) ≤ b ^ (1 + α) := Real.rpow_le_rpow hcpos.le hc.2.le h1a
  have hapow : 0 < a ^ (1 + α) := Real.rpow_pos_of_pos ha _
  have hcpow : 0 < c ^ (1 + α) := Real.rpow_pos_of_pos hcpos _
  rw [← hslope]
  dsimp [g']
  exact ⟨inv_anti₀ hcpow hpow2, inv_anti₀ hapow hpow1⟩

lemma sum_Ico_telescope {α : ℝ} (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) =
      1 - ((N + 1 : ℕ) : ℝ) ^ (-α) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
    ring

lemma realZeta_lower_bound {α : ℝ} (hα : 0 < α) : 1 / α ≤ realZeta α := by
  rw [realZeta_eq_tsum_inv hα]
  have hsum := summable_inv_rpow hα
  have hle : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (-α)) / α ≤ ∑' n : ℕ, ((n : ℝ) ^ (1 + α))⁻¹ := by
    intro N
    calc
      (1 - ((N + 1 : ℕ) : ℝ) ^ (-α)) / α
          = (∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) / α := by
            rw [sum_Ico_telescope]
      _ = ∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α := by
            rw [Finset.sum_div]
      _ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ) ^ (1 + α))⁻¹ := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact (inv_rpow_step_bounds hα (Finset.mem_Ico.mp hn).1).2
      _ ≤ ∑' n : ℕ, ((n : ℝ) ^ (1 + α))⁻¹ := by
            refine hsum.sum_le_tsum (Finset.Ico 1 (N + 1)) fun n _ => ?_
            exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have htend_nat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have htend_pow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp htend_nat
  have htend : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (-α)) / α) atTop (𝓝 (1 / α)) := by
    simpa [sub_zero, one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_pow).div_const α
  exact le_of_tendsto htend (Eventually.of_forall hle)

lemma realZeta_upper_bound {α : ℝ} (hα : 0 < α) : realZeta α ≤ 1 / α + 1 := by
  rw [realZeta_eq_tsum_inv hα]
  have hsum := summable_inv_rpow hα
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) ^ (1 + α))⁻¹ ≤ 1 / α + 1 := by
    intro N
    cases N with
    | zero =>
      simp
      positivity
    | succ M =>
      cases M with
      | zero =>
        have hne : (1 + α : ℝ) ≠ 0 := by linarith
        simp [Real.zero_rpow hne]
        positivity
      | succ K =>
        have hsplit : ∑ n ∈ Finset.range (K + 2), ((n : ℝ) ^ (1 + α))⁻¹ =
            ((0 : ℝ) ^ (1 + α))⁻¹ + ((1 : ℝ) ^ (1 + α))⁻¹ +
              ∑ n ∈ Finset.Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.cast_zero]
          have hshift : ∑ x ∈ Finset.range K, (((x + 1 + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ =
              ∑ n ∈ Finset.Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ := by
            rw [Finset.sum_Ico_eq_sum_range]
            simp only [add_tsub_cancel_right]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hnat : x + 1 + 1 = 1 + x + 1 := by omega
            rw [hnat]
          rw [hshift]
          ring
        rw [hsplit]
        have hne : (1 + α : ℝ) ≠ 0 := by linarith
        rw [Real.zero_rpow hne, inv_zero, Real.one_rpow, inv_one, zero_add]
        have hsum_le : ∑ n ∈ Finset.Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ ≤ 1 / α := by
          calc
            ∑ n ∈ Finset.Ico 1 (K + 1), (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹
                ≤ ∑ n ∈ Finset.Ico 1 (K + 1), ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  exact (inv_rpow_step_bounds hα (Finset.mem_Ico.mp hn).1).1
            _ = (1 - ((K + 1 : ℕ) : ℝ) ^ (-α)) / α := by
                  rw [← Finset.sum_div, sum_Ico_telescope]
            _ ≤ 1 / α := by
                  have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-α) :=
                    Real.rpow_nonneg (Nat.cast_nonneg _) _
                  exact div_le_div_of_nonneg_right (by linarith) hα.le
        linarith
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

/-! ### Section 2: Prime helpers and `realZeta` Euler product -/

def p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
def p3 : Nat.Primes := ⟨3, Nat.prime_three⟩

lemma p2_ne_p3 : p2 ≠ p3 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [p2, p3] at this

lemma primes_trichotomy (p : Nat.Primes) : p = p2 ∨ p = p3 ∨ 5 ≤ (p : ℕ) := by
  have h2 : 2 ≤ (p : ℕ) := p.2.two_le
  by_cases h5 : 5 ≤ (p : ℕ)
  · exact Or.inr (Or.inr h5)
  · have h4 : (p : ℕ) ≠ 4 := fun h => by
      have hp := p.2
      rw [h] at hp
      exact absurd hp (by decide)
    have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by omega
    rcases h23 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))

lemma add_split_primes (g : Nat.Primes → ℂ) (p : Nat.Primes) :
    (if p = p2 then g p2 else 0) + (if p = p3 then g p3 else 0) +
      (if 5 ≤ (p : ℕ) then g p else 0) = g p := by
  rcases primes_trichotomy p with rfl | rfl | h5
  · have h5' : ¬ (5 ≤ (p2 : ℕ)) := by decide
    simp [p2_ne_p3, h5']
  · have h5' : ¬ (5 ≤ (p3 : ℕ)) := by decide
    simp [p2_ne_p3.symm, h5']
  · have hne2 : p ≠ p2 := fun h => by subst h; norm_num [p2] at h5
    have hne3 : p ≠ p3 := fun h => by subst h; norm_num [p3] at h5
    simp [hne2, hne3, h5]

lemma mul_split_primes (g : Nat.Primes → ℂ) (p : Nat.Primes) :
    (if p = p2 then g p2 else 1) * (if p = p3 then g p3 else 1) *
      (if 5 ≤ (p : ℕ) then g p else 1) = g p := by
  rcases primes_trichotomy p with rfl | rfl | h5
  · have h5' : ¬ (5 ≤ (p2 : ℕ)) := by decide
    simp [p2_ne_p3, h5']
  · have h5' : ¬ (5 ≤ (p3 : ℕ)) := by decide
    simp [p2_ne_p3.symm, h5']
  · have hne2 : p ≠ p2 := fun h => by subst h; norm_num [p2] at h5
    have hne3 : p ≠ p3 := fun h => by subst h; norm_num [p3] at h5
    simp [hne2, hne3, h5]

noncomputable def primeInv (p : Nat.Primes) (α : ℝ) : ℝ := ((p : ℝ) ^ (1 + α))⁻¹

lemma primeInv_pos (p : Nat.Primes) (α : ℝ) : 0 < primeInv p α := by
  unfold primeInv
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  exact inv_pos.mpr (Real.rpow_pos_of_pos hp _)

lemma primeInv_le_inv (p : Nat.Primes) {α : ℝ} (hα : 0 ≤ α) :
    primeInv p α ≤ (p : ℝ)⁻¹ := by
  unfold primeInv
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpow : (p : ℝ) ≤ (p : ℝ) ^ (1 + α) := by
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  exact inv_anti₀ hp0 hpow

lemma primeInv_le_half (p : Nat.Primes) {α : ℝ} (hα : 0 ≤ α) :
    primeInv p α ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  exact (primeInv_le_inv p hα).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2)

lemma primeInv_le_fifth {p : Nat.Primes} (hp5 : 5 ≤ (p : ℕ)) {α : ℝ} (hα : 0 ≤ α) :
    primeInv p α ≤ 1 / 5 := by
  have hp5' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  exact (primeInv_le_inv p hα).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp5')

lemma primeInv_zero (p : Nat.Primes) : primeInv p 0 = (p : ℝ)⁻¹ := by
  simp [primeInv]

lemma primeInv_sq_le (p : Nat.Primes) {α : ℝ} (hα : 0 ≤ α) :
    (primeInv p α) ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
  rw [← inv_pow]
  exact pow_le_pow_left₀ (primeInv_pos p α).le (primeInv_le_inv p hα) 2

lemma summable_prime_inv_sq : Summable (fun p : Nat.Primes => ((p : ℝ) ^ (2 : ℕ))⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact hnat.comp_injective Subtype.val_injective

lemma summable_prime_inv_three_halves :
    Summable (fun p : Nat.Primes => ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact hnat.comp_injective Subtype.val_injective

noncomputable def S2 : ℝ := ∑' p : Nat.Primes, ((p : ℝ) ^ (2 : ℕ))⁻¹
noncomputable def S32 : ℝ := ∑' p : Nat.Primes, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma S2_nonneg : 0 ≤ S2 :=
  tsum_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _)

lemma S32_nonneg : 0 ≤ S32 :=
  tsum_nonneg fun _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma primeInv_pow_eq (p : Nat.Primes) (α : ℝ) (e : ℕ) :
    (((p ^ e : ℕ) : ℝ) ^ (1 + α))⁻¹ = (primeInv p α) ^ e := by
  unfold primeInv
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg (p : ℕ)),
    mul_comm, Real.rpow_mul (Nat.cast_nonneg (p : ℕ)), Real.rpow_natCast, inv_pow]

lemma realZeta_hasProd {α : ℝ} (hα : 0 < α) :
    HasProd (fun p : Nat.Primes => (1 - primeInv p α)⁻¹) (realZeta α) := by
  let f : ℕ → ℝ := fun n => if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + α) else 0
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n _
    dsimp [f]
    by_cases hm : 1 ≤ m
    · by_cases hn : 1 ≤ n
      · have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m)
          (Nat.cast_nonneg n), one_div, mul_inv]
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
  have hsum : Summable (fun n : ℕ => ‖f n‖) := by
    have hnorm : (fun n : ℕ => ‖f n‖) = fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹ := by
      ext n
      rw [Real.norm_of_nonneg]
      · exact realZeta_term_eq hα n
      · dsimp [f]
        split_ifs
        · positivity
        · exact le_rfl
    rw [hnorm]
    exact summable_inv_rpow hα
  have hprod := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
  refine hprod.congr_fun fun p => ?_
  have hterm : (fun e : ℕ => f ((p : ℕ) ^ e)) = fun e : ℕ => (primeInv p α) ^ e := by
    ext e
    have hpe : 1 ≤ (p : ℕ) ^ e := Nat.one_le_pow e _ p.2.pos
    dsimp [f]
    rw [if_pos hpe, one_div]
    exact primeInv_pow_eq p α e
  rw [hterm, tsum_geometric_of_lt_one (primeInv_pos p α).le
    ((primeInv_le_half p hα.le).trans_lt (by norm_num))]

lemma hasSum_neg_log_one_sub_primeInv {α : ℝ} (hα : 0 < α) :
    HasSum (fun p : Nat.Primes => -Real.log (1 - primeInv p α)) (Real.log (realZeta α)) := by
  have hsum_x : Summable (fun p : Nat.Primes => primeInv p α) :=
    (summable_inv_rpow hα).comp_injective Subtype.val_injective
  have hsum_log : Summable (fun p : Nat.Primes => -Real.log (1 - primeInv p α)) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hsum_x.mul_left 2)
    · have h1 : 0 < 1 - primeInv p α := by linarith [primeInv_le_half p hα.le]
      have h2 : 1 - primeInv p α ≤ 1 := by linarith [primeInv_pos p α]
      exact neg_nonneg.mpr (Real.log_nonpos h1.le h2)
    · have hx0 := primeInv_pos p α
      have hx12 := primeInv_le_half p hα.le
      have h1 : 0 < 1 - primeInv p α := by linarith
      have hlog : -Real.log (1 - primeInv p α) = Real.log ((1 - primeInv p α)⁻¹) :=
        (Real.log_inv _).symm
      rw [hlog]
      have hle1 : Real.log ((1 - primeInv p α)⁻¹) ≤ (1 - primeInv p α)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      have hle2 : (1 - primeInv p α)⁻¹ - 1 = primeInv p α / (1 - primeInv p α) := by
        field_simp [ne_of_gt h1]
        ring
      have hle3 : primeInv p α / (1 - primeInv p α) ≤ 2 * primeInv p α := by
        rw [div_le_iff₀ h1]
        nlinarith
      linarith
  have hpos : ∀ p : Nat.Primes, 0 < (1 - primeInv p α)⁻¹ := fun p =>
    inv_pos.mpr (by linarith [primeInv_le_half p hα.le])
  have hsum_log' : HasSum (fun p : Nat.Primes => Real.log ((1 - primeInv p α)⁻¹))
      (∑' p : Nat.Primes, -Real.log (1 - primeInv p α)) := by
    simpa only [Real.log_inv] using hsum_log.hasSum
  have hprod_exp : HasProd (fun p : Nat.Primes => (1 - primeInv p α)⁻¹)
      (Real.exp (∑' p : Nat.Primes, -Real.log (1 - primeInv p α))) :=
    Real.hasProd_of_hasSum_log hpos hsum_log'
  have hEq : realZeta α = Real.exp (∑' p : Nat.Primes, -Real.log (1 - primeInv p α)) :=
    (realZeta_hasProd hα).unique hprod_exp
  rw [hEq, Real.log_exp]
  exact hsum_log.hasSum

lemma zetaPow_hasProd (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasProd
      (fun p : Nat.Primes =>
        Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((-Real.log (1 - primeInv p α) : ℝ) : ℂ)))
      (Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.log (realZeta α) : ℝ) : ℂ))) := by
  have h1 : HasSum (fun p : Nat.Primes => ((-Real.log (1 - primeInv p α) : ℝ) : ℂ))
      ((Real.log (realZeta α) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hasSum_neg_log_one_sub_primeInv hα)) |>
      fun h => by
        simpa [HasSum, Function.comp_def, Complex.ofReal_sum] using h
  have h2 := h1.mul_left (Complex.exp ((θ : ℂ) * Complex.I))
  simpa [Function.comp_def] using h2.cexp

/-! ### Section 3: Elementary trig, exp, and log bounds -/

lemma norm_cexp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * (Real.sin (θ / 2)) ^ 2 := by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h3 := Real.cos_sq_add_sin_sq (θ / 2)
        have hmul : 2 * (θ / 2) = θ := by ring
        rw [hmul] at this
        linarith
      nlinarith
    rw [htrig, sq_abs]
    have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hs2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

lemma norm_cexp_I_sub_one_le_two (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
  calc
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := by norm_num

lemma abs_cos_sub_one_le (θ : ℝ) : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    have h3 := Real.cos_sq_add_sin_sq (θ / 2)
    have hmul : 2 * (θ / 2) = θ := by ring
    rw [hmul] at h2
    linarith
  rw [hcos, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg _)]
  have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hs2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

lemma abs_sin_sub_self_le_of_le_one {θ : ℝ} (hθ : |θ| ≤ 1) :
    |Real.sin θ - θ| ≤ |θ| ^ 3 := by
  have h := Real.sin_bound hθ
  have h1 : |Real.sin θ - θ| ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |-(θ ^ 3 / 6)| := by
    have heq : Real.sin θ - θ = (Real.sin θ - (θ - θ ^ 3 / 6)) + -(θ ^ 3 / 6) := by ring
    rw [heq]
    exact abs_add_le _ _
  have h2 : |-(θ ^ 3 / 6)| = |θ| ^ 3 / 6 := by
    rw [abs_neg, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have h5 : |θ| ^ 5 ≤ |θ| ^ 3 := by
    have hnn := abs_nonneg θ
    have hsq : |θ| ^ 2 ≤ 1 := by nlinarith
    have hcu : 0 ≤ |θ| ^ 3 := pow_nonneg hnn 3
    calc |θ| ^ 5 = |θ| ^ 3 * |θ| ^ 2 := by ring
      _ ≤ |θ| ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq hcu
      _ = |θ| ^ 3 := mul_one _
  linarith [pow_nonneg (abs_nonneg θ) 3]

lemma abs_sin_sub_self_le (θ : ℝ) : |Real.sin θ - θ| ≤ 2 * |θ| ^ 3 := by
  by_cases hθ : |θ| ≤ 1
  · linarith [abs_sin_sub_self_le_of_le_one hθ, pow_nonneg (abs_nonneg θ) 3]
  · push Not at hθ
    have h1 : |Real.sin θ - θ| ≤ |Real.sin θ| + |θ| := abs_sub _ _
    have h2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h3 : |θ| ≤ |θ| ^ 3 := by
      have hsq : 1 ≤ |θ| ^ 2 := by nlinarith
      nlinarith
    linarith

lemma abs_cexp_I_sub_one_sq_im_le (θ : ℝ) :
    |((Complex.exp ((θ : ℂ) * Complex.I) - 1) ^ 2).im| ≤ |θ| ^ 3 := by
  have him : ((Complex.exp ((θ : ℂ) * Complex.I) - 1) ^ 2).im =
      2 * (Real.cos θ - 1) * Real.sin θ := by
    rw [sq, Complex.mul_im]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    ring
  rw [him, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc := abs_cos_sub_one_le θ
  have hs : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  rw [hsq] at hc
  calc
    2 * |Real.cos θ - 1| * |Real.sin θ|
        ≤ 2 * (|θ| ^ 2 / 2) * |θ| := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hs (abs_nonneg _) ?_
          positivity
    _ = |θ| ^ 3 := by ring

lemma norm_cexp_I_sub_one_sub_I_mul_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 2 * θ ^ 2 := by
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤
      |(Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I).re| +
        |(Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I).re =
      Real.cos θ - 1 := by
    simp
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I).im =
      Real.sin θ - θ := by
    simp
  rw [hre, him] at hnorm
  have hc := abs_cos_sub_one_le θ
  have hs := abs_sin_sub_self_le_of_le_one hθ
  have hcu : |θ| ^ 3 ≤ θ ^ 2 := by
    rw [← sq_abs θ]
    nlinarith [abs_nonneg θ]
  linarith [sq_nonneg θ]

lemma abs_exp_sub_one_le {r R : ℝ} (hr : |r| ≤ R) :
    |Real.exp r - 1| ≤ Real.exp R * |r| := by
  have hR : 0 ≤ R := le_trans (abs_nonneg r) hr
  by_cases h0 : 0 ≤ r
  · have hpos : 0 ≤ Real.exp r - 1 := by linarith [Real.one_le_exp h0]
    rw [abs_of_nonneg hpos, abs_of_nonneg h0]
    have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    have h2 : (1 - r) * Real.exp r ≤ 1 := by
      have hexp := Real.exp_pos r
      calc (1 - r) * Real.exp r ≤ Real.exp (-r) * Real.exp r :=
            mul_le_mul_of_nonneg_right h1 hexp.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp r - 1 ≤ r * Real.exp r := by linarith
    have hrR : r ≤ R := by rwa [abs_of_nonneg h0] at hr
    calc Real.exp r - 1 ≤ Real.exp r * r := by linarith
      _ ≤ Real.exp R * r := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrR) h0
  · push Not at h0
    have hneg : Real.exp r - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr h0.le]
    rw [abs_of_nonpos hneg, abs_of_neg h0]
    have h1 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
    have h2 : -(Real.exp r - 1) ≤ -r := by linarith
    have h3 : 1 ≤ Real.exp R := Real.one_le_exp hR
    nlinarith

lemma norm_clog_one_add_sub_self_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h := Complex.norm_log_one_add_sub_self_le hz1
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := h
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by
      gcongr
    _ = ‖z‖ ^ 2 := by ring

lemma logTaylor_three (z : ℂ) : Complex.logTaylor 3 z = z - z ^ 2 / 2 := by
  simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma norm_clog_one_add_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 2 hz1
  rw [logTaylor_three] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hnn : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
  calc
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ ≤ ‖z‖ ^ (2 + 1) * (1 - ‖z‖)⁻¹ / (2 + 1) := h
    _ ≤ ‖z‖ ^ 3 * 2 / 3 := by
      norm_num
      gcongr
    _ ≤ ‖z‖ ^ 3 := by linarith

lemma abs_add_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |x + Real.log (1 - x)| ≤ x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  have hnorm : ‖((-x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx0]
    exact hx
  have h := norm_clog_one_add_sub_self_le_sq hnorm
  have hlog : Complex.log (1 + ((-x : ℝ) : ℂ)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    have h1x_eq : (1 : ℂ) + ((-x : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1x_eq, ← Complex.ofReal_log h1.le]
  rw [hlog] at h
  have hsub : ((Real.log (1 - x) : ℝ) : ℂ) - ((-x : ℝ) : ℂ) = (((x + Real.log (1 - x) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs] at h
  have hsq : ‖((-x : ℝ) : ℂ)‖ ^ 2 = x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx0]
  rwa [hsq] at h

lemma abs_div_one_sub_add_log_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |x / (1 - x) + Real.log (1 - x)| ≤ 3 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  have heq : x / (1 - x) + Real.log (1 - x) = x ^ 2 / (1 - x) + (x + Real.log (1 - x)) := by
    field_simp [ne_of_gt h1]
    ring
  rw [heq]
  have htri := abs_add_le (x ^ 2 / (1 - x)) (x + Real.log (1 - x))
  have hfirst : |x ^ 2 / (1 - x)| ≤ 2 * x ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) h1.le), div_le_iff₀ h1]
    nlinarith
  have hsecond := abs_add_log_one_sub_le hx0 hx
  linarith

lemma primeInv_sub_bounds (p : Nat.Primes) {α : ℝ} (hα : 0 < α) :
    0 ≤ (p : ℝ)⁻¹ - primeInv p α ∧
      (p : ℝ)⁻¹ - primeInv p α ≤ (p : ℝ)⁻¹ * (α * Real.log (p : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : 0 ≤ (p : ℝ)⁻¹ - primeInv p α := sub_nonneg.mpr (primeInv_le_inv p hα.le)
  refine ⟨h1, ?_⟩
  have hfact : primeInv p α = (p : ℝ)⁻¹ * Real.exp (-α * Real.log (p : ℝ)) := by
    unfold primeInv
    rw [Real.rpow_add hp0, Real.rpow_one, mul_inv, Real.rpow_def_of_pos hp0, ← Real.exp_neg]
    congr 2
    ring
  rw [hfact]
  have hdiff : (p : ℝ)⁻¹ - (p : ℝ)⁻¹ * Real.exp (-α * Real.log (p : ℝ)) =
      (p : ℝ)⁻¹ * (1 - Real.exp (-α * Real.log (p : ℝ))) := by ring
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp0.le)
  have hexp := Real.add_one_le_exp (-α * Real.log (p : ℝ))
  linarith

lemma inv_sq_mul_log_prime_le (p : Nat.Primes) :
    ((p : ℝ)⁻¹) ^ 2 * Real.log (p : ℝ) ≤ 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  let r : ℝ := (p : ℝ) ^ (1 / 2 : ℝ)
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr2 : r ^ (2 : ℕ) = (p : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have hlog : Real.log (p : ℝ) ≤ 2 * r := by
    have hl1 : Real.log (p : ℝ) = 2 * Real.log r := by
      rw [← hr2, Real.log_pow]
      norm_num
    have hl2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
    linarith
  have hmul : ((p : ℝ)⁻¹) ^ 2 * (2 * r) = 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    dsimp [r]
    have hpow : (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add hp0]
      norm_num
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
    have h32ne : (p : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp0 _)
    rw [inv_pow]
    field_simp [hpne, h32ne]
    nlinarith
  calc
    ((p : ℝ)⁻¹) ^ 2 * Real.log (p : ℝ) ≤ ((p : ℝ)⁻¹) ^ 2 * (2 * r) :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ = 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := hmul

lemma abs_c_omega_sub_le (p : Nat.Primes) {α : ℝ} (hα : 0 < α) :
    |(primeInv p α + Real.log (1 - primeInv p α)) - ((p : ℝ)⁻¹ + Real.log (1 - (p : ℝ)⁻¹))| ≤
      4 * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set a := primeInv p α
  set b := (p : ℝ)⁻¹
  have ha0 : 0 < a := primeInv_pos p α
  have hb12 : b ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    dsimp [b]
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hab : a ≤ b := primeInv_le_inv p hα.le
  by_cases heq : a = b
  · rw [heq, sub_self, abs_zero]
    positivity
  · have hlt : a < b := lt_of_le_of_ne hab heq
    let φ : ℝ → ℝ := fun t => t + Real.log (1 - t)
    let φ' : ℝ → ℝ := fun t => 1 - (1 - t)⁻¹
    have hcont : ContinuousOn φ (Set.Icc a b) := by
      intro t ht
      have ht1 : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2, hb12])
      exact (continuousAt_id.add
        ((continuousAt_const.sub continuousAt_id).log ht1)).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht1 : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2, hb12])
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := h1.log ht1
      have h3 : HasDerivAt φ (1 + (-1) / (1 - t)) t := (hasDerivAt_id t).add h2
      have hval : 1 + (-1) / (1 - t) = φ' t := by
        dsimp [φ']
        ring
      rwa [hval] at h3
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hderiv
    have hdiff : φ a - φ b = -(φ' c * (b - a)) := by
      have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hmul : φ' c * (b - a) = φ b - φ a := (eq_div_iff hne).mp hslope
      linarith
    have hc1 : 0 < 1 - c := by linarith [hc.2, hb12]
    have hφ' : |φ' c| ≤ 2 * b := by
      have heq' : φ' c = -(c / (1 - c)) := by
        dsimp [φ']
        field_simp [ne_of_gt hc1]
        ring
      rw [heq', abs_neg, abs_of_nonneg (div_nonneg (lt_trans ha0 hc.1).le hc1.le)]
      rw [div_le_iff₀ hc1]
      nlinarith [hc.2, hb12]
    have hsub := (primeInv_sub_bounds p hα).2
    have hlog := inv_sq_mul_log_prime_le p
    calc
      |φ a - φ b| = |φ' c| * (b - a) := by
        rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (2 * b) * (b * (α * Real.log (p : ℝ))) := by
        refine mul_le_mul hφ' hsub (sub_nonneg.mpr hab) ?_
        have : 0 ≤ b := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
      _ = 2 * α * (b ^ 2 * Real.log (p : ℝ)) := by ring
      _ ≤ 2 * α * (2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        exact mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = 4 * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring

lemma abs_c_Omega_sub_le (p : Nat.Primes) {α : ℝ} (hα : 0 < α) :
    |(primeInv p α / (1 - primeInv p α) + Real.log (1 - primeInv p α)) -
      ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) + Real.log (1 - (p : ℝ)⁻¹))| ≤
      8 * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set a := primeInv p α
  set b := (p : ℝ)⁻¹
  have ha0 : 0 < a := primeInv_pos p α
  have hb12 : b ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    dsimp [b]
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hab : a ≤ b := primeInv_le_inv p hα.le
  by_cases heq : a = b
  · rw [heq, sub_self, abs_zero]
    positivity
  · have hlt : a < b := lt_of_le_of_ne hab heq
    let φ : ℝ → ℝ := fun t => t / (1 - t) + Real.log (1 - t)
    let φ' : ℝ → ℝ := fun t => t / (1 - t) ^ 2
    have hcont : ContinuousOn φ (Set.Icc a b) := by
      intro t ht
      have ht1 : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2, hb12])
      exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) ht1).add
        ((continuousAt_const.sub continuousAt_id).log ht1)).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht1 : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2, hb12])
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hq : HasDerivAt (fun x : ℝ => x / (1 - x))
          ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t := (hasDerivAt_id t).div h1 ht1
      have hl : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := h1.log ht1
      have hsum : HasDerivAt φ ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2 + (-1) / (1 - t)) t :=
        hq.add hl
      have hval : (1 * (1 - t) - t * (-1)) / (1 - t) ^ 2 + (-1) / (1 - t) = φ' t := by
        dsimp [φ']
        field_simp [ht1]
        ring
      rwa [hval] at hsum
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hderiv
    have hdiff : φ a - φ b = -(φ' c * (b - a)) := by
      have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hmul : φ' c * (b - a) = φ b - φ a := (eq_div_iff hne).mp hslope
      linarith
    have hc1 : 1 / 2 ≤ 1 - c := by linarith [hc.2, hb12]
    have hc1sq : (1 / 4 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith
    have hφ' : |φ' c| ≤ 4 * b := by
      dsimp [φ']
      rw [abs_of_nonneg (div_nonneg (lt_trans ha0 hc.1).le (sq_nonneg _))]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hc.2, hb12]
    have hsub := (primeInv_sub_bounds p hα).2
    have hlog := inv_sq_mul_log_prime_le p
    calc
      |φ a - φ b| = |φ' c| * (b - a) := by
        rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (4 * b) * (b * (α * Real.log (p : ℝ))) := by
        refine mul_le_mul hφ' hsub (sub_nonneg.mpr hab) ?_
        have : 0 ≤ b := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
      _ = 4 * α * (b ^ 2 * Real.log (p : ℝ)) := by ring
      _ ≤ 4 * α * (2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        exact mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = 8 * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring

/-! ### Section 4: From `H` to `Complex.exp H` (shared small-`θ` lemma) -/

lemma exp_small_theta_bounds
    {C0 Cα θ α K : ℝ} {z : ℂ}
    (hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) (hθ : |θ| ≤ 1 / 4)
    (hC : |Cα - C0| ≤ K * α)
    (hz2 : ‖z - ((Cα * θ : ℝ) : ℂ) * Complex.I‖ ≤ K * θ ^ 2)
    (hz3 : |z.im - Cα * θ| ≤ K * |θ| ^ 3) :
    let R := K / 16
    let Bt := |C0| + 2 * K
    let Cre := Real.exp R * K + Bt ^ 2 / 2
    let Cim := Real.exp R * K * Bt + 2 * Bt ^ 3 + K
    ‖Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)‖ ≤
        (Cre + Cim + K) * (θ ^ 2 + α) ∧
      |(Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).im| ≤
        (Cim + K) * (|θ| ^ 3 + α * |θ|) := by
  intro R Bt Cre Cim
  set r : ℝ := z.re
  set t : ℝ := z.im
  have hr : |r| ≤ K * θ ^ 2 := by
    have h1 : |r| = |(z - ((Cα * θ : ℝ) : ℂ) * Complex.I).re| := by
      simp [r]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hz2
  have hθ2_le : θ ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs θ]
    nlinarith [abs_nonneg θ]
  have hrR : |r| ≤ R := by
    dsimp [R]
    nlinarith
  have hCα_abs : |Cα| ≤ |C0| + K := by
    have htri : |Cα| ≤ |Cα - C0| + |C0| := by
      simpa [sub_add_cancel] using abs_add_le (Cα - C0) C0
    nlinarith
  have ht_le : |t| ≤ Bt * |θ| := by
    have htri : |t| ≤ |t - Cα * θ| + |Cα * θ| := by
      simpa [sub_add_cancel] using abs_add_le (t - Cα * θ) (Cα * θ)
    have hcu : |θ| ^ 3 ≤ |θ| := by
      have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
      nlinarith [abs_nonneg θ]
    have hmul : |Cα * θ| = |Cα| * |θ| := abs_mul Cα θ
    dsimp [Bt]
    nlinarith [abs_nonneg θ]
  have hexp_r : |Real.exp r - 1| ≤ Real.exp R * K * θ ^ 2 := by
    calc |Real.exp r - 1| ≤ Real.exp R * |r| := abs_exp_sub_one_le hrR
      _ ≤ Real.exp R * (K * θ ^ 2) := mul_le_mul_of_nonneg_left hr (Real.exp_pos R).le
      _ = Real.exp R * K * θ ^ 2 := by ring
  have hre_bound : |(Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).re| ≤ Cre * θ ^ 2 := by
    have hre_eq : (Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).re =
        (Real.exp r - 1) * Real.cos t + (Real.cos t - 1) := by
      simp only [Complex.sub_re, Complex.exp_re, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, r, t]
      ring
    rw [hre_eq]
    have htri := abs_add_le ((Real.exp r - 1) * Real.cos t) (Real.cos t - 1)
    have h1 : |(Real.exp r - 1) * Real.cos t| ≤ Real.exp R * K * θ ^ 2 := by
      rw [abs_mul]
      calc |Real.exp r - 1| * |Real.cos t| ≤ |Real.exp r - 1| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg _)
        _ = |Real.exp r - 1| := mul_one _
        _ ≤ Real.exp R * K * θ ^ 2 := hexp_r
    have h2 : |Real.cos t - 1| ≤ Bt ^ 2 / 2 * θ ^ 2 := by
      have hc := abs_cos_sub_one_le t
      have ht2 : t ^ 2 ≤ (Bt * |θ|) ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      have hsq : (Bt * |θ|) ^ 2 = Bt ^ 2 * θ ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    dsimp [Cre]
    linarith
  have him_bound : |(Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).im| ≤
      Cim * |θ| ^ 3 + K * (α * |θ|) := by
    have him_eq : (Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).im =
        (Real.exp r - 1) * Real.sin t + (Real.sin t - t) + (t - Cα * θ) + (Cα - C0) * θ := by
      simp only [Complex.sub_im, Complex.exp_im, Complex.add_im, Complex.one_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, r, t]
      ring
    rw [him_eq]
    have htri1 := abs_add_le ((Real.exp r - 1) * Real.sin t + (Real.sin t - t) + (t - Cα * θ))
      ((Cα - C0) * θ)
    have htri2 := abs_add_le ((Real.exp r - 1) * Real.sin t + (Real.sin t - t)) (t - Cα * θ)
    have htri3 := abs_add_le ((Real.exp r - 1) * Real.sin t) (Real.sin t - t)
    have h1 : |(Real.exp r - 1) * Real.sin t| ≤ Real.exp R * K * Bt * |θ| ^ 3 := by
      rw [abs_mul]
      have hs : |Real.sin t| ≤ Bt * |θ| := Real.abs_sin_le_abs.trans ht_le
      calc |Real.exp r - 1| * |Real.sin t|
          ≤ (Real.exp R * K * θ ^ 2) * (Bt * |θ|) := by
            refine mul_le_mul hexp_r hs (abs_nonneg _) ?_
            positivity
        _ = Real.exp R * K * Bt * (|θ| ^ 2 * |θ|) := by rw [sq_abs]; ring
        _ = Real.exp R * K * Bt * |θ| ^ 3 := by ring
    have h2 : |Real.sin t - t| ≤ 2 * Bt ^ 3 * |θ| ^ 3 := by
      have hs := abs_sin_sub_self_le t
      have ht3 : |t| ^ 3 ≤ (Bt * |θ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht_le 3
      calc |Real.sin t - t| ≤ 2 * |t| ^ 3 := hs
        _ ≤ 2 * (Bt * |θ|) ^ 3 := by linarith
        _ = 2 * Bt ^ 3 * |θ| ^ 3 := by ring
    have h4 : |(Cα - C0) * θ| ≤ K * (α * |θ|) := by
      rw [abs_mul]
      calc |Cα - C0| * |θ| ≤ (K * α) * |θ| := mul_le_mul_of_nonneg_right hC (abs_nonneg θ)
        _ = K * (α * |θ|) := by ring
    dsimp [Cim]
    linarith
  have hBt_nn : 0 ≤ Bt := by dsimp [Bt]; positivity
  have hCre_nn : 0 ≤ Cre := by dsimp [Cre]; positivity
  have hCim_nn : 0 ≤ Cim := by dsimp [Cim]; positivity
  refine ⟨?_, ?_⟩
  · have hnorm := Complex.norm_le_abs_re_add_abs_im
      (Complex.exp z - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I))
    have hθ3_le : |θ| ^ 3 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      nlinarith [abs_nonneg θ]
    have hαθ_le : α * |θ| ≤ α := by nlinarith [abs_nonneg θ]
    have h1 : Cim * |θ| ^ 3 ≤ Cim * θ ^ 2 := mul_le_mul_of_nonneg_left hθ3_le hCim_nn
    have h2 : K * (α * |θ|) ≤ K * α := mul_le_mul_of_nonneg_left hαθ_le hK
    nlinarith [sq_nonneg θ]
  · nlinarith [pow_nonneg (abs_nonneg θ) 3, mul_nonneg hα0.le (abs_nonneg θ)]

/-! ### Section 5: Generic builder for `HasGoodEulerFactor` -/

noncomputable def charTerm (a : ℕ → ℕ) (θ α : ℝ) (n : ℕ) : ℂ :=
  if 1 ≤ n then
    Complex.exp (((θ * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
  else 0

lemma charTerm_cpow_eq {n : ℕ} (_hn : 1 ≤ n) (α : ℝ) :
    ((n : ℂ) ^ ((1 + α : ℝ) : ℂ)) = (((n : ℝ) ^ (1 + α) : ℝ) : ℂ) := by
  have h1 : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [h1, ← Complex.ofReal_cpow (Nat.cast_nonneg n) (1 + α)]

lemma charDirichlet_hasProd
    (a : ℕ → ℕ) (ha1 : a 1 = 0)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → m.Coprime n → a (m * n) = a m + a n)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, charTerm a θ α ((p : ℕ) ^ e))
      (charDirichlet a θ α) := by
  have hf0 : charTerm a θ α 0 = 0 := by simp [charTerm]
  have hf1 : charTerm a θ α 1 = 1 := by
    simp [charTerm, ha1]
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      charTerm a θ α (m * n) = charTerm a θ α m * charTerm a θ α n := by
    intro m n hcop
    dsimp [charTerm]
    by_cases hm : 1 ≤ m
    · by_cases hn : 1 ≤ n
      · have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
        simp only [hm, hn, hmn, ↓reduceIte, hamul hm hn hcop]
        rw [charTerm_cpow_eq hm, charTerm_cpow_eq hn, charTerm_cpow_eq hmn]
        push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        push_cast
        rw [mul_add, add_mul, Complex.exp_add, mul_div_mul_comm]
      · have hn0 : n = 0 := by omega
        subst hn0
        simp
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
  have hsum : Summable (fun n : ℕ => ‖charTerm a θ α n‖) := by
    have hnorm : (fun n : ℕ => ‖charTerm a θ α n‖) = fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹ := by
      ext n
      by_cases hn : 1 ≤ n
      · dsimp [charTerm]
        rw [if_pos hn, charTerm_cpow_eq hn, norm_div]
        have hcast : ((θ : ℂ) * ((a n : ℕ) : ℂ)) = ((θ * (a n : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_div]
      · have hn0 : n = 0 := by omega
        subst hn0
        have hne : (1 + α : ℝ) ≠ 0 := by linarith
        simp [charTerm, Real.zero_rpow hne]
    rw [hnorm]
    exact summable_inv_rpow hα
  exact EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0

lemma build_hasGoodEulerFactor
    (a : ℕ → ℕ) (ha1 : a 1 = 0)
    (hamul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → m.Coprime n → a (m * n) = a m + a n)
    (F h : Nat.Primes → ℝ → ℝ → ℂ)
    (c : Nat.Primes → ℝ → ℝ)
    (Ktail Kc Kdiff Kquad Kcub : ℝ)
    (hKtail : 0 ≤ Ktail) (_hKc : 0 ≤ Kc) (hKdiff : 0 ≤ Kdiff)
    (_hKquad : 0 ≤ Kquad) (_hKcub : 0 ≤ Kcub)
    (hEuler : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ) (p : Nat.Primes),
      Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((-Real.log (1 - primeInv p α) : ℝ) : ℂ)) *
        F p θ α = ∑' e : ℕ, charTerm a θ α ((p : ℕ) ^ e))
    (hF_cont : ∀ (α : ℝ), 0 < α → ∀ (p : Nat.Primes), Continuous (fun θ => F p θ α))
    (hF_bound : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ) (p : Nat.Primes), ‖F p θ α‖ ≤ 8)
    (hTail_cont : ∀ (α : ℝ), 0 < α → ∀ (p : Nat.Primes), 5 ≤ (p : ℕ) →
      Continuous (fun θ => h p θ α))
    (hTail_exp : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ) (p : Nat.Primes), 5 ≤ (p : ℕ) →
      Complex.exp (h p θ α) = F p θ α)
    (hTail_bound : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ) (p : Nat.Primes), 5 ≤ (p : ℕ) →
      ‖h p θ α‖ ≤ Ktail * ((p : ℝ) ^ (2 : ℕ))⁻¹)
    (hSmall_exp : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ), |θ| ≤ 1 / 4 → ∀ (p : Nat.Primes),
      Complex.exp (h p θ α) = F p θ α)
    (hSmall_quad : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ), |θ| ≤ 1 / 4 → ∀ (p : Nat.Primes),
      ‖h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I‖ ≤ Kquad * θ ^ 2 * ((p : ℝ) ^ (2 : ℕ))⁻¹)
    (hSmall_cub : ∀ (α : ℝ), 0 < α → ∀ (θ : ℝ), |θ| ≤ 1 / 4 → ∀ (p : Nat.Primes),
      |(h p θ α).im - c p α * θ| ≤ Kcub * |θ| ^ 3 * ((p : ℝ) ^ (2 : ℕ))⁻¹)
    (hc_bound : ∀ (α : ℝ), 0 ≤ α → ∀ (p : Nat.Primes), |c p α| ≤ Kc * ((p : ℝ) ^ (2 : ℕ))⁻¹)
    (hc_diff : ∀ (α : ℝ), 0 < α → ∀ (p : Nat.Primes),
      |c p α - c p 0| ≤ Kdiff * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :
    HasGoodEulerFactor a (∑' p : Nat.Primes, c p 0) := by
  set C0 : ℝ := ∑' p : Nat.Primes, c p 0
  set M0 : ℝ := 64 * Real.exp (Ktail * S2)
  set K : ℝ := max (Kdiff * S32) (max (Kquad * S2) (Kcub * S2))
  have hK : 0 ≤ K := le_trans (mul_nonneg hKdiff S32_nonneg) (le_max_left _ _)
  set R : ℝ := K / 16
  set Bt : ℝ := |C0| + 2 * K
  set Cre : ℝ := Real.exp R * K + Bt ^ 2 / 2
  set Cim : ℝ := Real.exp R * K * Bt + 2 * Bt ^ 3 + K
  set Mlarge : ℝ := 64 * (M0 + 1 + |C0| * Real.pi)
  set M : ℝ := max (max M0 1) (max (Cre + Cim + K) Mlarge)
  have hM0_pos : 0 < M0 := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) ((le_max_right M0 1).trans (le_max_left _ _))
  refine ⟨M, hM_pos, fun α hα0 hα1 => ?_⟩
  let tailH : ℝ → ℂ := fun θ => ∑' p : Nat.Primes, if 5 ≤ (p : ℕ) then h p θ α else 0
  let G : ℝ → ℂ := fun θ => F p2 θ α * F p3 θ α * Complex.exp (tailH θ)
  have htail_norm_le : ∀ (p : Nat.Primes) (θ : ℝ),
      ‖if 5 ≤ (p : ℕ) then h p θ α else 0‖ ≤ Ktail * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro p θ
    split_ifs with h5
    · exact hTail_bound α hα0 θ p h5
    · simp
      exact mul_nonneg hKtail (inv_nonneg.mpr (sq_nonneg _))
  have htail_sum_bound : Summable (fun p : Nat.Primes => Ktail * ((p : ℝ) ^ (2 : ℕ))⁻¹) :=
    summable_prime_inv_sq.mul_left Ktail
  have htail_summable : ∀ θ : ℝ, Summable (fun p : Nat.Primes => if 5 ≤ (p : ℕ) then h p θ α else 0) :=
    fun θ => Summable.of_norm_bounded htail_sum_bound (fun p => htail_norm_le p θ)
  have htail_cont : Continuous tailH := by
    refine continuous_tsum (fun p => ?_) htail_sum_bound (fun p θ => htail_norm_le p θ)
    by_cases h5 : 5 ≤ (p : ℕ)
    · simp only [h5, ↓reduceIte]
      exact hTail_cont α hα0 p h5
    · simp only [h5, ↓reduceIte]
      exact continuous_const
  have hG_cont : Continuous G :=
    ((hF_cont α hα0 p2).mul (hF_cont α hα0 p3)).mul (Complex.continuous_exp.comp htail_cont)
  have hG_euler : ∀ θ : ℝ,
      charDirichlet a θ α =
        Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.log (realZeta α) : ℝ) : ℂ)) * G θ := by
    intro θ
    have hprod_tail : HasProd (fun p : Nat.Primes => if 5 ≤ (p : ℕ) then F p θ α else 1)
        (Complex.exp (tailH θ)) := by
      have hcexp := (htail_summable θ).hasSum.cexp
      refine hcexp.congr_fun fun p => ?_
      dsimp [Function.comp_def]
      split_ifs with h5
      · exact (hTail_exp α hα0 θ p h5).symm
      · exact Complex.exp_zero.symm
    have hprod_p2 : HasProd (fun p : Nat.Primes => if p = p2 then F p2 θ α else 1) (F p2 θ α) :=
      hasProd_ite_eq p2 (F p2 θ α)
    have hprod_p3 : HasProd (fun p : Nat.Primes => if p = p3 then F p3 θ α else 1) (F p3 θ α) :=
      hasProd_ite_eq p3 (F p3 θ α)
    have hprod_F : HasProd (fun p : Nat.Primes => F p θ α) (G θ) := by
      have hmul3 := (hprod_p2.mul hprod_p3).mul hprod_tail
      refine hmul3.congr_fun fun p => ?_
      exact (mul_split_primes (fun q => F q θ α) p).symm
    have hprod_tot := (zetaPow_hasProd θ hα0).mul hprod_F
    have hprod_char := charDirichlet_hasProd a ha1 hamul θ hα0
    have hprod_tot' : HasProd (fun p : Nat.Primes => ∑' e : ℕ, charTerm a θ α ((p : ℕ) ^ e))
        (Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.log (realZeta α) : ℝ) : ℂ)) * G θ) :=
      hprod_tot.congr_fun fun p => (hEuler α hα0 θ p).symm
    exact hprod_char.unique hprod_tot'
  have hG_bound : ∀ θ : ℝ, ‖G θ‖ ≤ M0 := by
    intro θ
    have htail_norm : ‖tailH θ‖ ≤ Ktail * S2 := by
      calc ‖tailH θ‖ ≤ ∑' p : Nat.Primes, ‖if 5 ≤ (p : ℕ) then h p θ α else 0‖ :=
            norm_tsum_le_tsum_norm (htail_summable θ).norm
        _ ≤ ∑' p : Nat.Primes, Ktail * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
            Summable.tsum_le_tsum (fun p => htail_norm_le p θ) (htail_summable θ).norm htail_sum_bound
        _ = Ktail * S2 := by rw [tsum_mul_left]; rfl
    have hexp_norm : ‖Complex.exp (tailH θ)‖ ≤ Real.exp (Ktail * S2) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans htail_norm)
    dsimp [G, M0]
    rw [norm_mul, norm_mul]
    have h2 := hF_bound α hα0 θ p2
    have h3 := hF_bound α hα0 θ p3
    calc ‖F p2 θ α‖ * ‖F p3 θ α‖ * ‖Complex.exp (tailH θ)‖
        ≤ 8 * 8 * Real.exp (Ktail * S2) := by
          gcongr
      _ = 64 * Real.exp (Ktail * S2) := by ring
  have hc_sum : ∀ β : ℝ, 0 ≤ β → Summable (fun p : Nat.Primes => c p β) := fun β hβ =>
    Summable.of_norm_bounded (summable_prime_inv_sq.mul_left Kc) (fun p => by
      rw [Real.norm_eq_abs]; exact hc_bound β hβ p)
  set Cα : ℝ := ∑' p : Nat.Primes, c p α
  have hCdiff : |Cα - C0| ≤ K * α := by
    have hsub : Cα - C0 = ∑' p : Nat.Primes, (c p α - c p 0) :=
      ((hc_sum α hα0.le).tsum_sub (hc_sum 0 le_rfl)).symm
    have hdiff_bound : Summable (fun p : Nat.Primes => Kdiff * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      summable_prime_inv_three_halves.mul_left (Kdiff * α)
    have hdiff_summable : Summable (fun p : Nat.Primes => c p α - c p 0) :=
      (hc_sum α hα0.le).sub (hc_sum 0 le_rfl)
    rw [hsub]
    calc |∑' p : Nat.Primes, (c p α - c p 0)|
        = ‖∑' p : Nat.Primes, (c p α - c p 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p : Nat.Primes, ‖c p α - c p 0‖ := norm_tsum_le_tsum_norm hdiff_summable.norm
      _ ≤ ∑' p : Nat.Primes, Kdiff * α * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          Summable.tsum_le_tsum (fun p => by rw [Real.norm_eq_abs]; exact hc_diff α hα0 p)
            hdiff_summable.norm hdiff_bound
      _ = (Kdiff * S32) * α := by rw [tsum_mul_left]; dsimp [S32]; ring
      _ ≤ K * α := mul_le_mul_of_nonneg_right (le_max_left _ _) hα0.le
  have hG_small_and_large : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)‖ ≤ M * (θ ^ 2 + α) ∧
      |(G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|) := by
    intro θ hθmem
    by_cases hsmall : |θ| ≤ 1 / 4
    · let Hθ : ℂ := ∑' p : Nat.Primes, h p θ α
      have hh_summable : Summable (fun p : Nat.Primes => h p θ α) := by
        have hdom : Summable (fun p : Nat.Primes =>
            (Kquad * θ ^ 2 + Kc * |θ|) * ((p : ℝ) ^ (2 : ℕ))⁻¹) :=
          summable_prime_inv_sq.mul_left _
        refine Summable.of_norm_bounded hdom fun p => ?_
        have h1 := hSmall_quad α hα0 θ hsmall p
        have h2 := hc_bound α hα0.le p
        have htri : ‖h p θ α‖ ≤ ‖h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I‖ +
            ‖((c p α * θ : ℝ) : ℂ) * Complex.I‖ := by
          simpa [sub_add_cancel] using norm_add_le
            (h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I) (((c p α * θ : ℝ) : ℂ) * Complex.I)
        have h3 : ‖((c p α * θ : ℝ) : ℂ) * Complex.I‖ ≤ Kc * |θ| * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          calc |c p α| * |θ| ≤ (Kc * ((p : ℝ) ^ (2 : ℕ))⁻¹) * |θ| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg θ)
            _ = Kc * |θ| * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by ring
        linarith
      have hG_eq_exp : G θ = Complex.exp Hθ := by
        have hs2 : HasSum (fun p : Nat.Primes => if p = p2 then h p2 θ α else 0) (h p2 θ α) :=
          hasSum_ite_eq p2 (h p2 θ α)
        have hs3 : HasSum (fun p : Nat.Primes => if p = p3 then h p3 θ α else 0) (h p3 θ α) :=
          hasSum_ite_eq p3 (h p3 θ α)
        have hst : HasSum (fun p : Nat.Primes => if 5 ≤ (p : ℕ) then h p θ α else 0) (tailH θ) :=
          (htail_summable θ).hasSum
        have hsum_all : HasSum (fun p : Nat.Primes => h p θ α) (h p2 θ α + h p3 θ α + tailH θ) := by
          have hadd := (hs2.add hs3).add hst
          refine hadd.congr_fun fun p => ?_
          exact (add_split_primes (fun q => h q θ α) p).symm
        have hH_eq : Hθ = h p2 θ α + h p3 θ α + tailH θ := hsum_all.tsum_eq
        rw [hH_eq, Complex.exp_add, Complex.exp_add,
          hSmall_exp α hα0 θ hsmall p2, hSmall_exp α hα0 θ hsmall p3]
      have hshift_sum : Summable (fun p : Nat.Primes => ((c p α * θ : ℝ) : ℂ) * Complex.I) := by
        have h1 : Summable (fun p : Nat.Primes => c p α * θ) := (hc_sum α hα0.le).mul_right θ
        have h2 : Summable (fun p : Nat.Primes => ((c p α * θ : ℝ) : ℂ)) :=
          Complex.summable_ofReal.mpr h1
        exact h2.mul_right Complex.I
      have hshift_eq : ∑' p : Nat.Primes, ((c p α * θ : ℝ) : ℂ) * Complex.I =
          ((Cα * θ : ℝ) : ℂ) * Complex.I := by
        rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_mul_right]
      have hz2 : ‖Hθ - ((Cα * θ : ℝ) : ℂ) * Complex.I‖ ≤ K * θ ^ 2 := by
        rw [← hshift_eq]
        have hsub : Hθ - ∑' p : Nat.Primes, ((c p α * θ : ℝ) : ℂ) * Complex.I =
            ∑' p : Nat.Primes, (h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I) :=
          (hh_summable.tsum_sub hshift_sum).symm
        rw [hsub]
        have hdiff_s := hh_summable.sub hshift_sum
        have hdom := summable_prime_inv_sq.mul_left (Kquad * θ ^ 2)
        calc ‖∑' p : Nat.Primes, (h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I)‖
            ≤ ∑' p : Nat.Primes, ‖h p θ α - ((c p α * θ : ℝ) : ℂ) * Complex.I‖ :=
              norm_tsum_le_tsum_norm hdiff_s.norm
          _ ≤ ∑' p : Nat.Primes, Kquad * θ ^ 2 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
              Summable.tsum_le_tsum (fun p => hSmall_quad α hα0 θ hsmall p) hdiff_s.norm hdom
          _ = (Kquad * S2) * θ ^ 2 := by rw [tsum_mul_left]; dsimp [S2]; ring
          _ ≤ K * θ ^ 2 :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg θ)
      have hz3 : |Hθ.im - Cα * θ| ≤ K * |θ| ^ 3 := by
        have hHim : Hθ.im = ∑' p : Nat.Primes, (h p θ α).im := Complex.im_tsum hh_summable
        have hCim : Cα * θ = ∑' p : Nat.Primes, c p α * θ := (tsum_mul_right).symm
        have him_s : Summable (fun p : Nat.Primes => (h p θ α).im) :=
          Complex.imCLM.summable hh_summable
        have hcθ_s : Summable (fun p : Nat.Primes => c p α * θ) := (hc_sum α hα0.le).mul_right θ
        have hsub : Hθ.im - Cα * θ = ∑' p : Nat.Primes, ((h p θ α).im - c p α * θ) := by
          rw [hHim, hCim, ← him_s.tsum_sub hcθ_s]
        rw [hsub]
        have hdiff_s := him_s.sub hcθ_s
        have hdom := summable_prime_inv_sq.mul_left (Kcub * |θ| ^ 3)
        calc |∑' p : Nat.Primes, ((h p θ α).im - c p α * θ)|
            = ‖∑' p : Nat.Primes, ((h p θ α).im - c p α * θ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' p : Nat.Primes, ‖(h p θ α).im - c p α * θ‖ :=
              norm_tsum_le_tsum_norm hdiff_s.norm
          _ ≤ ∑' p : Nat.Primes, Kcub * |θ| ^ 3 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
              Summable.tsum_le_tsum (fun p => by rw [Real.norm_eq_abs]; exact hSmall_cub α hα0 θ hsmall p)
                hdiff_s.norm hdom
          _ = (Kcub * S2) * |θ| ^ 3 := by rw [tsum_mul_left]; dsimp [S2]; ring
          _ ≤ K * |θ| ^ 3 :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (pow_nonneg (abs_nonneg θ) 3)
      have ⟨hb1, hb2⟩ := exp_small_theta_bounds hK hα0 hα1 hsmall hCdiff hz2 hz3
      rw [hG_eq_exp]
      have hM_ge1 : Cre + Cim + K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hCre_nn : 0 ≤ Cre := by dsimp [Cre]; positivity
      have hM_ge2 : Cim + K ≤ M := by linarith
      refine ⟨hb1.trans (mul_le_mul_of_nonneg_right hM_ge1 (by positivity)),
        hb2.trans (mul_le_mul_of_nonneg_right hM_ge2 (by positivity))⟩
    · push Not at hsmall
      have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθmem.1, hθmem.2⟩
      have hdiff_norm : ‖G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)‖ ≤
          M0 + 1 + |C0| * Real.pi := by
        have htri1 := norm_sub_le (G θ) (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)
        have htri2 := norm_add_le (1 : ℂ) (((C0 * θ : ℝ) : ℂ) * Complex.I)
        have h3 : ‖((C0 * θ : ℝ) : ℂ) * Complex.I‖ = |C0| * |θ| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h4 : |C0| * |θ| ≤ |C0| * Real.pi := mul_le_mul_of_nonneg_left hθ_pi (abs_nonneg C0)
        have hGθ := hG_bound θ
        rw [norm_one] at htri2
        linarith
      have hMlarge_le : Mlarge ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hθ2 : (1 / 16 : ℝ) ≤ θ ^ 2 := by
        rw [← sq_abs θ]
        nlinarith
      have hθ3 : (1 / 64 : ℝ) ≤ |θ| ^ 3 := by
        have hsq : (1 / 16 : ℝ) ≤ |θ| ^ 2 := by nlinarith
        nlinarith
      have hBnn : 0 ≤ M0 + 1 + |C0| * Real.pi := by positivity
      refine ⟨?_, ?_⟩
      · calc ‖G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)‖
            ≤ M0 + 1 + |C0| * Real.pi := hdiff_norm
          _ ≤ Mlarge * θ ^ 2 := by dsimp [Mlarge]; nlinarith
          _ ≤ M * θ ^ 2 := mul_le_mul_of_nonneg_right hMlarge_le (sq_nonneg θ)
          _ ≤ M * (θ ^ 2 + α) := by nlinarith
      · calc |(G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)).im|
            ≤ ‖G θ - (1 + ((C0 * θ : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
          _ ≤ M0 + 1 + |C0| * Real.pi := hdiff_norm
          _ ≤ Mlarge * |θ| ^ 3 := by dsimp [Mlarge]; nlinarith
          _ ≤ M * |θ| ^ 3 := mul_le_mul_of_nonneg_right hMlarge_le (pow_nonneg (abs_nonneg θ) 3)
          _ ≤ M * (|θ| ^ 3 + α * |θ|) := by nlinarith [mul_nonneg hα0.le (abs_nonneg θ)]
  refine ⟨G, hG_cont.continuousOn, fun θ _ => hG_euler θ, fun θ _ => ?_,
    fun θ hθ => (hG_small_and_large θ hθ).1, fun θ hθ => (hG_small_and_large θ hθ).2⟩
  exact (hG_bound θ).trans ((le_max_left M0 1).trans (le_max_left _ _))

/-! ### Section 6: Local factor verification for `ω` (`cardDistinctFactors`) -/

noncomputable def F_omega (p : Nat.Primes) (θ α : ℝ) : ℂ :=
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let x : ℝ := primeInv p α
  (1 + (u - 1) * (x : ℂ)) * Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))

noncomputable def h_omega (p : Nat.Primes) (θ α : ℝ) : ℂ :=
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let x : ℝ := primeInv p α
  Complex.log (1 + (u - 1) * (x : ℂ)) + (u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)

noncomputable def c_omega (p : Nat.Primes) (α : ℝ) : ℝ :=
  primeInv p α + Real.log (1 - primeInv p α)

lemma norm_cexp_sub_one_mul_log_le (p : Nat.Primes) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖Complex.exp ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
      ((Real.log (1 - primeInv p α) : ℝ) : ℂ))‖ ≤ 4 := by
  rw [Complex.norm_exp]
  have hx0 := primeInv_pos p α
  have hx12 := primeInv_le_half p hα.le
  have h1 : 1 / 2 ≤ 1 - primeInv p α := by linarith
  have h2 : 1 - primeInv p α ≤ 1 := by linarith
  have hlog_abs : |Real.log (1 - primeInv p α)| ≤ Real.log 2 := by
    rw [abs_of_nonpos (Real.log_nonpos (by linarith) h2)]
    have hlog_le : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - primeInv p α) :=
      Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at hlog_le
    linarith
  have hre : ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
      ((Real.log (1 - primeInv p α) : ℝ) : ℂ)).re ≤ 2 * Real.log 2 := by
    calc ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
          ((Real.log (1 - primeInv p α) : ℝ) : ℂ)).re
        ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) *
            ((Real.log (1 - primeInv p α) : ℝ) : ℂ)‖ := Complex.re_le_norm _
      _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * |Real.log (1 - primeInv p α)| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * Real.log 2 :=
          mul_le_mul (norm_cexp_I_sub_one_le_two θ) hlog_abs (abs_nonneg _) (by norm_num)
  calc Real.exp ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
          ((Real.log (1 - primeInv p α) : ℝ) : ℂ)).re
      ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr hre
    _ = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
        rw [Real.exp_log (by norm_num)]
        norm_num

lemma omega_local_euler {α : ℝ} (hα : 0 < α) (θ : ℝ) (p : Nat.Primes) :
    Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((-Real.log (1 - primeInv p α) : ℝ) : ℂ)) *
      F_omega p θ α =
      ∑' e : ℕ, charTerm (fun n => ArithmeticFunction.cardDistinctFactors n) θ α ((p : ℕ) ^ e) := by
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set x : ℝ := primeInv p α
  have hx0 : 0 < x := primeInv_pos p α
  have hx12 : x ≤ 1 / 2 := primeInv_le_half p hα.le
  have h1x : 0 < 1 - x := by linarith
  have hterm : ∀ e : ℕ,
      charTerm (fun n => ArithmeticFunction.cardDistinctFactors n) θ α ((p : ℕ) ^ e) =
        if e = 0 then 1 else u * (x : ℂ) ^ e := by
    intro e
    have hpe : 1 ≤ (p : ℕ) ^ e := Nat.one_le_pow e _ p.2.pos
    dsimp [charTerm]
    rw [if_pos hpe, charTerm_cpow_eq hpe]
    have hpow : ((((((p : ℕ) ^ e : ℕ) : ℝ) ^ (1 + α) : ℝ) : ℂ))⁻¹ = (x : ℂ) ^ e := by
      rw [← Complex.ofReal_inv, primeInv_pow_eq p α e, Complex.ofReal_pow]
    by_cases he : e = 0
    · subst he
      simp [ArithmeticFunction.cardDistinctFactors_one]
    · rw [if_neg he, ArithmeticFunction.cardDistinctFactors_apply_prime_pow p.2 he]
      simp only [Nat.cast_one, mul_one, div_eq_mul_inv, hpow, u]
  have hgeom : Summable (fun k : ℕ => u * (x : ℂ) ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => (x : ℂ) ^ k) :=
      summable_geometric_of_norm_lt_one (by
        rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; linarith)
    have h2 : Summable (fun k : ℕ => (u * (x : ℂ)) * (x : ℂ) ^ k) := h1.mul_left _
    refine h2.congr fun k => ?_
    ring
  have htsum_all : Summable (fun e : ℕ =>
      charTerm (fun n => ArithmeticFunction.cardDistinctFactors n) θ α ((p : ℕ) ^ e)) := by
    rw [← summable_nat_add_iff 1]
    refine hgeom.congr fun k => ?_
    rw [hterm (k + 1), if_neg (Nat.succ_ne_zero k)]
  rw [htsum_all.tsum_eq_zero_add]
  rw [hterm 0, if_pos rfl]
  have hshift : (∑' k : ℕ, charTerm (fun n => ArithmeticFunction.cardDistinctFactors n) θ α
      ((p : ℕ) ^ (k + 1))) = u * (x : ℂ) * (1 - (x : ℂ))⁻¹ := by
    have heq : (fun k : ℕ => charTerm (fun n => ArithmeticFunction.cardDistinctFactors n) θ α
        ((p : ℕ) ^ (k + 1))) = fun k : ℕ => (u * (x : ℂ)) * (x : ℂ) ^ k := by
      ext k
      rw [hterm (k + 1), if_neg (Nat.succ_ne_zero k)]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one (by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; linarith)]
  rw [hshift]
  dsimp [F_omega]
  have hexp_comb :
      Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
        ((1 + (u - 1) * (x : ℂ)) * Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))) =
      (1 + (u - 1) * (x : ℂ)) * Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by
    have hmul : Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
        Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)) =
        Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
          ((1 + (u - 1) * (x : ℂ)) * Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)))
        = (1 + (u - 1) * (x : ℂ)) * (Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
            Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))) := by ring
      _ = (1 + (u - 1) * (x : ℂ)) * Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by rw [hmul]
  rw [hexp_comb]
  have hexp_inv : Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) = (1 - (x : ℂ))⁻¹ := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log h1x]
    push_cast
    rfl
  rw [hexp_inv]
  have h1x_ne : (1 - (x : ℂ)) ≠ 0 := by
    have : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_ne_zero]
    exact ne_of_gt h1x
  field_simp [h1x_ne]
  ring

lemma omega_F_bound {α : ℝ} (hα : 0 < α) (θ : ℝ) (p : Nat.Primes) :
    ‖F_omega p θ α‖ ≤ 8 := by
  dsimp [F_omega]
  rw [norm_mul]
  have hx0 := primeInv_pos p α
  have hx12 := primeInv_le_half p hα.le
  have h1 : ‖1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ)‖ ≤ 2 := by
    calc ‖1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = 1 + ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * primeInv p α := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      _ ≤ 1 + 2 * (1 / 2) := by
          have := mul_le_mul (norm_cexp_I_sub_one_le_two θ) hx12 hx0.le (by norm_num)
          linarith
      _ = 2 := by norm_num
  have h2 := norm_cexp_sub_one_mul_log_le p θ hα
  calc ‖1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ)‖ *
        ‖Complex.exp ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
          ((Real.log (1 - primeInv p α) : ℝ) : ℂ))‖
      ≤ 2 * 4 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 8 := by norm_num

lemma omega_h_exp_of_norm_lt_one {α : ℝ} {θ : ℝ} {p : Nat.Primes}
    (hz : ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ)‖ < 1) :
    Complex.exp (h_omega p θ α) = F_omega p θ α := by
  dsimp [h_omega, F_omega]
  rw [Complex.exp_add]
  have hne : 1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((primeInv p α : ℝ) : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hz)
  rw [Complex.exp_log hne]

/-! ### Section 7: Local factor verification for `Ω` (`cardFactors`) -/

noncomputable def F_Omega (p : Nat.Primes) (θ α : ℝ) : ℂ :=
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let x : ℝ := primeInv p α
  (1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) *
    Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))

noncomputable def h_Omega (p : Nat.Primes) (θ α : ℝ) : ℂ :=
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let x : ℝ := primeInv p α
  let y : ℝ := x / (1 - x);
  -(Complex.log (1 - (u - 1) * (y : ℂ))) + (u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)

noncomputable def c_Omega (p : Nat.Primes) (α : ℝ) : ℝ :=
  primeInv p α / (1 - primeInv p α) + Real.log (1 - primeInv p α)

lemma Omega_local_euler {α : ℝ} (hα : 0 < α) (θ : ℝ) (p : Nat.Primes) :
    Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((-Real.log (1 - primeInv p α) : ℝ) : ℂ)) *
      F_Omega p θ α =
      ∑' e : ℕ, charTerm (fun n => ArithmeticFunction.cardFactors n) θ α ((p : ℕ) ^ e) := by
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set x : ℝ := primeInv p α
  have hx0 : 0 < x := primeInv_pos p α
  have hx12 : x ≤ 1 / 2 := primeInv_le_half p hα.le
  have h1x : 0 < 1 - x := by linarith
  have hterm : (fun e : ℕ =>
      charTerm (fun n => ArithmeticFunction.cardFactors n) θ α ((p : ℕ) ^ e)) =
      fun e : ℕ => (u * (x : ℂ)) ^ e := by
    ext e
    have hpe : 1 ≤ (p : ℕ) ^ e := Nat.one_le_pow e _ p.2.pos
    dsimp [charTerm]
    rw [if_pos hpe, charTerm_cpow_eq hpe, ArithmeticFunction.cardFactors_apply_prime_pow p.2]
    have hpow : ((((((p : ℕ) ^ e : ℕ) : ℝ) ^ (1 + α) : ℝ) : ℂ))⁻¹ = (x : ℂ) ^ e := by
      rw [← Complex.ofReal_inv, primeInv_pow_eq p α e, Complex.ofReal_pow]
    have hexp_pow : Complex.exp ((θ : ℂ) * (e : ℂ) * Complex.I) = u ^ e := by
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [div_eq_mul_inv, hpow, hexp_pow, mul_pow]
  rw [hterm]
  have hnorm : ‖u * (x : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hx0.le]
    linarith
  rw [tsum_geometric_of_norm_lt_one hnorm]
  dsimp [F_Omega]
  have hexp_comb :
      Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
        ((1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) *
          Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))) =
      (1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) * Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by
    have hmul : Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
        Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)) =
        Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
          ((1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) *
            Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ)))
        = (1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) *
            (Complex.exp (u * ((-Real.log (1 - x) : ℝ) : ℂ)) *
              Complex.exp ((u - 1) * ((Real.log (1 - x) : ℝ) : ℂ))) := by ring
      _ = (1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) *
            Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) := by rw [hmul]
  rw [hexp_comb]
  have hexp_inv : Complex.exp ((-(Real.log (1 - x) : ℝ) : ℂ)) = (((1 - x : ℝ) : ℂ))⁻¹ := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log h1x]
  rw [hexp_inv, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt h1x)), mul_one]

lemma Omega_F_bound {α : ℝ} (hα : 0 < α) (θ : ℝ) (p : Nat.Primes) :
    ‖F_Omega p θ α‖ ≤ 8 := by
  dsimp [F_Omega]
  rw [norm_mul, norm_mul, norm_inv]
  have hx0 := primeInv_pos p α
  have hx12 := primeInv_le_half p hα.le
  have h1x : 0 < 1 - primeInv p α := by linarith
  have hden : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * ((primeInv p α : ℝ) : ℂ)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ)
      (Complex.exp ((θ : ℂ) * Complex.I) * ((primeInv p α : ℝ) : ℂ))
    rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hx0.le] at hrev
    linarith
  have hinv : ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * ((primeInv p α : ℝ) : ℂ)‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h1x_norm : ‖((1 - primeInv p α : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h1x.le]
    linarith
  have hexp := norm_cexp_sub_one_mul_log_le p θ hα
  calc ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * ((primeInv p α : ℝ) : ℂ)‖⁻¹ *
        ‖((1 - primeInv p α : ℝ) : ℂ)‖ *
        ‖Complex.exp ((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
          ((Real.log (1 - primeInv p α) : ℝ) : ℂ))‖
      ≤ 2 * 1 * 4 := by gcongr
    _ = 8 := by norm_num

lemma Omega_h_exp_of_norm_lt_one {α : ℝ} (hα : 0 < α) {θ : ℝ} {p : Nat.Primes}
    (hw : ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) *
      ((primeInv p α / (1 - primeInv p α) : ℝ) : ℂ)‖ < 1) :
    Complex.exp (h_Omega p θ α) = F_Omega p θ α := by
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set x : ℝ := primeInv p α
  set y : ℝ := x / (1 - x)
  have h1x : 0 < 1 - x := by linarith [primeInv_le_half p hα.le]
  have h1x_ne : ((1 - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1x)
  dsimp [h_Omega, F_Omega]
  rw [Complex.exp_add, Complex.exp_neg]
  have hmem : 1 - (u - 1) * (y : ℂ) ∈ Complex.slitPlane := by
    have : 1 - (u - 1) * (y : ℂ) = 1 + -((u - 1) * (y : ℂ)) := by ring
    rw [this]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  rw [Complex.exp_log (Complex.slitPlane_ne_zero hmem)]
  have halg : (1 - (u - 1) * (y : ℂ))⁻¹ = (1 - u * (x : ℂ))⁻¹ * ((1 - x : ℝ) : ℂ) := by
    have heq : 1 - (u - 1) * (y : ℂ) = (1 - u * (x : ℂ)) / ((1 - x : ℝ) : ℂ) := by
      dsimp [y]
      push_cast
      have h1x_ne' : (1 - (x : ℂ)) ≠ 0 := by simpa using h1x_ne
      field_simp [h1x_ne']
      ring
    rw [heq, inv_div, div_eq_mul_inv, mul_comm]
  rw [halg]

end Part1

/-! ### Main Part 1 Theorems -/

theorem realZeta_bounds {α : ℝ} (hα : 0 < α) :
    1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1 :=
  ⟨Part1.realZeta_lower_bound hα, Part1.realZeta_upper_bound hα⟩

theorem exists_goodEulerFactor_omega :
    ∃ C : ℝ, HasGoodEulerFactor (fun n => ArithmeticFunction.cardDistinctFactors n) C := by
  refine ⟨∑' p : Nat.Primes, Part1.c_omega p 0, ?_⟩
  refine Part1.build_hasGoodEulerFactor
    (fun n => ArithmeticFunction.cardDistinctFactors n)
    ArithmeticFunction.cardDistinctFactors_one
    (fun _ _ h => ArithmeticFunction.cardDistinctFactors_mul h)
    Part1.F_omega Part1.h_omega Part1.c_omega
    6 1 4 3 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun α hα θ p => Part1.omega_local_euler hα θ p)
    (fun α _ p => by
      dsimp [Part1.F_omega]
      fun_prop)
    (fun α hα θ p => Part1.omega_F_bound hα θ p)
    (fun α hα p hp5 => by
      dsimp [Part1.h_omega]
      refine Continuous.add ?_ (by fun_prop)
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      have hmem : 1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ((Part1.primeInv p α : ℝ) : ℂ) ∈
          Complex.slitPlane := by
        refine Complex.mem_slitPlane_of_norm_lt_one ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Part1.primeInv_pos p α).le]
        have h1 := Part1.norm_cexp_I_sub_one_le_two θ
        have h2 := Part1.primeInv_le_fifth hp5 hα.le
        nlinarith [Part1.primeInv_pos p α]
      exact ContinuousAt.comp
        (g := Complex.log)
        (f := fun t : ℝ => 1 + (Complex.exp ((t : ℂ) * Complex.I) - 1) * ((Part1.primeInv p α : ℝ) : ℂ))
        (continuousAt_clog hmem) (by fun_prop))
    (fun α hα θ p hp5 => by
      refine Part1.omega_h_exp_of_norm_lt_one ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Part1.primeInv_pos p α).le]
      have h1 := Part1.norm_cexp_I_sub_one_le_two θ
      have h2 := Part1.primeInv_le_fifth hp5 hα.le
      nlinarith [Part1.primeInv_pos p α])
    (fun α hα θ p hp5 => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set z : ℂ := (u - 1) * (x : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx5 : x ≤ 1 / 5 := Part1.primeInv_le_fifth hp5 hα.le
      have hz_norm : ‖z‖ ≤ 2 * x := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le_two θ) hx0.le
      have hz12 : ‖z‖ ≤ 1 / 2 := by linarith
      have heq : Part1.h_omega p θ α =
          (Complex.log (1 + z) - z) + (u - 1) * ((x + Real.log (1 - x) : ℝ) : ℂ) := by
        dsimp [Part1.h_omega, z]
        push_cast
        ring
      rw [heq]
      have htri := norm_add_le (Complex.log (1 + z) - z)
        ((u - 1) * ((x + Real.log (1 - x) : ℝ) : ℂ))
      have h1 : ‖Complex.log (1 + z) - z‖ ≤ 4 * x ^ 2 := by
        calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := Part1.norm_clog_one_add_sub_self_le_sq hz12
          _ ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
          _ = 4 * x ^ 2 := by ring
      have h2 : ‖(u - 1) * ((x + Real.log (1 - x) : ℝ) : ℂ)‖ ≤ 2 * x ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (Part1.norm_cexp_I_sub_one_le_two θ)
          (Part1.abs_add_log_one_sub_le hx0.le (by linarith)) (abs_nonneg _) (by norm_num)
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      linarith)
    (fun α hα θ hθ p => by
      refine Part1.omega_h_exp_of_norm_lt_one ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Part1.primeInv_pos p α).le]
      have h1 := Part1.norm_cexp_I_sub_one_le θ
      have h2 := Part1.primeInv_le_half p hα.le
      nlinarith [Part1.primeInv_pos p α, abs_nonneg θ])
    (fun α hα θ hθ p => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set z : ℂ := (u - 1) * (x : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx12 : x ≤ 1 / 2 := Part1.primeInv_le_half p hα.le
      have hz_norm : ‖z‖ ≤ |θ| * x := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le θ) hx0.le
      have hz12 : ‖z‖ ≤ 1 / 2 := by nlinarith [abs_nonneg θ]
      have heq : Part1.h_omega p θ α - ((Part1.c_omega p α * θ : ℝ) : ℂ) * Complex.I =
          (Complex.log (1 + z) - z) +
            (u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ) := by
        dsimp [Part1.h_omega, Part1.c_omega, z]
        push_cast
        ring
      rw [heq]
      have htri := norm_add_le (Complex.log (1 + z) - z)
        ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ))
      have h1 : ‖Complex.log (1 + z) - z‖ ≤ θ ^ 2 * x ^ 2 := by
        calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := Part1.norm_clog_one_add_sub_self_le_sq hz12
          _ ≤ (|θ| * x) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
          _ = θ ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
      have h2 : ‖(u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ)‖ ≤
          2 * θ ^ 2 * x ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖u - 1 - (θ : ℂ) * Complex.I‖ * |Part1.c_omega p α|
            ≤ (2 * θ ^ 2) * x ^ 2 :=
              mul_le_mul (Part1.norm_cexp_I_sub_one_sub_I_mul_le (by linarith))
                (Part1.abs_add_log_one_sub_le hx0.le hx12) (abs_nonneg _) (by positivity)
          _ = 2 * θ ^ 2 * x ^ 2 := by ring
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      have h3 : 3 * θ ^ 2 * x ^ 2 ≤ 3 * θ ^ 2 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith)
    (fun α hα θ hθ p => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set z : ℂ := (u - 1) * (x : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx12 : x ≤ 1 / 2 := Part1.primeInv_le_half p hα.le
      have hz_norm : ‖z‖ ≤ |θ| * x := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le θ) hx0.le
      have hz12 : ‖z‖ ≤ 1 / 2 := by nlinarith [abs_nonneg θ]
      have heq : (Part1.h_omega p θ α).im - Part1.c_omega p α * θ =
          (Complex.log (1 + z) - (z - z ^ 2 / 2)).im - (z ^ 2 / 2).im +
            ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ)).im := by
        have hdecomp : Part1.h_omega p θ α - ((Part1.c_omega p α * θ : ℝ) : ℂ) * Complex.I =
            (Complex.log (1 + z) - (z - z ^ 2 / 2)) - z ^ 2 / 2 +
              (u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ) := by
          dsimp [Part1.h_omega, Part1.c_omega, z]
          push_cast
          ring
        have him := congrArg Complex.im hdecomp
        simpa using him
      rw [heq]
      have htri1 := abs_add_le
        ((Complex.log (1 + z) - (z - z ^ 2 / 2)).im - (z ^ 2 / 2).im)
        (((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ)).im)
      have htri2 := abs_sub ((Complex.log (1 + z) - (z - z ^ 2 / 2)).im) ((z ^ 2 / 2).im)
      have h1 : |(Complex.log (1 + z) - (z - z ^ 2 / 2)).im| ≤ |θ| ^ 3 * x ^ 2 := by
        calc |(Complex.log (1 + z) - (z - z ^ 2 / 2)).im|
            ≤ ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ := Complex.abs_im_le_norm _
          _ ≤ ‖z‖ ^ 3 := Part1.norm_clog_one_add_sub_quad_le hz12
          _ ≤ (|θ| * x) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 3
          _ = |θ| ^ 3 * x ^ 2 * x := by ring
          _ ≤ |θ| ^ 3 * x ^ 2 * 1 := by
              refine mul_le_mul_of_nonneg_left (by linarith) ?_
              positivity
          _ = |θ| ^ 3 * x ^ 2 := mul_one _
      have h2 : |(z ^ 2 / 2).im| ≤ |θ| ^ 3 * x ^ 2 := by
        have hzim : (z ^ 2 / 2).im = x ^ 2 / 2 * ((u - 1) ^ 2).im := by
          dsimp [z]
          have : ((u - 1) * (x : ℂ)) ^ 2 / 2 = (((x ^ 2 / 2 : ℝ) : ℂ)) * (u - 1) ^ 2 := by
            push_cast
            ring
          rw [this, Complex.mul_im]
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [hzim, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
        have hsq := Part1.abs_cexp_I_sub_one_sq_im_le θ
        nlinarith [sq_nonneg x, pow_nonneg (abs_nonneg θ) 3]
      have h3 : |((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ)).im| ≤
          |θ| ^ 3 * x ^ 2 := by
        have him3 : ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_omega p α : ℝ) : ℂ)).im =
            (Real.sin θ - θ) * Part1.c_omega p α := by
          rw [Complex.mul_im]
          simp [u]
        rw [him3, abs_mul]
        exact mul_le_mul (Part1.abs_sin_sub_self_le_of_le_one (by linarith))
          (Part1.abs_add_log_one_sub_le hx0.le hx12) (abs_nonneg _) (pow_nonneg (abs_nonneg θ) 3)
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      have h4 : 3 * |θ| ^ 3 * x ^ 2 ≤ 3 * |θ| ^ 3 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith)
    (fun α hα p => by
      have hx0 := (Part1.primeInv_pos p α).le
      have hx12 := Part1.primeInv_le_half p hα
      calc |Part1.c_omega p α| ≤ (Part1.primeInv p α) ^ 2 :=
            Part1.abs_add_log_one_sub_le hx0 hx12
        _ ≤ 1 * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
            rw [one_mul]
            exact Part1.primeInv_sq_le p hα)
    (fun α hα p => by
      simpa only [Part1.c_omega, Part1.primeInv_zero] using Part1.abs_c_omega_sub_le p hα)

theorem exists_goodEulerFactor_Omega :
    ∃ C : ℝ, HasGoodEulerFactor (fun n => ArithmeticFunction.cardFactors n) C := by
  refine ⟨∑' p : Nat.Primes, Part1.c_Omega p 0, ?_⟩
  refine Part1.build_hasGoodEulerFactor
    (fun n => ArithmeticFunction.cardFactors n)
    ArithmeticFunction.cardFactors_one
    (fun hm hn _ => ArithmeticFunction.cardFactors_mul (by omega) (by omega))
    Part1.F_Omega Part1.h_Omega Part1.c_Omega
    14 3 8 10 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun α hα θ p => Part1.Omega_local_euler hα θ p)
    (fun α hα p => by
      dsimp [Part1.F_Omega]
      refine (Continuous.mul (Continuous.inv₀ (by fun_prop) fun θ => ?_) continuous_const).mul
        (by fun_prop)
      intro hzero
      have h1 : Complex.exp ((θ : ℂ) * Complex.I) * ((Part1.primeInv p α : ℝ) : ℂ) = 1 :=
        (sub_eq_zero.mp hzero).symm
      have hn : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((Part1.primeInv p α : ℝ) : ℂ)‖ = 1 := by
        rw [h1, norm_one]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Part1.primeInv_pos p α).le] at hn
      linarith [Part1.primeInv_le_half p hα.le])
    (fun α hα θ p => Part1.Omega_F_bound hα θ p)
    (fun α hα p hp5 => by
      dsimp [Part1.h_Omega]
      refine Continuous.add (Continuous.neg ?_) (by fun_prop)
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      have hx0 := Part1.primeInv_pos p α
      have hx5 := Part1.primeInv_le_fifth hp5 hα.le
      have h1x : 4 / 5 ≤ 1 - Part1.primeInv p α := by linarith
      have hy14 : Part1.primeInv p α / (1 - Part1.primeInv p α) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hmem : 1 - (Complex.exp ((θ : ℂ) * Complex.I) - 1) *
          ((Part1.primeInv p α / (1 - Part1.primeInv p α) : ℝ) : ℂ) ∈ Complex.slitPlane := by
        have heq : 1 - (Complex.exp ((θ : ℂ) * Complex.I) - 1) *
            ((Part1.primeInv p α / (1 - Part1.primeInv p α) : ℝ) : ℂ) =
            1 + -((Complex.exp ((θ : ℂ) * Complex.I) - 1) *
              ((Part1.primeInv p α / (1 - Part1.primeInv p α) : ℝ) : ℂ)) := by ring
        rw [heq]
        refine Complex.mem_slitPlane_of_norm_lt_one ?_
        rw [norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hx0.le (by linarith))]
        have h1 := Part1.norm_cexp_I_sub_one_le_two θ
        nlinarith [div_nonneg hx0.le (by linarith : 0 ≤ 1 - Part1.primeInv p α)]
      exact ContinuousAt.comp
        (g := Complex.log)
        (f := fun t : ℝ => 1 - (Complex.exp ((t : ℂ) * Complex.I) - 1) *
          ((Part1.primeInv p α / (1 - Part1.primeInv p α) : ℝ) : ℂ))
        (continuousAt_clog hmem) (by fun_prop))
    (fun α hα θ p hp5 => by
      refine Part1.Omega_h_exp_of_norm_lt_one hα ?_
      have hx0 := Part1.primeInv_pos p α
      have hx5 := Part1.primeInv_le_fifth hp5 hα.le
      have hy14 : Part1.primeInv p α / (1 - Part1.primeInv p α) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hx0.le (by linarith))]
      have h1 := Part1.norm_cexp_I_sub_one_le_two θ
      nlinarith [div_nonneg hx0.le (by linarith : 0 ≤ 1 - Part1.primeInv p α)])
    (fun α hα θ p hp5 => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set y : ℝ := x / (1 - x)
      set w : ℂ := (u - 1) * (y : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx5 : x ≤ 1 / 5 := Part1.primeInv_le_fifth hp5 hα.le
      have hy0 : 0 ≤ y := div_nonneg hx0.le (by linarith)
      have hy_le : y ≤ 5 / 4 * x := by
        dsimp [y]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hy14 : y ≤ 1 / 4 := by linarith
      have hw_norm : ‖w‖ ≤ 2 * y := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le_two θ) hy0
      have hw12 : ‖w‖ ≤ 1 / 2 := by linarith
      have heq : Part1.h_Omega p θ α =
          -(Complex.log (1 + (-w)) - (-w)) +
            (u - 1) * ((y + Real.log (1 - x) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + (-w) = 1 - w by ring]
        dsimp [Part1.h_Omega, w, y, x, u]
        push_cast
        ring
      rw [heq]
      have htri := norm_add_le (-(Complex.log (1 + (-w)) - (-w)))
        ((u - 1) * ((y + Real.log (1 - x) : ℝ) : ℂ))
      have h1 : ‖-(Complex.log (1 + (-w)) - (-w))‖ ≤ 8 * x ^ 2 := by
        rw [norm_neg]
        have hnw : ‖-w‖ ≤ 1 / 2 := by rwa [norm_neg]
        calc ‖Complex.log (1 + (-w)) - (-w)‖ ≤ ‖-w‖ ^ 2 :=
              Part1.norm_clog_one_add_sub_self_le_sq hnw
          _ = ‖w‖ ^ 2 := by rw [norm_neg]
          _ ≤ (2 * y) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
          _ ≤ (2 * (5 / 4 * x)) ^ 2 := by
              have : 2 * y ≤ 2 * (5 / 4 * x) := by linarith
              exact pow_le_pow_left₀ (by linarith) this 2
          _ = 25 / 4 * x ^ 2 := by ring
          _ ≤ 8 * x ^ 2 := by nlinarith [sq_nonneg x]
      have h2 : ‖(u - 1) * ((y + Real.log (1 - x) : ℝ) : ℂ)‖ ≤ 6 * x ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖u - 1‖ * |y + Real.log (1 - x)|
            ≤ 2 * (3 * x ^ 2) :=
              mul_le_mul (Part1.norm_cexp_I_sub_one_le_two θ)
                (Part1.abs_div_one_sub_add_log_le hx0.le (by linarith)) (abs_nonneg _) (by norm_num)
          _ = 6 * x ^ 2 := by ring
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      linarith)
    (fun α hα θ hθ p => by
      refine Part1.Omega_h_exp_of_norm_lt_one hα ?_
      have hx0 := Part1.primeInv_pos p α
      have hx12 := Part1.primeInv_le_half p hα.le
      have hy1 : Part1.primeInv p α / (1 - Part1.primeInv p α) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hx0.le (by linarith))]
      have h1 := Part1.norm_cexp_I_sub_one_le θ
      nlinarith [div_nonneg hx0.le (by linarith : 0 ≤ 1 - Part1.primeInv p α), abs_nonneg θ])
    (fun α hα θ hθ p => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set y : ℝ := x / (1 - x)
      set w : ℂ := (u - 1) * (y : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx12 : x ≤ 1 / 2 := Part1.primeInv_le_half p hα.le
      have hy0 : 0 ≤ y := div_nonneg hx0.le (by linarith)
      have hy2x : y ≤ 2 * x := by
        dsimp [y]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hy1 : y ≤ 1 := by linarith
      have hw_norm : ‖w‖ ≤ |θ| * y := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le θ) hy0
      have hw12 : ‖w‖ ≤ 1 / 2 := by nlinarith [abs_nonneg θ]
      have heq : Part1.h_Omega p θ α - ((Part1.c_Omega p α * θ : ℝ) : ℂ) * Complex.I =
          -(Complex.log (1 + (-w)) - (-w)) +
            (u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + (-w) = 1 - w by ring]
        dsimp [Part1.h_Omega, Part1.c_Omega, w, y, x, u]
        push_cast
        ring
      rw [heq]
      have htri := norm_add_le (-(Complex.log (1 + (-w)) - (-w)))
        ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ))
      have h1 : ‖-(Complex.log (1 + (-w)) - (-w))‖ ≤ 4 * θ ^ 2 * x ^ 2 := by
        rw [norm_neg]
        have hnw : ‖-w‖ ≤ 1 / 2 := by rwa [norm_neg]
        calc ‖Complex.log (1 + (-w)) - (-w)‖ ≤ ‖-w‖ ^ 2 :=
              Part1.norm_clog_one_add_sub_self_le_sq hnw
          _ = ‖w‖ ^ 2 := by rw [norm_neg]
          _ ≤ (|θ| * y) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
          _ ≤ (|θ| * (2 * x)) ^ 2 := by
              have : |θ| * y ≤ |θ| * (2 * x) := mul_le_mul_of_nonneg_left hy2x (abs_nonneg θ)
              exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg θ) hy0) this 2
          _ = 4 * θ ^ 2 * x ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      have h2 : ‖(u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ)‖ ≤
          6 * θ ^ 2 * x ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖u - 1 - (θ : ℂ) * Complex.I‖ * |Part1.c_Omega p α|
            ≤ (2 * θ ^ 2) * (3 * x ^ 2) :=
              mul_le_mul (Part1.norm_cexp_I_sub_one_sub_I_mul_le (by linarith))
                (Part1.abs_div_one_sub_add_log_le hx0.le hx12) (abs_nonneg _) (by positivity)
          _ = 6 * θ ^ 2 * x ^ 2 := by ring
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      have h3 : 10 * θ ^ 2 * x ^ 2 ≤ 10 * θ ^ 2 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith)
    (fun α hα θ hθ p => by
      set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      set x : ℝ := Part1.primeInv p α
      set y : ℝ := x / (1 - x)
      set w : ℂ := (u - 1) * (y : ℂ)
      have hx0 : 0 < x := Part1.primeInv_pos p α
      have hx12 : x ≤ 1 / 2 := Part1.primeInv_le_half p hα.le
      have hy0 : 0 ≤ y := div_nonneg hx0.le (by linarith)
      have hy2x : y ≤ 2 * x := by
        dsimp [y]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hy1 : y ≤ 1 := by linarith
      have hw_norm : ‖w‖ ≤ |θ| * y := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_right (Part1.norm_cexp_I_sub_one_le θ) hy0
      have hw12 : ‖w‖ ≤ 1 / 2 := by nlinarith [abs_nonneg θ]
      have heq : (Part1.h_Omega p θ α).im - Part1.c_Omega p α * θ =
          (-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))).im + (w ^ 2 / 2).im +
            ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ)).im := by
        have hdecomp : Part1.h_Omega p θ α - ((Part1.c_Omega p α * θ : ℝ) : ℂ) * Complex.I =
            -(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2)) + w ^ 2 / 2 +
              (u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ) := by
          rw [show (1 : ℂ) + (-w) = 1 - w by ring]
          dsimp [Part1.h_Omega, Part1.c_Omega, w, y, x, u]
          push_cast
          ring
        have him := congrArg Complex.im hdecomp
        simpa using him
      rw [heq]
      have htri1 := abs_add_le
        ((-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))).im + (w ^ 2 / 2).im)
        (((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ)).im)
      have htri2 := abs_add_le
        ((-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))).im) ((w ^ 2 / 2).im)
      have h1 : |(-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))).im| ≤ 4 * |θ| ^ 3 * x ^ 2 := by
        have hnw : ‖-w‖ ≤ 1 / 2 := by rwa [norm_neg]
        calc |(-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))).im|
            ≤ ‖-(Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2))‖ := Complex.abs_im_le_norm _
          _ = ‖Complex.log (1 + (-w)) - (-w - (-w) ^ 2 / 2)‖ := norm_neg _
          _ ≤ ‖-w‖ ^ 3 := Part1.norm_clog_one_add_sub_quad_le hnw
          _ = ‖w‖ ^ 3 := by rw [norm_neg]
          _ ≤ (|θ| * y) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 3
          _ = |θ| ^ 3 * y ^ 2 * y := by ring
          _ ≤ |θ| ^ 3 * (2 * x) ^ 2 * 1 := by
              have hy2 : y ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hy0 hy2x 2
              have hle1 : |θ| ^ 3 * y ^ 2 ≤ |θ| ^ 3 * (2 * x) ^ 2 :=
                mul_le_mul_of_nonneg_left hy2 (pow_nonneg (abs_nonneg θ) 3)
              exact mul_le_mul hle1 hy1 hy0 (by positivity)
          _ = 4 * |θ| ^ 3 * x ^ 2 := by ring
      have h2 : |(w ^ 2 / 2).im| ≤ 2 * |θ| ^ 3 * x ^ 2 := by
        have hwim : (w ^ 2 / 2).im = y ^ 2 / 2 * ((u - 1) ^ 2).im := by
          dsimp [w]
          have : ((u - 1) * (y : ℂ)) ^ 2 / 2 = (((y ^ 2 / 2 : ℝ) : ℂ)) * (u - 1) ^ 2 := by
            push_cast
            ring
          rw [this, Complex.mul_im]
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [hwim, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)]
        have hsq := Part1.abs_cexp_I_sub_one_sq_im_le θ
        have hy2 : y ^ 2 ≤ 4 * x ^ 2 := by
          have := pow_le_pow_left₀ hy0 hy2x 2
          linarith
        calc y ^ 2 / 2 * |((u - 1) ^ 2).im|
            ≤ (4 * x ^ 2 / 2) * |θ| ^ 3 :=
              mul_le_mul (by linarith) hsq (abs_nonneg _) (by positivity)
          _ = 2 * |θ| ^ 3 * x ^ 2 := by ring
      have h3 : |((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ)).im| ≤
          3 * |θ| ^ 3 * x ^ 2 := by
        have him3 : ((u - 1 - (θ : ℂ) * Complex.I) * ((Part1.c_Omega p α : ℝ) : ℂ)).im =
            (Real.sin θ - θ) * Part1.c_Omega p α := by
          rw [Complex.mul_im]
          simp [u]
        rw [him3, abs_mul]
        calc |Real.sin θ - θ| * |Part1.c_Omega p α|
            ≤ |θ| ^ 3 * (3 * x ^ 2) :=
              mul_le_mul (Part1.abs_sin_sub_self_le_of_le_one (by linarith))
                (Part1.abs_div_one_sub_add_log_le hx0.le hx12) (abs_nonneg _)
                (pow_nonneg (abs_nonneg θ) 3)
          _ = 3 * |θ| ^ 3 * x ^ 2 := by ring
      have hx2 : x ^ 2 ≤ ((p : ℝ) ^ (2 : ℕ))⁻¹ := Part1.primeInv_sq_le p hα.le
      have h4 : 9 * |θ| ^ 3 * x ^ 2 ≤ 9 * |θ| ^ 3 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith)
    (fun α hα p => by
      have hx0 := (Part1.primeInv_pos p α).le
      have hx12 := Part1.primeInv_le_half p hα
      calc |Part1.c_Omega p α| ≤ 3 * (Part1.primeInv p α) ^ 2 :=
            Part1.abs_div_one_sub_add_log_le hx0 hx12
        _ ≤ 3 * ((p : ℝ) ^ (2 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left (Part1.primeInv_sq_le p hα) (by norm_num))
    (fun α hα p => by
      simpa only [Part1.c_Omega, Part1.primeInv_zero] using Part1.abs_c_Omega_sub_le p hα)

end MO497052


namespace MO497052

open Real Filter Topology MeasureTheory OMA.S_mo_497052

namespace Part2

/-! ### Section A: Dirichlet kernel identity and indicator -/

lemma sin_dirichlet_step (N : ℕ) (θ : ℝ) :
    Real.sin ((((N + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((N : ℝ) + 1 / 2) * θ) =
      2 * Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (θ / 2) := by
  have h1 : ((((N + 1 : ℕ) : ℝ) + 1 / 2) * θ) = ((N + 1 : ℕ) : ℝ) * θ + θ / 2 := by
    push_cast; ring
  have h2 : (((N : ℝ) + 1 / 2) * θ) = ((N + 1 : ℕ) : ℝ) * θ - θ / 2 := by
    push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

lemma sin_dirichlet_sum (N : ℕ) (θ : ℝ) :
    Real.sin (((N : ℝ) + 1 / 2) * θ) =
      (1 + 2 * ∑ j ∈ Finset.Icc 1 N, Real.cos ((j : ℝ) * θ)) * Real.sin (θ / 2) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.sum_empty, mul_zero, add_zero, one_mul]
    congr 1; ring
  | succ N ih =>
    have hstep := sin_dirichlet_step N θ
    have hsum : ∑ j ∈ Finset.Icc 1 (N + 1), Real.cos ((j : ℝ) * θ) =
        (∑ j ∈ Finset.Icc 1 N, Real.cos ((j : ℝ) * θ)) + Real.cos (((N + 1 : ℕ) : ℝ) * θ) := by
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hsum]
    linarith

lemma sin_half_ne_zero_of_abs_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) (h0 : θ ≠ 0) :
    Real.sin (θ / 2) ≠ 0 := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · have hpos : 0 < -θ / 2 := by linarith
    have hltpi : -θ / 2 < Real.pi := by
      have : -θ ≤ Real.pi := by linarith [neg_le_abs θ]
      linarith
    have hsin : 0 < Real.sin (-θ / 2) := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
    have hneg : Real.sin (θ / 2) = -Real.sin (-θ / 2) := by
      rw [← Real.sin_neg]; ring_nf
    linarith
  · have hpos : 0 < θ / 2 := by linarith
    have hltpi : θ / 2 < Real.pi := by
      have : θ ≤ Real.pi := by linarith [le_abs_self θ]
      linarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hltpi)

lemma integral_cos_mul_pi (j : ℕ) (hj : 1 ≤ j) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * θ) = 0 := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun θ => Real.sin ((j : ℝ) * θ) / (j : ℝ)) (Real.cos ((j : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ => (j : ℝ) * θ) (j : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (j : ℝ)
    have h2 : HasDerivAt (fun θ => Real.sin ((j : ℝ) * θ)) (Real.cos ((j : ℝ) * x) * (j : ℝ)) x :=
      h1.sin
    have h3 : HasDerivAt (fun θ => Real.sin ((j : ℝ) * θ) / (j : ℝ))
        (Real.cos ((j : ℝ) * x) * (j : ℝ) / (j : ℝ)) x := h2.div_const (j : ℝ)
    simpa [mul_div_cancel_right₀ _ hjpos.ne'] using h3
  have hint : IntervalIntegrable (fun θ => Real.cos ((j : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin ((j : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi j
  have h2 : Real.sin ((j : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi j, neg_zero]
  rw [h1, h2]
  ring

lemma integral_dirichlet_nat (N : ℕ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi,
        Real.sin (((N : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) = 1 := by
  have hpi := Real.pi_pos
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      Real.sin (((N : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) =
        1 + 2 * ∑ j ∈ Finset.Icc 1 N, Real.cos ((j : ℝ) * θ) := by
    have hne0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne0] with θ hθ0 hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have habs : |θ| ≤ Real.pi := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
    have hsin0 : Real.sin (θ / 2) ≠ 0 := sin_half_ne_zero_of_abs_le_pi habs hθ0
    rw [sin_dirichlet_sum N θ, mul_div_cancel_right₀ _ hsin0]
  rw [intervalIntegral.integral_congr_ae hae]
  have hsum_int :
      ∫ θ in (-Real.pi)..Real.pi, (1 + 2 * ∑ j ∈ Finset.Icc 1 N, Real.cos ((j : ℝ) * θ)) =
        2 * Real.pi := by
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-Real.pi) Real.pi :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable
        (fun θ : ℝ => 2 * ∑ j ∈ Finset.Icc 1 N, Real.cos ((j : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable
        (continuous_const.mul (continuous_finsetSum _ fun j _ => by fun_prop)) _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hzero : ∑ j ∈ Finset.Icc 1 N, ∫ θ in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * θ) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        exact integral_cos_mul_pi j (Finset.mem_Icc.mp hj).1
      rw [hzero, smul_eq_mul]
      ring
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsum_int]
  field_simp [hpi.ne']

/-! ### Section B: Elementary trig, exponential, and Gaussian moment bounds -/

lemma abs_sin_half_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
  have h1 : 0 ≤ |θ| / 2 := by positivity
  have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hmul := Real.mul_le_sin h1 h2
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg hge])
    · rw [abs_of_neg hlt]
      have hneg : Real.sin (θ / 2) = -Real.sin (-θ / 2) := by
        rw [← Real.sin_neg]; ring_nf
      rw [hneg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hlt])
  rw [hsin_eq]
  have hrew : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
  linarith

lemma abs_sin_half_ge_quarter {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    |θ| / 4 ≤ |Real.sin (θ / 2)| := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hle : |θ| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 := abs_sin_half_ge hle
  have h2 : |θ| / 4 ≤ |θ| / Real.pi := by
    gcongr
  linarith

lemma one_sub_cos_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / 8 ≤ 1 - Real.cos θ := by
  have hident : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  rw [hident]
  have h1 := abs_sin_half_ge hθ
  have hsq1 : (|θ| / Real.pi) ^ 2 ≤ (|Real.sin (θ / 2)|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs] at hsq1
  have hsq2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
  have hdiv : θ ^ 2 / 16 ≤ θ ^ 2 / Real.pi ^ 2 := by
    gcongr
  have hrew : (|θ| / Real.pi) ^ 2 = θ ^ 2 / Real.pi ^ 2 := by
    rw [div_pow, hsq2]
  rw [hrew] at hsq1
  linarith

lemma one_sub_sq_div_two_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro t ht
      have h1 := Real.hasDerivAt_cos t
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      have hdt : HasDerivAt f (-Real.sin t + t) t := by
        have h3 := h1.sub h2
        have hval : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -Real.sin t + t := by
          norm_num
        rwa [hval] at h3
      rw [hdt.deriv]
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      linarith [Real.sin_le ht0]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  rcases le_or_gt 0 x with hx | hx
  · exact one_sub_sq_div_two_le_cos_nonneg hx
  · have h := one_sub_sq_div_two_le_cos_nonneg (show 0 ≤ -x by linarith)
    simpa [Real.cos_neg] using h

lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro t _
      have h1 := Real.hasDerivAt_sin t
      have h2 := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
      have hdt : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h3 := h1.sub h2
        have hval : Real.cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) =
            Real.cos t - (1 - t ^ 2 / 2) := by
          norm_num; ring
        rwa [hval] at h3
      rw [hdt.deriv]
      linarith [one_sub_sq_div_two_le_cos t]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

lemma cos_le_one_sub_sq_add_fourth_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro t ht
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      have h2 := Real.hasDerivAt_cos t
      have hdt : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
        have h3 := h1.sub h2
        have hval : 0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 -
            (-Real.sin t) = Real.sin t - (t - t ^ 3 / 6) := by
          norm_num; ring
        rwa [hval] at h3
      rw [hdt.deriv]
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      linarith [sub_cube_div_six_le_sin ht0]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

lemma cos_le_one_sub_sq_add_fourth (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases le_or_gt 0 x with hx | hx
  · exact cos_le_one_sub_sq_add_fourth_nonneg hx
  · have h := cos_le_one_sub_sq_add_fourth_nonneg (show 0 ≤ -x by linarith)
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    simpa [Real.cos_neg, h4] using h

lemma sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro t _
      have h1 := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
      have h2 := Real.hasDerivAt_sin t
      have hdt : HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        have h3 := h1.sub h2
        have hval : 1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 -
            Real.cos t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
          norm_num; ring
        rwa [hval] at h3
      rw [hdt.deriv]
      linarith [cos_le_one_sub_sq_add_fourth t]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    constructor
    · linarith [sub_cube_div_six_le_sin hx]
    · linarith [Real.sin_le hx, pow_nonneg hx 3]
  · have hnx : 0 ≤ -x := by linarith
    rw [abs_of_neg hx, abs_le]
    have h1 := Real.sin_le hnx
    have h2 := sub_cube_div_six_le_sin hnx
    rw [Real.sin_neg] at h1 h2
    constructor <;> linarith [pow_nonneg hnx 3]

lemma abs_sub_sin_sub_cube_le (x : ℝ) :
    |(x - Real.sin x) - x ^ 3 / 6| ≤ |x| ^ 5 / 120 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    constructor
    · linarith [sin_le_sub_cube_add_fifth hx]
    · linarith [sub_cube_div_six_le_sin hx, pow_nonneg hx 5]
  · have hnx : 0 ≤ -x := by linarith
    rw [abs_of_neg hx, abs_le]
    have h1 := sub_cube_div_six_le_sin hnx
    have h2 := sin_le_sub_cube_add_fifth hnx
    rw [Real.sin_neg] at h1 h2
    have hcube : (-x) ^ 3 = -(x ^ 3) := by ring
    rw [hcube] at h1 h2
    constructor <;> linarith [pow_nonneg hnx 5]

lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  rw [abs_le]
  constructor
  · linarith [Real.cos_le_one x, sq_nonneg x]
  · linarith [one_sub_sq_div_two_le_cos x]

lemma cos_sub_one_add_sq_bounds (x : ℝ) :
    0 ≤ Real.cos x - 1 + x ^ 2 / 2 ∧ Real.cos x - 1 + x ^ 2 / 2 ≤ x ^ 4 / 24 := by
  constructor
  · linarith [one_sub_sq_div_two_le_cos x]
  · linarith [cos_le_one_sub_sq_add_fourth x]

lemma abs_inv_sin_half_sub_two_div_le {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 4) :
    |1 / Real.sin (θ / 2) - 2 / θ| ≤ |θ| := by
  have hpi : |θ| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsin0 : Real.sin (θ / 2) ≠ 0 := sin_half_ne_zero_of_abs_le_pi hpi hθ0
  have hrew : 1 / Real.sin (θ / 2) - 2 / θ =
      (θ / 2 - Real.sin (θ / 2)) / (Real.sin (θ / 2) * (θ / 2)) := by
    field_simp [hsin0, hθ0]
  rw [hrew, abs_div, abs_mul]
  have hnum : |θ / 2 - Real.sin (θ / 2)| ≤ |θ| ^ 3 / 48 := by
    have := abs_sin_sub_self_le (θ / 2)
    rw [abs_sub_comm] at this
    have habs2 : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs2] at this
    linarith
  have hden : θ ^ 2 / 8 ≤ |Real.sin (θ / 2)| * |θ / 2| := by
    have h1 := abs_sin_half_ge_quarter hθ
    have habs2 : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs2]
    have h2 : |θ| / 4 * (|θ| / 2) = θ ^ 2 / 8 := by
      have : |θ| * |θ| = θ ^ 2 := by rw [← sq, sq_abs]
      linarith
    nlinarith [abs_nonneg θ]
  have hden_pos : 0 < |Real.sin (θ / 2)| * |θ / 2| := by
    have : 0 < θ ^ 2 / 8 := by positivity
    linarith
  rw [div_le_iff₀ hden_pos]
  have h3 : |θ| ^ 3 / 48 ≤ |θ| * (θ ^ 2 / 8) := by
    have : |θ| * θ ^ 2 = |θ| ^ 3 := by rw [← sq_abs θ]; ring
    nlinarith [abs_nonneg θ, pow_nonneg (abs_nonneg θ) 3]
  nlinarith [abs_nonneg θ]

lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hmul : (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right h1 hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact hmul
  nlinarith [Real.exp_pos u]

lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hle : x ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) := by
    apply Finset.single_le_sum (fun i _ => by positivity) hmem
  linarith

lemma exp_neg_le_div_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ (n.factorial : ℝ) / x ^ n := by
  have h := pow_div_factorial_le_exp hx.le n
  rw [Real.exp_neg]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow : 0 < x ^ n := pow_pos hx n
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [inv_eq_one_div, div_le_div_iff₀ hexp hpow]
  have hmul : x ^ n ≤ Real.exp x * (n.factorial : ℝ) := (div_le_iff₀ hfac).mp h
  linarith

lemma rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  have h : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h, Real.rpow_add hx, Real.rpow_one]

lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-b * x ^ 2)) := by
  have hb2 : 0 < b / 2 := by linarith
  let C : ℝ := 1 + (m.factorial : ℝ) / (b / 2) ^ m
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb2).const_mul C
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hpow_le : |x| ^ m ≤ 1 + (x ^ 2) ^ m := by
    rcases le_or_gt |x| 1 with hle | hgt
    · have : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hle
      linarith [pow_nonneg (sq_nonneg x) m]
    · have h1 : |x| ≤ x ^ 2 := by
        rw [← sq_abs x]; nlinarith
      have h2 : |x| ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) h1 m
      linarith
  have hbound : (x ^ 2) ^ m * Real.exp (-(b / 2) * x ^ 2) ≤ (m.factorial : ℝ) / (b / 2) ^ m := by
    have hu : 0 ≤ (b / 2) * x ^ 2 := by positivity
    have hpe := pow_div_factorial_le_exp hu m
    rw [mul_pow] at hpe
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hbm : 0 < (b / 2) ^ m := pow_pos hb2 m
    have hmul : (b / 2) ^ m * (x ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := by
      have h' := (div_le_iff₀ hfac).mp hpe
      linarith
    have hrew : -(b / 2) * x ^ 2 = -((b / 2) * x ^ 2) := by ring
    rw [hrew, Real.exp_neg, le_div_iff₀ hbm]
    have hexp : 0 < Real.exp ((b / 2) * x ^ 2) := Real.exp_pos _
    have h3 : (x ^ 2) ^ m * (Real.exp ((b / 2) * x ^ 2))⁻¹ * (b / 2) ^ m *
        Real.exp ((b / 2) * x ^ 2) ≤ (m.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := by
      calc (x ^ 2) ^ m * (Real.exp ((b / 2) * x ^ 2))⁻¹ * (b / 2) ^ m *
            Real.exp ((b / 2) * x ^ 2)
          = (b / 2) ^ m * (x ^ 2) ^ m := by field_simp [hexp.ne']
        _ ≤ (m.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := hmul
    exact le_of_mul_le_mul_right h3 hexp
  have h1exp : Real.exp (-(b / 2) * x ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  calc |x| ^ m * Real.exp (-(b / 2) * x ^ 2)
      ≤ (1 + (x ^ 2) ^ m) * Real.exp (-(b / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp (-(b / 2) * x ^ 2) + (x ^ 2) ^ m * Real.exp (-(b / 2) * x ^ 2) := by ring
    _ ≤ 1 + (m.factorial : ℝ) / (b / 2) ^ m := by linarith

lemma pow_mul_exp_neg_mul_sq_le_div_abs {b : ℝ} (hb : 0 < b) (m : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖x ^ m * Real.exp (-b * x ^ 2)‖ ≤ (((m + 1).factorial : ℝ) / b ^ (m + 1)) / |x| := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hxpos : 0 < |x| := by linarith
  have hpow : |x| ^ (m + 1) ≤ (x ^ 2) ^ (m + 1) := by
    have h1 : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
    exact pow_le_pow_left₀ (abs_nonneg x) h1 (m + 1)
  have hu : 0 < b * x ^ 2 := by
    have : 0 < x ^ 2 := by rw [← sq_abs x]; positivity
    positivity
  have hexp := exp_neg_le_div_pow hu (m + 1)
  have hrew : -b * x ^ 2 = -(b * x ^ 2) := by ring
  rw [hrew, le_div_iff₀ hxpos]
  calc |x| ^ m * Real.exp (-(b * x ^ 2)) * |x|
      = |x| ^ (m + 1) * Real.exp (-(b * x ^ 2)) := by rw [pow_succ]; ring
    _ ≤ (x ^ 2) ^ (m + 1) * (((m + 1).factorial : ℝ) / (b * x ^ 2) ^ (m + 1)) := by
        apply mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (sq_nonneg x) _)
    _ = ((m + 1).factorial : ℝ) / b ^ (m + 1) := by
        rw [mul_pow]
        have hx2pos : (0 : ℝ) < (x ^ 2) ^ (m + 1) := by
          have : 0 < x ^ 2 := by rw [← sq_abs x]; positivity
          positivity
        field_simp [hx2pos.ne', (pow_pos hb (m + 1)).ne']

lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  let C : ℝ := ((m + 1).factorial : ℝ) / b ^ (m + 1)
  have hlim : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 := pow_mul_exp_neg_mul_sq_le_div_abs hb m (by rwa [abs_of_nonneg (by linarith)])
  rwa [abs_of_nonneg (by linarith)] at h1

lemma tendsto_pow_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  let C : ℝ := ((m + 1).factorial : ℝ) / b ^ (m + 1)
  have hlim : Tendsto (fun x : ℝ => C / (-x)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have h1 := pow_mul_exp_neg_mul_sq_le_div_abs hb m (by rw [abs_of_neg (by linarith)]; linarith)
  rwa [abs_of_neg (by linarith)] at h1

lemma integral_even_pow_gaussian_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * (n + 1)) * Real.exp (-b * x ^ 2) =
      ((2 * (n : ℝ) + 1) / (2 * b)) * ∫ x : ℝ, x ^ (2 * n) * Real.exp (-b * x ^ 2) := by
  let f : ℝ → ℝ := fun x => -(x ^ (2 * n + 1) * Real.exp (-b * x ^ 2)) / (2 * b)
  let f' : ℝ → ℝ := fun x =>
    x ^ (2 * (n + 1)) * Real.exp (-b * x ^ 2) -
      ((2 * (n : ℝ) + 1) / (2 * b)) * (x ^ (2 * n) * Real.exp (-b * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) x := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * n + 1) x
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-b * u ^ 2))
        (Real.exp (-b * x ^ 2) * (-2 * b * x)) x := by
      have ha0 := (hasDerivAt_pow 2 x).const_mul (-b)
      have ha : HasDerivAt (fun u : ℝ => -b * u ^ 2) (-2 * b * x) x := by
        have hval : -b * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = -2 * b * x := by norm_num; ring
        rwa [hval] at ha0
      exact ha.exp
    have h3 := (h1.mul h2).neg.div_const (2 * b)
    have hval : -((((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) * Real.exp (-b * x ^ 2) +
        x ^ (2 * n + 1) * (Real.exp (-b * x ^ 2) * (-2 * b * x))) / (2 * b) = f' x := by
      dsimp only [f']
      push_cast
      have hp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hp, pow_succ]
      field_simp [hb.ne']
      ring
    rwa [hval] at h3
  have hint1 : Integrable (fun x : ℝ => x ^ (2 * (n + 1)) * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb (2 * (n + 1))
  have hint2 : Integrable (fun x : ℝ => ((2 * (n : ℝ) + 1) / (2 * b)) * (x ^ (2 * n) * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb (2 * n)).const_mul _
  have hint : Integrable f' := hint1.sub hint2
  have htop : Tendsto f atTop (𝓝 0) := by
    simpa [f] using ((tendsto_pow_mul_exp_neg_mul_sq_atTop hb (2 * n + 1)).neg).div_const (2 * b)
  have hbot : Tendsto f atBot (𝓝 0) := by
    simpa [f] using ((tendsto_pow_mul_exp_neg_mul_sq_atBot hb (2 * n + 1)).neg).div_const (2 * b)
  have hzero : ∫ x : ℝ, f' x = 0 := by
    have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
    simpa using this
  have hsub := MeasureTheory.integral_sub hint1 hint2
  rw [MeasureTheory.integral_const_mul] at hsub
  change ∫ x : ℝ, f' x = _ at hsub
  linarith

lemma integral_sq_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have h := integral_even_pow_gaussian_succ hb 0
  rw [show 2 * (0 + 1) = 2 by norm_num, show 2 * 0 = 0 by norm_num] at h
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add] at h
  rw [h, integral_gaussian b]

lemma integral_pow4_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  have h := integral_even_pow_gaussian_succ hb 1
  simp only [Nat.cast_one] at h
  rw [show 2 * (1 + 1) = 4 by norm_num, show 2 * 1 = 2 by norm_num] at h
  rw [h, integral_sq_gaussian hb]
  ring

lemma integral_pow6_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 6 * Real.exp (-b * x ^ 2) = (15 / (8 * b ^ 3)) * Real.sqrt (Real.pi / b) := by
  have h := integral_even_pow_gaussian_succ hb 2
  simp only [Nat.cast_ofNat] at h
  rw [show 2 * (2 + 1) = 6 by norm_num, show 2 * 2 = 4 by norm_num] at h
  rw [h, integral_pow4_gaussian hb]
  ring

lemma integral_pow8_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 8 * Real.exp (-b * x ^ 2) = (105 / (16 * b ^ 4)) * Real.sqrt (Real.pi / b) := by
  have h := integral_even_pow_gaussian_succ hb 3
  simp only [Nat.cast_ofNat] at h
  rw [show 2 * (3 + 1) = 8 by norm_num, show 2 * 3 = 6 by norm_num] at h
  rw [h, integral_pow6_gaussian hb]
  ring

/-! ### Section C: Integral representation of `constThreshSum` -/

lemma nat_le_of_two_pow_le {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 2 ^ (a n) ≤ n)
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℝ) ≤ (2 / (α * Real.log 2)) * (n : ℝ) ^ (α / 2) := by
  have h2pow : ((2 : ℝ) ^ (a n)) ≤ (n : ℝ) := by
    exact_mod_cast ha n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (a n) := by positivity
  have hlog1 : (a n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log h2pow_pos h2pow
    rwa [Real.log_pow] at this
  have hlog2 : (α / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (α / 2) := by
    have hpos : 0 < (n : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos hn_pos _
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow hn_pos] at hle
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom_pos : 0 < α * Real.log 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  nlinarith

lemma charDirichlet_summable (a : ℕ → ℕ) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if 1 ≤ n then
      Complex.exp (((θ * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
    else 0) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + α)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded hs (fun n => ?_)
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_div]
    have hnum : ‖Complex.exp (((θ * (a n : ℝ)) : ℂ) * Complex.I)‖ = 1 := by
      have : ((θ * (a n : ℝ)) : ℂ) = (((θ * (a n : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hden : ‖(n : ℂ) ^ ((1 + α : ℝ) : ℂ)‖ = (n : ℝ) ^ (1 + α) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    rw [hnum, hden]
  · simp only [norm_zero]
    positivity

lemma constThreshSum_summable (a : ℕ → ℕ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if 1 ≤ n then
      (if a n ≤ k then (-1 : ℝ) else 1) / (n : ℝ) ^ (1 + α) else 0) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + α)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded hs (fun n => ?_)
  split_ifs with hn hle
  · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · simp only [norm_zero]; positivity

lemma abs_constThreshSum_le_realZeta (a : ℕ → ℕ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    |constThreshSum a k α| ≤ realZeta α := by
  unfold constThreshSum realZeta
  have h1 := norm_tsum_le_tsum_norm (constThreshSum_summable a k hα).norm
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq (tsum_congr fun n => ?_))
  split_ifs with hn hle
  · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · simp

lemma tsum_sin_div_rpow_eq_im (a : ℕ → ℕ) (k : ℕ) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    (∑' n : ℕ, if 1 ≤ n then
      (Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ) / Real.sin (θ / 2)) / (n : ℝ) ^ (1 + α)
    else 0) =
      (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im /
        Real.sin (θ / 2) := by
  let z : ℂ := Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I)
  let θ' : ℝ := -θ
  have hsum : Summable (fun n : ℕ => z * (if 1 ≤ n then
      Complex.exp (((θ' * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
    else 0)) :=
    (charDirichlet_summable a θ' hα).mul_left z
  have hmul : z * charDirichlet a θ' α =
      ∑' n : ℕ, z * (if 1 ≤ n then
        Complex.exp (((θ' * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
      else 0) := by
    unfold charDirichlet
    rw [tsum_mul_left]
  have him : (z * charDirichlet a (-θ) α).im =
      ∑' n : ℕ, (z * (if 1 ≤ n then
        Complex.exp (((θ' * (a n : ℝ)) : ℂ) * Complex.I) / ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))
      else 0)).im := by
    change (z * charDirichlet a θ' α).im = _
    rw [hmul]
    exact Complex.imCLM.map_tsum hsum
  rw [him, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : ((n : ℂ) ^ ((1 + α : ℝ) : ℂ)) = (((n : ℝ) ^ (1 + α) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    have hprod : z * (Complex.exp (((θ' * (a n : ℝ)) : ℂ) * Complex.I) /
        ((n : ℂ) ^ ((1 + α : ℝ) : ℂ))) =
        Complex.exp (((((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ : ℝ) : ℂ) * Complex.I) /
          (((n : ℝ) ^ (1 + α) : ℝ) : ℂ) := by
      rw [hden, ← mul_div_assoc]
      dsimp only [z, θ']
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hprod, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring
  · simp

end Part2

theorem dirichlet_kernel_indicator (k m : ℕ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi,
        Real.sin (((k : ℝ) + 1 / 2 - (m : ℝ)) * θ) / Real.sin (θ / 2) =
      if m ≤ k then (1 : ℝ) else -1 := by
  split_ifs with h
  · let N : ℕ := k - m
    have hrew : (k : ℝ) + 1 / 2 - (m : ℝ) = (N : ℝ) + 1 / 2 := by
      have : (N : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub h
      linarith
    rw [hrew]
    exact Part2.integral_dirichlet_nat N
  · push Not at h
    let N : ℕ := m - k - 1
    have hrew : (k : ℝ) + 1 / 2 - (m : ℝ) = -((N : ℝ) + 1 / 2) := by
      have h1 : (m - k : ℕ) = N + 1 := by omega
      have h2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have h3 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      rw [h1, h3] at h2
      linarith
    have hfun : (fun θ : ℝ => Real.sin (((k : ℝ) + 1 / 2 - (m : ℝ)) * θ) / Real.sin (θ / 2)) =
        (fun θ : ℝ => -(Real.sin (((N : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2))) := by
      ext θ
      rw [hrew, neg_mul, Real.sin_neg, neg_div]
    rw [hfun, intervalIntegral.integral_neg, mul_neg, Part2.integral_dirichlet_nat N]

namespace Part2

lemma constThreshSum_eq_integral {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 2 ^ (a n) ≤ n)
    {α : ℝ} (hα : 0 < α) (k : ℕ) :
    constThreshSum a k α =
      -(1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im /
            Real.sin (θ / 2) := by
  have hpi := Real.pi_pos
  let f : ℕ → ℝ → ℝ := fun n θ =>
    if 1 ≤ n then
      (Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ) / Real.sin (θ / 2)) / (n : ℝ) ^ (1 + α)
    else 0
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [f, if_pos hn]
      exact (Measurable.div (Measurable.div
        (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))
        (Real.continuous_sin.measurable.comp (measurable_id.div_const 2)))
        measurable_const).aestronglyMeasurable
    · simp only [f, if_neg hn]
      exact aestronglyMeasurable_const
  let c : ℕ → ℝ := fun n =>
    if 1 ≤ n then Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) / (n : ℝ) ^ (1 + α) else 0
  have hc_nonneg : ∀ n, 0 ≤ c n := by
    intro n; dsimp [c]; split_ifs <;> positivity
  have hc_sum : Summable c := by
    have h1 : Summable (fun n : ℕ => Real.pi * ((k : ℝ) + 1) * ((1 : ℝ) / (n : ℝ) ^ (1 + α))) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
    have h2 : Summable (fun n : ℕ =>
        Real.pi * (2 / (α * Real.log 2)) * ((1 : ℝ) / (n : ℝ) ^ (1 + α / 2))) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le hc_nonneg (fun n => ?_) (h1.add h2)
    dsimp [c]
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_le := nat_le_of_two_pow_le ha hα hn
      have hrpow : (n : ℝ) ^ (α / 2) / (n : ℝ) ^ (1 + α) = 1 / (n : ℝ) ^ (1 + α / 2) := by
        rw [← Real.rpow_sub hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
        congr 1; ring
      have hpos_den : 0 < (n : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hn_pos _
      calc Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) / (n : ℝ) ^ (1 + α)
          ≤ Real.pi * ((k : ℝ) + 1 + (2 / (α * Real.log 2)) * (n : ℝ) ^ (α / 2)) /
              (n : ℝ) ^ (1 + α) := by
            gcongr
        _ = Real.pi * ((k : ℝ) + 1) * (1 / (n : ℝ) ^ (1 + α)) +
              Real.pi * (2 / (α * Real.log 2)) * ((n : ℝ) ^ (α / 2) / (n : ℝ) ^ (1 + α)) := by
            ring
        _ = Real.pi * ((k : ℝ) + 1) * (1 / (n : ℝ) ^ (1 + α)) +
              Real.pi * (2 / (α * Real.log 2)) * (1 / (n : ℝ) ^ (1 + α / 2)) := by
            rw [hrpow]
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
  have hbound : ∀ n : ℕ, ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖f n θ‖ ≤ c n := by
    intro n θ hθ
    rw [Real.norm_eq_abs]
    dsimp only [f, c]
    by_cases hn : 1 ≤ n
    · rw [if_pos hn, if_pos hn]
      by_cases h0 : θ = 0
      · subst h0; simp; positivity
      · have habs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
        have hsin_ge := abs_sin_half_ge habs
        have hsin_pos : 0 < |Real.sin (θ / 2)| :=
          abs_pos.mpr (sin_half_ne_zero_of_abs_le_pi habs h0)
        have hnum : |Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ)| ≤
            ((k : ℝ) + 1 + (a n : ℝ)) * |θ| := by
          calc |Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ)|
              ≤ |((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ| := Real.abs_sin_le_abs
            _ = |(k : ℝ) + 1 / 2 - (a n : ℝ)| * |θ| := abs_mul _ _
            _ ≤ ((k : ℝ) + 1 + (a n : ℝ)) * |θ| := by
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg θ)
                rw [abs_le]
                constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (a n)]
        have hq : |Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ) / Real.sin (θ / 2)| ≤
            Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) := by
          rw [abs_div, div_le_iff₀ hsin_pos]
          have h1 : ((k : ℝ) + 1 + (a n : ℝ)) * |θ| =
              Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) * (|θ| / Real.pi) := by
            field_simp [hpi.ne']
          have h2 : 0 ≤ Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) := by positivity
          calc |Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ)|
              ≤ Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) * (|θ| / Real.pi) := by linarith
            _ ≤ Real.pi * ((k : ℝ) + 1 + (a n : ℝ)) * |Real.sin (θ / 2)| :=
                mul_le_mul_of_nonneg_left hsin_ge h2
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        exact div_le_div_of_nonneg_right hq (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · rw [if_neg hn, if_neg hn, abs_zero]
  have hfin : (∑' n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ) ≠ ⊤ := by
    have hvol : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
      congr 1; ring
    have hle : ∀ n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ ≤ ENNReal.ofReal (c n * (2 * Real.pi)) := by
      intro n
      calc ∫⁻ θ, ‖f n θ‖ₑ ∂μ
          ≤ ∫⁻ _θ, ENNReal.ofReal (c n) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hbound n θ hθ)
        _ = ENNReal.ofReal (c n) * μ Set.univ := lintegral_const _
        _ = ENNReal.ofReal (c n) * ENNReal.ofReal (2 * Real.pi) := by rw [hvol]
        _ = ENNReal.ofReal (c n * (2 * Real.pi)) :=
            (ENNReal.ofReal_mul (hc_nonneg n)).symm
    have htsum_le : (∑' n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ) ≤
        ∑' n : ℕ, ENNReal.ofReal (c n * (2 * Real.pi)) := ENNReal.tsum_le_tsum hle
    have hne : (∑' n : ℕ, ENNReal.ofReal (c n * (2 * Real.pi))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hc_nonneg n) (by positivity))
          (hc_sum.mul_right (2 * Real.pi))]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne htsum_le
  have hint_tsum := MeasureTheory.integral_tsum hmeas hfin
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im /
        Real.sin (θ / 2) =
      ∑' n : ℕ, ∫ θ in (-Real.pi)..Real.pi, f n θ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hfun : (fun θ : ℝ =>
        (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im /
          Real.sin (θ / 2)) = fun θ => ∑' n, f n θ := by
      ext θ
      exact (tsum_sin_div_rpow_eq_im a k θ hα).symm
    rw [hfun]
    change ∫ θ, ∑' n, f n θ ∂μ = _
    rw [hint_tsum]
    refine tsum_congr fun n => ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hint_eq, ← tsum_mul_left]
  unfold constThreshSum
  refine tsum_congr fun n => ?_
  dsimp only [f]
  by_cases hn : 1 ≤ n
  · simp only [if_pos hn]
    rw [intervalIntegral.integral_div]
    have hind := dirichlet_kernel_indicator k (a n)
    have h1 : -(1 / (2 * Real.pi)) *
        ((∫ θ in (-Real.pi)..Real.pi,
            Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ) / Real.sin (θ / 2)) /
          (n : ℝ) ^ (1 + α)) =
        -((1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            Real.sin (((k : ℝ) + 1 / 2 - (a n : ℝ)) * θ) / Real.sin (θ / 2)) /
          (n : ℝ) ^ (1 + α) := by ring
    rw [h1, hind]
    split_ifs <;> ring
  · simp only [if_neg hn, intervalIntegral.integral_zero, mul_zero]

/-! ### Section D: Asymptotic evaluation of `constThreshSum` -/

lemma two_le_log_inv_of_le_one_tenth {α : ℝ} (hα : 0 < α) (hα10 : α ≤ 1 / 10) :
    2 ≤ Real.log (1 / α) := by
  have h10 : (10 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hexp2 : Real.exp 2 ≤ 10 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog : Real.log (Real.exp 2) ≤ Real.log (1 / α) :=
    Real.log_le_log (Real.exp_pos 2) (by linarith)
  rwa [Real.log_exp] at hlog

lemma sqrt_two_div_pi_mul_le {L : ℝ} (hL : 0 < L) :
    Real.sqrt (2 / (Real.pi * L)) ≤ 1 / Real.sqrt L := by
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hle : 2 / (Real.pi * L) ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith
  calc Real.sqrt (2 / (Real.pi * L))
      ≤ Real.sqrt (1 / L) := Real.sqrt_le_sqrt hle
    _ = 1 / Real.sqrt L := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

lemma x_le_one_add_cube {x : ℝ} (hx : 0 ≤ x) : x ≤ 1 + x ^ 3 := by
  rcases le_or_gt x 1 with h | h
  · linarith [pow_nonneg hx 3]
  · have h2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith

lemma sq_le_one_add_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 1 + x ^ 3 := by
  rcases le_or_gt x 1 with h | h
  · nlinarith [pow_nonneg hx 3]
  · nlinarith

lemma add_cube_le_four_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have h : 4 * (x ^ 3 + y ^ 3) - (x + y) ^ 3 = 3 * (x + y) * (x - y) ^ 2 := by ring
  nlinarith [sq_nonneg (x - y)]

lemma add_sq_le_two_mul {x y : ℝ} : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

lemma main_integrand_exact {Lα : ℝ} (hLα : 0 < Lα) (A C_a : ℝ) :
    -(1 / (2 * Real.pi)) *
      ∫ θ : ℝ, Real.exp (-(Lα / 2) * θ ^ 2) * (2 * (A - C_a) + (Lα / 3) * θ ^ 2) =
      -Real.sqrt (2 / (Real.pi * Lα)) * (A + 1 / 6 - C_a) := by
  have hb : 0 < Lα / 2 := by linarith
  have hint1 : Integrable (fun θ : ℝ => (2 * (A - C_a)) * Real.exp (-(Lα / 2) * θ ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hint2 : Integrable (fun θ : ℝ => (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _
  have hrew : (fun θ : ℝ => Real.exp (-(Lα / 2) * θ ^ 2) * (2 * (A - C_a) + (Lα / 3) * θ ^ 2)) =
      fun θ => (2 * (A - C_a)) * Real.exp (-(Lα / 2) * θ ^ 2) +
        (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2)) := by
    ext θ; ring
  rw [hrew, MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_gaussian (Lα / 2), integral_sq_gaussian hb]
  have hsqrt_eq : (1 / Real.pi) * Real.sqrt (Real.pi / (Lα / 2)) =
      Real.sqrt (2 / (Real.pi * Lα)) := by
    have hpi := Real.pi_pos
    rw [show (1 / Real.pi) * Real.sqrt (Real.pi / (Lα / 2)) =
          Real.sqrt ((1 / Real.pi) ^ 2 * (Real.pi / (Lα / 2))) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
    congr 1
    field_simp [hpi.ne', hLα.ne']
  have hcalc : -(1 / (2 * Real.pi)) *
      (2 * (A - C_a) * Real.sqrt (Real.pi / (Lα / 2)) +
        Lα / 3 * (1 / (2 * (Lα / 2)) * Real.sqrt (Real.pi / (Lα / 2)))) =
      -((1 / Real.pi) * Real.sqrt (Real.pi / (Lα / 2))) * (A + 1 / 6 - C_a) := by
    field_simp [Real.pi_pos.ne', hLα.ne']
    ring
  rw [hcalc, hsqrt_eq]

lemma integrand_euler_eq {a : ℕ → ℕ} {α Lα Z : ℝ} {G : ℝ → ℂ} {k : ℕ}
    (hZ_pos : 0 < Z) (hLα : Lα = Real.log Z)
    (hG_eq : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      charDirichlet a θ α =
        Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Lα : ℝ) : ℂ)) * G θ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im =
      Z * Real.exp ((Real.cos θ - 1) * Lα) *
        (Real.sin (((k : ℝ) + 1 / 2 - Lα) * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).re +
          Real.cos (((k : ℝ) + 1 / 2 - Lα) * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).im) := by
  have hmθ : -θ ∈ Set.Icc (-Real.pi) Real.pi := by
    rcases hθ with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  rw [hG_eq (-θ) hmθ]
  have hZexp : (Z : ℂ) = Complex.exp (Lα : ℂ) := by
    rw [hLα, ← Complex.ofReal_exp, Real.exp_log hZ_pos]
  let Φ : ℝ := ((k : ℝ) + 1 / 2 - Lα) * θ + Lα * (θ - Real.sin θ)
  have hexp_comb :
      Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) *
        Complex.exp (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (Lα : ℂ)) =
      (((Z * Real.exp ((Real.cos θ - 1) * Lα) : ℝ) : ℂ)) * Complex.exp ((Φ : ℂ) * Complex.I) := by
    have hsplit : (((Z * Real.exp ((Real.cos θ - 1) * Lα) : ℝ) : ℂ)) =
        (Z : ℂ) * ((Real.exp ((Real.cos θ - 1) * Lα) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsplit, hZexp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
    congr 1
    rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [Φ]
    push_cast
    ring
  rw [← mul_assoc, hexp_comb, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Integrand after applying the Euler-factor decomposition. -/
noncomputable def eulerF (Lα A : ℝ) (G : ℝ → ℂ) (θ : ℝ) : ℝ :=
  Real.exp ((Real.cos θ - 1) * Lα) *
    (Real.sin (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).re +
      Real.cos (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).im) / Real.sin (θ / 2)

/-- Leading Gaussian integrand on the real line. -/
noncomputable def mainInt (Lα A C_a : ℝ) (θ : ℝ) : ℝ :=
  Real.exp (-(Lα / 2) * θ ^ 2) * (2 * (A - C_a) + (Lα / 3) * θ ^ 2)

/-! Modular helpers for the inner pointwise difference bound -/

lemma inner_piece1_bound {Lα A δ W θ Ntrue : ℝ}
    (hLα : 64 ≤ Lα) (hW : 0 < W) (hθ0 : θ ≠ 0) (hθδ : |θ| ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hLδ4 : Lα * δ ^ 4 ≤ 1 / 4)
    (hNtrue : |Ntrue| ≤ W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3)) :
    |(Real.exp ((Real.cos θ - 1) * Lα) - Real.exp (-(Lα / 2) * θ ^ 2)) *
        Ntrue * (1 / Real.sin (θ / 2))| ≤
      Real.exp (-(Lα / 2) * θ ^ 2) * W *
        (4 * (|A| + 3) * Lα * θ ^ 4 + 4 * Lα ^ 2 * θ ^ 6) := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hθ4 : |θ| ≤ 1 / 4 := le_trans hθδ hδ4
  have hE0_pos : 0 < Real.exp (-(Lα / 2) * θ ^ 2) := Real.exp_pos _
  let r : ℝ := (Real.cos θ - 1 + θ ^ 2 / 2) * Lα
  have hcos_b := cos_sub_one_add_sq_bounds θ
  have hr0 : 0 ≤ r := mul_nonneg hcos_b.1 (by linarith)
  have hr_le : r ≤ Lα * θ ^ 4 / 24 := by dsimp only [r]; nlinarith
  have hθ4_le : θ ^ 4 ≤ δ ^ 4 := by
    have h1 : |θ| ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ (abs_nonneg θ) hθδ 4
    have hsq : |θ| ^ 4 = θ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    linarith
  have hr_half : r ≤ 1 / 2 := by nlinarith
  have hE_diff : |Real.exp ((Real.cos θ - 1) * Lα) - Real.exp (-(Lα / 2) * θ ^ 2)| ≤
      Real.exp (-(Lα / 2) * θ ^ 2) * (Lα * θ ^ 4) := by
    have hrew : Real.exp ((Real.cos θ - 1) * Lα) - Real.exp (-(Lα / 2) * θ ^ 2) =
        Real.exp (-(Lα / 2) * θ ^ 2) * (Real.exp r - 1) := by
      dsimp only [r]
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hrew, abs_mul, abs_of_pos hE0_pos, abs_of_nonneg (by linarith [Real.one_le_exp hr0])]
    have hexp := exp_sub_one_le_two_mul hr0 hr_half
    have : 2 * r ≤ Lα * θ ^ 4 := by nlinarith [pow_nonneg (sq_nonneg θ) 2]
    nlinarith
  have hinv_sin : |1 / Real.sin (θ / 2)| ≤ 4 / |θ| := by
    have hsin_ge := abs_sin_half_ge_quarter hθ4
    have hsin_pos : 0 < |Real.sin (θ / 2)| := by linarith
    rw [abs_div, abs_one, div_le_div_iff₀ hsin_pos hθ_pos]
    linarith
  rw [abs_mul, abs_mul]
  calc |Real.exp ((Real.cos θ - 1) * Lα) - Real.exp (-(Lα / 2) * θ ^ 2)| *
        |Ntrue| * |1 / Real.sin (θ / 2)|
      ≤ (Real.exp (-(Lα / 2) * θ ^ 2) * (Lα * θ ^ 4)) *
          (W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3)) * (4 / |θ|) := by
        apply mul_le_mul
        · exact mul_le_mul hE_diff hNtrue (abs_nonneg _) (by positivity)
        · exact hinv_sin
        · exact abs_nonneg _
        · positivity
    _ = Real.exp (-(Lα / 2) * θ ^ 2) * W *
          (4 * (|A| + 3) * Lα * θ ^ 4 + 4 * Lα ^ 2 * θ ^ 6) := by
        have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        have hcube : |θ| ^ 3 = θ ^ 2 * |θ| := by rw [pow_succ, hsq]
        rw [hcube]
        field_simp [hθ_pos.ne']

lemma inner_piece2_bound {Lα A W θ Ntrue : ℝ}
    (hLα : 64 ≤ Lα) (hW : 0 < W) (hθ0 : θ ≠ 0) (hθ4 : |θ| ≤ 1 / 4)
    (hNtrue : |Ntrue| ≤ W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3)) :
    |Real.exp (-(Lα / 2) * θ ^ 2) * Ntrue * (1 / Real.sin (θ / 2) - 2 / θ)| ≤
      Real.exp (-(Lα / 2) * θ ^ 2) * W * ((|A| + 3) * θ ^ 2 + Lα * θ ^ 4) := by
  have hE0_pos : 0 < Real.exp (-(Lα / 2) * θ ^ 2) := Real.exp_pos _
  have hinv := abs_inv_sin_half_sub_two_div_le hθ0 hθ4
  rw [abs_mul, abs_mul, abs_of_pos hE0_pos]
  calc Real.exp (-(Lα / 2) * θ ^ 2) * |Ntrue| * |1 / Real.sin (θ / 2) - 2 / θ|
      ≤ Real.exp (-(Lα / 2) * θ ^ 2) * (W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3)) * |θ| := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hNtrue hE0_pos.le
        · exact hinv
        · exact abs_nonneg _
        · positivity
    _ = Real.exp (-(Lα / 2) * θ ^ 2) * W *
          ((|A| + 3) * (|θ| * |θ|) + Lα * (|θ| ^ 3 * |θ|)) := by ring
    _ = Real.exp (-(Lα / 2) * θ ^ 2) * W * ((|A| + 3) * θ ^ 2 + Lα * θ ^ 4) := by
        have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        have h4 : |θ| ^ 4 = θ ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← pow_mul]
        have h1 : |θ| * |θ| = θ ^ 2 := by rw [← sq, hsq]
        have h2 : |θ| ^ 3 * |θ| = θ ^ 4 := by rw [← pow_succ, h4]
        rw [h1, h2]

lemma inner_piece3_bound {Lα α A C_a W θ ere eim : ℝ}
    (hLα : 64 ≤ Lα) (hαL : α * Lα ≤ 1)
    (hW1 : 1 ≤ W) (hWCa : |C_a| ≤ W) (hθ0 : θ ≠ 0)
    (here : |ere| ≤ W * (θ ^ 2 + α)) (heim : |eim| ≤ W * (|θ| ^ 3 + α * |θ|)) :
    let Φ := A * θ + Lα * (θ - Real.sin θ)
    let Ntrue := Real.sin Φ * (1 + ere) + Real.cos Φ * (-C_a * θ + eim)
    let Nmain := (A - C_a) * θ + (Lα / 6) * θ ^ 3
    |Ntrue - Nmain| * (2 / |θ|) ≤
      W * (2 * α * (|A| + 1) + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4) * θ ^ 2 +
        3 * Lα * θ ^ 4 + 2 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) := by
  intro Φ Ntrue Nmain
  have hW_pos : 0 < W := by linarith
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have h3p : |θ| ^ 3 = θ ^ 2 * |θ| := by rw [pow_succ, hsq]
  have h4p : |θ| ^ 4 = θ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← pow_mul]
  have h6p : |θ| ^ 6 = θ ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq, ← pow_mul]
  have h8p : |θ| ^ 8 = θ ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hsq, ← pow_mul]
  have hΦ_le : |Φ| ≤ |A| * |θ| + Lα * |θ| ^ 3 := by
    have hsin_diff : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact abs_sin_sub_self_le θ
    dsimp only [Φ]
    calc |A * θ + Lα * (θ - Real.sin θ)|
        ≤ |A * θ| + |Lα * (θ - Real.sin θ)| := abs_add_le _ _
      _ = |A| * |θ| + Lα * |θ - Real.sin θ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Lα)]
      _ ≤ |A| * |θ| + Lα * (|θ| ^ 3 / 6) := by gcongr
      _ ≤ |A| * |θ| + Lα * |θ| ^ 3 := by
          have : 0 ≤ Lα * |θ| ^ 3 := by positivity
          linarith
  have hNdiff : Ntrue - Nmain =
      (Real.sin Φ - Φ) + (Φ - (A * θ + (Lα / 6) * θ ^ 3)) +
      Real.sin Φ * ere + (Real.cos Φ - 1) * (-C_a * θ) + Real.cos Φ * eim := by
    dsimp only [Ntrue, Nmain]; ring
  have ht1 : |Real.sin Φ - Φ| * (2 / |θ|) ≤ W * (4 * |A| ^ 3 * θ ^ 2 + 4 * Lα ^ 3 * θ ^ 8) := by
    have h1 : |Real.sin Φ - Φ| ≤ |Φ| ^ 3 / 6 := abs_sin_sub_self_le Φ
    have h2 : |Φ| ^ 3 ≤ 4 * (|A| ^ 3 * |θ| ^ 3 + Lα ^ 3 * |θ| ^ 9) := by
      have h3 := pow_le_pow_left₀ (abs_nonneg Φ) hΦ_le 3
      have h4 := add_cube_le_four_mul (show 0 ≤ |A| * |θ| by positivity)
        (show 0 ≤ Lα * |θ| ^ 3 by positivity)
      have h5 : (|A| * |θ|) ^ 3 + (Lα * |θ| ^ 3) ^ 3 =
          |A| ^ 3 * |θ| ^ 3 + Lα ^ 3 * |θ| ^ 9 := by ring
      linarith
    have h3 : (|Φ| ^ 3 / 6) * (2 / |θ|) ≤ |Φ| ^ 3 / |θ| := by
      have hrew : (|Φ| ^ 3 / 6) * (2 / |θ|) = (1 / 3) * (|Φ| ^ 3 / |θ|) := by ring
      rw [hrew]
      have : 0 ≤ |Φ| ^ 3 / |θ| := by positivity
      linarith
    have h4 : (4 * (|A| ^ 3 * |θ| ^ 3 + Lα ^ 3 * |θ| ^ 9)) / |θ| =
        4 * |A| ^ 3 * θ ^ 2 + 4 * Lα ^ 3 * θ ^ 8 := by
      have h9p : |θ| ^ 9 = θ ^ 8 * |θ| := by rw [pow_succ, h8p]
      rw [h3p, h9p]
      field_simp [hθ_pos.ne']
    have h5 : |Real.sin Φ - Φ| * (2 / |θ|) ≤ 4 * |A| ^ 3 * θ ^ 2 + 4 * Lα ^ 3 * θ ^ 8 := by
      calc |Real.sin Φ - Φ| * (2 / |θ|)
          ≤ (|Φ| ^ 3 / 6) * (2 / |θ|) := by gcongr
        _ ≤ |Φ| ^ 3 / |θ| := h3
        _ ≤ (4 * (|A| ^ 3 * |θ| ^ 3 + Lα ^ 3 * |θ| ^ 9)) / |θ| := by gcongr
        _ = 4 * |A| ^ 3 * θ ^ 2 + 4 * Lα ^ 3 * θ ^ 8 := h4
    have hnn : 0 ≤ 4 * |A| ^ 3 * θ ^ 2 + 4 * Lα ^ 3 * θ ^ 8 := by positivity
    nlinarith
  have ht2 : |Φ - (A * θ + (Lα / 6) * θ ^ 3)| * (2 / |θ|) ≤ W * (Lα * θ ^ 4) := by
    have hrew : Φ - (A * θ + (Lα / 6) * θ ^ 3) = Lα * ((θ - Real.sin θ) - θ ^ 3 / 6) := by
      dsimp only [Φ]; ring
    rw [hrew, abs_mul, abs_of_pos (by linarith : 0 < Lα)]
    have h1 := abs_sub_sin_sub_cube_le θ
    have h5 : |θ| ^ 5 * (2 / |θ|) = 2 * θ ^ 4 := by
      rw [pow_succ, h4p]; field_simp [hθ_pos.ne']
    have h2 : Lα * |(θ - Real.sin θ) - θ ^ 3 / 6| * (2 / |θ|) ≤ Lα * θ ^ 4 := by
      calc Lα * |(θ - Real.sin θ) - θ ^ 3 / 6| * (2 / |θ|)
          ≤ Lα * (|θ| ^ 5 / 120) * (2 / |θ|) := by gcongr
        _ = Lα / 120 * (|θ| ^ 5 * (2 / |θ|)) := by ring
        _ = Lα / 120 * (2 * θ ^ 4) := by rw [h5]
        _ = (1 / 60) * (Lα * θ ^ 4) := by ring
        _ ≤ Lα * θ ^ 4 := by
            have : 0 ≤ Lα * θ ^ 4 := by positivity
            linarith
    have hnn : 0 ≤ Lα * θ ^ 4 := by positivity
    nlinarith
  have ht3 : |Real.sin Φ * ere| * (2 / |θ|) ≤
      W * (2 * α * |A| + 2 * (|A| + 1) * θ ^ 2 + 2 * Lα * θ ^ 4) := by
    rw [abs_mul]
    calc |Real.sin Φ| * |ere| * (2 / |θ|)
        ≤ (|A| * |θ| + Lα * |θ| ^ 3) * (W * (θ ^ 2 + α)) * (2 / |θ|) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (le_trans Real.abs_sin_le_abs hΦ_le) here (abs_nonneg _) (by positivity)
      _ = W * (2 * α * |A| + 2 * |A| * θ ^ 2 + 2 * Lα * θ ^ 4 + 2 * (α * Lα) * θ ^ 2) := by
          rw [h3p]; field_simp [hθ_pos.ne']; ring
      _ ≤ W * (2 * α * |A| + 2 * (|A| + 1) * θ ^ 2 + 2 * Lα * θ ^ 4) := by
          have : 2 * (α * Lα) * θ ^ 2 ≤ 2 * θ ^ 2 := by nlinarith [sq_nonneg θ]
          nlinarith
  have ht4 : |(Real.cos Φ - 1) * (-C_a * θ)| * (2 / |θ|) ≤
      W * (2 * A ^ 2 * θ ^ 2 + 2 * Lα ^ 2 * θ ^ 6) := by
    rw [abs_mul, abs_mul, abs_neg, abs_sub_comm]
    have h1 : |1 - Real.cos Φ| ≤ Φ ^ 2 / 2 := abs_one_sub_cos_le Φ
    have h2 : Φ ^ 2 ≤ 2 * (A ^ 2 * θ ^ 2 + Lα ^ 2 * θ ^ 6) := by
      have hsqΦ : Φ ^ 2 = |Φ| ^ 2 := (sq_abs Φ).symm
      rw [hsqΦ]
      have h3 := pow_le_pow_left₀ (abs_nonneg Φ) hΦ_le 2
      have h4 := add_sq_le_two_mul (x := |A| * |θ|) (y := Lα * |θ| ^ 3)
      have h5 : (|A| * |θ|) ^ 2 + (Lα * |θ| ^ 3) ^ 2 = A ^ 2 * θ ^ 2 + Lα ^ 2 * θ ^ 6 := by
        have hsqA : |A| ^ 2 = A ^ 2 := sq_abs A
        calc (|A| * |θ|) ^ 2 + (Lα * |θ| ^ 3) ^ 2
            = |A| ^ 2 * |θ| ^ 2 + Lα ^ 2 * |θ| ^ 6 := by ring
          _ = A ^ 2 * θ ^ 2 + Lα ^ 2 * θ ^ 6 := by rw [hsqA, hsq, h6p]
      linarith
    have h3 : |1 - Real.cos Φ| * (|C_a| * |θ|) * (2 / |θ|) = 2 * |C_a| * |1 - Real.cos Φ| := by
      field_simp [hθ_pos.ne']
    rw [h3]
    calc 2 * |C_a| * |1 - Real.cos Φ|
        ≤ 2 * W * (Φ ^ 2 / 2) := mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
      _ = W * Φ ^ 2 := by ring
      _ ≤ W * (2 * (A ^ 2 * θ ^ 2 + Lα ^ 2 * θ ^ 6)) := mul_le_mul_of_nonneg_left h2 hW_pos.le
      _ = W * (2 * A ^ 2 * θ ^ 2 + 2 * Lα ^ 2 * θ ^ 6) := by ring
  have ht5 : |Real.cos Φ * eim| * (2 / |θ|) ≤ W * (2 * α + 2 * θ ^ 2) := by
    rw [abs_mul]
    calc |Real.cos Φ| * |eim| * (2 / |θ|)
        ≤ 1 * (W * (|θ| ^ 3 + α * |θ|)) * (2 / |θ|) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (Real.abs_cos_le_one Φ) heim (abs_nonneg _) (by norm_num)
      _ = W * (2 * α + 2 * θ ^ 2) := by
          rw [h3p]; field_simp [hθ_pos.ne']; ring
  have htri : |Ntrue - Nmain| ≤
      |Real.sin Φ - Φ| + |Φ - (A * θ + (Lα / 6) * θ ^ 3)| +
      |Real.sin Φ * ere| + |(Real.cos Φ - 1) * (-C_a * θ)| + |Real.cos Φ * eim| := by
    rw [hNdiff]
    have h1 := abs_add_le ((Real.sin Φ - Φ) + (Φ - (A * θ + (Lα / 6) * θ ^ 3)) +
      Real.sin Φ * ere + (Real.cos Φ - 1) * (-C_a * θ)) (Real.cos Φ * eim)
    have h2 := abs_add_le ((Real.sin Φ - Φ) + (Φ - (A * θ + (Lα / 6) * θ ^ 3)) +
      Real.sin Φ * ere) ((Real.cos Φ - 1) * (-C_a * θ))
    have h3 := abs_add_le ((Real.sin Φ - Φ) + (Φ - (A * θ + (Lα / 6) * θ ^ 3)))
      (Real.sin Φ * ere)
    have h4 := abs_add_le (Real.sin Φ - Φ) (Φ - (A * θ + (Lα / 6) * θ ^ 3))
    linarith
  have hmul := mul_le_mul_of_nonneg_right htri (show 0 ≤ 2 / |θ| by positivity)
  linarith

lemma inner_pointwise_diff_bound
    {M C_a α Lα A δ : ℝ} {G : ℝ → ℂ}
    (hM : 0 < M) (hα : 0 < α) (hα10 : α ≤ 1 / 10)
    (hLα : 64 ≤ Lα) (hαL : α * Lα ≤ 1)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hLδ4 : Lα * δ ^ 4 ≤ 1 / 4)
    (hG_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M)
    (hG_err : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)‖ ≤ M * (θ ^ 2 + α))
    (hG_im : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|))
    {θ : ℝ} (hθ0 : θ ≠ 0) (hθδ : |θ| ≤ δ) :
    |eulerF Lα A G θ - mainInt Lα A C_a θ| ≤
      (1 + M + |C_a|) * (1 + |A| + A ^ 2 + |A| ^ 3) * Real.exp (-(Lα / 2) * θ ^ 2) *
        (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) := by
  unfold eulerF mainInt
  set W : ℝ := 1 + M + |C_a|
  set P : ℝ := 1 + |A| + A ^ 2 + |A| ^ 3
  set Φ : ℝ := A * θ + Lα * (θ - Real.sin θ)
  set E0 : ℝ := Real.exp (-(Lα / 2) * θ ^ 2)
  set Ntrue : ℝ := Real.sin Φ * (G (-θ)).re + Real.cos Φ * (G (-θ)).im
  set Nmain : ℝ := (A - C_a) * θ + (Lα / 6) * θ ^ 3
  have hθ4 : |θ| ≤ 1 / 4 := le_trans hθδ hδ4
  have hθpi : |θ| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hmθ_mem : -θ ∈ Set.Icc (-Real.pi) Real.pi := by
    have h1 := abs_le.mp hθpi; exact ⟨by linarith, by linarith⟩
  have hW1 : 1 ≤ W := by dsimp only [W]; linarith [abs_nonneg C_a]
  have hWM : M ≤ W := by dsimp only [W]; linarith [abs_nonneg C_a]
  have hWCa : |C_a| ≤ W := by dsimp only [W]; linarith
  have hW_pos : 0 < W := by linarith
  have hE0_pos : 0 < E0 := Real.exp_pos _
  set err : ℂ := G (-θ) - (1 + ((C_a * (-θ) : ℝ) : ℂ) * Complex.I)
  have herr_re : |err.re| ≤ W * (θ ^ 2 + α) := by
    have h1 : |err.re| ≤ ‖err‖ := Complex.abs_re_le_norm err
    have h2 : ‖err‖ ≤ M * (θ ^ 2 + α) := by simpa [err] using hG_err (-θ) hmθ_mem
    have h3 : M * (θ ^ 2 + α) ≤ W * (θ ^ 2 + α) :=
      mul_le_mul_of_nonneg_right hWM (by positivity)
    linarith
  have herr_im : |err.im| ≤ W * (|θ| ^ 3 + α * |θ|) := by
    have h1 := hG_im (-θ) hmθ_mem
    simp only [abs_neg] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hWM (by positivity))
  have hGre_eq : (G (-θ)).re = 1 + err.re := by
    dsimp only [err]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
    ring
  have hGim_eq : (G (-θ)).im = -C_a * θ + err.im := by
    dsimp only [err]
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero, zero_add]
    ring
  have hNtrue_le : |Ntrue| ≤ W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3) := by
    have hGre_le : |(G (-θ)).re| ≤ W := by
      linarith [Complex.abs_re_le_norm (G (-θ)), hG_norm (-θ) hmθ_mem]
    have hGim_le : |(G (-θ)).im| ≤ 3 * W * |θ| := by
      rw [hGim_eq]
      have hθ3_le : |θ| ^ 3 ≤ |θ| := by
        have : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
        nlinarith [abs_nonneg θ]
      have hαθ_le : α * |θ| ≤ |θ| := by nlinarith [abs_nonneg θ]
      calc |-C_a * θ + err.im|
          ≤ |C_a| * |θ| + |err.im| := by rw [← abs_neg C_a, ← abs_mul]; exact abs_add_le _ _
        _ ≤ W * |θ| + W * (|θ| ^ 3 + α * |θ|) := by gcongr
        _ ≤ 3 * W * |θ| := by nlinarith
    have hΦ_le : |Φ| ≤ |A| * |θ| + Lα * |θ| ^ 3 := by
      have hsd : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := by rw [abs_sub_comm]; exact abs_sin_sub_self_le θ
      dsimp only [Φ]
      calc |A * θ + Lα * (θ - Real.sin θ)|
          ≤ |A * θ| + |Lα * (θ - Real.sin θ)| := abs_add_le _ _
        _ = |A| * |θ| + Lα * |θ - Real.sin θ| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Lα)]
        _ ≤ |A| * |θ| + Lα * (|θ| ^ 3 / 6) := by gcongr
        _ = |A| * |θ| + (1 / 6) * (Lα * |θ| ^ 3) := by ring
        _ ≤ |A| * |θ| + Lα * |θ| ^ 3 := by
            have : 0 ≤ Lα * |θ| ^ 3 := by positivity
            linarith
    dsimp only [Ntrue]
    calc |Real.sin Φ * (G (-θ)).re + Real.cos Φ * (G (-θ)).im|
        ≤ |Real.sin Φ| * |(G (-θ)).re| + |Real.cos Φ| * |(G (-θ)).im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (|A| * |θ| + Lα * |θ| ^ 3) * W + 1 * (3 * W * |θ|) := by
          apply add_le_add
          · exact mul_le_mul (le_trans Real.abs_sin_le_abs hΦ_le) hGre_le (abs_nonneg _)
              (by positivity)
          · exact mul_le_mul (Real.abs_cos_le_one Φ) hGim_le (abs_nonneg _) (by norm_num)
      _ = W * ((|A| + 3) * |θ| + Lα * |θ| ^ 3) := by ring
  have hp1 := inner_piece1_bound hLα hW_pos hθ0 hθδ hδ4 hLδ4 hNtrue_le
  have hp2 := inner_piece2_bound hLα hW_pos hθ0 hθ4 hNtrue_le
  have hp3_raw := inner_piece3_bound (A := A) hLα hαL hW1 hWCa hθ0 herr_re herr_im
  have hp3 : |E0 * (Ntrue - Nmain) * (2 / θ)| ≤
      E0 * W * (2 * α * (|A| + 1) + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4) * θ ^ 2 +
        3 * Lα * θ ^ 4 + 2 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) := by
    have hN_eq : Ntrue = Real.sin Φ * (1 + err.re) + Real.cos Φ * (-C_a * θ + err.im) := by
      dsimp only [Ntrue]; rw [hGre_eq, hGim_eq]
    rw [abs_mul, abs_mul, abs_of_pos hE0_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_assoc E0, mul_assoc E0]
    rw [hN_eq]
    exact mul_le_mul_of_nonneg_left hp3_raw hE0_pos.le
  have hdecomp :
      Real.exp ((Real.cos θ - 1) * Lα) * Ntrue / Real.sin (θ / 2) -
        E0 * (2 * (A - C_a) + (Lα / 3) * θ ^ 2) =
      (Real.exp ((Real.cos θ - 1) * Lα) - E0) * Ntrue * (1 / Real.sin (θ / 2)) +
      E0 * Ntrue * (1 / Real.sin (θ / 2) - 2 / θ) +
      E0 * (Ntrue - Nmain) * (2 / θ) := by
    have hM_rew : E0 * (2 * (A - C_a) + (Lα / 3) * θ ^ 2) = E0 * Nmain * (2 / θ) := by
      dsimp only [Nmain]; field_simp [hθ0]; ring
    rw [hM_rew]; ring
  have htri : |Real.exp ((Real.cos θ - 1) * Lα) * Ntrue / Real.sin (θ / 2) -
        E0 * (2 * (A - C_a) + (Lα / 3) * θ ^ 2)| ≤
      |(Real.exp ((Real.cos θ - 1) * Lα) - E0) * Ntrue * (1 / Real.sin (θ / 2))| +
      |E0 * Ntrue * (1 / Real.sin (θ / 2) - 2 / θ)| +
      |E0 * (Ntrue - Nmain) * (2 / θ)| := by
    rw [hdecomp]
    have h1 := abs_add_le
      ((Real.exp ((Real.cos θ - 1) * Lα) - E0) * Ntrue * (1 / Real.sin (θ / 2)) +
        E0 * Ntrue * (1 / Real.sin (θ / 2) - 2 / θ))
      (E0 * (Ntrue - Nmain) * (2 / θ))
    have h2 := abs_add_le
      ((Real.exp ((Real.cos θ - 1) * Lα) - E0) * Ntrue * (1 / Real.sin (θ / 2)))
      (E0 * Ntrue * (1 / Real.sin (θ / 2) - 2 / θ))
    linarith
  have hsum_pieces :
      (4 * (|A| + 3) * Lα * θ ^ 4 + 4 * Lα ^ 2 * θ ^ 6) +
      ((|A| + 3) * θ ^ 2 + Lα * θ ^ 4) +
      (2 * α * (|A| + 1) + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4) * θ ^ 2 +
        3 * Lα * θ ^ 4 + 2 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) ≤
      P * (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) := by
    have hP1 : 1 ≤ P := by dsimp only [P]; linarith [abs_nonneg A, sq_nonneg A, pow_nonneg (abs_nonneg A) 3]
    have hc0 : 2 * α * (|A| + 1) ≤ P * (2 * α) := by
      have h1 : |A| + 1 ≤ P := by dsimp only [P]; linarith [sq_nonneg A, pow_nonneg (abs_nonneg A) 3]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * α by positivity)
      linarith
    have hc2 : (|A| + 3 + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4)) * θ ^ 2 ≤ P * (10 * θ ^ 2) := by
      have h1 : |A| + 3 + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4) ≤ 10 * P := by
        dsimp only [P]; linarith [abs_nonneg A, sq_nonneg A, pow_nonneg (abs_nonneg A) 3]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg θ)).trans_eq (by ring)
    have hc4 : (4 * (|A| + 3) + 1 + 3) * (Lα * θ ^ 4) ≤ P * (16 * Lα * θ ^ 4) := by
      have h1 : 4 * (|A| + 3) + 1 + 3 ≤ 16 * P := by
        dsimp only [P]; linarith [abs_nonneg A, sq_nonneg A, pow_nonneg (abs_nonneg A) 3]
      exact (mul_le_mul_of_nonneg_right h1 (show 0 ≤ Lα * θ ^ 4 by positivity)).trans_eq (by ring)
    have hc6 : 6 * Lα ^ 2 * θ ^ 6 ≤ P * (6 * Lα ^ 2 * θ ^ 6) :=
      le_mul_of_one_le_left (by positivity) hP1
    have hc8 : 4 * Lα ^ 3 * θ ^ 8 ≤ P * (4 * Lα ^ 3 * θ ^ 8) :=
      le_mul_of_one_le_left (by positivity) hP1
    linarith
  calc |Real.exp ((Real.cos θ - 1) * Lα) * Ntrue / Real.sin (θ / 2) -
        E0 * (2 * (A - C_a) + (Lα / 3) * θ ^ 2)|
      ≤ E0 * W * ((4 * (|A| + 3) * Lα * θ ^ 4 + 4 * Lα ^ 2 * θ ^ 6) +
          ((|A| + 3) * θ ^ 2 + Lα * θ ^ 4) +
          (2 * α * (|A| + 1) + (4 * |A| ^ 3 + 2 * A ^ 2 + 2 * |A| + 4) * θ ^ 2 +
            3 * Lα * θ ^ 4 + 2 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)) := by linarith
    _ ≤ E0 * W * (P * (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 +
          6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)) :=
        mul_le_mul_of_nonneg_left hsum_pieces (by positivity)
    _ = W * P * E0 * (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 +
          6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) := by ring

lemma integral_inner_err_le {Lα α : ℝ} (hLα : 64 ≤ Lα) (hα : 0 < α) (hαL : α * Lα ≤ 1) :
    ∫ θ : ℝ, Real.exp (-(Lα / 2) * θ ^ 2) *
        (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8) ≤
      1710 / (Lα * Real.sqrt Lα) := by
  have hLα_pos : 0 < Lα := by linarith
  have hb : 0 < Lα / 2 := by linarith
  let f0 : ℝ → ℝ := fun θ => (2 * α) * Real.exp (-(Lα / 2) * θ ^ 2)
  let f2 : ℝ → ℝ := fun θ => (10 : ℝ) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2))
  let f4 : ℝ → ℝ := fun θ => (16 * Lα) * (θ ^ 4 * Real.exp (-(Lα / 2) * θ ^ 2))
  let f6 : ℝ → ℝ := fun θ => (6 * Lα ^ 2) * (θ ^ 6 * Real.exp (-(Lα / 2) * θ ^ 2))
  let f8 : ℝ → ℝ := fun θ => (4 * Lα ^ 3) * (θ ^ 8 * Real.exp (-(Lα / 2) * θ ^ 2))
  have h0 : Integrable f0 := (integrable_exp_neg_mul_sq hb).const_mul _
  have h2 : Integrable f2 := (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _
  have h4 : Integrable f4 := (integrable_pow_mul_exp_neg_mul_sq hb 4).const_mul _
  have h6 : Integrable f6 := (integrable_pow_mul_exp_neg_mul_sq hb 6).const_mul _
  have h8 : Integrable f8 := (integrable_pow_mul_exp_neg_mul_sq hb 8).const_mul _
  have h02 : Integrable (fun θ => f0 θ + f2 θ) := h0.add h2
  have h024 : Integrable (fun θ => (f0 θ + f2 θ) + f4 θ) := h02.add h4
  have h0246 : Integrable (fun θ => ((f0 θ + f2 θ) + f4 θ) + f6 θ) := h024.add h6
  have hrew : (fun θ : ℝ => Real.exp (-(Lα / 2) * θ ^ 2) *
        (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)) =
      fun θ => (((f0 θ + f2 θ) + f4 θ) + f6 θ) + f8 θ := by
    ext θ; dsimp only [f0, f2, f4, f6, f8]; ring
  rw [hrew,
      MeasureTheory.integral_add h0246 h8,
      MeasureTheory.integral_add h024 h6,
      MeasureTheory.integral_add h02 h4,
      MeasureTheory.integral_add h0 h2]
  dsimp only [f0, f2, f4, f6, f8]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_gaussian (Lα / 2), integral_sq_gaussian hb, integral_pow4_gaussian hb,
      integral_pow6_gaussian hb, integral_pow8_gaussian hb]
  have hsqrt_le : Real.sqrt (Real.pi / (Lα / 2)) ≤ 3 / Real.sqrt Lα := by
    have h1 : Real.pi / (Lα / 2) ≤ 9 / Lα := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rw [div_le_div_iff₀ hb hLα_pos]
      nlinarith
    calc Real.sqrt (Real.pi / (Lα / 2))
        ≤ Real.sqrt (9 / Lα) := Real.sqrt_le_sqrt h1
      _ = 3 / Real.sqrt Lα := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by norm_num]
  have hsimp :
      2 * α * Real.sqrt (Real.pi / (Lα / 2)) +
        10 * (1 / (2 * (Lα / 2)) * Real.sqrt (Real.pi / (Lα / 2))) +
        16 * Lα * (3 / (4 * (Lα / 2) ^ 2) * Real.sqrt (Real.pi / (Lα / 2))) +
        6 * Lα ^ 2 * (15 / (8 * (Lα / 2) ^ 3) * Real.sqrt (Real.pi / (Lα / 2))) +
        4 * Lα ^ 3 * (105 / (16 * (Lα / 2) ^ 4) * Real.sqrt (Real.pi / (Lα / 2))) =
      (2 * α * Lα + 568) / Lα * Real.sqrt (Real.pi / (Lα / 2)) := by
    field_simp [hLα_pos.ne']
    ring
  rw [hsimp]
  have hnum : (2 * α * Lα + 568) / Lα ≤ 570 / Lα :=
    div_le_div_of_nonneg_right (by linarith) hLα_pos.le
  calc (2 * α * Lα + 568) / Lα * Real.sqrt (Real.pi / (Lα / 2))
      ≤ (570 / Lα) * (3 / Real.sqrt Lα) :=
        mul_le_mul hnum hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = 1710 / (Lα * Real.sqrt Lα) := by ring

lemma main_integrand_exact_def {Lα : ℝ} (hLα : 0 < Lα) (A C_a : ℝ) :
    -(1 / (2 * Real.pi)) * ∫ θ : ℝ, mainInt Lα A C_a θ =
      -Real.sqrt (2 / (Real.pi * Lα)) * (A + 1 / 6 - C_a) :=
  main_integrand_exact hLα A C_a

lemma main_integrand_tail_bound {Lα s δ A C_a : ℝ}
    (hLα : 64 ≤ Lα) (hs : 4 ≤ s) (hs3 : s ^ 3 = Lα) (hδ : δ = 1 / s) :
    |(∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ)| ≤
      73728 * (1 + |C_a|) * (1 + |A|) / (Lα * Real.sqrt Lα) := by
  have hLα_pos : 0 < Lα := by linarith
  have hs_pos : 0 < s := by linarith
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hb2 : 0 < Lα / 2 := by linarith
  have hb4 : 0 < Lα / 4 := by linarith
  have hM_int : Integrable (mainInt Lα A C_a) := by
    have h1 : Integrable (fun θ : ℝ => (2 * (A - C_a)) * Real.exp (-(Lα / 2) * θ ^ 2)) :=
      (integrable_exp_neg_mul_sq hb2).const_mul _
    have h2 : Integrable (fun θ : ℝ => (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb2 2).const_mul _
    have hrew : mainInt Lα A C_a = fun θ => (2 * (A - C_a)) * Real.exp (-(Lα / 2) * θ ^ 2) +
        (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2)) := by
      ext θ; unfold mainInt; ring
    rw [hrew]; exact h1.add h2
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioc (-δ) δ) measurableSet_Ioc hM_int
  have hsub : (∫ θ in Set.Ioc (-δ) δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ) =
      -(∫ θ in (Set.Ioc (-δ) δ)ᶜ, mainInt Lα A C_a θ) := by linarith
  rw [hsub, abs_neg]
  let G_dom : ℝ → ℝ := fun θ =>
    Real.exp (-s / 4) * (Real.exp (-(Lα / 4) * θ ^ 2) * (2 * (|A| + |C_a|) + (Lα / 3) * θ ^ 2))
  have hG_dom_int : Integrable G_dom := by
    have h1 : Integrable (fun θ : ℝ => (2 * (|A| + |C_a|)) * Real.exp (-(Lα / 4) * θ ^ 2)) :=
      (integrable_exp_neg_mul_sq hb4).const_mul _
    have h2 : Integrable (fun θ : ℝ => (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 4) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb4 2).const_mul _
    have hrew : G_dom = fun θ => Real.exp (-s / 4) *
        ((2 * (|A| + |C_a|)) * Real.exp (-(Lα / 4) * θ ^ 2) +
          (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 4) * θ ^ 2))) := by
      ext θ; dsimp only [G_dom]; ring
    rw [hrew]; exact (h1.add h2).const_mul _
  have hbound_pt : ∀ θ ∈ (Set.Ioc (-δ) δ)ᶜ, ‖mainInt Lα A C_a θ‖ ≤ G_dom θ := by
    intro θ hθ
    rw [Real.norm_eq_abs]
    unfold mainInt
    dsimp only [G_dom]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hδ_le : δ ≤ |θ| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hθ
      rcases hθ with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hLδ2 : Lα * δ ^ 2 = s := by
      rw [hδ, ← hs3]; field_simp [hs_pos.ne']
    have hexp_split : Real.exp (-(Lα / 2) * θ ^ 2) =
        Real.exp (-(Lα / 4) * θ ^ 2) * Real.exp (-(Lα / 4) * θ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(Lα / 4) * θ ^ 2) ≤ Real.exp (-s / 4) := by
      apply Real.exp_le_exp.mpr
      have hsq : δ ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ hδ_pos.le hδ_le 2
      nlinarith
    have hlin_le : |2 * (A - C_a) + (Lα / 3) * θ ^ 2| ≤ 2 * (|A| + |C_a|) + (Lα / 3) * θ ^ 2 := by
      calc |2 * (A - C_a) + (Lα / 3) * θ ^ 2|
          ≤ |2 * (A - C_a)| + |(Lα / 3) * θ ^ 2| := abs_add_le _ _
        _ = 2 * |A - C_a| + (Lα / 3) * θ ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg (show 0 ≤ Lα / 3 * θ ^ 2 by positivity)]
        _ ≤ 2 * (|A| + |C_a|) + (Lα / 3) * θ ^ 2 := by
            linarith [abs_sub A C_a]
    rw [hexp_split]
    calc Real.exp (-(Lα / 4) * θ ^ 2) * Real.exp (-(Lα / 4) * θ ^ 2) *
          |2 * (A - C_a) + (Lα / 3) * θ ^ 2|
        ≤ Real.exp (-s / 4) * Real.exp (-(Lα / 4) * θ ^ 2) *
          (2 * (|A| + |C_a|) + (Lα / 3) * θ ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
          · exact hlin_le
          · exact abs_nonneg _
          · positivity
      _ = Real.exp (-s / 4) * (Real.exp (-(Lα / 4) * θ ^ 2) *
          (2 * (|A| + |C_a|) + (Lα / 3) * θ ^ 2)) := by ring
  have h1 : |∫ θ in (Set.Ioc (-δ) δ)ᶜ, mainInt Lα A C_a θ| ≤
      ∫ θ in (Set.Ioc (-δ) δ)ᶜ, G_dom θ := by
    calc |∫ θ in (Set.Ioc (-δ) δ)ᶜ, mainInt Lα A C_a θ|
        = ‖∫ θ in (Set.Ioc (-δ) δ)ᶜ, mainInt Lα A C_a θ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ in (Set.Ioc (-δ) δ)ᶜ, ‖mainInt Lα A C_a θ‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ θ in (Set.Ioc (-δ) δ)ᶜ, G_dom θ :=
          MeasureTheory.setIntegral_mono_on hM_int.norm.integrableOn hG_dom_int.integrableOn
            measurableSet_Ioc.compl hbound_pt
  have h2 : ∫ θ in (Set.Ioc (-δ) δ)ᶜ, G_dom θ ≤ ∫ θ : ℝ, G_dom θ := by
    apply MeasureTheory.setIntegral_le_integral hG_dom_int
    filter_upwards with θ
    dsimp only [G_dom]; positivity
  have hG_eval : ∫ θ : ℝ, G_dom θ =
      Real.exp (-s / 4) * ((2 * (|A| + |C_a|) + 2 / 3) * Real.sqrt (Real.pi / (Lα / 4))) := by
    have h1i : Integrable (fun θ : ℝ => (2 * (|A| + |C_a|)) * Real.exp (-(Lα / 4) * θ ^ 2)) :=
      (integrable_exp_neg_mul_sq hb4).const_mul _
    have h2i : Integrable (fun θ : ℝ => (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 4) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb4 2).const_mul _
    have hrew : G_dom = fun θ => Real.exp (-s / 4) *
        ((2 * (|A| + |C_a|)) * Real.exp (-(Lα / 4) * θ ^ 2) +
          (Lα / 3) * (θ ^ 2 * Real.exp (-(Lα / 4) * θ ^ 2))) := by
      ext θ; dsimp only [G_dom]; ring
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1i h2i,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_gaussian (Lα / 4), integral_sq_gaussian hb4]
    field_simp [hLα_pos.ne']
    ring
  have hexp_s : Real.exp (-s / 4) ≤ 6144 / Lα := by
    have h := exp_neg_le_div_pow (show 0 < s / 4 by linarith) 4
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at h
    have hrew : -(s / 4) = -s / 4 := by ring
    rw [hrew] at h
    have hs4 : Lα ≤ s ^ 4 := by
      rw [← hs3]; nlinarith [pow_nonneg hs_pos.le 3]
    have h2 : 24 / (s / 4) ^ 4 = 6144 / s ^ 4 := by ring
    rw [h2] at h
    have h3 : 6144 / s ^ 4 ≤ 6144 / Lα := by gcongr
    linarith
  have hsqrt4 : Real.sqrt (Real.pi / (Lα / 4)) ≤ 4 / Real.sqrt Lα := by
    have hle : Real.pi / (Lα / 4) ≤ 16 / Lα := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rw [div_le_div_iff₀ hb4 hLα_pos]
      nlinarith
    calc Real.sqrt (Real.pi / (Lα / 4))
        ≤ Real.sqrt (16 / Lα) := Real.sqrt_le_sqrt hle
      _ = 4 / Real.sqrt Lα := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by norm_num]
  have hcoef : 2 * (|A| + |C_a|) + 2 / 3 ≤ 3 * (1 + |C_a|) * (1 + |A|) := by
    nlinarith [abs_nonneg A, abs_nonneg C_a]
  calc |∫ θ in (Set.Ioc (-δ) δ)ᶜ, mainInt Lα A C_a θ|
      ≤ ∫ θ : ℝ, G_dom θ := le_trans h1 h2
    _ = Real.exp (-s / 4) * ((2 * (|A| + |C_a|) + 2 / 3) * Real.sqrt (Real.pi / (Lα / 4))) := hG_eval
    _ ≤ (6144 / Lα) * ((3 * (1 + |C_a|) * (1 + |A|)) * (4 / Real.sqrt Lα)) := by
        apply mul_le_mul hexp_s _ (by positivity) (by positivity)
        exact mul_le_mul hcoef hsqrt4 (Real.sqrt_nonneg _) (by positivity)
    _ = 73728 * (1 + |C_a|) * (1 + |A|) / (Lα * Real.sqrt Lα) := by ring

lemma euler_integrand_integrableOn {M C_a α Lα A : ℝ} {G : ℝ → ℂ}
    (hM : 0 < M) (hα : 0 < α) (hα10 : α ≤ 1 / 10) (hLα : 0 < Lα)
    (hG_cont : ContinuousOn G (Set.Icc (-Real.pi) Real.pi))
    (hG_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M)
    (hG_im : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|)) :
    IntegrableOn (eulerF Lα A G) (Set.Icc (-Real.pi) Real.pi) := by
  let Φ : ℝ → ℝ := fun θ => A * θ + Lα * (θ - Real.sin θ)
  have hGneg_cont : ContinuousOn (fun θ => G (-θ)) (Set.Icc (-Real.pi) Real.pi) :=
    hG_cont.comp continuous_neg.continuousOn (fun θ hθ => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  have hGneg_meas : AEStronglyMeasurable (fun θ => G (-θ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    hGneg_cont.aestronglyMeasurable measurableSet_Icc
  have hnum_meas : AEStronglyMeasurable
      (fun θ => Real.exp ((Real.cos θ - 1) * Lα) *
        (Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have h1 : AEStronglyMeasurable (fun θ => Real.exp ((Real.cos θ - 1) * Lα))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h2 : AEStronglyMeasurable (fun θ => Real.sin (Φ θ))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Continuous.aestronglyMeasurable (by dsimp only [Φ]; fun_prop)
    have h3 : AEStronglyMeasurable (fun θ => Real.cos (Φ θ))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Continuous.aestronglyMeasurable (by dsimp only [Φ]; fun_prop)
    have hre : AEStronglyMeasurable (fun θ => (G (-θ)).re)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Complex.continuous_re.comp_aestronglyMeasurable hGneg_meas
    have him : AEStronglyMeasurable (fun θ => (G (-θ)).im)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      Complex.continuous_im.comp_aestronglyMeasurable hGneg_meas
    exact h1.mul ((h2.mul hre).add (h3.mul him))
  have hsin_inv : AEStronglyMeasurable (fun θ : ℝ => (Real.sin (θ / 2))⁻¹)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ((Real.continuous_sin.measurable.comp (measurable_id.div_const 2)).inv).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (eulerF Lα A G)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have hrew : eulerF Lα A G = fun θ =>
        (Real.exp ((Real.cos θ - 1) * Lα) *
          (Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im)) *
          (Real.sin (θ / 2))⁻¹ := by
      ext θ; unfold eulerF; dsimp only [Φ]; rw [div_eq_mul_inv]
    rw [hrew]
    exact hnum_meas.mul hsin_inv
  let CF : ℝ := Real.pi * ((|A| + 2 * Lα) * M + |C_a| + M * (Real.pi ^ 2 + 1))
  refine Integrable.of_bound hF_meas CF ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs]
  unfold eulerF
  by_cases h0 : θ = 0
  · subst h0; simp only [zero_div, Real.sin_zero, div_zero, abs_zero]
    dsimp only [CF]; positivity
  · have habs : |θ| ≤ Real.pi := abs_le.mpr hθ
    have hmθ : -θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hsin_ge := abs_sin_half_ge habs
    have hsin_pos : 0 < |Real.sin (θ / 2)| :=
      abs_pos.mpr (sin_half_ne_zero_of_abs_le_pi habs h0)
    have hexp1 : Real.exp ((Real.cos θ - 1) * Lα) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.cos_le_one θ]
    have hΦb : |Φ θ| ≤ (|A| + 2 * Lα) * |θ| := by
      dsimp only [Φ]
      have hts : |θ - Real.sin θ| ≤ 2 * |θ| := by
        calc |θ - Real.sin θ| ≤ |θ| + |Real.sin θ| := abs_sub _ _
          _ ≤ |θ| + |θ| := by linarith [Real.abs_sin_le_abs (x := θ)]
          _ = 2 * |θ| := by ring
      calc |A * θ + Lα * (θ - Real.sin θ)|
          ≤ |A * θ| + |Lα * (θ - Real.sin θ)| := abs_add_le _ _
        _ = |A| * |θ| + Lα * |θ - Real.sin θ| := by
            rw [abs_mul, abs_mul, abs_of_pos hLα]
        _ ≤ (|A| + 2 * Lα) * |θ| := by nlinarith
    have hGre : |(G (-θ)).re| ≤ M := le_trans (Complex.abs_re_le_norm _) (hG_norm (-θ) hmθ)
    have hGim : |(G (-θ)).im| ≤ (|C_a| + M * (Real.pi ^ 2 + 1)) * |θ| := by
      have him := hG_im (-θ) hmθ
      simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, zero_add, abs_neg] at him
      have htri : |(G (-θ)).im| ≤ |C_a * (-θ)| + M * (|θ| ^ 3 + α * |θ|) := by
        have := abs_sub_abs_le_abs_sub (G (-θ)).im (C_a * (-θ))
        linarith
      rw [abs_mul, abs_neg] at htri
      have h3 : |θ| ^ 3 ≤ Real.pi ^ 2 * |θ| := by
        have : |θ| ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) habs 2
        nlinarith [abs_nonneg θ]
      have hα1 : α * |θ| ≤ |θ| := by nlinarith [abs_nonneg θ]
      nlinarith [abs_nonneg θ]
    have hnum : |Real.exp ((Real.cos θ - 1) * Lα) *
        (Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im)| ≤
        ((|A| + 2 * Lα) * M + |C_a| + M * (Real.pi ^ 2 + 1)) * |θ| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hinner : |Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im| ≤
          ((|A| + 2 * Lα) * M + |C_a| + M * (Real.pi ^ 2 + 1)) * |θ| := by
        calc |Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im|
            ≤ |Real.sin (Φ θ)| * |(G (-θ)).re| + |Real.cos (Φ θ)| * |(G (-θ)).im| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ ((|A| + 2 * Lα) * |θ|) * M + 1 * ((|C_a| + M * (Real.pi ^ 2 + 1)) * |θ|) := by
              apply add_le_add
              · exact mul_le_mul (le_trans Real.abs_sin_le_abs hΦb) hGre (abs_nonneg _)
                  (by positivity)
              · exact mul_le_mul (Real.abs_cos_le_one _) hGim (abs_nonneg _) (by norm_num)
          _ = ((|A| + 2 * Lα) * M + |C_a| + M * (Real.pi ^ 2 + 1)) * |θ| := by ring
      nlinarith [abs_nonneg (Real.sin (Φ θ) * (G (-θ)).re + Real.cos (Φ θ) * (G (-θ)).im)]
    rw [abs_div, div_le_iff₀ hsin_pos]
    have hpi := Real.pi_pos
    have h1 : ((|A| + 2 * Lα) * M + |C_a| + M * (Real.pi ^ 2 + 1)) * |θ| =
        CF * (|θ| / Real.pi) := by
      dsimp only [CF]; field_simp [hpi.ne']
    have hCF_nn : 0 ≤ CF := by dsimp only [CF]; positivity
    nlinarith

lemma outer_integral_bound {M Lα s δ A : ℝ} {G : ℝ → ℂ}
    (hM : 0 < M) (hLα : 64 ≤ Lα) (hs4 : 4 ≤ s) (hs3 : s ^ 3 = Lα) (hδ : δ = 1 / s)
    (hG_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M) :
    |∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| + |∫ θ in δ..Real.pi, eulerF Lα A G θ| ≤
      20000000000 * M / (Lα * Real.sqrt Lα) := by
  have hLα_pos : 0 < Lα := by linarith
  have hs_pos : 0 < s := by linarith
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδ, div_le_div_iff₀ hs_pos (by norm_num)]; linarith
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_gt_three]
  have hLα32_pos : 0 < Lα * Real.sqrt Lα := by positivity
  have hLα32_le_s5 : Lα * Real.sqrt Lα ≤ s ^ 5 := by
    have hsq : (Lα * Real.sqrt Lα) ^ 2 ≤ (s ^ 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLα_pos.le, ← hs3]
      have hs1 : 1 ≤ s := by linarith
      have : s ^ 9 ≤ s ^ 10 := by rw [pow_succ]; nlinarith [pow_nonneg hs_pos.le 9]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have houter_pt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      |eulerF Lα A G θ| ≤ 8 * M * s * Real.exp (-s / 8) := by
    intro θ hθδ hθpi
    have hmθ : -θ ∈ Set.Icc (-Real.pi) Real.pi := by
      have h := abs_le.mp hθpi; exact ⟨by linarith, by linarith⟩
    have hcos : (Real.cos θ - 1) * Lα ≤ -s / 8 := by
      have h1 := one_sub_cos_ge hθpi
      have hsq : δ ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ hδ_pos.le hθδ 2
      have hLδ2 : Lα * δ ^ 2 = s := by
        rw [hδ, ← hs3]; field_simp [hs_pos.ne']
      nlinarith
    have hexp : Real.exp ((Real.cos θ - 1) * Lα) ≤ Real.exp (-s / 8) := Real.exp_le_exp.mpr hcos
    have hnum : |Real.sin (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).re +
        Real.cos (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).im| ≤ 2 * M := by
      have hre : |(G (-θ)).re| ≤ M := le_trans (Complex.abs_re_le_norm _) (hG_norm (-θ) hmθ)
      have him : |(G (-θ)).im| ≤ M := le_trans (Complex.abs_im_le_norm _) (hG_norm (-θ) hmθ)
      calc |Real.sin (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).re +
            Real.cos (A * θ + Lα * (θ - Real.sin θ)) * (G (-θ)).im|
          ≤ |Real.sin _| * |(G (-θ)).re| + |Real.cos _| * |(G (-θ)).im| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * M + 1 * M := by
            apply add_le_add
            · exact mul_le_mul (Real.abs_sin_le_one _) hre (abs_nonneg _) (by norm_num)
            · exact mul_le_mul (Real.abs_cos_le_one _) him (abs_nonneg _) (by norm_num)
        _ = 2 * M := by ring
    have hsin_ge : 1 / (Real.pi * s) ≤ |Real.sin (θ / 2)| := by
      have h1 := abs_sin_half_ge hθpi
      have h2 : 1 / (Real.pi * s) = δ / Real.pi := by rw [hδ]; ring
      rw [h2]; exact le_trans (div_le_div_of_nonneg_right hθδ Real.pi_pos.le) h1
    have hsin_pos : 0 < |Real.sin (θ / 2)| := by linarith [show 0 < 1 / (Real.pi * s) by positivity]
    unfold eulerF
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), div_le_iff₀ hsin_pos]
    have hprod := mul_le_mul hexp hnum (abs_nonneg _) (Real.exp_pos _).le
    have h8 : Real.exp (-s / 8) * (2 * M) ≤ 8 * M * s * Real.exp (-s / 8) * (1 / (Real.pi * s)) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : 8 * M * s * Real.exp (-s / 8) * (1 / (Real.pi * s)) =
          (8 / Real.pi) * (M * Real.exp (-s / 8)) := by field_simp [hs_pos.ne', Real.pi_pos.ne']
      rw [h1]
      have h2 : 2 ≤ 8 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
      have hMe : 0 ≤ M * Real.exp (-s / 8) := by positivity
      have h3 : Real.exp (-s / 8) * (2 * M) = 2 * (M * Real.exp (-s / 8)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 hMe
    nlinarith [show 0 ≤ 8 * M * s * Real.exp (-s / 8) by positivity]
  have hleft : |∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| ≤ (8 * M * s * Real.exp (-s / 8)) * 4 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ)
      (f := eulerF Lα A G) (C := 8 * M * s * Real.exp (-s / 8)) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [Real.norm_eq_abs]
        have h1' : δ ≤ |θ| := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
        have h2' : |θ| ≤ Real.pi := by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]
        exact houter_pt θ h1' h2')
    rw [Real.norm_eq_abs] at h1
    have hlen : |-δ - -Real.pi| ≤ 4 := by
      rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    nlinarith [show 0 ≤ 8 * M * s * Real.exp (-s / 8) by positivity]
  have hright : |∫ θ in δ..Real.pi, eulerF Lα A G θ| ≤ (8 * M * s * Real.exp (-s / 8)) * 4 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
      (f := eulerF Lα A G) (C := 8 * M * s * Real.exp (-s / 8)) (fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [Real.norm_eq_abs]
        have h1' : δ ≤ |θ| := by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1]
        have h2' : |θ| ≤ Real.pi := by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2]
        exact houter_pt θ h1' h2')
    rw [Real.norm_eq_abs] at h1
    have hlen : |Real.pi - δ| ≤ 4 := by
      rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    nlinarith [show 0 ≤ 8 * M * s * Real.exp (-s / 8) by positivity]
  have hexp_s6 : s * Real.exp (-s / 8) ≤ 720 * 8 ^ 6 / (Lα * Real.sqrt Lα) := by
    have h1 := exp_neg_le_div_pow (show 0 < s / 8 by linarith) 6
    have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
    rw [hfac] at h1
    have hrew : -(s / 8) = -s / 8 := by ring
    rw [hrew] at h1
    have h2 : s * (720 / (s / 8) ^ 6) = 720 * 8 ^ 6 / s ^ 5 := by
      field_simp [hs_pos.ne']
    have h3 : 720 * 8 ^ 6 / s ^ 5 ≤ 720 * 8 ^ 6 / (Lα * Real.sqrt Lα) := by gcongr
    calc s * Real.exp (-s / 8) ≤ s * (720 / (s / 8) ^ 6) :=
          mul_le_mul_of_nonneg_left h1 hs_pos.le
      _ = 720 * 8 ^ 6 / s ^ 5 := h2
      _ ≤ 720 * 8 ^ 6 / (Lα * Real.sqrt Lα) := h3
  calc |∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| + |∫ θ in δ..Real.pi, eulerF Lα A G θ|
      ≤ 64 * M * (s * Real.exp (-s / 8)) := by linarith
    _ ≤ 64 * M * (720 * 8 ^ 6 / (Lα * Real.sqrt Lα)) :=
        mul_le_mul_of_nonneg_left hexp_s6 (by positivity)
    _ ≤ 20000000000 * M / (Lα * Real.sqrt Lα) := by
        have : (64 : ℝ) * (720 * 8 ^ 6) ≤ 20000000000 := by norm_num
        have h1 : 64 * M * (720 * 8 ^ 6 / (Lα * Real.sqrt Lα)) =
            (64 * (720 * 8 ^ 6)) * M / (Lα * Real.sqrt Lα) := by ring
        rw [h1]
        apply div_le_div_of_nonneg_right _ hLα32_pos.le
        nlinarith

lemma inner_integral_diff_bound {M C_a α Lα A δ : ℝ} {G : ℝ → ℂ}
    (hM : 0 < M) (hα : 0 < α) (hα10 : α ≤ 1 / 10)
    (hLα : 64 ≤ Lα) (hαL : α * Lα ≤ 1)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hLδ4 : Lα * δ ^ 4 ≤ 1 / 4)
    (hG_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M)
    (hG_err : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)‖ ≤ M * (θ ^ 2 + α))
    (hG_im : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|))
    (hF_ii : IntervalIntegrable (eulerF Lα A G) volume (-δ) δ) :
    |(∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)| ≤
      1710 * (1 + M + |C_a|) * (1 + |A| + A ^ 2 + |A| ^ 3) / (Lα * Real.sqrt Lα) := by
  let W : ℝ := 1 + M + |C_a|
  let P : ℝ := 1 + |A| + A ^ 2 + |A| ^ 3
  have hM_ii : IntervalIntegrable (mainInt Lα A C_a) volume (-δ) δ :=
    Continuous.intervalIntegrable (by unfold mainInt; fun_prop) _ _
  rw [← intervalIntegral.integral_sub hF_ii hM_ii, intervalIntegral.integral_of_le (by linarith)]
  let Err : ℝ → ℝ := fun θ =>
    W * P * Real.exp (-(Lα / 2) * θ ^ 2) *
      (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)
  have hErr_int : Integrable Err := by
    have hb : 0 < Lα / 2 := by linarith
    have h0 : Integrable (fun θ : ℝ => (2 * α) * Real.exp (-(Lα / 2) * θ ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul _
    have h2 : Integrable (fun θ : ℝ => (10 : ℝ) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul _
    have h4 : Integrable (fun θ : ℝ => (16 * Lα) * (θ ^ 4 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb 4).const_mul _
    have h6 : Integrable (fun θ : ℝ => (6 * Lα ^ 2) * (θ ^ 6 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb 6).const_mul _
    have h8 : Integrable (fun θ : ℝ => (4 * Lα ^ 3) * (θ ^ 8 * Real.exp (-(Lα / 2) * θ ^ 2))) :=
      (integrable_pow_mul_exp_neg_mul_sq hb 8).const_mul _
    have hrew : Err = fun θ => (W * P) *
        ((((2 * α) * Real.exp (-(Lα / 2) * θ ^ 2) +
          (10 : ℝ) * (θ ^ 2 * Real.exp (-(Lα / 2) * θ ^ 2))) +
          (16 * Lα) * (θ ^ 4 * Real.exp (-(Lα / 2) * θ ^ 2))) +
          (6 * Lα ^ 2) * (θ ^ 6 * Real.exp (-(Lα / 2) * θ ^ 2)) +
          (4 * Lα ^ 3) * (θ ^ 8 * Real.exp (-(Lα / 2) * θ ^ 2))) := by
      ext θ; dsimp only [Err]; ring
    rw [hrew]; exact ((((h0.add h2).add h4).add h6).add h8).const_mul (W * P)
  have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-δ) δ)),
      ‖eulerF Lα A G θ - mainInt Lα A C_a θ‖ ≤ Err θ := by
    have hne0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := by rw [ae_iff]; simp
    have hne0_r : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-δ) δ)), θ ≠ 0 := ae_restrict_of_ae hne0
    filter_upwards [hne0_r, ae_restrict_mem measurableSet_Ioc] with θ hθ0 hθmem
    rw [Real.norm_eq_abs]
    have hθδ : |θ| ≤ δ := abs_le.mpr ⟨hθmem.1.le, hθmem.2⟩
    exact inner_pointwise_diff_bound hM hα hα10 hLα hαL hδ0 hδ4 hLδ4
      hG_norm hG_err hG_im hθ0 hθδ
  have hsub_int : IntegrableOn (fun θ => eulerF Lα A G θ - mainInt Lα A C_a θ) (Set.Ioc (-δ) δ) :=
    (hF_ii.sub hM_ii).1
  have h1 : |∫ θ in Set.Ioc (-δ) δ, (eulerF Lα A G θ - mainInt Lα A C_a θ)| ≤
      ∫ θ in Set.Ioc (-δ) δ, Err θ := by
    calc |∫ θ in Set.Ioc (-δ) δ, (eulerF Lα A G θ - mainInt Lα A C_a θ)|
        = ‖∫ θ in Set.Ioc (-δ) δ, (eulerF Lα A G θ - mainInt Lα A C_a θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ in Set.Ioc (-δ) δ, ‖eulerF Lα A G θ - mainInt Lα A C_a θ‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ θ in Set.Ioc (-δ) δ, Err θ :=
          MeasureTheory.integral_mono_ae hsub_int.norm hErr_int.integrableOn hae_le
  have h2 : ∫ θ in Set.Ioc (-δ) δ, Err θ ≤ ∫ θ : ℝ, Err θ := by
    apply MeasureTheory.setIntegral_le_integral hErr_int
    filter_upwards with θ
    dsimp only [Err, W, P]
    have hW_nn : 0 ≤ 1 + M + |C_a| := by linarith [abs_nonneg C_a]
    have hP_nn : 0 ≤ 1 + |A| + A ^ 2 + |A| ^ 3 := by positivity
    positivity
  have h3 : ∫ θ : ℝ, Err θ ≤ 1710 * W * P / (Lα * Real.sqrt Lα) := by
    have hrew : Err = fun θ => (W * P) * (Real.exp (-(Lα / 2) * θ ^ 2) *
        (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)) := by
      ext θ; dsimp only [Err]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hWP_nn : 0 ≤ W * P := by
      dsimp only [W, P]
      have hW_nn : 0 ≤ 1 + M + |C_a| := by linarith [abs_nonneg C_a]
      have hP_nn : 0 ≤ 1 + |A| + A ^ 2 + |A| ^ 3 := by positivity
      positivity
    have h4 := integral_inner_err_le hLα hα hαL
    calc (W * P) * ∫ θ : ℝ, Real.exp (-(Lα / 2) * θ ^ 2) *
            (2 * α + 10 * θ ^ 2 + 16 * Lα * θ ^ 4 + 6 * Lα ^ 2 * θ ^ 6 + 4 * Lα ^ 3 * θ ^ 8)
        ≤ (W * P) * (1710 / (Lα * Real.sqrt Lα)) := mul_le_mul_of_nonneg_left h4 hWP_nn
      _ = 1710 * W * P / (Lα * Real.sqrt Lα) := by ring
  exact le_trans (le_trans h1 h2) h3

lemma main_term_replace_Lα_with_L {L Lα α M C_a : ℝ} {k : ℕ}
    (hL64 : 64 < L) (hL_le_Lα : L ≤ Lα) (hLα_le : Lα ≤ L + α)
    (hα10 : α ≤ 1 / 10) (hα_le_L3 : α ≤ 6 / L ^ 3) (hM : 0 < M) :
    |(-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a)) -
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| ≤
      (6 + 2 * (1 + M + |C_a|) * (1 + |(k : ℝ) - L| ^ 3)) / (L * Real.sqrt L) := by
  set W : ℝ := 1 + M + |C_a|
  set u : ℝ := |(k : ℝ) - L|
  set B : ℝ := 1 + u ^ 3
  have hL_pos : 0 < L := by linarith
  have hLα_pos : 0 < Lα := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrtLα_pos : 0 < Real.sqrt Lα := Real.sqrt_pos.mpr hLα_pos
  have hrew : (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a)) -
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a)) =
      Real.sqrt (2 / (Real.pi * Lα)) * (Lα - L) +
      (Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))) *
        ((k : ℝ) + 2 / 3 - L - C_a) := by ring
  rw [hrew]
  have hsqrt_le1 : Real.sqrt (2 / (Real.pi * Lα)) ≤ 1 := by
    have h1 := sqrt_two_div_pi_mul_le hLα_pos
    have h2 : 1 ≤ Real.sqrt Lα := by rw [Real.le_sqrt (by norm_num) hLα_pos.le]; linarith
    have h3 : 1 / Real.sqrt Lα ≤ 1 := by rw [div_le_one hsqrtLα_pos]; exact h2
    linarith
  have hpart1 : |Real.sqrt (2 / (Real.pi * Lα)) * (Lα - L)| ≤ 6 / (L * Real.sqrt L) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith)]
    have h1 : L * Real.sqrt L ≤ L ^ 3 := by
      have hsL : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hL_pos.le]; nlinarith
      have hL2 : L ≤ L ^ 2 := by nlinarith
      calc L * Real.sqrt L ≤ L * L := mul_le_mul_of_nonneg_left hsL hL_pos.le
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ 3 := by nlinarith
    have h2 : Lα - L ≤ 6 / (L * Real.sqrt L) := by
      calc Lα - L ≤ α := by linarith
        _ ≤ 6 / L ^ 3 := hα_le_L3
        _ ≤ 6 / (L * Real.sqrt L) := by gcongr
    nlinarith
  have hsqrt_diff : |Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))| ≤
      1 / (L * Real.sqrt L) := by
    have hle_s : Real.sqrt L ≤ Real.sqrt Lα := Real.sqrt_le_sqrt hL_le_Lα
    have h1 : Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα)) =
        Real.sqrt (2 / Real.pi) * (1 / Real.sqrt L - 1 / Real.sqrt Lα) := by
      have hA : Real.sqrt (2 / (Real.pi * L)) = Real.sqrt (2 / Real.pi) * (1 / Real.sqrt L) := by
        rw [show 2 / (Real.pi * L) = (2 / Real.pi) * (1 / L) by ring,
            Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, one_div]
      have hB : Real.sqrt (2 / (Real.pi * Lα)) = Real.sqrt (2 / Real.pi) * (1 / Real.sqrt Lα) := by
        rw [show 2 / (Real.pi * Lα) = (2 / Real.pi) * (1 / Lα) by ring,
            Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, one_div]
      rw [hA, hB]; ring
    have hnonneg : 0 ≤ Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα)) := by
      rw [h1]
      apply mul_nonneg (Real.sqrt_nonneg _)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hsqrtL_pos hle_s
    rw [abs_of_nonneg hnonneg, h1]
    have h2pi : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hinv_diff : 1 / Real.sqrt L - 1 / Real.sqrt Lα ≤ 1 / (L * Real.sqrt L) := by
      have hident : 1 / Real.sqrt L - 1 / Real.sqrt Lα =
          (Lα - L) / (Real.sqrt L * Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L)) := by
        have hdiff_sq : (Real.sqrt Lα - Real.sqrt L) * (Real.sqrt Lα + Real.sqrt L) = Lα - L := by
          nlinarith [Real.sq_sqrt hLα_pos.le, Real.sq_sqrt hL_pos.le]
        have hden_ne : Real.sqrt L * Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L) ≠ 0 := by
          positivity
        field_simp [hsqrtL_pos.ne', hsqrtLα_pos.ne', hden_ne]
        linarith
      rw [hident]
      have hden_ge : L * Real.sqrt L ≤ Real.sqrt L * Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L) := by
        have : L ≤ Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L) := by
          nlinarith [Real.sq_sqrt hLα_pos.le, Real.sq_sqrt hL_pos.le]
        nlinarith
      have hnum_le : Lα - L ≤ 1 := by linarith
      calc (Lα - L) / (Real.sqrt L * Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L))
          ≤ 1 / (Real.sqrt L * Real.sqrt Lα * (Real.sqrt Lα + Real.sqrt L)) := by gcongr
        _ ≤ 1 / (L * Real.sqrt L) := by gcongr
    calc Real.sqrt (2 / Real.pi) * (1 / Real.sqrt L - 1 / Real.sqrt Lα)
        ≤ 1 * (1 / (L * Real.sqrt L)) :=
          mul_le_mul h2pi hinv_diff
            (by rw [sub_nonneg]; exact one_div_le_one_div_of_le hsqrtL_pos hle_s) (by norm_num)
      _ = 1 / (L * Real.sqrt L) := one_mul _
  have hlin : |(k : ℝ) + 2 / 3 - L - C_a| ≤ 2 * W * B := by
    have hrew2 : (k : ℝ) + 2 / 3 - L - C_a = ((k : ℝ) - L) + (2 / 3 - C_a) := by ring
    rw [hrew2]
    have h1 := abs_add_le ((k : ℝ) - L) (2 / 3 - C_a)
    have h2 := abs_sub (2 / 3 : ℝ) C_a
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h2
    have hu_le_B := x_le_one_add_cube (abs_nonneg ((k : ℝ) - L))
    have hB1 : 1 ≤ B := by dsimp only [B, u]; linarith [pow_nonneg (abs_nonneg ((k : ℝ) - L)) 3]
    dsimp only [W]
    nlinarith [abs_nonneg C_a]
  have hpart2 : |(Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))) *
      ((k : ℝ) + 2 / 3 - L - C_a)| ≤ 2 * W * B / (L * Real.sqrt L) := by
    rw [abs_mul]
    calc |Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))| *
          |(k : ℝ) + 2 / 3 - L - C_a|
        ≤ (1 / (L * Real.sqrt L)) * (2 * W * B) :=
          mul_le_mul hsqrt_diff hlin (abs_nonneg _) (by positivity)
      _ = 2 * W * B / (L * Real.sqrt L) := by ring
  calc |Real.sqrt (2 / (Real.pi * Lα)) * (Lα - L) +
        (Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))) *
          ((k : ℝ) + 2 / 3 - L - C_a)|
      ≤ |Real.sqrt (2 / (Real.pi * Lα)) * (Lα - L)| +
        |(Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * Lα))) *
          ((k : ℝ) + 2 / 3 - L - C_a)| := abs_add_le _ _
    _ ≤ 6 / (L * Real.sqrt L) + 2 * W * B / (L * Real.sqrt L) := by linarith
    _ = (6 + 2 * W * B) / (L * Real.sqrt L) := by ring

lemma constThreshSum_case3 {a : ℕ → ℕ} {C_a M α : ℝ} {k : ℕ} {G : ℝ → ℂ}
    (hM : 0 < M) (hα : 0 < α) (hα10 : α ≤ 1 / 10)
    (hL64 : 64 < Real.log (1 / α))
    (hZ_b : 1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1)
    (ha : ∀ n, 1 ≤ n → 2 ^ (a n) ≤ n)
    (hG_cont : ContinuousOn G (Set.Icc (-Real.pi) Real.pi))
    (hG_eq : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      charDirichlet a θ α =
        Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * ((Real.log (realZeta α) : ℝ) : ℂ)) * G θ)
    (hG_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖G θ‖ ≤ M)
    (hG_err : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)‖ ≤ M * (θ ^ 2 + α))
    (hG_im : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(G θ - (1 + ((C_a * θ : ℝ) : ℂ) * Complex.I)).im| ≤ M * (|θ| ^ 3 + α * |θ|)) :
    |α * constThreshSum a k α -
      (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
        ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
      5000000000 * (1 + M + |C_a|) ^ 2 * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) /
        (Real.log (1 / α) * Real.sqrt (Real.log (1 / α))) := by
  set L : ℝ := Real.log (1 / α)
  set Z : ℝ := realZeta α
  set Lα : ℝ := Real.log Z
  set W : ℝ := 1 + M + |C_a|
  set u : ℝ := |(k : ℝ) - L|
  set B : ℝ := 1 + u ^ 3
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hL32_pos : 0 < L * Real.sqrt L := by positivity
  have hW1 : 1 ≤ W := by dsimp only [W]; linarith [abs_nonneg C_a]
  have hW_pos : 0 < W := by linarith
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith [pow_nonneg (abs_nonneg ((k : ℝ) - L)) 3]
  have hZ_pos : 0 < Z := by
    have hinv : 0 < 1 / α := by positivity
    linarith [hZ_b.1]
  have hα_eq_exp : α = Real.exp (-L) := by
    dsimp only [L]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hα_le_L3 : α ≤ 6 / L ^ 3 := by
    rw [hα_eq_exp]
    have h := exp_neg_le_div_pow hL_pos 3
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rwa [hfac] at h
  have hL_le_Lα : L ≤ Lα := Real.log_le_log (by positivity) hZ_b.1
  have hLα_le : Lα ≤ L + α := by
    have h1 : Z ≤ (1 / α) * (1 + α) := by
      have : (1 / α) * (1 + α) = 1 / α + 1 := by field_simp [hα.ne']
      linarith [hZ_b.2]
    have h2 : Lα ≤ Real.log ((1 / α) * (1 + α)) := Real.log_le_log hZ_pos h1
    rw [Real.log_mul (by positivity) (by linarith)] at h2
    have h3 : Real.log (1 + α) ≤ α := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + α by linarith); linarith
    linarith
  have hLα64 : 64 ≤ Lα := by linarith
  have hLα_pos : 0 < Lα := by linarith
  have hαLα : α * Lα ≤ 1 := by
    have h1 : α * Lα ≤ (6 / L ^ 3) * (2 * L) :=
      mul_le_mul hα_le_L3 (by linarith) hLα_pos.le (by positivity)
    have h2 : (6 / L ^ 3) * (2 * L) = 12 / L ^ 2 := by field_simp [hL_pos.ne']; ring
    rw [h2] at h1
    have h3 : 12 / L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hL32_le_Lα32 : L * Real.sqrt L ≤ Lα * Real.sqrt Lα :=
    mul_le_mul hL_le_Lα (Real.sqrt_le_sqrt hL_le_Lα) hsqrtL_pos.le hLα_pos.le
  have hLα32_pos : 0 < Lα * Real.sqrt Lα := by positivity
  set A : ℝ := (k : ℝ) + 1 / 2 - Lα
  have hA_le_u1 : |A| ≤ u + 1 := by
    have hrew : A = ((k : ℝ) - L) + (1 / 2 - (Lα - L)) := by dsimp only [A]; ring
    rw [hrew]
    have h1 := abs_add_le ((k : ℝ) - L) (1 / 2 - (Lα - L))
    have h2 : |1 / 2 - (Lα - L)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  set P : ℝ := 1 + |A| + A ^ 2 + |A| ^ 3
  have hP_le_B : P ≤ 11 * B := by
    have hu_nn : 0 ≤ u := abs_nonneg _
    have h1 : |A| ≤ 2 * B := by linarith [x_le_one_add_cube hu_nn]
    have h2 : A ^ 2 ≤ 4 * B := by
      have hs1 : A ^ 2 = |A| ^ 2 := (sq_abs A).symm
      rw [hs1]
      have hs2 : |A| ^ 2 ≤ (u + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg A) hA_le_u1 2
      have hs3 := add_sq_le_two_mul (x := u) (y := 1)
      have hs4 := sq_le_one_add_cube hu_nn
      dsimp only [B]; nlinarith
    have h3 : |A| ^ 3 ≤ 4 * B := by
      have hc1 : |A| ^ 3 ≤ (u + 1) ^ 3 := pow_le_pow_left₀ (abs_nonneg A) hA_le_u1 3
      have hc2 := add_cube_le_four_mul hu_nn (by norm_num : (0 : ℝ) ≤ 1)
      dsimp only [B]; linarith
    dsimp only [P]; linarith
  set s : ℝ := Lα ^ ((1 : ℝ) / 3)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hLα_pos _
  have hs3 : s ^ 3 = Lα := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLα_pos.le]; norm_num
  have hs4 : 4 ≤ s := by
    by_contra hlt; push Not at hlt
    have : s ^ 3 < 64 := by nlinarith [sq_nonneg s]
    linarith
  set δ : ℝ := 1 / s
  have hδ_pos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_gt_three]
  have hLαδ4 : Lα * δ ^ 4 ≤ 1 / 4 := by
    have hrew : Lα * δ ^ 4 = 1 / s := by dsimp only [δ]; rw [← hs3]; field_simp [hs_pos.ne']
    rw [hrew]; exact hδ4
  have hcts_eq_F : constThreshSum a k α =
      -(Z / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ := by
    rw [constThreshSum_eq_integral ha hα k]
    have hcongr : ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp ((((k : ℝ) + 1 / 2) * θ : ℝ) * Complex.I) * charDirichlet a (-θ) α).im /
          Real.sin (θ / 2) =
        ∫ θ in (-Real.pi)..Real.pi, Z * eulerF Lα A G θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have heq := integrand_euler_eq (k := k) hZ_pos rfl hG_eq hθ
      dsimp only
      rw [heq]; unfold eulerF; dsimp only [A]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  have hstep1 : |α * constThreshSum a k α -
      (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ)| ≤
      6 / (L * Real.sqrt L) := by
    have hF_abs : |(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ| ≤ 1 := by
      have h1 : |constThreshSum a k α| ≤ Z := abs_constThreshSum_le_realZeta a k hα
      have h2 : |constThreshSum a k α| =
          Z * |(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ| := by
        rw [hcts_eq_F]
        have : -(Z / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ =
            -(Z * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ)) := by ring
        rw [this, abs_neg, abs_mul, abs_of_pos hZ_pos]
      rw [h2] at h1
      exact le_of_mul_le_mul_left (by linarith : Z * |(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ| ≤ Z * 1) hZ_pos
    have hrew : α * constThreshSum a k α -
        (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) =
        -(α * Z - 1) * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) := by
      rw [hcts_eq_F]; ring
    rw [hrew, abs_mul, abs_neg]
    have hαZ : |α * Z - 1| ≤ α := by
      rw [abs_le]
      have h1 : 1 ≤ α * Z := by
        have := mul_le_mul_of_nonneg_left hZ_b.1 hα.le
        rwa [mul_one_div_cancel hα.ne'] at this
      have h2 : α * Z ≤ 1 + α := by
        have := mul_le_mul_of_nonneg_left hZ_b.2 hα.le
        rw [mul_add, mul_one_div_cancel hα.ne', mul_one] at this; exact this
      constructor <;> linarith
    have h6 : α ≤ 6 / (L * Real.sqrt L) := by
      have h1 : L * Real.sqrt L ≤ L ^ 3 := by
        have hsL : Real.sqrt L ≤ L := by
          rw [Real.sqrt_le_left hL_pos.le, sq]
          exact le_mul_of_one_le_right hL_pos.le (by linarith)
        have h23 : L ^ 2 ≤ L ^ 3 := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (sq_nonneg L) (by linarith)
        calc L * Real.sqrt L ≤ L * L := mul_le_mul_of_nonneg_left hsL hL_pos.le
          _ = L ^ 2 := (sq L).symm
          _ ≤ L ^ 3 := h23
      calc α ≤ 6 / L ^ 3 := hα_le_L3
        _ ≤ 6 / (L * Real.sqrt L) := by gcongr
    calc |α * Z - 1| * |(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ|
        ≤ α * 1 := mul_le_mul hαZ hF_abs (abs_nonneg _) hα.le
      _ ≤ 6 / (L * Real.sqrt L) := by linarith
  have hF_intOn : IntegrableOn (eulerF Lα A G) (Set.Icc (-Real.pi) Real.pi) :=
    euler_integrand_integrableOn hM hα hα10 hLα_pos hG_cont hG_norm hG_im
  have hF_int_sub : ∀ (p q : ℝ), -Real.pi ≤ p → p ≤ q → q ≤ Real.pi →
      IntervalIntegrable (eulerF Lα A G) volume p q := by
    intro p q hp hpq hq
    refine (hF_intOn.mono_set (fun x hx => ?_)).intervalIntegrable
    rw [Set.uIcc_of_le hpq] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF_split : ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ =
      (∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ) +
      (∫ θ in (-δ)..δ, eulerF Lα A G θ) +
      (∫ θ in δ..Real.pi, eulerF Lα A G θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int_sub (-Real.pi) (-δ) le_rfl (by linarith) (by linarith))
      (hF_int_sub (-δ) δ (by linarith) (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int_sub (-Real.pi) δ le_rfl (by linarith) (by linarith))
      (hF_int_sub δ Real.pi (by linarith) (by linarith) le_rfl)
    linarith
  have houter := outer_integral_bound (δ := δ) (A := A) hM hLα64 hs4 hs3 rfl hG_norm
  have hinner : |(∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)| ≤
      1710 * W * P / (Lα * Real.sqrt Lα) :=
    inner_integral_diff_bound hM hα hα10 hLα64 hαLα hδ_pos hδ4 hLαδ4
      hG_norm hG_err hG_im (hF_int_sub (-δ) δ (by linarith) (by linarith) (by linarith))
  have htail := main_integrand_tail_bound (δ := δ) (A := A) (C_a := C_a) hLα64 hs4 hs3 rfl
  have hexact := main_integrand_exact_def hLα_pos A C_a
  have hA_shift : A + 1 / 6 - C_a = (k : ℝ) + 2 / 3 - Lα - C_a := by dsimp only [A]; ring
  rw [hA_shift] at hexact
  have hstep6 : |(-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a)) -
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| ≤
      (6 + 2 * W * B) / (L * Real.sqrt L) :=
    main_term_replace_Lα_with_L (C_a := C_a) (k := k) hL64 hL_le_Lα hLα_le hα10 hα_le_L3 hM
  have hF_to_M : |(-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) -
      (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a))| ≤
      (1 / (2 * Real.pi)) *
        (|∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| + |∫ θ in δ..Real.pi, eulerF Lα A G θ| +
          |(∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)| +
          |(∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ)|) := by
    rw [← hexact]
    have hrew : (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) -
        (-(1 / (2 * Real.pi)) * ∫ θ : ℝ, mainInt Lα A C_a θ) =
        -(1 / (2 * Real.pi)) *
          ((∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ) + (∫ θ in δ..Real.pi, eulerF Lα A G θ) +
            ((∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)) +
            ((∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ))) := by
      rw [hF_split]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := abs_add_le
      ((∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ) + (∫ θ in δ..Real.pi, eulerF Lα A G θ) +
        ((∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)))
      ((∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ))
    have h2 := abs_add_le
      ((∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ) + (∫ θ in δ..Real.pi, eulerF Lα A G θ))
      ((∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ))
    have h3 := abs_add_le
      (∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ) (∫ θ in δ..Real.pi, eulerF Lα A G θ)
    linarith
  have hinv_2pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  have hM_le_W : M ≤ W := by dsimp only [W]; linarith [abs_nonneg C_a]
  have h1Ca_le_W : 1 + |C_a| ≤ W := by dsimp only [W]; linarith
  have h1A_le_P : 1 + |A| ≤ P := by
    dsimp only [P]; linarith [sq_nonneg A, pow_nonneg (abs_nonneg A) 3]
  have hWB_nn : 0 ≤ W * B := by positivity
  have hsum_Lα : |∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| +
      |∫ θ in δ..Real.pi, eulerF Lα A G θ| +
      |(∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)| +
      |(∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ)| ≤
      20001000000 * W * B / (Lα * Real.sqrt Lα) := by
    have houter_WB : 20000000000 * M / (Lα * Real.sqrt Lα) ≤
        20000000000 * W * B / (Lα * Real.sqrt Lα) := by
      apply div_le_div_of_nonneg_right _ hLα32_pos.le
      have hMB : M ≤ W * B := le_trans hM_le_W (le_mul_of_one_le_right hW_pos.le hB1)
      linarith
    have hinner_WB : 1710 * W * P / (Lα * Real.sqrt Lα) ≤
        18810 * W * B / (Lα * Real.sqrt Lα) := by
      apply div_le_div_of_nonneg_right _ hLα32_pos.le
      have hWP : W * P ≤ W * (11 * B) := mul_le_mul_of_nonneg_left hP_le_B hW_pos.le
      linarith
    have htail_WB : 73728 * (1 + |C_a|) * (1 + |A|) / (Lα * Real.sqrt Lα) ≤
        811008 * W * B / (Lα * Real.sqrt Lα) := by
      apply div_le_div_of_nonneg_right _ hLα32_pos.le
      have : (1 + |C_a|) * (1 + |A|) ≤ W * (11 * B) :=
        mul_le_mul h1Ca_le_W (le_trans h1A_le_P hP_le_B) (by positivity) hW_pos.le
      linarith
    have hadd : (20000000000 * W * B + 18810 * W * B + 811008 * W * B) / (Lα * Real.sqrt Lα) ≤
        20001000000 * W * B / (Lα * Real.sqrt Lα) := by
      apply div_le_div_of_nonneg_right _ hLα32_pos.le
      linarith
    calc |∫ θ in (-Real.pi)..(-δ), eulerF Lα A G θ| + |∫ θ in δ..Real.pi, eulerF Lα A G θ| +
          |(∫ θ in (-δ)..δ, eulerF Lα A G θ) - (∫ θ in (-δ)..δ, mainInt Lα A C_a θ)| +
          |(∫ θ in (-δ)..δ, mainInt Lα A C_a θ) - (∫ θ : ℝ, mainInt Lα A C_a θ)|
        ≤ 20000000000 * W * B / (Lα * Real.sqrt Lα) +
          18810 * W * B / (Lα * Real.sqrt Lα) +
          811008 * W * B / (Lα * Real.sqrt Lα) := by linarith
      _ = (20000000000 * W * B + 18810 * W * B + 811008 * W * B) / (Lα * Real.sqrt Lα) := by ring
      _ ≤ 20001000000 * W * B / (Lα * Real.sqrt Lα) := hadd
  have hF_to_M_L : |(-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) -
      (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a))| ≤
      (20001000000 / 6) * W * B / (L * Real.sqrt L) := by
    have h1 : 20001000000 * W * B / (Lα * Real.sqrt Lα) ≤
        20001000000 * W * B / (L * Real.sqrt L) :=
      div_le_div_of_nonneg_left (by positivity) hL32_pos hL32_le_Lα32
    have h2 : (1 / (2 * Real.pi)) * (20001000000 * W * B / (L * Real.sqrt L)) ≤
        (1 / 6) * (20001000000 * W * B / (L * Real.sqrt L)) :=
      mul_le_mul_of_nonneg_right hinv_2pi (by positivity)
    have h3 : (1 / 6) * (20001000000 * W * B / (L * Real.sqrt L)) =
        (20001000000 / 6) * W * B / (L * Real.sqrt L) := by ring
    calc |(-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) -
          (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a))|
        ≤ (1 / (2 * Real.pi)) * (20001000000 * W * B / (Lα * Real.sqrt Lα)) :=
          le_trans hF_to_M (mul_le_mul_of_nonneg_left hsum_Lα (by positivity))
      _ ≤ (1 / (2 * Real.pi)) * (20001000000 * W * B / (L * Real.sqrt L)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (20001000000 / 6) * W * B / (L * Real.sqrt L) := by linarith
  have hfinal_tri : |α * constThreshSum a k α -
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| ≤
      |α * constThreshSum a k α -
        (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ)| +
      |(-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ) -
        (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a))| +
      |(-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a)) -
        (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| := by
    have h1 := abs_sub_le (α * constThreshSum a k α)
      (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ)
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))
    have h2 := abs_sub_le (-(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, eulerF Lα A G θ)
      (-Real.sqrt (2 / (Real.pi * Lα)) * ((k : ℝ) + 2 / 3 - Lα - C_a))
      (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))
    linarith
  have hW_le_W2 : W ≤ W ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hW_pos.le hW1
  calc |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))|
      ≤ 6 / (L * Real.sqrt L) + (20001000000 / 6) * W * B / (L * Real.sqrt L) +
        (6 + 2 * W * B) / (L * Real.sqrt L) := by linarith
    _ = (12 + ((20001000000 / 6) + 2) * (W * B)) / (L * Real.sqrt L) := by ring
    _ ≤ 5000000000 * W ^ 2 * B / (L * Real.sqrt L) := by
        apply div_le_div_of_nonneg_right _ hL32_pos.le
        have h1WB : 1 ≤ W * B := one_le_mul_of_one_le_of_one_le hW1 hB1
        have hWB : W * B ≤ W ^ 2 * B := mul_le_mul_of_nonneg_right hW_le_W2 (by linarith)
        linarith

end Part2

theorem constThreshSum_asymptotic {a : ℕ → ℕ} {C_a : ℝ}
    (hG : HasGoodEulerFactor a C_a)
    (hZ : ∀ {α : ℝ}, 0 < α → 1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1)
    (ha : ∀ n, 1 ≤ n → 2 ^ (a n) ≤ n) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
        |α * constThreshSum a k α -
          (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
            ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
          K * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) / (Real.log (1 / α)) ^ ((3 : ℝ) / 2) := by
  rcases hG with ⟨M, hM, hG_all⟩
  set W : ℝ := 1 + M + |C_a|
  have hW1 : 1 ≤ W := by dsimp only [W]; linarith [abs_nonneg C_a]
  have hW_pos : 0 < W := by linarith
  have hW_le : W ≤ W ^ 2 := by nlinarith
  refine ⟨5000000000 * W ^ 2, by positivity, ?_⟩
  intro α hα hα10 k
  set L : ℝ := Real.log (1 / α)
  have hL2 : 2 ≤ L := Part2.two_le_log_inv_of_le_one_tenth hα hα10
  have hL_pos : 0 < L := by linarith
  rw [Part2.rpow_three_halves hL_pos]
  set u : ℝ := |(k : ℝ) - L|
  set B : ℝ := 1 + u ^ 3
  have hu_nonneg : 0 ≤ u := abs_nonneg _
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith [pow_nonneg hu_nonneg 3]
  have hB_pos : 0 < B := by linarith
  have hZ_b := hZ hα
  have hcts_le2 : |α * constThreshSum a k α| ≤ 2 := by
    rw [abs_mul, abs_of_pos hα]
    have h1 := Part2.abs_constThreshSum_le_realZeta a k hα
    have h2 : α * realZeta α ≤ 1 + α := by
      have := mul_le_mul_of_nonneg_left hZ_b.2 hα.le
      rw [mul_add, mul_one_div_cancel hα.ne', mul_one] at this
      exact this
    nlinarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hL32_pos : 0 < L * Real.sqrt L := by positivity
  have hlin : |(k : ℝ) + 2 / 3 - L - C_a| ≤ u + 1 + |C_a| := by
    have hrew : (k : ℝ) + 2 / 3 - L - C_a = ((k : ℝ) - L) + (2 / 3 - C_a) := by ring
    rw [hrew]
    have h1 := abs_add_le ((k : ℝ) - L) (2 / 3 - C_a)
    have h2 := abs_sub (2 / 3 : ℝ) C_a
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h2
    linarith
  -- Case 1: L ≤ 64
  by_cases hL64 : L ≤ 64
  · have hsqrt8 : Real.sqrt L ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hL32_le : L * Real.sqrt L ≤ 512 := by nlinarith
    have hsqrt_le1 : Real.sqrt (2 / (Real.pi * L)) ≤ 1 := by
      have h1 := Part2.sqrt_two_div_pi_mul_le hL_pos
      have h2 : 1 ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      have h3 : 1 / Real.sqrt L ≤ 1 := by rw [div_le_one hsqrtL_pos]; exact h2
      linarith
    have hterm2 : |Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a)| ≤
        u + 1 + |C_a| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (2 / (Real.pi * L)) * |(k : ℝ) + 2 / 3 - L - C_a|
          ≤ 1 * (u + 1 + |C_a|) := mul_le_mul hsqrt_le1 hlin (abs_nonneg _) (by norm_num)
        _ = u + 1 + |C_a| := one_mul _
    have hu_le_B : u ≤ B := Part2.x_le_one_add_cube hu_nonneg
    have hlhs : |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| ≤ 4 * W * B := by
      calc |α * constThreshSum a k α -
            (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))|
          ≤ |α * constThreshSum a k α| +
            |Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a)| := by
            rw [neg_mul, sub_neg_eq_add]; exact abs_add_le _ _
        _ ≤ 2 + (u + 1 + |C_a|) := by linarith
        _ ≤ 4 * W * B := by dsimp only [W]; nlinarith [abs_nonneg C_a]
    rw [le_div_iff₀ hL32_pos]
    have hmul : |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))| * (L * Real.sqrt L) ≤
        (4 * W * B) * 512 :=
      mul_le_mul hlhs hL32_le hL32_pos.le (by positivity)
    have hWB : (4 * W * B) * 512 ≤ 5000000000 * W ^ 2 * B := by
      have : 2048 * W ≤ 5000000000 * W ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Now 64 < L
  push Not at hL64
  have hsqrt8 : 8 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
  -- Case 2: Real.sqrt L ≤ u
  by_cases hu_big : Real.sqrt L ≤ u
  · have hL32_le_u3 : L * Real.sqrt L ≤ u ^ 3 := by
      have h1 : Real.sqrt L ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hsqrtL_pos.le hu_big 3
      have h2 : Real.sqrt L ^ 3 = L * Real.sqrt L := by
        rw [pow_succ, pow_two, Real.mul_self_sqrt hL_pos.le]
      linarith
    have huL_le_u3 : u * L ≤ u ^ 3 := by
      have h1 : L ≤ u ^ 2 := by
        have := pow_le_pow_left₀ hsqrtL_pos.le hu_big 2
        rwa [Real.sq_sqrt hL_pos.le] at this
      nlinarith
    have h1_le : 1 ≤ B / (L * Real.sqrt L) := by
      rw [one_le_div hL32_pos]; dsimp only [B]; linarith
    have hu_div_le : u / Real.sqrt L ≤ B / (L * Real.sqrt L) := by
      rw [div_le_div_iff₀ hsqrtL_pos hL32_pos]
      have : u * (L * Real.sqrt L) = (u * L) * Real.sqrt L := by ring
      dsimp only [B]; nlinarith
    have hterm2 : |Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a)| ≤
        (1 / Real.sqrt L) * (u + 1 + |C_a|) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Part2.sqrt_two_div_pi_mul_le hL_pos) hlin (abs_nonneg _) (by positivity)
    calc |α * constThreshSum a k α -
          (-Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a))|
        ≤ |α * constThreshSum a k α| +
          |Real.sqrt (2 / (Real.pi * L)) * ((k : ℝ) + 2 / 3 - L - C_a)| := by
          rw [neg_mul, sub_neg_eq_add]; exact abs_add_le _ _
      _ ≤ 2 + (1 / Real.sqrt L) * (u + 1 + |C_a|) := by linarith
      _ = 2 + u / Real.sqrt L + (1 + |C_a|) / Real.sqrt L := by ring
      _ ≤ 2 + u / Real.sqrt L + (1 + |C_a|) := by
          have : (1 + |C_a|) / Real.sqrt L ≤ 1 + |C_a| := by
            rw [div_le_iff₀ hsqrtL_pos]; nlinarith [abs_nonneg C_a]
          linarith
      _ ≤ (4 + |C_a|) * (B / (L * Real.sqrt L)) := by nlinarith [abs_nonneg C_a]
      _ ≤ 5000000000 * W ^ 2 * B / (L * Real.sqrt L) := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [W]; nlinarith [abs_nonneg C_a]
  -- Case 3: 64 < L and u < Real.sqrt L
  rcases hG_all α hα (by linarith) with ⟨G, hG_cont, hG_eq, hG_norm, hG_err, hG_im⟩
  exact Part2.constThreshSum_case3 hM hα hα10 hL64 hZ_b ha hG_cont hG_eq hG_norm hG_err hG_im

end MO497052



namespace MO497052

open Real Filter Topology MeasureTheory OMA.S_mo_497052

namespace Part3

/-! ### Section 1: Helpers for `infinitelyManySignChanges_of_dirichletSign` -/

private lemma abs_signFn (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : |signFn a c n| = 1 := by
  unfold signFn
  split_ifs <;> norm_num

private lemma harmSum_zero (a : ℕ → ℕ) (c : ℝ) : harmSum a c 0 = 0 := by
  simp [harmSum]

private lemma harmSum_one (a : ℕ → ℕ) (c : ℝ) : harmSum a c 1 = 0 := by
  simp [harmSum]

private lemma harmSum_succ (a : ℕ → ℕ) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    harmSum a c (n + 1) = harmSum a c n + signFn a c (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold harmSum
  have hmem : n + 1 ∉ Finset.Icc 2 n := by simp
  have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert hmem, add_comm]

private lemma abel_sum_harmSum (a : ℕ → ℕ) (c : ℝ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * w n =
      harmSum a c N * w N +
        ∑ n ∈ Finset.range N, harmSum a c n * (w n - w (n + 1)) := by
  induction N with
  | zero =>
    simp [harmSum_zero]
  | succ N ih =>
    cases N with
    | zero =>
      simp [harmSum_zero, harmSum_one]
    | succ m =>
      have h1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hmem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
      have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hrange := Finset.sum_range_succ
        (fun n => harmSum a c n * (w n - w (n + 1))) (m + 1)
      rw [hIcc, Finset.sum_insert hmem, ih, harmSum_succ a c h1, hrange]
      ring

private lemma summable_dirichletSign_term (a : ℕ → ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => if 2 ≤ n then signFn a c n / (n : ℝ) ^ (1 + δ) else 0) := by
  have hdom : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + δ)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded hdom (fun n => ?_)
  split_ifs with hn
  · rw [Real.norm_eq_abs, abs_div, abs_signFn,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · simp only [norm_zero]
    positivity

private lemma finSum_dirichletSign_eq (a : ℕ → ℕ) (c δ : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), if 2 ≤ n then signFn a c n / (n : ℝ) ^ (1 + δ) else 0) =
      ∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * ((n : ℝ) ^ δ)⁻¹ := by
  rw [← Finset.sum_filter]
  have hfilt : Finset.filter (fun n => 2 ≤ n) (Finset.range (N + 1)) = Finset.Icc 2 N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_add hnpos, Real.rpow_one]
  ring

private lemma abs_harmSum_le_log (a : ℕ → ℕ) (c : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |harmSum a c N| ≤ Real.log (N : ℝ) := by
  unfold harmSum
  calc
    |∑ n ∈ Finset.Icc 2 N, signFn a c n / (n : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 2 N, |signFn a c n / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [abs_div, abs_signFn, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnm1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          have : 1 ≤ n - 1 := by omega
          positivity
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hnm1pos hnpos)
        rw [Real.log_div hnm1pos.ne' hnpos.ne'] at hlog
        have hsub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
          rw [hcast]
          field_simp [hnpos.ne']
          ring
        linarith
    _ = Real.log (N : ℝ) := by
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hmem : k + 1 ∉ Finset.Icc 2 k := by simp
          have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert hmem, ih]
          simp

private lemma tendsto_harmSum_mul_inv_rpow (a : ℕ → ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => harmSum a c N * ((N : ℝ) ^ δ)⁻¹) atTop (nhds 0) := by
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |harmSum a c N * ((N : ℝ) ^ δ)⁻¹| ≤ (2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_le : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (δ / 2))
      rw [Real.log_rpow hNpos] at h1
      have h2 : (δ / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by linarith
      have h3 : 0 < δ / 2 := half_pos hδ
      rw [show (2 / δ) * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ (δ / 2) / (δ / 2) by field_simp [hδ.ne']]
      exact (le_div_iff₀' h3).mpr h2
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hNpos.le δ))]
    calc
      |harmSum a c N| * ((N : ℝ) ^ δ)⁻¹
        ≤ Real.log (N : ℝ) * ((N : ℝ) ^ δ)⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_harmSum_le_log a c hN) (by positivity)
      _ ≤ ((2 / δ) * (N : ℝ) ^ (δ / 2)) * ((N : ℝ) ^ δ)⁻¹ :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
          rw [mul_assoc, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
          ring_nf
  have hlim_rhs : Tendsto (fun N : ℕ => (2 / δ) * (N : ℝ) ^ (-(δ / 2))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop |>.const_mul (2 / δ)
  have hlim_abs : Tendsto (fun N : ℕ => |harmSum a c N * ((N : ℝ) ^ δ)⁻¹|) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa [Real.norm_eq_abs, abs_abs] using hbound N hN
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim_abs)

private lemma inv_rpow_sub_nonneg {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ ((n : ℝ) ^ δ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ δ)⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : (n : ℝ) ^ δ ≤ ((n + 1 : ℕ) : ℝ) ^ δ :=
    Real.rpow_le_rpow hnpos.le (by exact_mod_cast Nat.le_succ n) hδ.le
  have hinv : (((n + 1 : ℕ) : ℝ) ^ δ)⁻¹ ≤ ((n : ℝ) ^ δ)⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hnpos δ) hle
  linarith

private lemma inv_rpow_sub_le_one {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ((n : ℝ) ^ δ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ δ)⁻¹ ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have hinv_le : ((n : ℝ) ^ δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hnonneg : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ δ)⁻¹ := by positivity
  linarith

/-! ### Section 2: Helpers for `psiFunc_eq_blockWeight_sum` -/

private lemma blockWeight_sum_identity (v : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v =
      (∑ j ∈ Finset.range N, Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - v)))
      - (N : ℝ) * Real.exp (-Real.exp (((N + 1 : ℕ) : ℝ) - v))
      - (∑ m ∈ Finset.range N, (1 - Real.exp (-Real.exp (-((m : ℝ)) - v))))
      + (N : ℝ) * (1 - Real.exp (-Real.exp (-((N : ℝ)) - v))) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    unfold blockWeight
    push_cast
    have heq1 : -((N : ℝ) + 1) + 1 - v = -(N : ℝ) - v := by ring
    have heq2 : -((N : ℝ) + 1) - v = -((N : ℝ) + 1) - v := rfl
    have heq3 : (N : ℝ) + 1 + 1 - v = (N : ℝ) + 1 + 1 - v := rfl
    rw [heq1]
    ring

private lemma tendsto_nat_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (nhds 0) := by
  by_cases hrz : r = 0
  · subst hrz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [zero_pow (by omega : N ≠ 0)]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    set c : ℝ := r⁻¹ - 1 with hc_def
    have hc : 0 < c := sub_pos.mpr (one_lt_inv₀ hrpos |>.mpr hr1)
    have h1c : 1 + c = r⁻¹ := by simp [hc_def]
    have hbound : ∀ N : ℕ, 2 ≤ N → (N : ℝ) * r ^ N ≤ (2 / c ^ 2) * ((N : ℝ) - 1)⁻¹ := by
      intro N hN
      have hpow_ge : 1 + (N : ℝ) * c + ((N : ℝ) * ((N : ℝ) - 1) / 2) * c ^ 2 ≤ (1 + c) ^ N := by
        induction N, hN using Nat.le_induction with
        | base =>
          push_cast
          nlinarith [sq_nonneg c]
        | succ k hk ih =>
          rw [pow_succ]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have h1 : (1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2) * (1 + c) ≤
              (1 + c) ^ k * (1 + c) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
          have h2 : 1 + ((k + 1 : ℕ) : ℝ) * c +
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * c ^ 2 ≤
              (1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2) * (1 + c) := by
            push_cast
            have hcub : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 3 := by
              have : 0 ≤ (k : ℝ) - 1 := by linarith
              positivity
            nlinarith
          exact le_trans h2 h1
      have hNm1 : 0 < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hquad : ((N : ℝ) * ((N : ℝ) - 1) / 2) * c ^ 2 ≤ r⁻¹ ^ N := by
        rw [← h1c]
        have : 0 ≤ 1 + (N : ℝ) * c := by positivity
        linarith
      have hrN : r ^ N = (r⁻¹ ^ N)⁻¹ := by rw [inv_pow, inv_inv]
      have hinv_le : r ^ N ≤ (((N : ℝ) * ((N : ℝ) - 1) / 2) * c ^ 2)⁻¹ := by
        rw [hrN]
        exact inv_anti₀ (by positivity) hquad
      calc
        (N : ℝ) * r ^ N
          ≤ (N : ℝ) * (((N : ℝ) * ((N : ℝ) - 1) / 2) * c ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le hNpos.le
        _ = (2 / c ^ 2) * ((N : ℝ) - 1)⁻¹ := by
            field_simp [hNpos.ne', hNm1.ne', hc.ne']
    have hlim_rhs : Tendsto (fun N : ℕ => (2 / c ^ 2) * ((N : ℝ) - 1)⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (2 / c ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact hbound N hN

private lemma exp_neg_exp_le_pow (v : ℝ) (j : ℕ) :
    Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - v)) ≤ (Real.exp (-Real.exp (-v))) ^ (j + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hexp_ge : ((j + 1 : ℕ) : ℝ) ≤ Real.exp ((j + 1 : ℕ) : ℝ) := by
    have h := Real.add_one_le_exp ((j + 1 : ℕ) : ℝ)
    linarith
  have hsplit : Real.exp (((j + 1 : ℕ) : ℝ) - v) = Real.exp ((j + 1 : ℕ) : ℝ) * Real.exp (-v) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hsplit]
  nlinarith [Real.exp_pos (-v)]

private lemma summable_psi_pos (v : ℝ) :
    Summable (fun j : ℕ => Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - v))) := by
  set r : ℝ := Real.exp (-Real.exp (-v))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-v)))
  have hgeom : Summable (fun j : ℕ => r * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) hgeom
  simpa [pow_succ'] using exp_neg_exp_le_pow v j

private lemma one_sub_exp_neg_exp_le (v : ℝ) (m : ℕ) :
    1 - Real.exp (-Real.exp (-(m : ℝ) - v)) ≤ Real.exp (-v) * (Real.exp (-1)) ^ m := by
  have h1 : 1 - Real.exp (-Real.exp (-(m : ℝ) - v)) ≤ Real.exp (-(m : ℝ) - v) := by
    have h := Real.add_one_le_exp (-Real.exp (-(m : ℝ) - v))
    linarith
  have h2 : Real.exp (-(m : ℝ) - v) = Real.exp (-v) * (Real.exp (-1)) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  linarith

private lemma summable_psi_neg (v : ℝ) :
    Summable (fun m : ℕ => 1 - Real.exp (-Real.exp (-(m : ℝ) - v))) := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun m : ℕ => Real.exp (-v) * (Real.exp (-1)) ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => one_sub_exp_neg_exp_le v m) hgeom
  have : Real.exp (-Real.exp (-(m : ℝ) - v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
  linarith

/-! ### Section 3: Helpers for `psiFunc_gap` -/

private noncomputable def expNegPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-x) ^ k / (Nat.factorial k : ℝ)

private lemma expNegPoly_zero_arg (n : ℕ) : expNegPoly n 0 = 1 := by
  unfold expNegPoly
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expNegPoly_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => expNegPoly (n + 1) t) (-expNegPoly n x) x := by
  unfold expNegPoly
  have hrew : (fun t => ∑ k ∈ Finset.range (n + 2), (-t) ^ k / (Nat.factorial k : ℝ)) =
      (fun t => (∑ k ∈ Finset.range (n + 1), (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) + 1) := by
    funext t
    rw [Finset.sum_range_succ']
    simp
  rw [hrew]
  have hsum : HasDerivAt
      (fun t => ∑ k ∈ Finset.range (n + 1), (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (∑ k ∈ Finset.range (n + 1), -((-x) ^ k / (Nat.factorial k : ℝ))) x := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hpow : HasDerivAt (fun t => (-t) ^ (k + 1))
        (-((k + 1 : ℕ) : ℝ) * (-x) ^ k) x := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      exact (h1.pow (k + 1)).congr_deriv (by simp; ring)
    have hdiv := hpow.div_const (Nat.factorial (k + 1) : ℝ)
    refine hdiv.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hne1, hne2]
  have hadd := hsum.add_const (1 : ℝ)
  exact hadd.congr_deriv (by rw [Finset.sum_neg_distrib])

private lemma expNegPoly_sign_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * (expNegPoly n x - Real.exp (-x)) := by
  induction n generalizing x with
  | zero =>
    simp only [expNegPoly, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith
  | succ n ih =>
    let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ (n + 1) * (expNegPoly (n + 1) t - Real.exp (-t))
    have hderiv : ∀ t : ℝ, HasDerivAt f ((-1 : ℝ) ^ n * (expNegPoly n t - Real.exp (-t))) t := by
      intro t
      have h1 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have h2 := (hasDerivAt_expNegPoly_succ n t).sub h1
      have h3 := h2.const_mul ((-1 : ℝ) ^ (n + 1))
      exact h3.congr_deriv (by rw [pow_succ]; ring)
    have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hderiv t).deriv]
      exact ih (le_of_lt (by simpa [interior_Ici] using ht))
    have h0 : f 0 = 0 := by
      simp [f, expNegPoly_zero_arg]
    have hle := hmono Set.self_mem_Ici hx hx
    simpa [f, h0] using hle

private lemma exp_neg_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h := expNegPoly_sign_bound 4 hx
  simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma deg5_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  have h := expNegPoly_sign_bound 5 hx
  simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_neg_le_deg6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  have h := expNegPoly_sign_bound 6 hx
  simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma deg7_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 ≤
      Real.exp (-x) := by
  have h := expNegPoly_sign_bound 7 hx
  simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h
  linarith

private lemma mul_Icc_bound {a b c d x y lo hi : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hlo : lo ≤ a * c) (hhi : b * d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  refine ⟨le_trans hlo (mul_le_mul hx.1 hy.1 hc (le_trans ha hx.1)),
    le_trans (mul_le_mul hx.2 hy.2 (le_trans hc hy.1) (le_trans ha (le_trans hx.1 hx.2))) hhi⟩

private lemma geom_ratio_lb {x y a b lo : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hx : a ≤ x) (hy : b ≤ y) (hy1 : y < 1) (hlo : lo * (1 - b) ≤ a) :
    lo ≤ x / (1 - y) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 1 - y ≤ 1 - b := by linarith
  by_cases hlo0 : 0 ≤ lo
  · exact le_trans (mul_le_mul_of_nonneg_left h2 hlo0) (le_trans hlo hx)
  · nlinarith

private lemma geom_ratio_ub {x y a b hi : ℝ} (hx : 0 ≤ x) (hb : b < 1)
    (hxa : x ≤ a) (hy : y ≤ b) (hhi : a ≤ hi * (1 - b)) :
    x / (1 - y) ≤ hi := by
  have hy1 : 0 < 1 - y := by linarith
  rw [div_le_iff₀ hy1]
  have hhi0 : 0 ≤ hi := by nlinarith
  have h1 : 1 - b ≤ 1 - y := by linarith
  exact le_trans hxa (le_trans hhi (mul_le_mul_of_nonneg_left h1 hhi0))

private lemma inv_lb {x y yhi lo : ℝ} (hx : 0 < x) (hmul : x * y = 1)
    (hy : y ≤ yhi) (hlo : lo * yhi ≤ 1) : lo ≤ x := by
  have hypos : 0 < y := pos_of_mul_pos_right (by rw [hmul]; norm_num) hx.le
  have hyhi : 0 < yhi := lt_of_lt_of_le hypos hy
  have h1 : 1 ≤ x * yhi := by rw [← hmul]; exact mul_le_mul_of_nonneg_left hy hx.le
  exact le_of_mul_le_mul_right (le_trans hlo h1) hyhi

private lemma inv_ub {x y ylo hi : ℝ} (hx : 0 < x) (hmul : x * y = 1)
    (hylo : 0 < ylo) (hy : ylo ≤ y) (hhi : 1 ≤ hi * ylo) : x ≤ hi := by
  have h1 : x * ylo ≤ 1 := by rw [← hmul]; exact mul_le_mul_of_nonneg_left hy hx.le
  exact le_of_mul_le_mul_right (le_trans h1 hhi) hylo

private lemma exp_neg_geom_tsum (v : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (∑' m : ℕ, (Real.exp (-(m : ℝ) - v)) ^ k) =
      Real.exp (-(k : ℝ) * v) / (1 - Real.exp (-(k : ℝ))) := by
  have hrew : (fun m : ℕ => (Real.exp (-(m : ℝ) - v)) ^ k) =
      (fun m : ℕ => Real.exp (-(k : ℝ) * v) * (Real.exp (-(k : ℝ))) ^ m) := by
    funext m
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le]
  · ring
  · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (by omega)))

private lemma summable_exp_neg_pow (v : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun m : ℕ => (Real.exp (-(m : ℝ) - v)) ^ k) := by
  have hrew : (fun m : ℕ => (Real.exp (-(m : ℝ) - v)) ^ k) =
      (fun m : ℕ => Real.exp (-(k : ℝ) * v) * (Real.exp (-(k : ℝ))) ^ m) := by
    funext m
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hrew]
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (by omega)))

private lemma psi_neg_tsum_ge_deg6 (v : ℝ) :
    Real.exp (-v) / (1 - Real.exp (-1))
      - (1 / 2) * (Real.exp (-2 * v) / (1 - Real.exp (-2)))
      + (1 / 6) * (Real.exp (-3 * v) / (1 - Real.exp (-3)))
      - (1 / 24) * (Real.exp (-4 * v) / (1 - Real.exp (-4)))
      + (1 / 120) * (Real.exp (-5 * v) / (1 - Real.exp (-5)))
      - (1 / 720) * (Real.exp (-6 * v) / (1 - Real.exp (-6))) ≤
      ∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - v))) := by
  have hs1 := summable_exp_neg_pow v 1 (by norm_num)
  have hs2 := (summable_exp_neg_pow v 2 (by norm_num)).mul_left (1 / 2 : ℝ)
  have hs3 := (summable_exp_neg_pow v 3 (by norm_num)).mul_left (1 / 6 : ℝ)
  have hs4 := (summable_exp_neg_pow v 4 (by norm_num)).mul_left (1 / 24 : ℝ)
  have hs5 := (summable_exp_neg_pow v 5 (by norm_num)).mul_left (1 / 120 : ℝ)
  have hs6 := (summable_exp_neg_pow v 6 (by norm_num)).mul_left (1 / 720 : ℝ)
  have hcomb : Summable (fun m : ℕ =>
      (Real.exp (-(m : ℝ) - v)) ^ 1
      - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
      + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
      - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
      + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
      - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6) :=
    (((((hs1.sub hs2).add hs3).sub hs4).add hs5).sub hs6)
  have hle : (∑' m : ℕ,
      ((Real.exp (-(m : ℝ) - v)) ^ 1
      - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
      + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
      - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
      + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
      - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6)) ≤
      ∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - v))) := by
    refine Summable.tsum_le_tsum (fun m => ?_) hcomb (summable_psi_neg v)
    have h := exp_neg_le_deg6 (Real.exp_pos (-(m : ℝ) - v)).le
    linarith
  have heval : (∑' m : ℕ,
      ((Real.exp (-(m : ℝ) - v)) ^ 1
      - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
      + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
      - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
      + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
      - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6)) =
      Real.exp (-v) / (1 - Real.exp (-1))
      - (1 / 2) * (Real.exp (-2 * v) / (1 - Real.exp (-2)))
      + (1 / 6) * (Real.exp (-3 * v) / (1 - Real.exp (-3)))
      - (1 / 24) * (Real.exp (-4 * v) / (1 - Real.exp (-4)))
      + (1 / 120) * (Real.exp (-5 * v) / (1 - Real.exp (-5)))
      - (1 / 720) * (Real.exp (-6 * v) / (1 - Real.exp (-6))) := by
    rw [Summable.tsum_sub ((((hs1.sub hs2).add hs3).sub hs4).add hs5) hs6,
      Summable.tsum_add (((hs1.sub hs2).add hs3).sub hs4) hs5,
      Summable.tsum_sub ((hs1.sub hs2).add hs3) hs4,
      Summable.tsum_add (hs1.sub hs2) hs3,
      Summable.tsum_sub hs1 hs2]
    simp only [tsum_mul_left, exp_neg_geom_tsum v 1 (by norm_num),
      exp_neg_geom_tsum v 2 (by norm_num), exp_neg_geom_tsum v 3 (by norm_num),
      exp_neg_geom_tsum v 4 (by norm_num), exp_neg_geom_tsum v 5 (by norm_num),
      exp_neg_geom_tsum v 6 (by norm_num)]
    norm_num
  linarith

private lemma psi_neg_tsum_le_deg7 (v : ℝ) :
    (∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - v)))) ≤
      Real.exp (-v) / (1 - Real.exp (-1))
      - (1 / 2) * (Real.exp (-2 * v) / (1 - Real.exp (-2)))
      + (1 / 6) * (Real.exp (-3 * v) / (1 - Real.exp (-3)))
      - (1 / 24) * (Real.exp (-4 * v) / (1 - Real.exp (-4)))
      + (1 / 120) * (Real.exp (-5 * v) / (1 - Real.exp (-5)))
      - (1 / 720) * (Real.exp (-6 * v) / (1 - Real.exp (-6)))
      + (1 / 5040) * (Real.exp (-7 * v) / (1 - Real.exp (-7))) := by
  have hs1 := summable_exp_neg_pow v 1 (by norm_num)
  have hs2 := (summable_exp_neg_pow v 2 (by norm_num)).mul_left (1 / 2 : ℝ)
  have hs3 := (summable_exp_neg_pow v 3 (by norm_num)).mul_left (1 / 6 : ℝ)
  have hs4 := (summable_exp_neg_pow v 4 (by norm_num)).mul_left (1 / 24 : ℝ)
  have hs5 := (summable_exp_neg_pow v 5 (by norm_num)).mul_left (1 / 120 : ℝ)
  have hs6 := (summable_exp_neg_pow v 6 (by norm_num)).mul_left (1 / 720 : ℝ)
  have hs7 := (summable_exp_neg_pow v 7 (by norm_num)).mul_left (1 / 5040 : ℝ)
  have hcomb : Summable (fun m : ℕ =>
      (Real.exp (-(m : ℝ) - v)) ^ 1
      - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
      + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
      - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
      + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
      - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6
      + (1 / 5040) * (Real.exp (-(m : ℝ) - v)) ^ 7) :=
    ((((((hs1.sub hs2).add hs3).sub hs4).add hs5).sub hs6).add hs7)
  have hle : (∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - v)))) ≤
      ∑' m : ℕ,
        ((Real.exp (-(m : ℝ) - v)) ^ 1
        - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
        + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
        - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
        + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
        - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6
        + (1 / 5040) * (Real.exp (-(m : ℝ) - v)) ^ 7) := by
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_psi_neg v) hcomb
    have h := deg7_le_exp_neg (Real.exp_pos (-(m : ℝ) - v)).le
    linarith
  have heval : (∑' m : ℕ,
      ((Real.exp (-(m : ℝ) - v)) ^ 1
      - (1 / 2) * (Real.exp (-(m : ℝ) - v)) ^ 2
      + (1 / 6) * (Real.exp (-(m : ℝ) - v)) ^ 3
      - (1 / 24) * (Real.exp (-(m : ℝ) - v)) ^ 4
      + (1 / 120) * (Real.exp (-(m : ℝ) - v)) ^ 5
      - (1 / 720) * (Real.exp (-(m : ℝ) - v)) ^ 6
      + (1 / 5040) * (Real.exp (-(m : ℝ) - v)) ^ 7)) =
      Real.exp (-v) / (1 - Real.exp (-1))
      - (1 / 2) * (Real.exp (-2 * v) / (1 - Real.exp (-2)))
      + (1 / 6) * (Real.exp (-3 * v) / (1 - Real.exp (-3)))
      - (1 / 24) * (Real.exp (-4 * v) / (1 - Real.exp (-4)))
      + (1 / 120) * (Real.exp (-5 * v) / (1 - Real.exp (-5)))
      - (1 / 720) * (Real.exp (-6 * v) / (1 - Real.exp (-6)))
      + (1 / 5040) * (Real.exp (-7 * v) / (1 - Real.exp (-7))) := by
    rw [Summable.tsum_add (((((hs1.sub hs2).add hs3).sub hs4).add hs5).sub hs6) hs7,
      Summable.tsum_sub ((((hs1.sub hs2).add hs3).sub hs4).add hs5) hs6,
      Summable.tsum_add (((hs1.sub hs2).add hs3).sub hs4) hs5,
      Summable.tsum_sub ((hs1.sub hs2).add hs3) hs4,
      Summable.tsum_add (hs1.sub hs2) hs3,
      Summable.tsum_sub hs1 hs2]
    simp only [tsum_mul_left, exp_neg_geom_tsum v 1 (by norm_num),
      exp_neg_geom_tsum v 2 (by norm_num), exp_neg_geom_tsum v 3 (by norm_num),
      exp_neg_geom_tsum v 4 (by norm_num), exp_neg_geom_tsum v 5 (by norm_num),
      exp_neg_geom_tsum v 6 (by norm_num), exp_neg_geom_tsum v 7 (by norm_num)]
    norm_num
  linarith

private lemma exp_neg_mul_eq_pow (t : ℝ) (m : ℕ) :
    Real.exp (-((m : ℝ) * t)) = (Real.exp (-t)) ^ m := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma exp_neg_ub_pow4 {x xlo b0 b1 b2 : ℝ} (hxlo : 0 ≤ xlo) (hle : xlo ≤ x)
    (hb0 : 1 - xlo / 4 + (xlo / 4) ^ 2 / 2 - (xlo / 4) ^ 3 / 6 + (xlo / 4) ^ 4 / 24 -
      (xlo / 4) ^ 5 / 120 + (xlo / 4) ^ 6 / 720 ≤ b0)
    (hb1 : b0 * b0 ≤ b1) (hb2 : b1 * b1 ≤ b2) : Real.exp (-x) ≤ b2 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-xlo) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-xlo) = (Real.exp (-(xlo / 4))) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(xlo / 4)) ≤ b0 := le_trans (exp_neg_le_deg6 (by positivity)) hb0
  have h0 : 0 ≤ Real.exp (-(xlo / 4)) := (Real.exp_pos _).le
  have h4 : Real.exp (-(xlo / 4)) * Real.exp (-(xlo / 4)) ≤ b1 :=
    le_trans (mul_le_mul h3 h3 h0 (le_trans h0 h3)) hb1
  have h5 : (Real.exp (-(xlo / 4))) ^ 4 ≤ b2 := by
    have hpow : (Real.exp (-(xlo / 4))) ^ 4 =
        (Real.exp (-(xlo / 4)) * Real.exp (-(xlo / 4))) *
        (Real.exp (-(xlo / 4)) * Real.exp (-(xlo / 4))) := by ring
    rw [hpow]
    exact le_trans (mul_le_mul h4 h4 (mul_nonneg h0 h0) (le_trans (mul_nonneg h0 h0) h4)) hb2
  linarith

private lemma exp_neg_ub_pow8 {x xlo b0 b1 b2 b3 : ℝ} (hxlo : 0 ≤ xlo) (hle : xlo ≤ x)
    (hb0 : 1 - xlo / 8 + (xlo / 8) ^ 2 / 2 - (xlo / 8) ^ 3 / 6 + (xlo / 8) ^ 4 / 24 -
      (xlo / 8) ^ 5 / 120 + (xlo / 8) ^ 6 / 720 ≤ b0)
    (hb1 : b0 * b0 ≤ b1) (hb2 : b1 * b1 ≤ b2) (hb3 : b2 * b2 ≤ b3) : Real.exp (-x) ≤ b3 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-xlo) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-xlo) = (Real.exp (-(xlo / 8))) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(xlo / 8)) ≤ b0 := le_trans (exp_neg_le_deg6 (by positivity)) hb0
  have h0 : 0 ≤ Real.exp (-(xlo / 8)) := (Real.exp_pos _).le
  have h4 : (Real.exp (-(xlo / 8))) ^ 2 ≤ b1 := by
    rw [sq]; exact le_trans (mul_le_mul h3 h3 h0 (le_trans h0 h3)) hb1
  have h5 : (Real.exp (-(xlo / 8))) ^ 4 ≤ b2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq]
    exact le_trans (mul_le_mul h4 h4 (sq_nonneg _) (le_trans (sq_nonneg _) h4)) hb2
  have h6 : (Real.exp (-(xlo / 8))) ^ 8 ≤ b3 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, sq]
    exact le_trans (mul_le_mul h5 h5 (by positivity) (le_trans (by positivity) h5)) hb3
  linarith

private lemma exp_neg_ub_pow16_deg4 {x xlo b0 b1 b2 b3 b4 : ℝ} (hxlo : 0 ≤ xlo) (hle : xlo ≤ x)
    (hb0 : 1 - xlo / 16 + (xlo / 16) ^ 2 / 2 - (xlo / 16) ^ 3 / 6 + (xlo / 16) ^ 4 / 24 ≤ b0)
    (hb1 : b0 * b0 ≤ b1) (hb2 : b1 * b1 ≤ b2) (hb3 : b2 * b2 ≤ b3) (hb4 : b3 * b3 ≤ b4) :
    Real.exp (-x) ≤ b4 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-xlo) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-xlo) = (Real.exp (-(xlo / 16))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(xlo / 16)) ≤ b0 := le_trans (exp_neg_le_deg4 (by positivity)) hb0
  have h0 : 0 ≤ Real.exp (-(xlo / 16)) := (Real.exp_pos _).le
  have h4 : (Real.exp (-(xlo / 16))) ^ 2 ≤ b1 := by
    rw [sq]; exact le_trans (mul_le_mul h3 h3 h0 (le_trans h0 h3)) hb1
  have h5 : (Real.exp (-(xlo / 16))) ^ 4 ≤ b2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq]
    exact le_trans (mul_le_mul h4 h4 (by positivity) (le_trans (by positivity) h4)) hb2
  have h6 : (Real.exp (-(xlo / 16))) ^ 8 ≤ b3 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, sq]
    exact le_trans (mul_le_mul h5 h5 (by positivity) (le_trans (by positivity) h5)) hb3
  have h7 : (Real.exp (-(xlo / 16))) ^ 16 ≤ b4 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, sq]
    exact le_trans (mul_le_mul h6 h6 (by positivity) (le_trans (by positivity) h6)) hb4
  linarith

private lemma exp_neg_lb_pow4 {x xhi b0 b1 b2 : ℝ} (hxhi : 0 ≤ xhi) (hle : x ≤ xhi)
    (hb0pos : 0 ≤ b0)
    (hb0 : b0 ≤ 1 - xhi / 4 + (xhi / 4) ^ 2 / 2 - (xhi / 4) ^ 3 / 6 + (xhi / 4) ^ 4 / 24 -
      (xhi / 4) ^ 5 / 120 + (xhi / 4) ^ 6 / 720 - (xhi / 4) ^ 7 / 5040)
    (hb1pos : 0 ≤ b1) (hb1 : b1 ≤ b0 * b0) (hb2 : b2 ≤ b1 * b1) : b2 ≤ Real.exp (-x) := by
  have h1 : Real.exp (-xhi) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-xhi) = (Real.exp (-(xhi / 4))) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : b0 ≤ Real.exp (-(xhi / 4)) := le_trans hb0 (deg7_le_exp_neg (by positivity))
  have h4 : b1 ≤ (Real.exp (-(xhi / 4))) ^ 2 := by
    rw [sq]; exact le_trans hb1 (mul_le_mul h3 h3 hb0pos (le_trans hb0pos h3))
  have h5 : b2 ≤ (Real.exp (-(xhi / 4))) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq]
    exact le_trans hb2 (mul_le_mul h4 h4 hb1pos (le_trans hb1pos h4))
  linarith

private lemma exp_neg_lb_pow16_deg5 {x xhi b0 b1 b2 b3 b4 : ℝ} (hxhi : 0 ≤ xhi) (hle : x ≤ xhi)
    (hb0pos : 0 ≤ b0)
    (hb0 : b0 ≤ 1 - xhi / 16 + (xhi / 16) ^ 2 / 2 - (xhi / 16) ^ 3 / 6 + (xhi / 16) ^ 4 / 24 -
      (xhi / 16) ^ 5 / 120)
    (hb1pos : 0 ≤ b1) (hb1 : b1 ≤ b0 * b0)
    (hb2pos : 0 ≤ b2) (hb2 : b2 ≤ b1 * b1)
    (hb3pos : 0 ≤ b3) (hb3 : b3 ≤ b2 * b2)
    (hb4 : b4 ≤ b3 * b3) : b4 ≤ Real.exp (-x) := by
  have h1 : Real.exp (-xhi) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-xhi) = (Real.exp (-(xhi / 16))) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : b0 ≤ Real.exp (-(xhi / 16)) := le_trans hb0 (deg5_le_exp_neg (by positivity))
  have h4 : b1 ≤ (Real.exp (-(xhi / 16))) ^ 2 := by
    rw [sq]; exact le_trans hb1 (mul_le_mul h3 h3 hb0pos (le_trans hb0pos h3))
  have h5 : b2 ≤ (Real.exp (-(xhi / 16))) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq]
    exact le_trans hb2 (mul_le_mul h4 h4 hb1pos (le_trans hb1pos h4))
  have h6 : b3 ≤ (Real.exp (-(xhi / 16))) ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, sq]
    exact le_trans hb3 (mul_le_mul h5 h5 hb2pos (le_trans hb2pos h5))
  have h7 : b4 ≤ (Real.exp (-(xhi / 16))) ^ 16 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, sq]
    exact le_trans hb4 (mul_le_mul h6 h6 hb3pos (le_trans hb3pos h6))
  linarith

/-! ### Section 4: Helpers for `exists_indicator_poly_sandwich` -/

private noncomputable def ramp (x y u : ℝ) : ℝ :=
  max 0 (min 1 ((u - x) / (y - x)))

private lemma continuous_ramp (x y : ℝ) : Continuous (ramp x y) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (x y u : ℝ) : 0 ≤ ramp x y u := le_max_left _ _

private lemma ramp_le_one (x y u : ℝ) : ramp x y u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma ramp_eq_zero {x y u : ℝ} (hxy : x < y) (hu : u ≤ x) : ramp x y u = 0 := by
  unfold ramp
  have hdiv : (u - x) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmin : min 1 ((u - x) / (y - x)) ≤ 0 := le_trans (min_le_right _ _) hdiv
  exact max_eq_left hmin

private lemma ramp_eq_one {x y u : ℝ} (hxy : x < y) (hu : y ≤ u) : ramp x y u = 1 := by
  unfold ramp
  have hdiv : 1 ≤ (u - x) / (y - x) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left hdiv]
  norm_num

private lemma exp_neg_one_bounds :
    (1 : ℝ) / 3 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 3 / 8 := by
  constructor
  · have h := expNegPoly_sign_bound 3 (by norm_num : (0 : ℝ) ≤ 1)
    simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial] at h
    norm_num at h
    linarith
  · have h := exp_neg_le_deg4 (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
    linarith

private lemma exp_neg_exp_neg_one_bounds :
    (5 : ℝ) / 8 ≤ Real.exp (-Real.exp (-1)) ∧ Real.exp (-Real.exp (-1)) ≤ 3 / 4 := by
  obtain ⟨ha1, ha2⟩ := exp_neg_one_bounds
  constructor
  · have h1 : Real.exp (-(3 / 8 : ℝ)) ≤ Real.exp (-Real.exp (-1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (5 : ℝ) / 8 ≤ Real.exp (-(3 / 8 : ℝ)) := by
      have h := Real.add_one_le_exp (-(3 / 8 : ℝ))
      linarith
    linarith
  · have h1 : Real.exp (-Real.exp (-1)) ≤ Real.exp (-(1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(1 / 3 : ℝ)) ≤ 3 / 4 := by
      have h := expNegPoly_sign_bound 2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      simp only [expNegPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at h
      norm_num at h
      linarith
    linarith

private lemma sum_nat_mul_half_pow_le (B : ℕ) :
    ∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 := by
  have heq : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k =
        4 - 2 * ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [heq B]
  have : 0 ≤ 2 * ((B + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B := by positivity
  linarith

private lemma integral_exp_mul_poly_term (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun w : ℝ => Real.exp (-w) * (Real.exp (-lam * w)) ^ k) (Set.Ioi 0) ∧
      (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) * (Real.exp (-lam * w)) ^ k) =
        1 / (1 + (k : ℝ) * lam) := by
  have hfun : (fun w : ℝ => Real.exp (-w) * (Real.exp (-lam * w)) ^ k) =
      (fun w : ℝ => Real.exp (-(1 + (k : ℝ) * lam) * w)) := by
    funext w
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hneg : -(1 + (k : ℝ) * lam) < 0 := neg_lt_zero.mpr (by positivity)
  rw [hfun]
  refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
  rw [integral_exp_mul_Ioi hneg 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hneg.ne]

private lemma integral_exp_weight_term {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn
      (fun w : ℝ => Real.exp (-w) *
        (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) (Set.Ioi 0) ∧
      (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) *
        (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) =
        2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam)) := by
  have h1 := integral_exp_mul_poly_term 1 hlam
  have h2 := integral_exp_mul_poly_term 2 hlam
  have h3 := integral_exp_mul_poly_term 3 hlam
  have hfun : (fun w : ℝ => Real.exp (-w) *
        (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) =
      (fun w : ℝ =>
        Real.exp (-w) * (Real.exp (-lam * w)) ^ 1
        - 2 * (Real.exp (-w) * (Real.exp (-lam * w)) ^ 2)
        + Real.exp (-w) * (Real.exp (-lam * w)) ^ 3) := by
    funext w
    ring
  rw [hfun]
  have h2' : IntegrableOn (fun w : ℝ => 2 * (Real.exp (-w) * (Real.exp (-lam * w)) ^ 2))
      (Set.Ioi 0) := h2.1.const_mul 2
  have h12 : IntegrableOn (fun w : ℝ =>
      Real.exp (-w) * (Real.exp (-lam * w)) ^ 1 -
        2 * (Real.exp (-w) * (Real.exp (-lam * w)) ^ 2)) (Set.Ioi 0) := h1.1.sub h2'
  have hint : IntegrableOn (fun w : ℝ =>
      Real.exp (-w) * (Real.exp (-lam * w)) ^ 1
      - 2 * (Real.exp (-w) * (Real.exp (-lam * w)) ^ 2)
      + Real.exp (-w) * (Real.exp (-lam * w)) ^ 3) (Set.Ioi 0) :=
    h12.add h3.1
  refine ⟨hint, ?_⟩
  rw [integral_add h12 h3.1, integral_sub h1.1 h2', integral_const_mul, h1.2, h2.2, h3.2]
  push_cast
  have hd1 : (1 + lam) ≠ 0 := by positivity
  have hd2 : (1 + 2 * lam) ≠ 0 := by positivity
  have hd3 : (1 + 3 * lam) ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3]
  ring

private lemma integral_exp_indicator_interval {c₁ c₂ lam : ℝ}
    (hc₁ : 0 < c₁) (hc12 : c₁ < c₂) (hc₂ : c₂ < 1) (hlam : 0 < lam) :
    IntegrableOn
      (fun w : ℝ => Real.exp (-w) *
        (if c₁ ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ c₂ then (1 : ℝ) else 0))
      (Set.Ioi 0) ∧
      (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w) *
        (if c₁ ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ c₂ then (1 : ℝ) else 0)) =
        c₂ ^ (1 / lam) - c₁ ^ (1 / lam) := by
  set t₁ : ℝ := -Real.log c₂ / lam
  set t₂ : ℝ := -Real.log c₁ / lam
  have hlog2 : Real.log c₂ < 0 := Real.log_neg (lt_trans hc₁ hc12) hc₂
  have hlog1 : Real.log c₁ < Real.log c₂ := Real.log_lt_log hc₁ hc12
  have ht₁ : 0 < t₁ := div_pos (neg_pos.mpr hlog2) hlam
  have ht12 : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by linarith) hlam.le
  have hfun : (fun w : ℝ => Real.exp (-w) *
        (if c₁ ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ c₂ then (1 : ℝ) else 0)) =
      (Set.Icc t₁ t₂).indicator (fun w : ℝ => Real.exp (-w)) := by
    funext w
    rw [Set.indicator]
    have hiff : (c₁ ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ c₂) ↔ w ∈ Set.Icc t₁ t₂ := by
      rw [Set.mem_Icc]
      constructor
      · rintro ⟨hL, hR⟩
        have hL' : Real.log c₁ ≤ -lam * w := by
          simpa [Real.log_exp] using Real.log_le_log hc₁ hL
        have hR' : -lam * w ≤ Real.log c₂ := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hR
        constructor
        · rw [div_le_iff₀ hlam]; linarith
        · rw [le_div_iff₀ hlam]; linarith
      · rintro ⟨hL, hR⟩
        rw [div_le_iff₀ hlam] at hL
        rw [le_div_iff₀ hlam] at hR
        constructor
        · rw [← Real.exp_log hc₁]
          exact Real.exp_le_exp.mpr (by linarith)
        · rw [← Real.exp_log (lt_trans hc₁ hc12)]
          exact Real.exp_le_exp.mpr (by linarith)
    by_cases h : w ∈ Set.Icc t₁ t₂
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [hfun]
  have hint_Icc : IntegrableOn (fun w : ℝ => Real.exp (-w)) (Set.Icc t₁ t₂) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioi (0 : ℝ) := fun w hw => lt_of_lt_of_le ht₁ hw.1
  have hint : IntegrableOn ((Set.Icc t₁ t₂).indicator (fun w : ℝ => Real.exp (-w))) (Set.Ioi 0) := by
    simp only [IntegrableOn, integrable_indicator_iff measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
    exact hint_Icc
  refine ⟨hint, ?_⟩
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht12]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ => (-1 : ℝ) * Real.exp (-w)) (f' := fun w : ℝ => Real.exp (-w))
    (fun w _ => ((hasDerivAt_id w).neg.exp.const_mul (-1 : ℝ)).congr_deriv (by simp))
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable t₁ t₂)
  rw [hftc]
  have he1 : Real.exp (-t₁) = c₂ ^ (1 / lam) := by
    rw [Real.rpow_def_of_pos (lt_trans hc₁ hc12)]
    congr 1
    simp only [t₁]
    ring
  have he2 : Real.exp (-t₂) = c₁ ^ (1 / lam) := by
    rw [Real.rpow_def_of_pos hc₁]
    congr 1
    simp only [t₂]
    ring
  linarith

private lemma rpow_sub_rpow_le {c₁ c₂ s : ℝ} (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) (hs : 0 < s) :
    c₂ ^ s - c₁ ^ s ≤ c₂ ^ s * s * ((c₂ - c₁) / c₁) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  have h1 : c₁ ^ s = c₂ ^ s * Real.exp (s * Real.log (c₁ / c₂)) := by
    rw [Real.rpow_def_of_pos hc₁, Real.rpow_def_of_pos hc₂, ← Real.exp_add,
      Real.log_div hc₁.ne' hc₂.ne']
    congr 1
    ring
  have h2 : s * Real.log (c₁ / c₂) + 1 ≤ Real.exp (s * Real.log (c₁ / c₂)) :=
    Real.add_one_le_exp _
  have h3 : Real.log (c₂ / c₁) ≤ (c₂ - c₁) / c₁ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hc₂ hc₁)
    have hsub : c₂ / c₁ - 1 = (c₂ - c₁) / c₁ := by field_simp [hc₁.ne']
    linarith
  have hlog_neg : -Real.log (c₁ / c₂) = Real.log (c₂ / c₁) := by
    rw [Real.log_div hc₁.ne' hc₂.ne', Real.log_div hc₂.ne' hc₁.ne']
    ring
  have h4 : c₂ ^ s - c₁ ^ s ≤ c₂ ^ s * (s * Real.log (c₂ / c₁)) := by
    rw [h1]
    have hpos : 0 ≤ c₂ ^ s := (Real.rpow_pos_of_pos hc₂ s).le
    have : 1 - Real.exp (s * Real.log (c₁ / c₂)) ≤ s * Real.log (c₂ / c₁) := by
      rw [← hlog_neg]
      linarith
    nlinarith
  have h5 : c₂ ^ s * (s * Real.log (c₂ / c₁)) ≤ c₂ ^ s * (s * ((c₂ - c₁) / c₁)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hs.le) (Real.rpow_pos_of_pos hc₂ s).le
  linarith

private lemma seven_eighths_rpow_mul_le {s : ℝ} (hs : 0 < s) :
    s * (7 / 8 : ℝ) ^ s ≤ 200 / s := by
  have h78 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
      linarith
    linarith
  have hrpow : (7 / 8 : ℝ) ^ s ≤ Real.exp (-(s / 10)) := by
    calc
      (7 / 8 : ℝ) ^ s ≤ (Real.exp (-(1 / 10 : ℝ))) ^ s :=
        Real.rpow_le_rpow (by norm_num) h78 hs.le
      _ = Real.exp (-(s / 10)) := by
        rw [← Real.exp_mul]
        congr 1
        ring
  have hexp_sq : (s / 10) ^ 2 / 2 ≤ Real.exp (s / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ s / 10) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    have : 0 ≤ s / 10 := by positivity
    linarith
  have hinv : Real.exp (-(s / 10)) ≤ 200 / s ^ 2 := by
    rw [Real.exp_neg]
    have h1 : (Real.exp (s / 10))⁻¹ ≤ ((s / 10) ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hexp_sq
    calc
      (Real.exp (s / 10))⁻¹ ≤ ((s / 10) ^ 2 / 2)⁻¹ := h1
      _ = 200 / s ^ 2 := by field_simp [hs.ne']; ring
  calc
    s * (7 / 8 : ℝ) ^ s ≤ s * (200 / s ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans hrpow hinv) hs.le
    _ = 200 / s := by field_simp [hs.ne']

private lemma sum_Icc_neg_pos_of_zero {F : ℤ → ℝ} (h0 : F 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), F j =
      (∑ k ∈ Finset.range n, F ((k + 1 : ℕ) : ℤ)) +
      (∑ k ∈ Finset.range n, F (-((k + 1 : ℕ) : ℤ))) := by
  induction n with
  | zero =>
    simp [h0]
  | succ m ih =>
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : -((m + 1 : ℕ) : ℤ) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma poly_sandwich_int_single {D : ℕ} {pLo pHi : Fin D → ℝ} {η δ lam : ℝ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16) (hlam : 0 < lam)
    (hdiff_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∑ m : Fin D, pHi m * u ^ (m.1 + 1)) - (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) ≤
        4 * δ * (u * (1 - u) ^ 2) +
          (if Real.exp (-1) - η ≤ u ∧ u ≤ Real.exp (-1) + η then (1 : ℝ) else 0) +
          (if Real.exp (-Real.exp (-1)) - η ≤ u ∧ u ≤ Real.exp (-Real.exp (-1)) + η
            then (1 : ℝ) else 0)) :
    (∫ w in Set.Ioi (0 : ℝ),
      Real.exp (-w) *
        ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
         (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) ≤
      4 * δ * (2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam))) +
      ((Real.exp (-1) + η) ^ (1 / lam) - (Real.exp (-1) - η) ^ (1 / lam)) +
      ((Real.exp (-Real.exp (-1)) + η) ^ (1 / lam) -
        (Real.exp (-Real.exp (-1)) - η) ^ (1 / lam)) := by
  set a : ℝ := Real.exp (-1)
  set b : ℝ := Real.exp (-Real.exp (-1))
  obtain ⟨ha1, ha2⟩ := exp_neg_one_bounds
  obtain ⟨hb1, hb2⟩ := exp_neg_exp_neg_one_bounds
  have hintL : IntegrableOn
      (fun w : ℝ => Real.exp (-w) *
        ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
         (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) (Set.Ioi 0) := by
    have hrew : (fun w : ℝ => Real.exp (-w) *
        ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
         (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) =
        (fun w : ℝ => ∑ m : Fin D,
          (pHi m - pLo m) * (Real.exp (-w) * (Real.exp (-lam * w)) ^ (m.1 + 1))) := by
      funext w
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hrew]
    exact integrable_finsetSum _ (fun m _ =>
      (integral_exp_mul_poly_term (m.1 + 1) hlam).1.const_mul (pHi m - pLo m))
  have hWint := integral_exp_weight_term hlam
  have hI1 := integral_exp_indicator_interval (c₁ := a - η) (c₂ := a + η)
    (by linarith) (by linarith) (by linarith) hlam
  have hI2 := integral_exp_indicator_interval (c₁ := b - η) (c₂ := b + η)
    (by linarith) (by linarith) (by linarith) hlam
  have hW4 : IntegrableOn
      (fun w : ℝ =>
        4 * δ * (Real.exp (-w) * (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)))
      (Set.Ioi 0) := hWint.1.const_mul (4 * δ)
  have hW4I1 : IntegrableOn
      (fun w : ℝ =>
        4 * δ * (Real.exp (-w) * (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) +
        Real.exp (-w) *
          (if a - η ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ a + η then (1 : ℝ) else 0))
      (Set.Ioi 0) := hW4.add hI1.1
  have hintR : IntegrableOn
      (fun w : ℝ =>
        4 * δ * (Real.exp (-w) * (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) +
        Real.exp (-w) *
          (if a - η ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ a + η then (1 : ℝ) else 0) +
        Real.exp (-w) *
          (if b - η ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ b + η then (1 : ℝ) else 0))
      (Set.Ioi 0) :=
    hW4I1.add hI2.1
  have hle_int : (∫ w in Set.Ioi (0 : ℝ),
      Real.exp (-w) *
        ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
         (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) ≤
      ∫ w in Set.Ioi (0 : ℝ),
        (4 * δ * (Real.exp (-w) * (Real.exp (-lam * w) * (1 - Real.exp (-lam * w)) ^ 2)) +
        Real.exp (-w) *
          (if a - η ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ a + η then (1 : ℝ) else 0) +
        Real.exp (-w) *
          (if b - η ≤ Real.exp (-lam * w) ∧ Real.exp (-lam * w) ≤ b + η then (1 : ℝ) else 0)) := by
    refine setIntegral_mono_on hintL hintR measurableSet_Ioi (fun w hw => ?_)
    have hu_mem : Real.exp (-lam * w) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hw])⟩
    have hpt := hdiff_pt (Real.exp (-lam * w)) hu_mem
    have hexp : 0 ≤ Real.exp (-w) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hpt hexp
    linarith
  rw [integral_add hW4I1 hI2.1, integral_add hW4 hI1.1,
    integral_const_mul, hWint.2, hI1.2, hI2.2] at hle_int
  exact hle_int

private lemma poly_sandwich_integral_bound {D : ℕ} {pLo pHi : Fin D → ℝ} {η δ : ℝ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16) (hδ_pos : 0 < δ)
    (hdiff_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∑ m : Fin D, pHi m * u ^ (m.1 + 1)) - (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) ≤
        4 * δ * (u * (1 - u) ^ 2) +
          (if Real.exp (-1) - η ≤ u ∧ u ≤ Real.exp (-1) + η then (1 : ℝ) else 0) +
          (if Real.exp (-Real.exp (-1)) - η ≤ u ∧ u ≤ Real.exp (-Real.exp (-1)) + η
            then (1 : ℝ) else 0))
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (B : ℕ) :
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      |(j : ℝ)| *
        (∫ w in Set.Ioi (0 : ℝ),
          Real.exp (-w) *
            ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
             (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)))) ≤
      (8 * δ + 3200 * η) * 4 + (8 * δ + 16 * η) * 4 := by
  set a : ℝ := Real.exp (-1)
  set b : ℝ := Real.exp (-Real.exp (-1))
  obtain ⟨ha1, ha2⟩ := exp_neg_one_bounds
  obtain ⟨hb1, hb2⟩ := exp_neg_exp_neg_one_bounds
  have hpos_j : ∀ k : ℕ,
      let j : ℤ := ((k + 1 : ℕ) : ℤ)
      |(j : ℝ)| *
        (∫ w in Set.Ioi (0 : ℝ),
          Real.exp (-w) *
            ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
             (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)))) ≤
        (8 * δ + 3200 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    intro k
    dsimp only
    set j : ℤ := ((k + 1 : ℕ) : ℤ)
    set lam : ℝ := Real.exp (v - (j : ℝ) - 1)
    have hlam : 0 < lam := Real.exp_pos _
    have hs : 0 < 1 / lam := div_pos zero_lt_one hlam
    have hlam_le : lam ≤ (1 / 2 : ℝ) ^ k := by
      have h1 : lam ≤ Real.exp (-(k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (j : ℝ) = (k : ℝ) + 1 := by simp [j]
        linarith [hv.2]
      have h2 : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : (Real.exp (-1)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) k
      linarith
    have hlam_le1 : lam ≤ 1 := le_trans hlam_le (pow_le_one₀ (by norm_num) (by norm_num))
    have htermW : 2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam)) ≤ 2 * lam := by
      have hsq : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have hden : 1 ≤ (1 + lam) * (1 + 2 * lam) * (1 + 3 * lam) := by nlinarith
      have h1 : 2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam)) ≤ 2 * lam ^ 2 :=
        div_le_self (by positivity) hden
      nlinarith
    have htermI : ∀ c₁ c₂ : ℝ, 1 / 4 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 7 / 8 → c₂ - c₁ = 2 * η →
        c₂ ^ (1 / lam) - c₁ ^ (1 / lam) ≤ 1600 * η * lam := by
      intro c₁ c₂ hc₁ hc12 hc₂ hdiff
      have h1 := rpow_sub_rpow_le (by linarith : 0 < c₁) hc12 hs
      have h2 : c₂ ^ (1 / lam) ≤ (7 / 8 : ℝ) ^ (1 / lam) :=
        Real.rpow_le_rpow (by linarith) hc₂ hs.le
      have h3 : (c₂ - c₁) / c₁ ≤ 8 * η := by
        rw [hdiff, div_le_iff₀ (by linarith)]; nlinarith
      have h4 : (1 / lam) * (7 / 8 : ℝ) ^ (1 / lam) ≤ 200 * lam := by
        have h := seven_eighths_rpow_mul_le hs
        simpa [div_div_eq_mul_div] using h
      calc
        c₂ ^ (1 / lam) - c₁ ^ (1 / lam)
          ≤ c₂ ^ (1 / lam) * (1 / lam) * ((c₂ - c₁) / c₁) := h1
        _ ≤ (7 / 8 : ℝ) ^ (1 / lam) * (1 / lam) * (8 * η) := by
            have ha' : c₂ ^ (1 / lam) * (1 / lam) ≤ (7 / 8 : ℝ) ^ (1 / lam) * (1 / lam) :=
              mul_le_mul_of_nonneg_right h2 hs.le
            exact mul_le_mul ha' h3 (by positivity) (by positivity)
        _ = 8 * η * ((1 / lam) * (7 / 8 : ℝ) ^ (1 / lam)) := by ring
        _ ≤ 8 * η * (200 * lam) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1600 * η * lam := by ring
    have hI1 := htermI (a - η) (a + η) (by linarith) (by linarith) (by linarith) (by ring)
    have hI2 := htermI (b - η) (b + η) (by linarith) (by linarith) (by linarith) (by ring)
    have hbase := poly_sandwich_int_single hη_pos hη_le16 hlam hdiff_pt
    have hW_mul : 4 * δ * (2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam))) ≤
        4 * δ * (2 * lam) :=
      mul_le_mul_of_nonneg_left htermW (by positivity)
    have hint_le : (∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) *
          ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
           (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) ≤
        (8 * δ + 3200 * η) * (1 / 2 : ℝ) ^ k := by
      calc
        _ ≤ 4 * δ * (2 * lam) + 1600 * η * lam + 1600 * η * lam := by
            linarith only [hbase, hW_mul, hI1, hI2]
        _ = (8 * δ + 3200 * η) * lam := by ring
        _ ≤ (8 * δ + 3200 * η) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hlam_le (by positivity)
    have habs : |(j : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
      rw [show (j : ℝ) = ((k + 1 : ℕ) : ℝ) by simp [j], abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    calc
      ((k + 1 : ℕ) : ℝ) * _ ≤ ((k + 1 : ℕ) : ℝ) * ((8 * δ + 3200 * η) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg _)
      _ = (8 * δ + 3200 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
  have hneg_j : ∀ k : ℕ,
      let j : ℤ := -((k + 1 : ℕ) : ℤ)
      |(j : ℝ)| *
        (∫ w in Set.Ioi (0 : ℝ),
          Real.exp (-w) *
            ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
             (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)))) ≤
        (8 * δ + 16 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    intro k
    dsimp only
    set j : ℤ := -((k + 1 : ℕ) : ℤ)
    set lam : ℝ := Real.exp (v - (j : ℝ) - 1)
    have hlam : 0 < lam := Real.exp_pos _
    have hs : 0 < 1 / lam := div_pos zero_lt_one hlam
    have hs_le : 1 / lam ≤ (1 / 2 : ℝ) ^ k := by
      have h1 : 1 / lam = Real.exp ((j : ℝ) + 1 - v) := by
        rw [one_div, ← Real.exp_neg]; congr 1; ring
      rw [h1]
      have h2 : Real.exp ((j : ℝ) + 1 - v) ≤ Real.exp (-(k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (j : ℝ) = -((k : ℝ) + 1) := by simp [j]
        linarith [hv.1]
      have h3 : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h4 : (Real.exp (-1)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) k
      linarith
    have htermW : 2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam)) ≤ 2 * (1 / lam) := by
      have hsq : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have hcub : 0 < lam ^ 3 := pow_pos hlam 3
      have hden : lam ^ 3 ≤ (1 + lam) * (1 + 2 * lam) * (1 + 3 * lam) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have : 2 * (1 / lam) * lam ^ 3 = 2 * lam ^ 2 := by field_simp [hlam.ne']
      nlinarith
    have htermI : ∀ c₁ c₂ : ℝ, 1 / 4 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 7 / 8 → c₂ - c₁ = 2 * η →
        c₂ ^ (1 / lam) - c₁ ^ (1 / lam) ≤ 8 * η * (1 / lam) := by
      intro c₁ c₂ hc₁ hc12 hc₂ hdiff
      have h1 := rpow_sub_rpow_le (by linarith : 0 < c₁) hc12 hs
      have h2 : c₂ ^ (1 / lam) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hs.le
      have h3 : (c₂ - c₁) / c₁ ≤ 8 * η := by
        rw [hdiff, div_le_iff₀ (by linarith)]; nlinarith
      calc
        c₂ ^ (1 / lam) - c₁ ^ (1 / lam)
          ≤ c₂ ^ (1 / lam) * (1 / lam) * ((c₂ - c₁) / c₁) := h1
        _ ≤ 1 * (1 / lam) * (8 * η) := by
            have ha' : c₂ ^ (1 / lam) * (1 / lam) ≤ 1 * (1 / lam) :=
              mul_le_mul_of_nonneg_right h2 hs.le
            exact mul_le_mul ha' h3 (by positivity) (by positivity)
        _ = 8 * η * (1 / lam) := by ring
    have hI1 := htermI (a - η) (a + η) (by linarith) (by linarith) (by linarith) (by ring)
    have hI2 := htermI (b - η) (b + η) (by linarith) (by linarith) (by linarith) (by ring)
    have hbase := poly_sandwich_int_single hη_pos hη_le16 hlam hdiff_pt
    have hW_mul : 4 * δ * (2 * lam ^ 2 / ((1 + lam) * (1 + 2 * lam) * (1 + 3 * lam))) ≤
        4 * δ * (2 * (1 / lam)) :=
      mul_le_mul_of_nonneg_left htermW (by positivity)
    have hint_le : (∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) *
          ((∑ m : Fin D, pHi m * (Real.exp (-lam * w)) ^ (m.1 + 1)) -
           (∑ m : Fin D, pLo m * (Real.exp (-lam * w)) ^ (m.1 + 1)))) ≤
        (8 * δ + 16 * η) * (1 / 2 : ℝ) ^ k := by
      calc
        _ ≤ 4 * δ * (2 * (1 / lam)) + 8 * η * (1 / lam) + 8 * η * (1 / lam) := by
            linarith only [hbase, hW_mul, hI1, hI2]
        _ = (8 * δ + 16 * η) * (1 / lam) := by ring
        _ ≤ (8 * δ + 16 * η) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
    have habs : |(j : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
      rw [show (j : ℝ) = -((k + 1 : ℕ) : ℝ) by simp [j], abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    calc
      ((k + 1 : ℕ) : ℝ) * _ ≤ ((k + 1 : ℕ) : ℝ) * ((8 * δ + 16 * η) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg _)
      _ = (8 * δ + 16 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
  let F : ℤ → ℝ := fun j =>
    |(j : ℝ)| *
      (∫ w in Set.Ioi (0 : ℝ),
        Real.exp (-w) *
          ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
           (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1))))
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [Int.cast_zero, abs_zero, zero_mul]
  change ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), F j ≤ _
  rw [sum_Icc_neg_pos_of_zero hF0 B]
  have hS1 : ∑ k ∈ Finset.range B, F ((k + 1 : ℕ) : ℤ) ≤ (8 * δ + 3200 * η) * 4 := by
    calc
      ∑ k ∈ Finset.range B, F ((k + 1 : ℕ) : ℤ)
        ≤ ∑ k ∈ Finset.range B, (8 * δ + 3200 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum (fun k _ => hpos_j k)
      _ = (8 * δ + 3200 * η) * ∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (8 * δ + 3200 * η) * 4 :=
          mul_le_mul_of_nonneg_left (sum_nat_mul_half_pow_le B) (by positivity)
  have hS2 : ∑ k ∈ Finset.range B, F (-((k + 1 : ℕ) : ℤ)) ≤ (8 * δ + 16 * η) * 4 := by
    calc
      ∑ k ∈ Finset.range B, F (-((k + 1 : ℕ) : ℤ))
        ≤ ∑ k ∈ Finset.range B, (8 * δ + 16 * η) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum (fun k _ => hneg_j k)
      _ = (8 * δ + 16 * η) * ∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (8 * δ + 16 * η) * 4 :=
          mul_le_mul_of_nonneg_left (sum_nat_mul_half_pow_le B) (by positivity)
  exact add_le_add hS1 hS2

end Part3

/-! ### Main Theorem 1: `infinitelyManySignChanges_of_dirichletSign` -/

theorem infinitelyManySignChanges_of_dirichletSign (a : ℕ → ℕ) (c : ℝ)
    (hpos : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ M < dirichletSign a c δ)
    (hneg : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ dirichletSign a c δ < -M) :
    InfinitelyManySignChanges (harmSum a c) := by
  constructor
  · by_contra hnot
    rw [Filter.not_frequently] at hnot
    rw [Filter.eventually_atTop] at hnot
    obtain ⟨N₀, hN₀⟩ := hnot
    set M : ℝ := ∑ n ∈ Finset.range N₀, |harmSum a c n|
    obtain ⟨δ, hδ, hMlt⟩ := hpos M
    let w : ℕ → ℝ := fun n => ((n : ℝ) ^ δ)⁻¹
    have hsum_lim : Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * w n)
        atTop (nhds (dirichletSign a c δ)) := by
      have h1 := (Part3.summable_dirichletSign_term a c hδ).hasSum.tendsto_sum_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr (fun N => ?_)
      exact Part3.finSum_dirichletSign_eq a c δ N
    have hbound : ∀ᶠ N in atTop,
        (∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * w n) ≤
          harmSum a c N * w N + M := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [Part3.abel_sum_harmSum a c w N]
      have hsplit : Finset.range N = Finset.range N₀ ∪ Finset.Ico N₀ N := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ n ∈ Finset.Ico N₀ N, harmSum a c n * (w n - w (n + 1)) ≤ 0 := by
        refine Finset.sum_nonpos (fun n hn => ?_)
        have hnN₀ : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hle0 : harmSum a c n ≤ 0 := not_lt.mp (hN₀ n hnN₀)
        by_cases hn2 : 2 ≤ n
        · exact mul_nonpos_of_nonpos_of_nonneg hle0 (Part3.inv_rpow_sub_nonneg hn2 hδ)
        · have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · simp [Part3.harmSum_zero]
          · simp [Part3.harmSum_one]
      have hhead : ∑ n ∈ Finset.range N₀, harmSum a c n * (w n - w (n + 1)) ≤ M := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        by_cases hn2 : 2 ≤ n
        · have h0 := Part3.inv_rpow_sub_nonneg hn2 hδ
          have h1 := Part3.inv_rpow_sub_le_one hn2 hδ
          calc
            harmSum a c n * (w n - w (n + 1))
              ≤ |harmSum a c n| * (w n - w (n + 1)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) h0
            _ ≤ |harmSum a c n| * 1 :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |harmSum a c n| := mul_one _
        · have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · simp [Part3.harmSum_zero]
          · simp [Part3.harmSum_one]
      linarith
    have hrhs_lim : Tendsto (fun N : ℕ => harmSum a c N * w N + M) atTop (nhds M) := by
      simpa using (Part3.tendsto_harmSum_mul_inv_rpow a c hδ).add_const M
    have hle : dirichletSign a c δ ≤ M := le_of_tendsto_of_tendsto hsum_lim hrhs_lim hbound
    linarith
  · by_contra hnot
    rw [Filter.not_frequently] at hnot
    rw [Filter.eventually_atTop] at hnot
    obtain ⟨N₀, hN₀⟩ := hnot
    set M : ℝ := ∑ n ∈ Finset.range N₀, |harmSum a c n|
    obtain ⟨δ, hδ, hMgt⟩ := hneg M
    let w : ℕ → ℝ := fun n => ((n : ℝ) ^ δ)⁻¹
    have hsum_lim : Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * w n)
        atTop (nhds (dirichletSign a c δ)) := by
      have h1 := (Part3.summable_dirichletSign_term a c hδ).hasSum.tendsto_sum_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr (fun N => ?_)
      exact Part3.finSum_dirichletSign_eq a c δ N
    have hbound : ∀ᶠ N in atTop,
        harmSum a c N * w N - M ≤
          ∑ n ∈ Finset.Icc 2 N, (signFn a c n / (n : ℝ)) * w n := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [Part3.abel_sum_harmSum a c w N]
      have hsplit : Finset.range N = Finset.range N₀ ∪ Finset.Ico N₀ N := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : 0 ≤ ∑ n ∈ Finset.Ico N₀ N, harmSum a c n * (w n - w (n + 1)) := by
        refine Finset.sum_nonneg (fun n hn => ?_)
        have hnN₀ : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hge0 : 0 ≤ harmSum a c n := not_lt.mp (hN₀ n hnN₀)
        by_cases hn2 : 2 ≤ n
        · exact mul_nonneg hge0 (Part3.inv_rpow_sub_nonneg hn2 hδ)
        · have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · simp [Part3.harmSum_zero]
          · simp [Part3.harmSum_one]
      have hhead : -M ≤ ∑ n ∈ Finset.range N₀, harmSum a c n * (w n - w (n + 1)) := by
        rw [show -M = ∑ n ∈ Finset.range N₀, -|harmSum a c n| by rw [Finset.sum_neg_distrib]]
        refine Finset.sum_le_sum (fun n _ => ?_)
        by_cases hn2 : 2 ≤ n
        · have h0 := Part3.inv_rpow_sub_nonneg hn2 hδ
          have h1 := Part3.inv_rpow_sub_le_one hn2 hδ
          calc
            -|harmSum a c n| = -|harmSum a c n| * 1 := by ring
            _ ≤ -|harmSum a c n| * (w n - w (n + 1)) := by nlinarith [abs_nonneg (harmSum a c n)]
            _ ≤ harmSum a c n * (w n - w (n + 1)) :=
              mul_le_mul_of_nonneg_right (neg_abs_le _) h0
        · have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · simp [Part3.harmSum_zero]
          · simp [Part3.harmSum_one]
      linarith
    have hlhs_lim : Tendsto (fun N : ℕ => harmSum a c N * w N - M) atTop (nhds (-M)) := by
      simpa using (Part3.tendsto_harmSum_mul_inv_rpow a c hδ).sub_const M
    have hle : -M ≤ dirichletSign a c δ := le_of_tendsto_of_tendsto hlhs_lim hsum_lim hbound
    linarith

/-! ### Main Theorem 2: `psiFunc_eq_blockWeight_sum` -/

theorem psiFunc_eq_blockWeight_sum (v : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => v - ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v)
      Filter.atTop (nhds (psiFunc v)) := by
  have hrew : (fun N : ℕ => v - ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v) =
      (fun N : ℕ =>
        (v - (∑ j ∈ Finset.range N, Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - v)))
          + (∑ m ∈ Finset.range N, (1 - Real.exp (-Real.exp (-((m : ℝ)) - v)))))
        + (N : ℝ) * Real.exp (-Real.exp (((N + 1 : ℕ) : ℝ) - v))
        - (N : ℝ) * (1 - Real.exp (-Real.exp (-((N : ℝ)) - v)))) := by
    funext N
    rw [Part3.blockWeight_sum_identity v N]
    ring
  rw [hrew]
  have hpos_lim := (Part3.summable_psi_pos v).hasSum.tendsto_sum_nat
  have hneg_lim := (Part3.summable_psi_neg v).hasSum.tendsto_sum_nat
  have hbd1 : Tendsto
      (fun N : ℕ => (N : ℝ) * Real.exp (-Real.exp (((N + 1 : ℕ) : ℝ) - v)))
      atTop (nhds 0) := by
    set r : ℝ := Real.exp (-Real.exp (-v))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos (-v)))
    have hdom : Tendsto (fun N : ℕ => r * ((N : ℝ) * r ^ N)) atTop (nhds 0) := by
      simpa using (Part3.tendsto_nat_mul_pow_of_lt_one hr0 hr1).const_mul r
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) hdom
    calc
      (N : ℝ) * Real.exp (-Real.exp (((N + 1 : ℕ) : ℝ) - v))
        ≤ (N : ℝ) * r ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (Part3.exp_neg_exp_le_pow v N) (Nat.cast_nonneg N)
      _ = r * ((N : ℝ) * r ^ N) := by rw [pow_succ']; ring
  have hbd2 : Tendsto
      (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-Real.exp (-((N : ℝ)) - v))))
      atTop (nhds 0) := by
    have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hdom : Tendsto
        (fun N : ℕ => Real.exp (-v) * ((N : ℝ) * (Real.exp (-1)) ^ N)) atTop (nhds 0) := by
      simpa using (Part3.tendsto_nat_mul_pow_of_lt_one hr0 hr1).const_mul (Real.exp (-v))
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hdom
    · have : Real.exp (-Real.exp (-((N : ℝ)) - v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
      exact mul_nonneg (Nat.cast_nonneg N) (by linarith)
    · calc
        (N : ℝ) * (1 - Real.exp (-Real.exp (-((N : ℝ)) - v)))
          ≤ (N : ℝ) * (Real.exp (-v) * (Real.exp (-1)) ^ N) :=
            mul_le_mul_of_nonneg_left (Part3.one_sub_exp_neg_exp_le v N) (Nat.cast_nonneg N)
        _ = Real.exp (-v) * ((N : ℝ) * (Real.exp (-1)) ^ N) := by ring
  have hmain := (((tendsto_const_nhds (x := v)).sub hpos_lim).add hneg_lim).add hbd1 |>.sub hbd2
  simpa [psiFunc] using hmain

/-! ### Main Theorem 3: `psiFunc_gap` -/

theorem psiFunc_gap :
    (1 : ℝ) / 10000 < psiFunc (4 / 5) - psiFunc (3 / 10) := by
  -- Step 1: Pin r = exp(-1/10)
  set r : ℝ := Real.exp (-(1 / 10 : ℝ))
  have hr : (4524187 : ℝ) / 5000000 ≤ r ∧ r ≤ 72387 / 80000 := by
    constructor
    · have h := Part3.deg5_le_exp_neg (by norm_num : (0 : ℝ) ≤ 1 / 10)
      norm_num at h
      linarith
    · have h := Part3.exp_neg_le_deg6 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      norm_num at h
      linarith
  -- Step 2: Powers of r = exp(-1/10)
  have hr2 : (8187307 : ℝ) / 10000000 ≤ r ^ 2 ∧ r ^ 2 ≤ 818731 / 1000000 := by
    simpa [sq] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hr hr
      (by norm_num) (by norm_num)
  have hr3 : (7408181 : ℝ) / 10000000 ≤ r ^ 3 ∧ r ^ 3 ≤ 3704093 / 5000000 := by
    simpa [pow_succ'] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hr hr2
      (by norm_num) (by norm_num)
  have hr4 : (6703199 : ℝ) / 10000000 ≤ r ^ 4 ∧ r ^ 4 ≤ 1340641 / 2000000 := by
    simpa [show r ^ 4 = r ^ 2 * r ^ 2 by ring] using
      Part3.mul_Icc_bound (by norm_num) (by norm_num) hr2 hr2 (by norm_num) (by norm_num)
  have hr5 : (1213061 : ℝ) / 2000000 ≤ r ^ 5 ∧ r ^ 5 ≤ 189541 / 312500 := by
    simpa [show r ^ 5 = r ^ 2 * r ^ 3 by ring] using
      Part3.mul_Icc_bound (by norm_num) (by norm_num) hr2 hr3 (by norm_num) (by norm_num)
  have hr7 : (4965851 : ℝ) / 10000000 ≤ r ^ 7 ∧ r ^ 7 ≤ 4965859 / 10000000 := by
    simpa [show r ^ 7 = r ^ 3 * r ^ 4 by ring] using
      Part3.mul_Icc_bound (by norm_num) (by norm_num) hr3 hr4 (by norm_num) (by norm_num)
  have hr8 : (4493287 : ℝ) / 10000000 ≤ r ^ 8 ∧ r ^ 8 ≤ 280831 / 625000 := by
    simpa [show r ^ 8 = r ^ 4 * r ^ 4 by ring] using
      Part3.mul_Icc_bound (by norm_num) (by norm_num) hr4 hr4 (by norm_num) (by norm_num)
  have hr10 : (459849 : ℝ) / 1250000 ≤ r ^ 10 ∧ r ^ 10 ≤ 3678801 / 10000000 := by
    simpa [show r ^ 10 = r ^ 5 * r ^ 5 by ring] using
      Part3.mul_Icc_bound (by norm_num) (by norm_num) hr5 hr5 (by norm_num) (by norm_num)
  -- Powers of r^10 = exp(-1), r^8 = exp(-4/5), r^3 = exp(-3/10)
  have hp10_2 : (1353351 : ℝ) / 10000000 ≤ (r ^ 10) ^ 2 ∧ (r ^ 10) ^ 2 ≤ 676679 / 5000000 := by
    simpa [sq] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hr10 hr10
      (by norm_num) (by norm_num)
  have hp10_3 : (497869 : ℝ) / 10000000 ≤ (r ^ 10) ^ 3 ∧ (r ^ 10) ^ 3 ≤ 248937 / 5000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp10_2 hr10
      (by norm_num) (by norm_num)
  have hp10_4 : (36631 : ℝ) / 2000000 ≤ (r ^ 10) ^ 4 ∧ (r ^ 10) ^ 4 ≤ 91579 / 5000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp10_3 hr10
      (by norm_num) (by norm_num)
  have hp10_5 : (33689 : ℝ) / 5000000 ≤ (r ^ 10) ^ 5 ∧ (r ^ 10) ^ 5 ≤ 67381 / 10000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp10_4 hr10
      (by norm_num) (by norm_num)
  have hp10_6 : (12393 : ℝ) / 5000000 ≤ (r ^ 10) ^ 6 ∧ (r ^ 10) ^ 6 ≤ 24789 / 10000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp10_5 hr10
      (by norm_num) (by norm_num)
  have hp10_7 : (4559 : ℝ) / 5000000 ≤ (r ^ 10) ^ 7 ∧ (r ^ 10) ^ 7 ≤ 57 / 62500 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp10_6 hr10
      (by norm_num) (by norm_num)
  have hp8_2 : (1009481 : ℝ) / 5000000 ≤ (r ^ 8) ^ 2 ∧ (r ^ 8) ^ 2 ≤ 2018971 / 10000000 := by
    simpa [sq] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hr8 hr8
      (by norm_num) (by norm_num)
  have hp8_3 : (907177 : ℝ) / 10000000 ≤ (r ^ 8) ^ 3 ∧ (r ^ 8) ^ 3 ≤ 56699 / 625000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp8_2 hr8
      (by norm_num) (by norm_num)
  have hp8_4 : (20381 : ℝ) / 500000 ≤ (r ^ 8) ^ 4 ∧ (r ^ 8) ^ 4 ≤ 3261 / 80000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp8_3 hr8
      (by norm_num) (by norm_num)
  have hp8_5 : (36631 : ℝ) / 2000000 ≤ (r ^ 8) ^ 5 ∧ (r ^ 8) ^ 5 ≤ 91579 / 5000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp8_4 hr8
      (by norm_num) (by norm_num)
  have hp8_6 : (10287 : ℝ) / 1250000 ≤ (r ^ 8) ^ 6 ∧ (r ^ 8) ^ 6 ≤ 82299 / 10000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp8_5 hr8
      (by norm_num) (by norm_num)
  have hp3_2 : (2744057 : ℝ) / 5000000 ≤ (r ^ 3) ^ 2 ∧ (r ^ 3) ^ 2 ≤ 2744061 / 5000000 := by
    simpa [sq] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hr3 hr3
      (by norm_num) (by norm_num)
  have hp3_3 : (2032847 : ℝ) / 5000000 ≤ (r ^ 3) ^ 3 ∧ (r ^ 3) ^ 3 ≤ 4065703 / 10000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp3_2 hr3
      (by norm_num) (by norm_num)
  have hp3_4 : (3011939 : ℝ) / 10000000 ≤ (r ^ 3) ^ 4 ∧ (r ^ 3) ^ 4 ≤ 3011949 / 10000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp3_3 hr3
      (by norm_num) (by norm_num)
  have hp3_5 : (1115649 : ℝ) / 5000000 ≤ (r ^ 3) ^ 5 ∧ (r ^ 3) ^ 5 ≤ 557827 / 2500000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp3_4 hr3
      (by norm_num) (by norm_num)
  have hp3_6 : (330597 : ℝ) / 2000000 ≤ (r ^ 3) ^ 6 ∧ (r ^ 3) ^ 6 ≤ 330599 / 2000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp3_5 hr3
      (by norm_num) (by norm_num)
  have hp3_7 : (1224561 : ℝ) / 10000000 ≤ (r ^ 3) ^ 7 ∧ (r ^ 3) ^ 7 ≤ 122457 / 1000000 := by
    simpa [pow_succ] using Part3.mul_Icc_bound (by norm_num) (by norm_num) hp3_6 hr3
      (by norm_num) (by norm_num)
  -- Identify exponentials as powers of r
  have hre : ∀ (m : ℕ), Real.exp (-((m : ℝ) / 10)) = r ^ m := by
    intro m
    simp only [r, ← Real.exp_nat_mul]
    congr 1
    ring
  have h_e1 : Real.exp (-1) = r ^ 10 := by simpa using hre 10
  have h_e2 : Real.exp (-2) = (r ^ 10) ^ 2 := by
    rw [← pow_mul]; simpa [show (20 : ℝ) / 10 = 2 by norm_num] using hre 20
  have h_e3 : Real.exp (-3) = (r ^ 10) ^ 3 := by
    rw [← pow_mul]; simpa [show (30 : ℝ) / 10 = 3 by norm_num] using hre 30
  have h_e4 : Real.exp (-4) = (r ^ 10) ^ 4 := by
    rw [← pow_mul]; simpa [show (40 : ℝ) / 10 = 4 by norm_num] using hre 40
  have h_e5 : Real.exp (-5) = (r ^ 10) ^ 5 := by
    rw [← pow_mul]; simpa [show (50 : ℝ) / 10 = 5 by norm_num] using hre 50
  have h_e6 : Real.exp (-6) = (r ^ 10) ^ 6 := by
    rw [← pow_mul]; simpa [show (60 : ℝ) / 10 = 6 by norm_num] using hre 60
  have h_e7 : Real.exp (-7) = (r ^ 10) ^ 7 := by
    rw [← pow_mul]; simpa [show (70 : ℝ) / 10 = 7 by norm_num] using hre 70
  have h_08_1 : Real.exp (-(4 / 5 : ℝ)) = r ^ 8 := by
    simpa [show (8 : ℝ) / 10 = 4 / 5 by norm_num] using hre 8
  have h_08_2 : Real.exp (-2 * (4 / 5 : ℝ)) = (r ^ 8) ^ 2 := by
    rw [← pow_mul]; simpa [show -((16 : ℝ) / 10) = -2 * (4 / 5) by norm_num] using hre 16
  have h_08_3 : Real.exp (-3 * (4 / 5 : ℝ)) = (r ^ 8) ^ 3 := by
    rw [← pow_mul]; simpa [show -((24 : ℝ) / 10) = -3 * (4 / 5) by norm_num] using hre 24
  have h_08_4 : Real.exp (-4 * (4 / 5 : ℝ)) = (r ^ 8) ^ 4 := by
    rw [← pow_mul]; simpa [show -((32 : ℝ) / 10) = -4 * (4 / 5) by norm_num] using hre 32
  have h_08_5 : Real.exp (-5 * (4 / 5 : ℝ)) = (r ^ 8) ^ 5 := by
    rw [← pow_mul]; simpa [show -((40 : ℝ) / 10) = -5 * (4 / 5) by norm_num] using hre 40
  have h_08_6 : Real.exp (-6 * (4 / 5 : ℝ)) = (r ^ 8) ^ 6 := by
    rw [← pow_mul]; simpa [show -((48 : ℝ) / 10) = -6 * (4 / 5) by norm_num] using hre 48
  have h_03_1 : Real.exp (-(3 / 10 : ℝ)) = r ^ 3 := by
    simpa using hre 3
  have h_03_2 : Real.exp (-2 * (3 / 10 : ℝ)) = (r ^ 3) ^ 2 := by
    rw [← pow_mul]; simpa [show -((6 : ℝ) / 10) = -2 * (3 / 10) by norm_num] using hre 6
  have h_03_3 : Real.exp (-3 * (3 / 10 : ℝ)) = (r ^ 3) ^ 3 := by
    rw [← pow_mul]; simpa [show -((9 : ℝ) / 10) = -3 * (3 / 10) by norm_num] using hre 9
  have h_03_4 : Real.exp (-4 * (3 / 10 : ℝ)) = (r ^ 3) ^ 4 := by
    rw [← pow_mul]; simpa [show -((12 : ℝ) / 10) = -4 * (3 / 10) by norm_num] using hre 12
  have h_03_5 : Real.exp (-5 * (3 / 10 : ℝ)) = (r ^ 3) ^ 5 := by
    rw [← pow_mul]; simpa [show -((15 : ℝ) / 10) = -5 * (3 / 10) by norm_num] using hre 15
  have h_03_6 : Real.exp (-6 * (3 / 10 : ℝ)) = (r ^ 3) ^ 6 := by
    rw [← pow_mul]; simpa [show -((18 : ℝ) / 10) = -6 * (3 / 10) by norm_num] using hre 18
  have h_03_7 : Real.exp (-7 * (3 / 10 : ℝ)) = (r ^ 3) ^ 7 := by
    rw [← pow_mul]; simpa [show -((21 : ℝ) / 10) = -7 * (3 / 10) by norm_num] using hre 21
  -- Step 3: Bounds on the 6 + 7 geometric ratios for the negative sums
  have hn08_1 : (710827 : ℝ) / 1000000 ≤ r ^ 8 / (1 - r ^ 10) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hr8.1 hr10.1 (by linarith only [hr10.2]) (by norm_num)
  have hn08_2 : (r ^ 8) ^ 2 / (1 - (r ^ 10) ^ 2) ≤ 116749 / 500000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp8_2.2 hp10_2.2 (by norm_num)
  have hn08_3 : (9547 : ℝ) / 100000 ≤ (r ^ 8) ^ 3 / (1 - (r ^ 10) ^ 3) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hp8_3.1 hp10_3.1 (by linarith only [hp10_3.2]) (by norm_num)
  have hn08_4 : (r ^ 8) ^ 4 / (1 - (r ^ 10) ^ 4) ≤ 10381 / 250000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp8_4.2 hp10_4.2 (by norm_num)
  have hn08_5 : (18439 : ℝ) / 1000000 ≤ (r ^ 8) ^ 5 / (1 - (r ^ 10) ^ 5) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hp8_5.1 hp10_5.1 (by linarith only [hp10_5.2]) (by norm_num)
  have hn08_6 : (r ^ 8) ^ 6 / (1 - (r ^ 10) ^ 6) ≤ 8251 / 1000000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp8_6.2 hp10_6.2 (by norm_num)
  have hneg08_lb : (710827 : ℝ) / 1000000 - (1 / 2) * (116749 / 500000) +
      (1 / 6) * (9547 / 100000) - (1 / 24) * (10381 / 250000) +
      (1 / 120) * (18439 / 1000000) - (1 / 720) * (8251 / 1000000) ≤
      ∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - 4 / 5))) := by
    have h := Part3.psi_neg_tsum_ge_deg6 (4 / 5)
    rw [h_08_1, h_08_2, h_08_3, h_08_4, h_08_5, h_08_6,
      h_e1, h_e2, h_e3, h_e4, h_e5, h_e6] at h
    linarith only [h, hn08_1, hn08_2, hn08_3, hn08_4, hn08_5, hn08_6]
  have hn03_1 : r ^ 3 / (1 - r ^ 10) ≤ 1171959 / 1000000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hr3.2 hr10.2 (by norm_num)
  have hn03_2 : (634709 : ℝ) / 1000000 ≤ (r ^ 3) ^ 2 / (1 - (r ^ 10) ^ 2) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hp3_2.1 hp10_2.1 (by linarith only [hp10_2.2]) (by norm_num)
  have hn03_3 : (r ^ 3) ^ 3 / (1 - (r ^ 10) ^ 3) ≤ 427873 / 1000000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp3_3.2 hp10_3.2 (by norm_num)
  have hn03_4 : (306813 : ℝ) / 1000000 ≤ (r ^ 3) ^ 4 / (1 - (r ^ 10) ^ 4) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hp3_4.1 hp10_4.1 (by linarith only [hp10_4.2]) (by norm_num)
  have hn03_5 : (r ^ 3) ^ 5 / (1 - (r ^ 10) ^ 5) ≤ 44929 / 200000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp3_5.2 hp10_5.2 (by norm_num)
  have hn03_6 : (165709 : ℝ) / 1000000 ≤ (r ^ 3) ^ 6 / (1 - (r ^ 10) ^ 6) :=
    Part3.geom_ratio_lb (by norm_num) (by norm_num) hp3_6.1 hp10_6.1 (by linarith only [hp10_6.2]) (by norm_num)
  have hn03_7 : (r ^ 3) ^ 7 / (1 - (r ^ 10) ^ 7) ≤ 122569 / 1000000 :=
    Part3.geom_ratio_ub (by positivity) (by norm_num) hp3_7.2 hp10_7.2 (by norm_num)
  have hneg03_ub : (∑' m : ℕ, (1 - Real.exp (-Real.exp (-(m : ℝ) - 3 / 10)))) ≤
      (1171959 : ℝ) / 1000000 - (1 / 2) * (634709 / 1000000) +
      (1 / 6) * (427873 / 1000000) - (1 / 24) * (306813 / 1000000) +
      (1 / 120) * (44929 / 200000) - (1 / 720) * (165709 / 1000000) +
      (1 / 5040) * (122569 / 1000000) := by
    have h := Part3.psi_neg_tsum_le_deg7 (3 / 10)
    rw [h_03_1, h_03_2, h_03_3, h_03_4, h_03_5, h_03_6, h_03_7,
      h_e1, h_e2, h_e3, h_e4, h_e5, h_e6, h_e7] at h
    linarith only [h, hn03_1, hn03_2, hn03_3, hn03_4, hn03_5, hn03_6, hn03_7]
  -- Step 4: Bounds on the 5 positive-exponent double exponentials
  have hx02 : (610701 : ℝ) / 500000 ≤ Real.exp (1 - 4 / 5) := by
    have hmul : Real.exp (1 - 4 / 5) * r ^ 2 = 1 := by
      rw [← hre 2, ← Real.exp_add]; norm_num
    exact Part3.inv_lb (Real.exp_pos _) hmul hr2.2 (by norm_num)
  have hx12 : (3320109 : ℝ) / 1000000 ≤ Real.exp (2 - 4 / 5) := by
    have hmul : Real.exp (2 - 4 / 5) * (r ^ 10 * r ^ 2) = 1 := by
      rw [← hre 10, ← hre 2, ← Real.exp_add, ← Real.exp_add]; norm_num
    have hprod : r ^ 10 * r ^ 2 ≤ (3678801 / 10000000) * (818731 / 1000000) :=
      mul_le_mul hr10.2 hr2.2 (by positivity) (by norm_num)
    exact Part3.inv_lb (Real.exp_pos _) hmul hprod (by norm_num)
  have hx22 : (564061 : ℝ) / 62500 ≤ Real.exp (3 - 4 / 5) := by
    have hmul : Real.exp (3 - 4 / 5) * ((r ^ 10) ^ 2 * r ^ 2) = 1 := by
      rw [← h_e2, ← hre 2, ← Real.exp_add, ← Real.exp_add]; norm_num
    have hprod : (r ^ 10) ^ 2 * r ^ 2 ≤ (676679 / 5000000) * (818731 / 1000000) :=
      mul_le_mul hp10_2.2 hr2.2 (by positivity) (by norm_num)
    exact Part3.inv_lb (Real.exp_pos _) hmul hprod (by norm_num)
  have hx07 : Real.exp (1 - 3 / 10) ≤ 1006877 / 500000 := by
    have hmul : Real.exp (1 - 3 / 10) * r ^ 7 = 1 := by
      rw [← hre 7, ← Real.exp_add]; norm_num
    exact Part3.inv_ub (Real.exp_pos _) hmul (by norm_num) hr7.1 (by norm_num)
  have hx17 : Real.exp (2 - 3 / 10) ≤ 2736977 / 500000 := by
    have hmul : Real.exp (2 - 3 / 10) * (r ^ 10 * r ^ 7) = 1 := by
      rw [← hre 10, ← hre 7, ← Real.exp_add, ← Real.exp_add]; norm_num
    have hprod : (459849 / 1250000) * (4965851 / 10000000) ≤ r ^ 10 * r ^ 7 :=
      mul_le_mul hr10.1 hr7.1 (by norm_num) (by positivity)
    exact Part3.inv_ub (Real.exp_pos _) hmul (by norm_num) hprod (by norm_num)
  have he02 : Real.exp (-Real.exp (1 - 4 / 5)) ≤ 2948169 / 10000000 :=
    Part3.exp_neg_ub_pow4 (b0 := 1842163 / 2500000) (b1 := 678713 / 1250000)
      (by norm_num) hx02 (by norm_num) (by norm_num) (by norm_num)
  have he12 : Real.exp (-Real.exp (2 - 4 / 5)) ≤ 90373 / 2500000 :=
    Part3.exp_neg_ub_pow8 (b0 := 6603317 / 10000000) (b1 := 218019 / 500000)
      (b2 := 475323 / 2500000) (by norm_num) hx12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he22 : Real.exp (-Real.exp (3 - 4 / 5)) ≤ 1219 / 10000000 :=
    Part3.exp_neg_ub_pow16_deg4 (b0 := 2846643 / 5000000) (b1 := 3241351 / 10000000)
      (b2 := 262659 / 2500000) (b3 := 6899 / 625000) (by norm_num) hx22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he07 : (1334863 : ℝ) / 10000000 ≤ Real.exp (-Real.exp (1 - 3 / 10)) :=
    Part3.exp_neg_lb_pow4 (b0 := 1208897 / 2000000) (b1 := 3653579 / 10000000)
      (by norm_num) hx07 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he17 : (41943 : ℝ) / 10000000 ≤ Real.exp (-Real.exp (2 - 3 / 10)) :=
    Part3.exp_neg_lb_pow16_deg5 (b0 := 7102593 / 10000000) (b1 := 2522341 / 5000000)
      (b2 := 2544881 / 10000000) (b3 := 647641 / 10000000) (by norm_num) hx17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  -- Step 5: Tail bound for j >= 3 at v = 4/5, and dropping j >= 2 at v = 3/10
  have hpos08_ub : (∑' j : ℕ, Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - 4 / 5))) ≤
      (2948169 : ℝ) / 10000000 + 90373 / 2500000 + 1219 / 10000000 + 1 / 1000000 := by
    rw [← (Part3.summable_psi_pos (4 / 5)).sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have htail : (∑' k : ℕ, Real.exp (-Real.exp (((k + 3 + 1 : ℕ) : ℝ) - 4 / 5))) ≤ 1 / 1000000 := by
      have hexp32 : (18 : ℝ) ≤ Real.exp (4 - 4 / 5) := by
        have hmul : Real.exp (4 - 4 / 5) * ((r ^ 10) ^ 3 * r ^ 2) = 1 := by
          rw [← h_e3, ← hre 2, ← Real.exp_add, ← Real.exp_add]; norm_num
        have hprod : (r ^ 10) ^ 3 * r ^ 2 ≤ (248937 / 5000000) * (818731 / 1000000) :=
          mul_le_mul hp10_3.2 hr2.2 (by positivity) (by norm_num)
        exact Part3.inv_lb (Real.exp_pos _) hmul hprod (by norm_num)
      have he18 : Real.exp (-18) ≤ (2 / 5 : ℝ) ^ 18 := by
        rw [show (-18 : ℝ) = ((18 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
        have hr10_le : Real.exp (-1) ≤ 2 / 5 := by rw [h_e1]; linarith only [hr10.2]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hr10_le 18
      have hterm : ∀ k : ℕ,
          Real.exp (-Real.exp (((k + 3 + 1 : ℕ) : ℝ) - 4 / 5)) ≤
            ((2 / 5 : ℝ) ^ 18) * ((2 / 5 : ℝ) ^ 18) ^ k := by
        intro k
        have harg : (18 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ Real.exp (((k + 3 + 1 : ℕ) : ℝ) - 4 / 5) := by
          have hsplit : Real.exp (((k + 3 + 1 : ℕ) : ℝ) - 4 / 5) =
              Real.exp (4 - 4 / 5) * Real.exp (k : ℝ) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hsplit]
          have hk : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := by
            push_cast; exact Real.add_one_le_exp (k : ℝ)
          exact mul_le_mul hexp32 hk (Nat.cast_nonneg _) (Real.exp_pos _).le
        calc
          Real.exp (-Real.exp (((k + 3 + 1 : ℕ) : ℝ) - 4 / 5))
            ≤ Real.exp (-(18 * ((k + 1 : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith only [harg])
          _ = (Real.exp (-18)) ^ (k + 1) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ ((2 / 5 : ℝ) ^ 18) ^ (k + 1) :=
              pow_le_pow_left₀ (Real.exp_pos _).le he18 (k + 1)
          _ = ((2 / 5 : ℝ) ^ 18) * ((2 / 5 : ℝ) ^ 18) ^ k := by rw [pow_succ']
      have hgeom : Summable (fun k : ℕ => ((2 / 5 : ℝ) ^ 18) * ((2 / 5 : ℝ) ^ 18) ^ k) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      have hsum_le := Summable.tsum_le_tsum hterm
        ((Part3.summable_psi_pos (4 / 5)).comp_injective (add_left_injective 3)) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hsum_le
      have hnum : ((2 / 5 : ℝ) ^ 18) * (1 - (2 / 5 : ℝ) ^ 18)⁻¹ ≤ 1 / 1000000 := by norm_num
      exact le_trans hsum_le hnum
    norm_num at he02 he12 he22 htail ⊢
    linarith only [he02, he12, he22, htail]
  have hpos03_lb : (1334863 : ℝ) / 10000000 + 41943 / 10000000 ≤
      ∑' j : ℕ, Real.exp (-Real.exp (((j + 1 : ℕ) : ℝ) - 3 / 10)) := by
    rw [← (Part3.summable_psi_pos (3 / 10)).sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have htail_nonneg : 0 ≤ ∑' k : ℕ, Real.exp (-Real.exp (((k + 2 + 1 : ℕ) : ℝ) - 3 / 10)) :=
      tsum_nonneg (fun _ => (Real.exp_pos _).le)
    norm_num at he07 he17 htail_nonneg ⊢
    linarith only [he07, he17, htail_nonneg]
  -- Step 6: Combine all bounds!
  unfold psiFunc
  linarith only [hpos08_ub, hpos03_lb, hneg08_lb, hneg03_ub]

/-! ### Main Theorem 4: `exists_indicator_poly_sandwich` -/

theorem exists_indicator_poly_sandwich (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (pLo pHi : Fin D → ℝ),
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) ≤
          (if Real.exp (-1) ≤ u ∧ u < Real.exp (-Real.exp (-1)) then (1 : ℝ) else 0)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        (if Real.exp (-1) ≤ u ∧ u < Real.exp (-Real.exp (-1)) then (1 : ℝ) else 0) ≤
          (∑ m : Fin D, pHi m * u ^ (m.1 + 1))) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ B : ℕ,
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          |(j : ℝ)| *
            (∫ w in Set.Ioi (0 : ℝ),
              Real.exp (-w) *
                ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
                 (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)))) ≤ ε) := by
  set a : ℝ := Real.exp (-1)
  set b : ℝ := Real.exp (-Real.exp (-1))
  obtain ⟨ha1, ha2⟩ := Part3.exp_neg_one_bounds
  obtain ⟨hb1, hb2⟩ := Part3.exp_neg_exp_neg_one_bounds
  set η : ℝ := min (1 / 16) (ε / 30000)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_leε : η ≤ ε / 30000 := min_le_right _ _
  set δ : ℝ := ε / 200
  have hδ_pos : 0 < δ := by positivity
  -- Continuous piecewise-linear sandwich functions fLo <= indicator <= fHi
  let fLo : ℝ → ℝ := fun u => min (Part3.ramp a (a + η) u) (1 - Part3.ramp (b - η) b u)
  let fHi : ℝ → ℝ := fun u => min (Part3.ramp (a - η) a u) (1 - Part3.ramp b (b + η) u)
  let Wsafe : ℝ → ℝ := fun u => max (1 / 1000) (u * (1 - u) ^ 2)
  let gLo : ℝ → ℝ := fun u => fLo u / Wsafe u
  let gHi : ℝ → ℝ := fun u => fHi u / Wsafe u
  have hWsafe_pos : ∀ u : ℝ, 0 < Wsafe u := fun u => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hWsafe_eq : ∀ u : ℝ, a - η ≤ u → u ≤ b + η → Wsafe u = u * (1 - u) ^ 2 := by
    intro u hu1 hu2
    apply max_eq_right
    have h1 : (1 / 4 : ℝ) ≤ u := by linarith
    have h2 : (1 / 8 : ℝ) ≤ 1 - u := by linarith
    nlinarith [sq_nonneg (1 - u)]
  have hfLo_zero : ∀ u : ℝ, (u ≤ a ∨ b ≤ u) → fLo u = 0 := by
    intro u hu
    rcases hu with hle | hge
    · have hr := Part3.ramp_eq_zero (by linarith : a < a + η) hle
      have h1 : 0 ≤ 1 - Part3.ramp (b - η) b u := by linarith [Part3.ramp_le_one (b - η) b u]
      simp [fLo, hr, min_eq_left h1]
    · have hr := Part3.ramp_eq_one (by linarith : b - η < b) hge
      have h1 : 0 ≤ Part3.ramp a (a + η) u := Part3.ramp_nonneg _ _ _
      simp [fLo, hr, min_eq_right h1]
  have hfHi_zero : ∀ u : ℝ, (u ≤ a - η ∨ b + η ≤ u) → fHi u = 0 := by
    intro u hu
    rcases hu with hle | hge
    · have hr := Part3.ramp_eq_zero (by linarith : a - η < a) hle
      have h1 : 0 ≤ 1 - Part3.ramp b (b + η) u := by linarith [Part3.ramp_le_one b (b + η) u]
      simp [fHi, hr, min_eq_left h1]
    · have hr := Part3.ramp_eq_one (by linarith : b < b + η) hge
      have h1 : 0 ≤ Part3.ramp (a - η) a u := Part3.ramp_nonneg _ _ _
      simp [fHi, hr, min_eq_right h1]
  have hfLo_eq : ∀ u : ℝ, u * (1 - u) ^ 2 * gLo u = fLo u := by
    intro u
    by_cases h : a - η ≤ u ∧ u ≤ b + η
    · simp only [gLo, hWsafe_eq u h.1 h.2]
      have hpos : 0 < u * (1 - u) ^ 2 := by
        rw [← hWsafe_eq u h.1 h.2]; exact hWsafe_pos u
      exact mul_div_cancel₀ _ hpos.ne'
    · have hzero : fLo u = 0 := hfLo_zero u (by
        by_contra hc; push Not at hc; exact h ⟨by linarith, by linarith⟩)
      simp [gLo, hzero]
  have hfHi_eq : ∀ u : ℝ, u * (1 - u) ^ 2 * gHi u = fHi u := by
    intro u
    by_cases h : a - η ≤ u ∧ u ≤ b + η
    · simp only [gHi, hWsafe_eq u h.1 h.2]
      have hpos : 0 < u * (1 - u) ^ 2 := by
        rw [← hWsafe_eq u h.1 h.2]; exact hWsafe_pos u
      exact mul_div_cancel₀ _ hpos.ne'
    · have hzero : fHi u = 0 := hfHi_zero u (by
        by_contra hc; push Not at hc; exact h ⟨by linarith, by linarith⟩)
      simp [gHi, hzero]
  have hcont_Wsafe : Continuous Wsafe := by
    unfold Wsafe
    fun_prop
  have hcont_gLo : Continuous gLo := by
    refine Continuous.div ?_ hcont_Wsafe (fun u => (hWsafe_pos u).ne')
    exact (Part3.continuous_ramp _ _).min (continuous_const.sub (Part3.continuous_ramp _ _))
  have hcont_gHi : Continuous gHi := by
    refine Continuous.div ?_ hcont_Wsafe (fun u => (hWsafe_pos u).ne')
    exact (Part3.continuous_ramp _ _).min (continuous_const.sub (Part3.continuous_ramp _ _))
  -- Apply Weierstrass approximation on [0, 1]
  obtain ⟨qLo, hqLo⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u => gLo u - δ)
    (hcont_gLo.sub continuous_const).continuousOn δ hδ_pos
  obtain ⟨qHi, hqHi⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u => gHi u + δ)
    (hcont_gHi.add continuous_const).continuousOn δ hδ_pos
  let PLo : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) ^ 2 * qLo
  let PHi : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) ^ 2 * qHi
  let D : ℕ := max PLo.natDegree PHi.natDegree + 1
  let pLo : Fin D → ℝ := fun m => PLo.coeff (m.1 + 1)
  let pHi : Fin D → ℝ := fun m => PHi.coeff (m.1 + 1)
  have hPLo_eval : ∀ u : ℝ, (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) =
      u * (1 - u) ^ 2 * qLo.eval u := by
    intro u
    have hdeg : PLo.natDegree < D + 1 := by omega
    have h0 : PLo.coeff 0 = 0 := by
      rw [show PLo = Polynomial.X * ((1 - Polynomial.X) ^ 2 * qLo) by ring]
      exact Polynomial.coeff_X_mul_zero _
    have hsum : PLo.eval u = ∑ m : Fin D, pLo m * u ^ (m.1 + 1) := by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ', h0, zero_mul, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k => PLo.coeff (k + 1) * u ^ (k + 1)) D]
    rw [← hsum]
    simp [PLo]
  have hPHi_eval : ∀ u : ℝ, (∑ m : Fin D, pHi m * u ^ (m.1 + 1)) =
      u * (1 - u) ^ 2 * qHi.eval u := by
    intro u
    have hdeg : PHi.natDegree < D + 1 := by omega
    have h0 : PHi.coeff 0 = 0 := by
      rw [show PHi = Polynomial.X * ((1 - Polynomial.X) ^ 2 * qHi) by ring]
      exact Polynomial.coeff_X_mul_zero _
    have hsum : PHi.eval u = ∑ m : Fin D, pHi m * u ^ (m.1 + 1) := by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ', h0, zero_mul, add_zero,
        ← Fin.sum_univ_eq_sum_range (fun k => PHi.coeff (k + 1) * u ^ (k + 1)) D]
    rw [← hsum]
    simp [PHi]
  refine ⟨D, pLo, pHi, ?_, ?_, ?_⟩
  · -- Lower bound on [0, 1]
    intro u hu
    rw [hPLo_eval u]
    have hq : qLo.eval u ≤ gLo u := by
      have h := (abs_lt.mp (hqLo u hu)).2
      linarith
    have hW : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu.1 (sq_nonneg _)
    have h1 : u * (1 - u) ^ 2 * qLo.eval u ≤ fLo u := by
      calc
        u * (1 - u) ^ 2 * qLo.eval u ≤ u * (1 - u) ^ 2 * gLo u :=
          mul_le_mul_of_nonneg_left hq hW
        _ = fLo u := hfLo_eq u
    have h2 : fLo u ≤ (if a ≤ u ∧ u < b then (1 : ℝ) else 0) := by
      split_ifs with h
      · exact le_trans (min_le_left _ _) (Part3.ramp_le_one _ _ _)
      · have hzero : u ≤ a ∨ b ≤ u := by
          by_contra hc; push Not at hc; exact h ⟨hc.1.le, hc.2⟩
        rw [hfLo_zero u hzero]
    exact le_trans h1 h2
  · -- Upper bound on [0, 1]
    intro u hu
    rw [hPHi_eval u]
    have hq : gHi u ≤ qHi.eval u := by
      have h := (abs_lt.mp (hqHi u hu)).1
      linarith
    have hW : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu.1 (sq_nonneg _)
    have h1 : fHi u ≤ u * (1 - u) ^ 2 * qHi.eval u := by
      calc
        fHi u = u * (1 - u) ^ 2 * gHi u := (hfHi_eq u).symm
        _ ≤ u * (1 - u) ^ 2 * qHi.eval u := mul_le_mul_of_nonneg_left hq hW
    have h2 : (if a ≤ u ∧ u < b then (1 : ℝ) else 0) ≤ fHi u := by
      split_ifs with h
      · have hr1 := Part3.ramp_eq_one (by linarith : a - η < a) h.1
        have hr2 := Part3.ramp_eq_zero (by linarith : b < b + η) h.2.le
        simp [fHi, hr1, hr2]
      · exact le_min (Part3.ramp_nonneg _ _ _) (by linarith [Part3.ramp_le_one b (b + η) u])
    exact le_trans h2 h1
  · -- Weighted integral sum bound
    intro v hv B
    -- Pointwise upper bound on PHi(u) - PLo(u) for u in [0, 1]
    have hdiff_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∑ m : Fin D, pHi m * u ^ (m.1 + 1)) - (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) ≤
          4 * δ * (u * (1 - u) ^ 2) +
            (if a - η ≤ u ∧ u ≤ a + η then (1 : ℝ) else 0) +
            (if b - η ≤ u ∧ u ≤ b + η then (1 : ℝ) else 0) := by
      intro u hu
      rw [hPHi_eval u, hPLo_eval u]
      have hqH : qHi.eval u ≤ gHi u + 2 * δ := by
        have h := (abs_lt.mp (hqHi u hu)).2; linarith
      have hqL : gLo u - 2 * δ ≤ qLo.eval u := by
        have h := (abs_lt.mp (hqLo u hu)).1; linarith
      have hW : 0 ≤ u * (1 - u) ^ 2 := mul_nonneg hu.1 (sq_nonneg _)
      have h1 : u * (1 - u) ^ 2 * qHi.eval u - u * (1 - u) ^ 2 * qLo.eval u ≤
          (fHi u - fLo u) + 4 * δ * (u * (1 - u) ^ 2) := by
        calc
          u * (1 - u) ^ 2 * qHi.eval u - u * (1 - u) ^ 2 * qLo.eval u
            = u * (1 - u) ^ 2 * (qHi.eval u - qLo.eval u) := by ring
          _ ≤ u * (1 - u) ^ 2 * (gHi u - gLo u + 4 * δ) :=
              mul_le_mul_of_nonneg_left (by linarith) hW
          _ = u * (1 - u) ^ 2 * gHi u - u * (1 - u) ^ 2 * gLo u + 4 * δ * (u * (1 - u) ^ 2) := by ring
          _ = (fHi u - fLo u) + 4 * δ * (u * (1 - u) ^ 2) := by rw [hfHi_eq u, hfLo_eq u]
      have h2 : fHi u - fLo u ≤
          (if a - η ≤ u ∧ u ≤ a + η then (1 : ℝ) else 0) +
          (if b - η ≤ u ∧ u ≤ b + η then (1 : ℝ) else 0) := by
        have hfLo_nonneg : 0 ≤ fLo u :=
          le_min (Part3.ramp_nonneg _ _ _) (by linarith [Part3.ramp_le_one (b - η) b u])
        have hfHi_le1 : fHi u ≤ 1 := le_trans (min_le_left _ _) (Part3.ramp_le_one _ _ _)
        by_cases hA : a - η ≤ u ∧ u ≤ a + η
        · rw [if_pos hA]
          have : 0 ≤ (if b - η ≤ u ∧ u ≤ b + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · by_cases hB : b - η ≤ u ∧ u ≤ b + η
          · rw [if_neg hA, if_pos hB]
            linarith
          · have hzero : fHi u - fLo u = 0 := by
              by_cases h1 : u ≤ a - η
              · rw [hfHi_zero u (Or.inl h1), hfLo_zero u (Or.inl (by linarith))]; ring
              · by_cases h2 : b + η ≤ u
                · rw [hfHi_zero u (Or.inr h2), hfLo_zero u (Or.inr (by linarith))]; ring
                · have huA : a + η < u := by
                    by_contra hc; exact hA ⟨by linarith, by linarith⟩
                  have huB : u < b - η := by
                    by_contra hc; exact hB ⟨by linarith, by linarith⟩
                  have hr1 := Part3.ramp_eq_one (by linarith : a - η < a) (by linarith : a ≤ u)
                  have hr2 := Part3.ramp_eq_zero (by linarith : b < b + η) (by linarith : u ≤ b)
                  have hr3 := Part3.ramp_eq_one (by linarith : a < a + η) huA.le
                  have hr4 := Part3.ramp_eq_zero (by linarith : b - η < b) huB.le
                  simp [fHi, fLo, hr1, hr2, hr3, hr4]
            rw [hzero, if_neg hA, if_neg hB]
            norm_num
      linarith
    refine le_trans (Part3.poly_sandwich_integral_bound hη_pos hη_le16 hδ_pos hdiff_pt hv B) ?_
    have hδ_eq : δ = ε / 200 := rfl
    linarith only [hη_leε, hδ_eq, hε]

end MO497052


namespace MO497052

open Real Filter Topology MeasureTheory OMA.S_mo_497052

namespace Part4

/-! ### Helper definitions -/

private noncomputable def constSign (a : ℕ → ℕ) (k n : ℕ) : ℝ :=
  if a n ≤ k then (-1 : ℝ) else 1

private noncomputable def kThresh (c : ℝ) (n : ℕ) : ℤ :=
  ⌈Real.log (Real.log (n : ℝ)) + c⌉ - 1

private noncomputable def indBlock (u : ℝ) : ℝ :=
  if Real.exp (-1) ≤ u ∧ u < Real.exp (-Real.exp (-1)) then 1 else 0

private noncomputable def polyEval {D : ℕ} (p : Fin D → ℝ) (u : ℝ) : ℝ :=
  ∑ m : Fin D, p m * u ^ (m.1 + 1)

private noncomputable def polyInt {D : ℕ} (p : Fin D → ℝ) (v : ℝ) (j : ℤ) : ℝ :=
  ∑ m : Fin D, p m / (1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1))

/-! ### Section A: Integral bridge for the polynomial sandwich -/

private lemma integrableOn_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun w : ℝ => Real.exp (-r * w)) (Set.Ioi (0 : ℝ)) := by
  simpa using integrableOn_exp_mul_Ioi (by linarith : -r < 0) (0 : ℝ)

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    (∫ w in Set.Ioi (0 : ℝ), Real.exp (-r * w)) = 1 / r := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun w : ℝ => -(1 / r) * Real.exp (-r * w)) (Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun w : ℝ => -r * w) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-r * w)) (Real.exp (-r * x) * (-r)) x :=
      h1.exp
    have h3 := h2.const_mul (-(1 / r))
    have heq : -(1 / r) * (Real.exp (-r * x) * -r) = Real.exp (-r * x) := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp
    rwa [heq] at h3
  have hcont : ContinuousWithinAt (fun w : ℝ => -(1 / r) * Real.exp (-r * w)) (Set.Ici 0) 0 := by
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
  have htend : Tendsto (fun w : ℝ => -(1 / r) * Real.exp (-r * w)) atTop (nhds 0) := by
    have hmul : Tendsto (fun w : ℝ => -r * w) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -r < 0) tendsto_id
    have hexp : Tendsto (fun w : ℝ => Real.exp (-r * w)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.const_mul (-(1 / r))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_exp_neg_mul hr) htend
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

private lemma exp_neg_mul_poly_term (c_m lam w : ℝ) (k : ℕ) :
    Real.exp (-w) * (c_m * (Real.exp (-lam * w)) ^ k) =
      c_m * Real.exp (-(1 + (k : ℝ) * lam) * w) := by
  rw [← Real.exp_nat_mul]
  calc
    Real.exp (-w) * (c_m * Real.exp ((k : ℝ) * (-lam * w)))
        = c_m * (Real.exp (-w) * Real.exp ((k : ℝ) * (-lam * w))) := by ring
    _ = c_m * Real.exp (-w + (k : ℝ) * (-lam * w)) := by rw [← Real.exp_add]
    _ = c_m * Real.exp (-(1 + (k : ℝ) * lam) * w) := by congr 2; ring

private lemma integrableOn_Ioi_exp_neg_mul_poly {D : ℕ} (p : Fin D → ℝ) (v : ℝ) (j : ℤ) :
    IntegrableOn
      (fun w : ℝ => Real.exp (-w) * polyEval p (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)))
      (Set.Ioi (0 : ℝ)) := by
  have hfun : (fun w : ℝ =>
      Real.exp (-w) * polyEval p (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      (fun w : ℝ => ∑ m : Fin D, p m *
        Real.exp (-(1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1)) * w)) := by
    ext w
    simp only [polyEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact exp_neg_mul_poly_term (p m) (Real.exp (v - (j : ℝ) - 1)) w (m.1 + 1)
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun m _ => ?_
  have hr : 0 < 1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1) := by positivity
  exact (integrableOn_Ioi_exp_neg_mul hr).const_mul (p m)

private lemma integral_Ioi_exp_neg_mul_poly {D : ℕ} (p : Fin D → ℝ) (v : ℝ) (j : ℤ) :
    (∫ w in Set.Ioi (0 : ℝ),
      Real.exp (-w) * polyEval p (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      polyInt p v j := by
  have hfun : (fun w : ℝ =>
      Real.exp (-w) * polyEval p (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      (fun w : ℝ => ∑ m : Fin D, p m *
        Real.exp (-(1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1)) * w)) := by
    ext w
    simp only [polyEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact exp_neg_mul_poly_term (p m) (Real.exp (v - (j : ℝ) - 1)) w (m.1 + 1)
  rw [hfun, integral_finsetSum]
  · simp only [polyInt]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hr : 0 < 1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1) := by positivity
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hr, mul_one_div]
  · intro m _
    have hr : 0 < 1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1) := by positivity
    exact (integrableOn_Ioi_exp_neg_mul hr).const_mul (p m)

private lemma indBlock_exp_eq_indicator (v : ℝ) (j : ℤ) (w : ℝ) :
    Real.exp (-w) * indBlock (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) =
      (Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v))).indicator
        (fun x => Real.exp (-x)) w := by
  set lam := Real.exp (v - (j : ℝ) - 1)
  have hlam : 0 < lam := Real.exp_pos _
  have hcond : (Real.exp (-1) ≤ Real.exp (-lam * w) ∧
      Real.exp (-lam * w) < Real.exp (-Real.exp (-1))) ↔
      w ∈ Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v)) := by
    rw [Real.exp_le_exp, Real.exp_lt_exp, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : lam * w ≤ 1 := by linarith
      have h2' : Real.exp (-1) < lam * w := by linarith
      constructor
      · have : Real.exp (-1) / lam < w := (div_lt_iff₀ hlam).mpr (by linarith)
        have hdiv : Real.exp (-1) / lam = Real.exp ((j : ℝ) - v) := by
          simp only [lam, ← Real.exp_sub]; congr 1; ring
        rwa [hdiv] at this
      · have : w ≤ 1 / lam := (le_div_iff₀ hlam).mpr (by linarith)
        have hdiv : 1 / lam = Real.exp ((j : ℝ) + 1 - v) := by
          simp only [lam, one_div, ← Real.exp_neg]; congr 1; ring
        rwa [hdiv] at this
    · rintro ⟨h1, h2⟩
      have ha : Real.exp (-1) / lam = Real.exp ((j : ℝ) - v) := by
        simp only [lam, ← Real.exp_sub]; congr 1; ring
      have hb : 1 / lam = Real.exp ((j : ℝ) + 1 - v) := by
        simp only [lam, one_div, ← Real.exp_neg]; congr 1; ring
      rw [← ha] at h1
      rw [← hb] at h2
      have h1' : Real.exp (-1) < lam * w := by
        have := (div_lt_iff₀ hlam).mp h1
        linarith
      have h2' : lam * w ≤ 1 := by
        have := (le_div_iff₀ hlam).mp h2
        linarith
      constructor <;> linarith
  simp only [indBlock, Set.indicator]
  by_cases h : w ∈ Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v))
  · rw [if_pos (hcond.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h, mul_zero]

private lemma integrableOn_Ioi_exp_neg_mul_ind (v : ℝ) (j : ℤ) :
    IntegrableOn
      (fun w : ℝ => Real.exp (-w) * indBlock (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)))
      (Set.Ioi (0 : ℝ)) := by
  have hfun : (fun w : ℝ =>
      Real.exp (-w) * indBlock (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      (Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v))).indicator
        (fun x => Real.exp (-x)) := by
    ext w
    exact indBlock_exp_eq_indicator v j w
  rw [hfun, integrableOn_indicator_iff measurableSet_Ioc]
  have hinter : Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v)) ∩ Set.Ioi (0 : ℝ) =
      Set.Ioc (Real.exp ((j : ℝ) - v)) (Real.exp ((j : ℝ) + 1 - v)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, and_iff_left_iff_imp]
    intro hx
    exact lt_trans (Real.exp_pos _) hx.1
  rw [hinter]
  exact ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

private lemma integral_Ioi_exp_neg_mul_ind (v : ℝ) (j : ℤ) :
    (∫ w in Set.Ioi (0 : ℝ),
      Real.exp (-w) * indBlock (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      blockWeight j v := by
  set a := Real.exp ((j : ℝ) - v)
  set b := Real.exp ((j : ℝ) + 1 - v)
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hfun : (fun w : ℝ =>
      Real.exp (-w) * indBlock (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w))) =
      (Set.Ioc a b).indicator (fun x => Real.exp (-x)) := by
    ext w
    exact indBlock_exp_eq_indicator v j w
  rw [hfun, setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, and_iff_right_iff_imp]
    intro hx
    exact lt_trans (Real.exp_pos _) hx.1
  rw [hinter, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x := h1.exp
    have h3 := h2.neg
    have heq : -(Real.exp (-x) * (-1)) = Real.exp (-x) := by ring
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [blockWeight, a, b]
  ring

private lemma sand_bounds {D : ℕ} {pLo pHi : Fin D → ℝ} {ε : ℝ}
    (hLo : ∀ u ∈ Set.Icc (0 : ℝ) 1, polyEval pLo u ≤ indBlock u)
    (hHi : ∀ u ∈ Set.Icc (0 : ℝ) 1, indBlock u ≤ polyEval pHi u)
    (hGap : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ B : ℕ,
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        |(j : ℝ)| *
          (∫ w in Set.Ioi (0 : ℝ),
            Real.exp (-w) *
              (polyEval pHi (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) -
               polyEval pLo (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)))) ≤ ε)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∀ j : ℤ, polyInt pLo v j ≤ blockWeight j v ∧ blockWeight j v ≤ polyInt pHi v j) ∧
    (∀ B : ℕ,
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), |(j : ℝ)| * (polyInt pHi v j - polyInt pLo v j) ≤ ε) := by
  constructor
  · intro j
    have hu : ∀ w ∈ Set.Ioi (0 : ℝ),
        Real.exp (-Real.exp (v - (j : ℝ) - 1) * w) ∈ Set.Icc (0 : ℝ) 1 := by
      intro w hw
      refine ⟨le_of_lt (Real.exp_pos _), ?_⟩
      rw [Real.exp_le_one_iff]
      have hlam : 0 < Real.exp (v - (j : ℝ) - 1) := Real.exp_pos _
      have hw' : 0 < w := hw
      nlinarith
    constructor
    · rw [← integral_Ioi_exp_neg_mul_poly pLo v j, ← integral_Ioi_exp_neg_mul_ind v j]
      refine setIntegral_mono_on (integrableOn_Ioi_exp_neg_mul_poly pLo v j)
        (integrableOn_Ioi_exp_neg_mul_ind v j) measurableSet_Ioi ?_
      intro w hw
      exact mul_le_mul_of_nonneg_left (hLo _ (hu w hw)) (le_of_lt (Real.exp_pos _))
    · rw [← integral_Ioi_exp_neg_mul_ind v j, ← integral_Ioi_exp_neg_mul_poly pHi v j]
      refine setIntegral_mono_on (integrableOn_Ioi_exp_neg_mul_ind v j)
        (integrableOn_Ioi_exp_neg_mul_poly pHi v j) measurableSet_Ioi ?_
      intro w hw
      exact mul_le_mul_of_nonneg_left (hHi _ (hu w hw)) (le_of_lt (Real.exp_pos _))
  · intro B
    have hB := hGap v hv B
    refine le_trans (le_of_eq ?_) hB
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← integral_Ioi_exp_neg_mul_poly pHi v j, ← integral_Ioi_exp_neg_mul_poly pLo v j,
      ← integral_sub (integrableOn_Ioi_exp_neg_mul_poly pHi v j)
        (integrableOn_Ioi_exp_neg_mul_poly pLo v j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    ring

/-! ### Section B: Summability, threshold equivalence, and decomposition -/

private lemma summable_inv_rpow {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + α) else 0) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + α)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine h1.congr fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [if_pos hn]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [if_neg (by omega), Nat.cast_zero, Real.zero_rpow (by linarith), div_zero]

private lemma summable_of_abs_le_inv_rpow {α C : ℝ} (hα : 0 < α) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (hf : ∀ n, 1 ≤ n → |f n| ≤ C / (n : ℝ) ^ (1 + α)) :
    Summable f := by
  have hdom : Summable (fun n : ℕ =>
      max C 0 * (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + α) else 0)) :=
    (summable_inv_rpow hα).mul_left (max C 0)
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs]
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, mul_one_div]
    refine le_trans (hf n hn) ?_
    exact div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [hf0, abs_zero, if_neg (by omega), mul_zero]

private lemma constSign_abs (a : ℕ → ℕ) (k n : ℕ) : |constSign a k n| = 1 := by
  unfold constSign
  split_ifs <;> norm_num

private lemma signFn_abs (a : ℕ → ℕ) (c : ℝ) (n : ℕ) : |signFn a c n| = 1 := by
  unfold signFn
  split_ifs <;> norm_num

private lemma signFn_sub_constSign_abs (a : ℕ → ℕ) (c : ℝ) (k n : ℕ) :
    |signFn a c n - constSign a k n| ≤ 2 := by
  calc
    |signFn a c n - constSign a k n| ≤ |signFn a c n| + |constSign a k n| := abs_sub _ _
    _ = 1 + 1 := by rw [signFn_abs, constSign_abs]
    _ = 2 := by norm_num

private lemma constSign_sub_constSign_abs (a : ℕ → ℕ) (k K₀ n : ℕ) :
    |constSign a k n - constSign a K₀ n| ≤ 2 := by
  calc
    |constSign a k n - constSign a K₀ n| ≤ |constSign a k n| + |constSign a K₀ n| := abs_sub _ _
    _ = 1 + 1 := by rw [constSign_abs, constSign_abs]
    _ = 2 := by norm_num

private lemma summable_constThreshSum (a : ℕ → ℕ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if 1 ≤ n then constSign a k n / (n : ℝ) ^ (1 + α) else 0) := by
  refine summable_of_abs_le_inv_rpow (C := 1) hα _ (by simp) fun n hn => ?_
  rw [if_pos hn, abs_div, constSign_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

private lemma summable_dirichletSign (a : ℕ → ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => if 2 ≤ n then signFn a c n / (n : ℝ) ^ (1 + δ) else 0) := by
  refine summable_of_abs_le_inv_rpow (C := 1) hδ _ (by simp) fun n hn => ?_
  by_cases h2 : 2 ≤ n
  · rw [if_pos h2, abs_div, signFn_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [if_neg h2, abs_zero]
    positivity

private lemma kThresh_lt_iff (c : ℝ) (n m : ℕ) :
    (m : ℝ) < Real.log (Real.log (n : ℝ)) + c ↔ (m : ℤ) ≤ kThresh c n := by
  unfold kThresh
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hceil : ⌈Real.log (Real.log (n : ℝ)) + c⌉ ≤ (m : ℤ) := by omega
    have hle' : Real.log (Real.log (n : ℝ)) + c ≤ (m : ℝ) := by
      exact_mod_cast (Int.ceil_le.mp hceil)
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have hceil : ⌈Real.log (Real.log (n : ℝ)) + c⌉ ≤ (m : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hlt)
    omega

private lemma signFn_eq_constSign_of_kThresh {a : ℕ → ℕ} {c : ℝ} {n k : ℕ}
    (hk : kThresh c n = (k : ℤ)) :
    signFn a c n = constSign a k n := by
  unfold signFn constSign
  have hiff : (a n : ℝ) < Real.log (Real.log (n : ℝ)) + c ↔ a n ≤ k := by
    rw [kThresh_lt_iff, hk]
    exact Int.ofNat_le
  by_cases h : a n ≤ k
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

private lemma kThresh_eq_iff_indBlock {c : ℝ} {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    kThresh c n = k ↔
      Real.exp (-1) ≤ (n : ℝ) ^ (-Real.exp (-((k : ℝ) + 1 - c))) ∧
        (n : ℝ) ^ (-Real.exp (-((k : ℝ) + 1 - c))) < Real.exp (-Real.exp (-1)) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  set d := Real.exp (-((k : ℝ) + 1 - c))
  have hd_pos : 0 < d := Real.exp_pos _
  have hrpow : (n : ℝ) ^ (-d) = Real.exp (-d * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [hrpow, Real.exp_le_exp, Real.exp_lt_exp]
  unfold kThresh
  have hceil : ⌈Real.log (Real.log (n : ℝ)) + c⌉ - 1 = k ↔
      ⌈Real.log (Real.log (n : ℝ)) + c⌉ = k + 1 := by omega
  rw [hceil, Int.ceil_eq_iff]
  push_cast
  have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
  rw [hsub]
  have h1 : (k : ℝ) < Real.log (Real.log (n : ℝ)) + c ↔
      Real.exp ((k : ℝ) - c) < Real.log (n : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.exp_pos _) hlog_pos, Real.log_exp]
    constructor <;> intro h <;> linarith
  have h2 : Real.log (Real.log (n : ℝ)) + c ≤ (k : ℝ) + 1 ↔
      Real.log (n : ℝ) ≤ Real.exp ((k : ℝ) + 1 - c) := by
    rw [← Real.log_le_log_iff hlog_pos (Real.exp_pos _), Real.log_exp]
    constructor <;> intro h <;> linarith
  rw [h1, h2]
  have hmul1 : d * Real.exp ((k : ℝ) - c) = Real.exp (-1) := by
    simp only [d, ← Real.exp_add]; congr 1; ring
  have hmul2 : d * Real.exp ((k : ℝ) + 1 - c) = 1 := by
    simp only [d, ← Real.exp_add]
    have : -((k : ℝ) + 1 - c) + ((k : ℝ) + 1 - c) = 0 := by ring
    rw [this, Real.exp_zero]
  constructor
  · rintro ⟨hlt, hle⟩
    have ha : d * Real.exp ((k : ℝ) - c) < d * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_left hlt hd_pos
    have hb : d * Real.log (n : ℝ) ≤ d * Real.exp ((k : ℝ) + 1 - c) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hd_pos)
    rw [hmul1] at ha
    rw [hmul2] at hb
    constructor <;> linarith
  · rintro ⟨hle, hlt⟩
    have ha : d * Real.exp ((k : ℝ) - c) < d * Real.log (n : ℝ) := by rw [hmul1]; linarith
    have hb : d * Real.log (n : ℝ) ≤ d * Real.exp ((k : ℝ) + 1 - c) := by rw [hmul2]; linarith
    exact ⟨lt_of_mul_lt_mul_left ha (le_of_lt hd_pos),
      le_of_mul_le_mul_left hb hd_pos⟩

private lemma indBlock_eq_ite_kThresh {c : ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    indBlock ((n : ℝ) ^ (-Real.exp (-((k : ℝ) + 1 - c)))) =
      if 2 ≤ n ∧ kThresh c n = k then 1 else 0 := by
  by_cases h2 : 2 ≤ n
  · unfold indBlock
    have hiff := kThresh_eq_iff_indBlock (c := c) h2 k
    by_cases hk : kThresh c n = k
    · rw [if_pos (hiff.mp hk), if_pos ⟨h2, hk⟩]
    · rw [if_neg (fun hc => hk (hiff.mpr hc)), if_neg (fun hc => hk hc.2)]
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [if_neg (by omega)]
    unfold indBlock
    simp only [Nat.cast_one, Real.one_rpow]
    have hlt : Real.exp (-Real.exp (-1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [Real.exp_pos (-1 : ℝ)]
    rw [if_neg (by intro h; linarith)]

private lemma dirichletSign_sub_constThreshSum (a : ℕ → ℕ) (c : ℝ) (K₀ B : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    dirichletSign a c δ - constThreshSum a K₀ δ =
      -constSign a K₀ 1 +
      (∑' n : ℕ, if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) +
      (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        ∑' n : ℕ, if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) +
      (∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) := by
  have hsum_dir := summable_dirichletSign a c hδ
  have hsum_ct := summable_constThreshSum a K₀ hδ
  have hct_split : constThreshSum a K₀ δ =
      constSign a K₀ 1 +
      ∑' n : ℕ, if 2 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0 := by
    unfold constThreshSum
    have hfun : (fun n : ℕ => if 1 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0) =
        (fun n : ℕ => (if n = 1 then constSign a K₀ 1 else 0) +
          (if 2 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0)) := by
      ext n
      by_cases h1 : n = 1
      · subst h1; simp [Real.one_rpow]
      · by_cases h2 : 2 ≤ n
        · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · have h0 : n = 0 := by omega
          subst h0; simp
    have hsum1 : Summable (fun n : ℕ => if n = 1 then constSign a K₀ 1 else 0) :=
      summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp at hn; simp [hn])
    have hsum2 : Summable (fun n : ℕ => if 2 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0) := by
      refine summable_of_abs_le_inv_rpow (C := 1) hδ _ (by simp) fun n hn => ?_
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2, abs_div, constSign_abs,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      · rw [if_neg h2, abs_zero]; positivity
    change (∑' n : ℕ, if 1 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0) = _
    rw [hfun, hsum1.tsum_add hsum2, tsum_ite_eq]
  have hsum2 : Summable (fun n : ℕ => if 2 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0) := by
    refine summable_of_abs_le_inv_rpow (C := 1) hδ _ (by simp) fun n hn => ?_
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, abs_div, constSign_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    · rw [if_neg h2, abs_zero]; positivity
  have hsub : dirichletSign a c δ - constThreshSum a K₀ δ =
      -constSign a K₀ 1 +
      ∑' n : ℕ, if 2 ≤ n then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0 := by
    rw [hct_split]
    unfold dirichletSign
    have hdiff :
        (∑' n : ℕ, if 2 ≤ n then signFn a c n / (n : ℝ) ^ (1 + δ) else 0) -
        (∑' n : ℕ, if 2 ≤ n then constSign a K₀ n / (n : ℝ) ^ (1 + δ) else 0) =
        ∑' n : ℕ, if 2 ≤ n then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0 := by
      rw [← hsum_dir.tsum_sub hsum2]
      refine tsum_congr fun n => ?_
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2, if_pos h2, if_pos h2, sub_div]
      · simp [h2]
    linarith
  rw [hsub]
  have hsum_lo : Summable (fun n : ℕ =>
      if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) := by
    refine summable_of_abs_le_inv_rpow (C := 2) hδ _ (by simp) fun n hn => ?_
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · rw [abs_zero]; positivity
  have hsum_hi : Summable (fun n : ℕ =>
      if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) := by
    refine summable_of_abs_le_inv_rpow (C := 2) hδ _ (by simp) fun n hn => ?_
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · rw [abs_zero]; positivity
  have hsum_blk : ∀ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Summable (fun n : ℕ =>
      if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) := by
    intro j _
    refine summable_of_abs_le_inv_rpow (C := 2) hδ _ (by simp) fun n hn => ?_
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · rw [abs_zero]; positivity
  have hsum_mid : Summable (fun n : ℕ =>
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) :=
    summable_sum hsum_blk
  have hpt : (fun n : ℕ =>
      if 2 ≤ n then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) =
      (fun n : ℕ =>
        ((if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) +
         (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
            then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0)) +
        (if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0)) := by
    ext n
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      by_cases hlo : kThresh c n < (K₀ : ℤ) - (B : ℤ)
      · rw [if_pos ⟨h2, hlo⟩, if_neg (by omega)]
        have hzero : ∀ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            (if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
              then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) = 0 := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [if_neg (by omega)]
        rw [Finset.sum_eq_zero hzero, add_zero, add_zero]
      · by_cases hhi : (K₀ : ℤ) + (B : ℤ) < kThresh c n
        · rw [if_neg (by omega), if_pos ⟨h2, hhi⟩]
          have hzero : ∀ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
              (if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
                then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) = 0 := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            rw [if_neg (by omega)]
          rw [Finset.sum_eq_zero hzero, add_zero, zero_add]
        · rw [if_neg (by omega), if_neg (by omega), zero_add, add_zero]
          set j0 : ℤ := kThresh c n - (K₀ : ℤ)
          have hj0_mem : j0 ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
            rw [Finset.mem_Icc]; omega
          rw [Finset.sum_eq_single j0]
          · rw [if_pos ⟨h2, by omega⟩]
          · intro j _ hne
            rw [if_neg (by omega)]
          · intro hnot
            exact absurd hj0_mem hnot
    · simp [h2]
  rw [hpt, (hsum_lo.add hsum_mid).tsum_add hsum_hi, hsum_lo.tsum_add hsum_mid,
    Summable.tsum_finsetSum hsum_blk]
  ring

/-! ### Section C: Tail bounds -/

private lemma harmonic_Icc_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hratio_pos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
        have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
          have h2 : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast
            field_simp [ne_of_gt hm1_pos]
            ring
          linarith
        have hlog := Real.log_le_log hratio_pos hexp
        rw [Real.log_exp, Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos), neg_div] at hlog
        linarith
      linarith

private lemma lowTail_bound (a : ℕ → ℕ) (c v : ℝ) (hv : 0 ≤ v) (K₀ B : ℕ)
    (ht₀ : 1 ≤ (K₀ : ℝ) + v - c)
    (hB : Real.log ((K₀ : ℝ) + v - c) ≤ (B : ℝ)) :
    let t₀ := (K₀ : ℝ) + v - c
    let δ := Real.exp (-t₀)
    δ * |∑' n : ℕ, if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| ≤ 2 / t₀ := by
  intro t₀ δ
  have ht₀_pos : 0 < t₀ := by linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  set N_lo : ℕ := Nat.floor (Real.exp (Real.exp (t₀ - v - (B : ℝ))))
  have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 2 N_lo →
      (if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨h2, hlt⟩
    apply hn
    rw [Finset.mem_Icc]
    refine ⟨h2, ?_⟩
    have hceil : ⌈Real.log (Real.log (n : ℝ)) + c⌉ ≤ (K₀ : ℤ) - (B : ℤ) := by
      unfold kThresh at hlt; omega
    have hle1 : Real.log (Real.log (n : ℝ)) + c ≤ (K₀ : ℝ) - (B : ℝ) := by
      exact_mod_cast (Int.ceil_le.mp hceil)
    have hle2 : Real.log (Real.log (n : ℝ)) ≤ t₀ - v - (B : ℝ) := by
      simp only [t₀]; linarith
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hle3 : Real.log (n : ℝ) ≤ Real.exp (t₀ - v - (B : ℝ)) := by
      rw [← Real.log_le_log_iff hlog_pos (Real.exp_pos _), Real.log_exp]
      exact hle2
    have hle4 : (n : ℝ) ≤ Real.exp (Real.exp (t₀ - v - (B : ℝ))) := by
      rw [← Real.log_le_log_iff (by linarith : (0 : ℝ) < (n : ℝ)) (Real.exp_pos _), Real.log_exp]
      exact hle3
    exact Nat.le_floor hle4
  rw [tsum_eq_sum hsupp]
  have habs : |∑ n ∈ Finset.Icc 2 N_lo,
      if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| ≤
      2 * ∑ n ∈ Finset.Icc 2 N_lo, (1 : ℝ) / (n : ℝ) := by
    calc
      |∑ n ∈ Finset.Icc 2 N_lo,
          if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0|
          ≤ ∑ n ∈ Finset.Icc 2 N_lo,
              |if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
               then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 N_lo, 2 * ((1 : ℝ) / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Icc] at hn
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            split_ifs
            · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _)]
              have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
                simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : (1 : ℝ) ≤ 1 + δ)
              calc
                |signFn a c n - constSign a K₀ n| / (n : ℝ) ^ (1 + δ)
                    ≤ 2 / (n : ℝ) ^ (1 + δ) :=
                      div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
                        (Real.rpow_nonneg (le_of_lt hn_pos) _)
                _ ≤ 2 / (n : ℝ) :=
                      div_le_div_of_nonneg_left (by norm_num) hn_pos hrpow
                _ = 2 * ((1 : ℝ) / (n : ℝ)) := by ring
            · rw [abs_zero]; positivity
      _ = 2 * ∑ n ∈ Finset.Icc 2 N_lo, (1 : ℝ) / (n : ℝ) := by rw [← Finset.mul_sum]
  by_cases hN : N_lo < 2
  · have hemp : Finset.Icc 2 N_lo = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty, abs_zero, mul_zero]
    positivity
  · have hN1 : 1 ≤ N_lo := by omega
    have hharm := harmonic_Icc_le_log N_lo hN1
    have hN_le : (N_lo : ℝ) ≤ Real.exp (Real.exp (t₀ - v - (B : ℝ))) :=
      Nat.floor_le (le_of_lt (Real.exp_pos _))
    have hlog_le : Real.log (N_lo : ℝ) ≤ Real.exp (t₀ - v - (B : ℝ)) := by
      have hN_pos : (0 : ℝ) < (N_lo : ℝ) := by exact_mod_cast (by omega : 0 < N_lo)
      calc
        Real.log (N_lo : ℝ) ≤ Real.log (Real.exp (Real.exp (t₀ - v - (B : ℝ)))) :=
          Real.log_le_log hN_pos hN_le
        _ = Real.exp (t₀ - v - (B : ℝ)) := Real.log_exp _
    calc
      δ * |∑ n ∈ Finset.Icc 2 N_lo,
          if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0|
          ≤ δ * (2 * Real.exp (t₀ - v - (B : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ_pos)
            linarith
      _ = 2 * Real.exp (-v - (B : ℝ)) := by
            simp only [δ]
            calc
              Real.exp (-t₀) * (2 * Real.exp (t₀ - v - (B : ℝ)))
                  = 2 * (Real.exp (-t₀) * Real.exp (t₀ - v - (B : ℝ))) := by ring
              _ = 2 * Real.exp (-t₀ + (t₀ - v - (B : ℝ))) := by rw [← Real.exp_add]
              _ = 2 * Real.exp (-v - (B : ℝ)) := by congr 2; ring
      _ ≤ 2 * Real.exp (-Real.log t₀) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            linarith
      _ = 2 / t₀ := by
            rw [Real.exp_neg, Real.exp_log ht₀_pos]
            ring

private lemma highTail_bound (a : ℕ → ℕ) (c v : ℝ) (hv : v ≤ 1)
    (hZ : ∀ {α : ℝ}, 0 < α → 1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1)
    (K₀ B : ℕ)
    (ht₀ : 1 ≤ (K₀ : ℝ) + v - c)
    (hB : Real.log ((K₀ : ℝ) + v - c) + 1 ≤ (B : ℝ)) :
    let t₀ := (K₀ : ℝ) + v - c
    let δ := Real.exp (-t₀)
    δ * |∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| ≤ 6 / t₀ := by
  intro t₀ δ
  have ht₀_pos : 0 < t₀ := by linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ2_pos : 0 < δ / 2 := by positivity
  set E : ℝ := Real.exp (-Real.exp (B : ℝ) / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have hsum_hi : Summable (fun n : ℕ =>
      if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0) := by
    refine summable_of_abs_le_inv_rpow (C := 2) hδ_pos _ (by simp) fun n hn => ?_
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · rw [abs_zero]; positivity
  have hsum_dom : Summable (fun n : ℕ =>
      (2 * E) * (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + δ / 2) else 0)) :=
    (summable_inv_rpow hδ2_pos).mul_left (2 * E)
  have hpt_le : ∀ n : ℕ,
      |if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| ≤
      (2 * E) * (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + δ / 2) else 0) := by
    intro n
    split_ifs with hcond h1
    · rcases hcond with ⟨h2, hgt⟩
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hceil_gt : (K₀ : ℤ) + (B : ℤ) + 1 < ⌈Real.log (Real.log (n : ℝ)) + c⌉ := by
        unfold kThresh at hgt; omega
      have hgt1 : ((K₀ : ℤ) + (B : ℤ) + 1 : ℝ) < Real.log (Real.log (n : ℝ)) + c := by
        have := Int.lt_ceil.mp hceil_gt
        exact_mod_cast this
      have hgt2 : t₀ + (B : ℝ) < Real.log (Real.log (n : ℝ)) := by
        simp only [t₀]; push_cast at hgt1; linarith
      have hgt3 : Real.exp (t₀ + (B : ℝ)) < Real.log (n : ℝ) := by
        rw [← Real.log_lt_log_iff (Real.exp_pos _) hlog_pos, Real.log_exp]
        exact hgt2
      have hgt4 : Real.exp (B : ℝ) < δ * Real.log (n : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hgt3 hδ_pos
        have heq : δ * Real.exp (t₀ + (B : ℝ)) = Real.exp (B : ℝ) := by
          simp only [δ, ← Real.exp_add]; congr 1; ring
        linarith
      have hfac : (n : ℝ) ^ (-(δ / 2)) ≤ E := by
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        linarith
      have hsplit : (1 : ℝ) / (n : ℝ) ^ (1 + δ) =
          (n : ℝ) ^ (-(δ / 2)) * ((1 : ℝ) / (n : ℝ) ^ (1 + δ / 2)) := by
        have hr1 : (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 + δ / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hr1, Real.rpow_neg (le_of_lt hn_pos)]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos (δ / 2)),
          ne_of_gt (Real.rpow_pos_of_pos hn_pos (1 + δ / 2))]
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _)]
      calc
        |signFn a c n - constSign a K₀ n| / (n : ℝ) ^ (1 + δ)
            ≤ 2 / (n : ℝ) ^ (1 + δ) :=
              div_le_div_of_nonneg_right (signFn_sub_constSign_abs a c K₀ n)
                (Real.rpow_nonneg (le_of_lt hn_pos) _)
        _ = 2 * ((n : ℝ) ^ (-(δ / 2)) * ((1 : ℝ) / (n : ℝ) ^ (1 + δ / 2))) := by
              rw [← hsplit]; ring
        _ ≤ 2 * (E * ((1 : ℝ) / (n : ℝ) ^ (1 + δ / 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (2 * E) * (1 / (n : ℝ) ^ (1 + δ / 2)) := by ring
    · omega
    · rw [abs_zero]; positivity
    · rw [abs_zero, mul_zero]
  have htsum_le : |∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| ≤
      (2 * E) * realZeta (δ / 2) := by
    calc
      |∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
          then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0|
          ≤ ∑' n : ℕ, |if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
              then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_hi.norm
      _ ≤ ∑' n : ℕ, (2 * E) * (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ (1 + δ / 2) else 0) :=
            hsum_hi.abs.tsum_le_tsum hpt_le hsum_dom
      _ = (2 * E) * realZeta (δ / 2) := by rw [tsum_mul_left]; rfl
  have hZ_ub : realZeta (δ / 2) ≤ 2 / δ + 1 := by
    have h := (hZ hδ2_pos).2
    have heq : 1 / (δ / 2) = 2 / δ := by field_simp
    linarith
  have hδ_le1 : δ ≤ 1 := by
    simp only [δ]
    rw [Real.exp_le_one_iff]
    linarith
  have hE_le : E ≤ 1 / t₀ := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hEB : 2 * t₀ ≤ Real.exp (B : ℝ) := by
      calc
        2 * t₀ = t₀ * 2 := by ring
        _ ≤ t₀ * Real.exp 1 := mul_le_mul_of_nonneg_left hexp1 (le_of_lt ht₀_pos)
        _ = Real.exp (Real.log t₀ + 1) := by rw [Real.exp_add, Real.exp_log ht₀_pos]
        _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr hB
    have hE1 : E ≤ Real.exp (-t₀) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hE2 : Real.exp (-t₀) ≤ 1 / t₀ := by
      rw [Real.exp_neg, inv_eq_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) ht₀_pos ?_
      linarith [Real.add_one_le_exp t₀]
    linarith
  calc
    δ * |∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
        then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0|
        ≤ δ * ((2 * E) * (2 / δ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ_pos)
          exact le_trans htsum_le (mul_le_mul_of_nonneg_left hZ_ub (by positivity))
    _ = 2 * E * (2 + δ) := by field_simp [ne_of_gt hδ_pos]
    _ ≤ 2 * (1 / t₀) * (2 + 1) := by
          have h1 : 2 * E ≤ 2 * (1 / t₀) := by linarith
          nlinarith
    _ = 6 / t₀ := by ring

/-! ### Section D: Block sandwiching and polynomial-Dirichlet identity -/

private lemma poly_constThreshSum_identity (a : ℕ → ℕ) {D : ℕ} (p : Fin D → ℝ)
    (c : ℝ) (k K₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∑' n : ℕ, if 1 ≤ n then
      polyEval p ((n : ℝ) ^ (-Real.exp (-((k : ℝ) + 1 - c)))) *
        ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ)) else 0) =
    ∑ m : Fin D, p m *
      (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (-((k : ℝ) + 1 - c))) -
       constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (-((k : ℝ) + 1 - c)))) := by
  set d := Real.exp (-((k : ℝ) + 1 - c))
  have hd_pos : 0 < d := Real.exp_pos _
  have hterm : ∀ (m : Fin D) (n : ℕ), 1 ≤ n →
      (p m * ((n : ℝ) ^ (-d)) ^ (m.1 + 1)) *
        ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ)) =
      p m * ((constSign a k n - constSign a K₀ n) /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) := by
    intro m n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr1 : ((n : ℝ) ^ (-d)) ^ (m.1 + 1) = (n : ℝ) ^ (-(((m.1 + 1 : ℕ) : ℝ) * d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1; ring
    have hr2 : (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) =
        (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (((m.1 + 1 : ℕ) : ℝ) * d) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hr1, hr2, Real.rpow_neg (le_of_lt hn_pos)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos (1 + δ)),
      ne_of_gt (Real.rpow_pos_of_pos hn_pos (((m.1 + 1 : ℕ) : ℝ) * d))]
  have hfun : (fun n : ℕ => if 1 ≤ n then
      polyEval p ((n : ℝ) ^ (-d)) *
        ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ)) else 0) =
      (fun n : ℕ => ∑ m : Fin D,
        if 1 ≤ n then p m * ((constSign a k n - constSign a K₀ n) /
          (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) else 0) := by
    ext n
    by_cases hn : 1 ≤ n
    · rw [if_pos hn]
      simp only [polyEval, Finset.sum_mul, if_pos hn]
      exact Finset.sum_congr rfl fun m _ => hterm m n hn
    · simp [hn]
  have hsum_m : ∀ m ∈ (Finset.univ : Finset (Fin D)), Summable (fun n : ℕ =>
      if 1 ≤ n then p m * ((constSign a k n - constSign a K₀ n) /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) else 0) := by
    intro m _
    have hα : 0 < δ + ((m.1 + 1 : ℕ) : ℝ) * d := by positivity
    refine summable_of_abs_le_inv_rpow (C := |p m| * 2) hα _ (by simp) fun n hn => ?_
    rw [if_pos hn, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    calc
      |p m| * (|constSign a k n - constSign a K₀ n| /
          (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)))
          ≤ |p m| * (2 / (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (constSign_sub_constSign_abs a k K₀ n)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (abs_nonneg _)
      _ = |p m| * 2 / (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) := by ring
  rw [hfun, Summable.tsum_finsetSum hsum_m]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hα : 0 < δ + ((m.1 + 1 : ℕ) : ℝ) * d := by positivity
  have hsk := summable_constThreshSum a k hα
  have hsK := summable_constThreshSum a K₀ hα
  have htsum : (∑' n : ℕ, if 1 ≤ n then p m * ((constSign a k n - constSign a K₀ n) /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) else 0) =
      p m * ∑' n : ℕ, if 1 ≤ n then (constSign a k n - constSign a K₀ n) /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs <;> ring
  rw [htsum]
  congr 1
  have hct_eq : constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
      constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d) =
      (∑' n : ℕ, if 1 ≤ n then constSign a k n /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) else 0) -
      (∑' n : ℕ, if 1 ≤ n then constSign a K₀ n /
        (n : ℝ) ^ (1 + (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) else 0) := rfl
  rw [hct_eq, ← hsk.tsum_sub hsK]
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, if_pos hn, if_pos hn, sub_div]
  · simp [hn]

private lemma constSign_sub_nonneg_of_le (a : ℕ → ℕ) {k K₀ : ℕ} (hk : k ≤ K₀) (n : ℕ) :
    0 ≤ constSign a k n - constSign a K₀ n := by
  unfold constSign
  split_ifs with h1 h2 h3
  · norm_num
  · omega
  · norm_num
  · norm_num

private lemma constSign_sub_nonpos_of_ge (a : ℕ → ℕ) {k K₀ : ℕ} (hk : K₀ ≤ k) (n : ℕ) :
    constSign a k n - constSign a K₀ n ≤ 0 := by
  have := constSign_sub_nonneg_of_le a hk n
  linarith

private lemma blockSum_sandwich (a : ℕ → ℕ) {D : ℕ} {pLo pHi : Fin D → ℝ}
    (hLo : ∀ u ∈ Set.Icc (0 : ℝ) 1, polyEval pLo u ≤ indBlock u)
    (hHi : ∀ u ∈ Set.Icc (0 : ℝ) 1, indBlock u ≤ polyEval pHi u)
    (c : ℝ) (K₀ : ℕ) (j : ℤ) (hj_pos : 0 ≤ (K₀ : ℤ) + j) {δ : ℝ} (hδ : 0 < δ) :
    let k : ℕ := ((K₀ : ℤ) + j).toNat
    let d : ℝ := Real.exp (-((k : ℝ) + 1 - c))
    let bSum : ℝ := ∑' n : ℕ, if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0
    let sLo : ℝ := ∑ m : Fin D, pLo m *
      (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
       constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))
    let sHi : ℝ := ∑ m : Fin D, pHi m *
      (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
       constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))
    (j ≤ 0 → sLo ≤ bSum ∧ bSum ≤ sHi) ∧
    (0 ≤ j → sHi ≤ bSum ∧ bSum ≤ sLo) := by
  intro k d bSum sLo sHi
  have hk_cast : (k : ℤ) = (K₀ : ℤ) + j := Int.toNat_of_nonneg hj_pos
  have hu_mem : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-d) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨Real.rpow_nonneg (Nat.cast_nonneg n) _, ?_⟩
    have hd_pos : 0 < d := Real.exp_pos _
    simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : -d ≤ 0)
  have hbSum_eq : bSum = ∑' n : ℕ, if 1 ≤ n then
      indBlock ((n : ℝ) ^ (-d)) * ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ))
      else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn1 : 1 ≤ n
    · have hd_cast : d = Real.exp (-(((k : ℤ) : ℝ) + 1 - c)) := by simp [d]
      rw [if_pos hn1, hd_cast, indBlock_eq_ite_kThresh hn1 (k : ℤ), hk_cast]
      by_cases hcond : 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
      · rw [if_pos hcond, if_pos hcond, one_mul]
        have hk' : kThresh c n = (k : ℤ) := by rw [hk_cast]; exact hcond.2
        rw [signFn_eq_constSign_of_kThresh hk']
      · rw [if_neg hcond, if_neg hcond, zero_mul]
    · rw [if_neg hn1, if_neg (by omega)]
  have hsum_ind : Summable (fun n : ℕ => if 1 ≤ n then
      indBlock ((n : ℝ) ^ (-d)) * ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ))
      else 0) := by
    refine summable_of_abs_le_inv_rpow (C := 2) hδ _ (by simp) fun n hn => ?_
    rw [if_pos hn, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hind_le : |indBlock ((n : ℝ) ^ (-d))| ≤ 1 := by
      unfold indBlock; split_ifs <;> norm_num
    calc
      |indBlock ((n : ℝ) ^ (-d))| * (|constSign a k n - constSign a K₀ n| / (n : ℝ) ^ (1 + δ))
          ≤ 1 * (2 / (n : ℝ) ^ (1 + δ)) := by
            refine mul_le_mul hind_le ?_ (by positivity) (by norm_num)
            exact div_le_div_of_nonneg_right (constSign_sub_constSign_abs a k K₀ n)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = 2 / (n : ℝ) ^ (1 + δ) := one_mul _
  have hsum_poly : ∀ (p : Fin D → ℝ), Summable (fun n : ℕ => if 1 ≤ n then
      polyEval p ((n : ℝ) ^ (-d)) * ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ))
      else 0) := by
    intro p
    set Mp := ∑ m : Fin D, |p m|
    refine summable_of_abs_le_inv_rpow (C := Mp * 2) hδ _ (by simp) fun n hn => ?_
    rw [if_pos hn, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hpu : |polyEval p ((n : ℝ) ^ (-d))| ≤ Mp := by
      have hu := hu_mem n hn
      calc
        |polyEval p ((n : ℝ) ^ (-d))|
            ≤ ∑ m : Fin D, |p m * ((n : ℝ) ^ (-d)) ^ (m.1 + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin D, |p m| := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul, abs_pow, abs_of_nonneg hu.1]
              have hp1 : ((n : ℝ) ^ (-d)) ^ (m.1 + 1) ≤ 1 :=
                pow_le_one₀ hu.1 hu.2
              nlinarith [abs_nonneg (p m)]
    calc
      |polyEval p ((n : ℝ) ^ (-d))| * (|constSign a k n - constSign a K₀ n| / (n : ℝ) ^ (1 + δ))
          ≤ Mp * (2 / (n : ℝ) ^ (1 + δ)) := by
            refine mul_le_mul hpu ?_ (by positivity) (Finset.sum_nonneg fun m _ => abs_nonneg _)
            exact div_le_div_of_nonneg_right (constSign_sub_constSign_abs a k K₀ n)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = Mp * 2 / (n : ℝ) ^ (1 + δ) := by ring
  have hsLo_eq : sLo = ∑' n : ℕ, if 1 ≤ n then
      polyEval pLo ((n : ℝ) ^ (-d)) * ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ))
      else 0 := (poly_constThreshSum_identity a pLo c k K₀ hδ).symm
  have hsHi_eq : sHi = ∑' n : ℕ, if 1 ≤ n then
      polyEval pHi ((n : ℝ) ^ (-d)) * ((constSign a k n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ))
      else 0 := (poly_constThreshSum_identity a pHi c k K₀ hδ).symm
  constructor
  · intro hj
    have hk_le : k ≤ K₀ := by omega
    rw [hsLo_eq, hsHi_eq, hbSum_eq]
    constructor
    · refine (hsum_poly pLo).tsum_le_tsum ?_ hsum_ind
      intro n
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, if_pos hn]
        exact mul_le_mul_of_nonneg_right (hLo _ (hu_mem n hn))
          (div_nonneg (constSign_sub_nonneg_of_le a hk_le n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · simp [hn]
    · refine hsum_ind.tsum_le_tsum ?_ (hsum_poly pHi)
      intro n
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, if_pos hn]
        exact mul_le_mul_of_nonneg_right (hHi _ (hu_mem n hn))
          (div_nonneg (constSign_sub_nonneg_of_le a hk_le n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · simp [hn]
  · intro hj
    have hk_ge : K₀ ≤ k := by omega
    rw [hsLo_eq, hsHi_eq, hbSum_eq]
    constructor
    · refine (hsum_poly pHi).tsum_le_tsum ?_ hsum_ind
      intro n
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, if_pos hn]
        exact mul_le_mul_of_nonpos_right (hHi _ (hu_mem n hn))
          (div_nonpos_of_nonpos_of_nonneg (constSign_sub_nonpos_of_ge a hk_ge n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · simp [hn]
    · refine hsum_ind.tsum_le_tsum ?_ (hsum_poly pLo)
      intro n
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, if_pos hn]
        exact mul_le_mul_of_nonpos_right (hLo _ (hu_mem n hn))
          (div_nonpos_of_nonpos_of_nonneg (constSign_sub_nonpos_of_ge a hk_ge n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · simp [hn]

/-! ### Section E: Asymptotic estimates for single terms and blocks -/

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h1]
  by_cases hx0 : x = 0
  · subst hx0
    rw [show (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num, Real.zero_rpow (by norm_num), zero_mul]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sqrt_inv_diff_le {L t₀ : ℝ} (hL : 0 < L) (hLt : L ≤ t₀) (hL2 : t₀ / 2 ≤ L) :
    |Real.sqrt (2 / (Real.pi * L)) - Real.sqrt (2 / (Real.pi * t₀))| ≤
      Real.sqrt (2 / (Real.pi * t₀)) * (2 * (t₀ - L) / t₀) := by
  have ht₀ : 0 < t₀ := lt_of_lt_of_le hL hLt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : Real.sqrt (2 / (Real.pi * L)) =
      Real.sqrt (2 / (Real.pi * t₀)) * Real.sqrt (t₀ / L) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt ht₀, ne_of_gt hL, ne_of_gt hpi]
  have hratio_ge1 : 1 ≤ t₀ / L := (one_le_div hL).mpr hLt
  have hsqrt_ge1 : 1 ≤ Real.sqrt (t₀ / L) := by
    simpa using Real.sqrt_le_sqrt hratio_ge1
  have hsqrt_le : Real.sqrt (t₀ / L) - 1 ≤ t₀ / L - 1 := by
    have hsq : Real.sqrt (t₀ / L) * Real.sqrt (t₀ / L) = t₀ / L :=
      Real.mul_self_sqrt (by positivity)
    nlinarith
  have hdiff_le : t₀ / L - 1 ≤ 2 * (t₀ - L) / t₀ := by
    have h1 : t₀ / L - 1 = (t₀ - L) / L := by field_simp [ne_of_gt hL]
    rw [h1]
    have h2 : (t₀ - L) / L ≤ (t₀ - L) / (t₀ / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hL2
    have h3 : (t₀ - L) / (t₀ / 2) = 2 * (t₀ - L) / t₀ := by field_simp [ne_of_gt ht₀]
    linarith
  rw [hfac]
  have hnn : 0 ≤ Real.sqrt (2 / (Real.pi * t₀)) * Real.sqrt (t₀ / L) -
      Real.sqrt (2 / (Real.pi * t₀)) := by
    nlinarith [Real.sqrt_nonneg (2 / (Real.pi * t₀))]
  rw [abs_of_nonneg hnn]
  have hrew : Real.sqrt (2 / (Real.pi * t₀)) * Real.sqrt (t₀ / L) -
      Real.sqrt (2 / (Real.pi * t₀)) =
      Real.sqrt (2 / (Real.pi * t₀)) * (Real.sqrt (t₀ / L) - 1) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (le_trans hsqrt_le hdiff_le)
    (Real.sqrt_nonneg (2 / (Real.pi * t₀)))

private lemma sqrt_two_div_pi_bounds {s : ℝ} (hs : 0 < s) :
    1 / (2 * s ^ 4) ≤ Real.sqrt (2 / (Real.pi * s ^ 8)) ∧
    Real.sqrt (2 / (Real.pi * s ^ 8)) ≤ 1 / s ^ 4 := by
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hs4 : 0 < s ^ 4 := by positivity
  have hs8 : 0 < s ^ 8 := by positivity
  constructor
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * s ^ 4))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow]
    have hsq : (2 * s ^ 4) ^ 2 = 4 * s ^ 8 := by ring
    rw [hsq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / s ^ 4)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow]
    have hsq : (s ^ 4) ^ 2 = s ^ 8 := by ring
    rw [hsq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma single_diff_asymp
    (a : ℕ → ℕ) (C_a c v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {K_asymp : ℝ} (hK_pos : 0 < K_asymp)
    (hAsymp : ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
      |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
          ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
        K_asymp * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) /
          (Real.log (1 / α)) ^ ((3 : ℝ) / 2))
    {D : ℕ} (K₀ : ℕ)
    (s : ℝ) (hs_ge : max 2 (max (|c| + 1) (|Real.log (8 * (D : ℝ) + 1)| + 1)) ≤ s)
    (hs_CD : 40 * (8 * (D : ℝ) + 1) ≤ s ^ 8)
    (ht₀_eq : (K₀ : ℝ) + v - c = s ^ 8)
    (j : ℤ) (hj_abs : |(j : ℝ)| ≤ 10 * s)
    (hj_B : (j : ℝ) ≥ -(Real.log (s ^ 8) + 2))
    (hj_pos : 0 ≤ (K₀ : ℤ) + j)
    (m : Fin D) :
    let t₀ := s ^ 8
    let δ := Real.exp (-t₀)
    let k : ℕ := ((K₀ : ℤ) + j).toNat
    let d : ℝ := Real.exp (-((k : ℝ) + 1 - c))
    let lam : ℝ := Real.exp (v - (j : ℝ) - 1)
    let α := δ + ((m.1 + 1 : ℕ) : ℝ) * d
    let R := Real.sqrt (2 / (Real.pi * t₀))
    |δ * (constThreshSum a k α - constThreshSum a K₀ α) -
      (-(j : ℝ) * R / (1 + ((m.1 + 1 : ℕ) : ℝ) * lam))| ≤
      R * ((72016 * K_asymp + 180) / s ^ 5) := by
  intro t₀ δ k d lam α R
  have hs_ge2 : (2 : ℝ) ≤ s := le_trans (le_max_left _ _) hs_ge
  have hs_pos : 0 < s := by linarith
  have hs_c : |c| + 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge
  have hs_CDlog : |Real.log (8 * (D : ℝ) + 1)| + 1 ≤ s :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_ge
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_ge1 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ s ^ 8 := by nlinarith [pow_nonneg (le_of_lt hs_pos) 6]
    exact this
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hk_cast : (k : ℝ) = (K₀ : ℝ) + (j : ℝ) := by
    have h1 : (k : ℤ) = (K₀ : ℤ) + j := Int.toNat_of_nonneg hj_pos
    exact_mod_cast h1
  have hd_eq : d = δ * lam := by
    simp only [d, δ, lam, ← Real.exp_add]
    congr 1
    linarith [ht₀_eq, hk_cast]
  set F : ℝ := 1 + ((m.1 + 1 : ℕ) : ℝ) * lam
  have hF_gt1 : 1 < F := by
    have hlam : 0 < lam := Real.exp_pos _
    have hm1 : (0 : ℝ) < ((m.1 + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hF_pos : 0 < F := by linarith
  have hα_eq : α = δ * F := by simp only [α, F, hd_eq]; ring
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  -- Bound F ≤ C_D * t₀
  set C_D : ℝ := 8 * (D : ℝ) + 1
  have hCD_ge1 : 1 ≤ C_D := by simp only [C_D]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hlam_le : lam ≤ 8 * t₀ := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hv1 : v ≤ 1 := hv.2
    have harg : v - (j : ℝ) - 1 ≤ Real.log t₀ + 2 := by
      simp only [t₀]; linarith
    calc
      lam = Real.exp (v - (j : ℝ) - 1) := rfl
      _ ≤ Real.exp (Real.log t₀ + 2) := Real.exp_le_exp.mpr harg
      _ = t₀ * Real.exp 2 := by rw [Real.exp_add, Real.exp_log ht₀_pos]
      _ ≤ t₀ * 8 := mul_le_mul_of_nonneg_left hexp2 (le_of_lt ht₀_pos)
      _ = 8 * t₀ := by ring
  have hF_le : F ≤ C_D * t₀ := by
    have hm_le : ((m.1 + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt m.2)
    have hlam_nn : 0 ≤ lam := le_of_lt (Real.exp_pos _)
    have h1 : ((m.1 + 1 : ℕ) : ℝ) * lam ≤ (D : ℝ) * (8 * t₀) :=
      mul_le_mul hm_le hlam_le hlam_nn (Nat.cast_nonneg D)
    simp only [F, C_D]
    nlinarith
  -- Show α ≤ 1 / 10
  have hα_le : α ≤ 1 / 10 := by
    have hexp_ge : t₀ ^ 2 / 4 ≤ Real.exp t₀ := by
      have h1 : t₀ / 2 ≤ Real.exp (t₀ / 2) := by linarith [Real.add_one_le_exp (t₀ / 2)]
      have h2 : Real.exp t₀ = Real.exp (t₀ / 2) * Real.exp (t₀ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hδ_le : δ ≤ 4 / t₀ ^ 2 := by
      simp only [δ, Real.exp_neg, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.exp_pos t₀) (by positivity)]
      nlinarith
    calc
      α = δ * F := hα_eq
      _ ≤ (4 / t₀ ^ 2) * (C_D * t₀) :=
            mul_le_mul hδ_le hF_le (le_of_lt hF_pos) (by positivity)
      _ = 4 * C_D / t₀ := by field_simp [ne_of_gt ht₀_pos]
      _ ≤ 1 / 10 := by
            rw [div_le_div_iff₀ ht₀_pos (by norm_num)]
            simp only [C_D, t₀]; linarith
  -- Compute L = log (1 / α) = t₀ - q
  set q : ℝ := Real.log F
  set L : ℝ := Real.log (1 / α)
  have hq_pos : 0 < q := Real.log_pos hF_gt1
  have hL_eq : L = t₀ - q := by
    have h1 : 1 / α = Real.exp t₀ / F := by
      rw [hα_eq, show δ = Real.exp (-t₀) from rfl, Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos t₀), ne_of_gt hF_pos]
    simp only [L, q, h1, Real.log_div (ne_of_gt (Real.exp_pos t₀)) (ne_of_gt hF_pos),
      Real.log_exp]
  have hlog_t₀_le : Real.log t₀ ≤ 8 * s := by
    have h1 : Real.log t₀ = 8 * Real.log s := by
      simp only [t₀, Real.log_pow]; ring
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    linarith
  have hq_le : q ≤ 9 * s := by
    calc
      q = Real.log F := rfl
      _ ≤ Real.log (C_D * t₀) := Real.log_le_log hF_pos hF_le
      _ = Real.log C_D + Real.log t₀ := Real.log_mul (by linarith) (ne_of_gt ht₀_pos)
      _ ≤ |Real.log C_D| + 8 * s := by linarith [le_abs_self (Real.log C_D)]
      _ ≤ 9 * s := by simp only [C_D] at *; linarith
  have hs7_ge : (18 : ℝ) ≤ s ^ 7 := by
    have h2 : (2 : ℝ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (by norm_num) hs_ge2 7
    norm_num at h2
    linarith
  have hL_ge : t₀ / 2 ≤ L := by
    rw [hL_eq]
    have : 9 * s ≤ s ^ 8 / 2 := by
      have : 18 * s ≤ s ^ 7 * s := mul_le_mul_of_nonneg_right hs7_ge (le_of_lt hs_pos)
      have hpow : s ^ 7 * s = s ^ 8 := by ring
      linarith
    simp only [t₀]; linarith
  have hL_pos : 0 < L := by linarith
  have hL_le : L ≤ t₀ := by linarith
  -- Apply hAsymp at k and K₀
  have hasymp_k := hAsymp α hα_pos hα_le k
  have hasymp_K := hAsymp α hα_pos hα_le K₀
  set RL : ℝ := Real.sqrt (2 / (Real.pi * L))
  have hsub_asymp :
      |α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL)| ≤
        K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) := by
    have h1 : α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL) =
        (α * constThreshSum a k α - (-RL * ((k : ℝ) + 2 / 3 - L - C_a))) -
        (α * constThreshSum a K₀ α - (-RL * ((K₀ : ℝ) + 2 / 3 - L - C_a))) := by
      rw [hk_cast]; ring
    rw [h1]
    calc
      |(α * constThreshSum a k α - (-RL * ((k : ℝ) + 2 / 3 - L - C_a))) -
        (α * constThreshSum a K₀ α - (-RL * ((K₀ : ℝ) + 2 / 3 - L - C_a)))|
          ≤ |α * constThreshSum a k α - (-RL * ((k : ℝ) + 2 / 3 - L - C_a))| +
            |α * constThreshSum a K₀ α - (-RL * ((K₀ : ℝ) + 2 / 3 - L - C_a))| := abs_sub _ _
      _ ≤ K_asymp * (1 + |(k : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) +
          K_asymp * (1 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) := add_le_add hasymp_k hasymp_K
      _ = K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) := by ring
  -- Divide by F > 1
  have hdiv_asymp :
      |δ * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL / F)| ≤
        K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) := by
    have hrew : δ * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL / F) =
        (α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL)) / F := by
      rw [hα_eq]; field_simp [ne_of_gt hF_pos]
    rw [hrew, abs_div, abs_of_pos hF_pos]
    calc
      |α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL)| / F
          ≤ |α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (le_of_lt hF_gt1)
      _ = |α * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL)| := div_one _
      _ ≤ K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) := hsub_asymp
  -- Bound |K₀ - L| and |k - L|
  have hcv_abs : |c - v| ≤ s := by
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have habs_v : |v| ≤ 1 := by rw [abs_of_nonneg hv0]; exact hv1
    calc
      |c - v| ≤ |c| + |v| := abs_sub c v
      _ ≤ |c| + 1 := by linarith
      _ ≤ s := hs_c
  have hKL_abs : |(K₀ : ℝ) - L| ≤ 10 * s := by
    have h1 : (K₀ : ℝ) - L = (c - v) + q := by linarith [ht₀_eq, hL_eq]
    rw [h1]
    calc
      |(c - v) + q| ≤ |c - v| + |q| := abs_add_le _ _
      _ = |c - v| + q := by rw [abs_of_pos hq_pos]
      _ ≤ s + 9 * s := by linarith
      _ = 10 * s := by ring
  have hkL_abs : |(k : ℝ) - L| ≤ 20 * s := by
    have h1 : (k : ℝ) - L = (j : ℝ) + ((K₀ : ℝ) - L) := by rw [hk_cast]; ring
    rw [h1]
    calc
      |(j : ℝ) + ((K₀ : ℝ) - L)| ≤ |(j : ℝ)| + |(K₀ : ℝ) - L| := abs_add_le _ _
      _ ≤ 10 * s + 10 * s := by linarith
      _ = 20 * s := by ring
  have hnum_le : 2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3 ≤ 9002 * s ^ 3 := by
    have h1 : |(k : ℝ) - L| ^ 3 ≤ (20 * s) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hkL_abs 3
    have h2 : |(K₀ : ℝ) - L| ^ 3 ≤ (10 * s) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hKL_abs 3
    have hs3 : (1 : ℝ) ≤ s ^ 3 := by
      have : (1 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      simpa using this
    have h1' : (20 * s) ^ 3 = 8000 * s ^ 3 := by ring
    have h2' : (10 * s) ^ 3 = 1000 * s ^ 3 := by ring
    linarith only [h1, h2, h1', h2', hs3]
  have hL32_ge : s ^ 12 / 4 ≤ L ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves (le_of_lt hL_pos)]
    have hsqrt_ge : s ^ 4 / 2 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ s ^ 4 / 2)]
      refine Real.sqrt_le_sqrt ?_
      have hsq : (s ^ 4 / 2) ^ 2 = s ^ 8 / 4 := by ring
      rw [hsq]
      simp only [t₀] at hL_ge
      linarith
    have hL_ge' : s ^ 8 / 2 ≤ L := hL_ge
    calc
      s ^ 12 / 4 = (s ^ 8 / 2) * (s ^ 4 / 2) := by ring
      _ ≤ L * Real.sqrt L := mul_le_mul hL_ge' hsqrt_ge (by positivity) (le_of_lt hL_pos)
  have herr1 :
      K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2) ≤
        R * (72016 * K_asymp / s ^ 5) := by
    have hR_lb := (sqrt_two_div_pi_bounds hs_pos).1
    have hR_lb' : 1 / (2 * s ^ 4) ≤ R := hR_lb
    calc
      K_asymp * (2 + |(k : ℝ) - L| ^ 3 + |(K₀ : ℝ) - L| ^ 3) / L ^ ((3 : ℝ) / 2)
          ≤ K_asymp * (9002 * s ^ 3) / (s ^ 12 / 4) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hL32_ge
            exact mul_le_mul_of_nonneg_left hnum_le (le_of_lt hK_pos)
      _ = (1 / (2 * s ^ 4)) * (72016 * K_asymp / s ^ 5) := by
            field_simp [ne_of_gt hs_pos]; ring
      _ ≤ R * (72016 * K_asymp / s ^ 5) :=
            mul_le_mul_of_nonneg_right hR_lb' (by positivity)
  -- Bound the RL → R term
  have herr2 : |-(j : ℝ) * RL / F - (-(j : ℝ) * R / F)| ≤ R * (180 / s ^ 5) := by
    have hrew : -(j : ℝ) * RL / F - (-(j : ℝ) * R / F) = (-(j : ℝ) / F) * (RL - R) := by ring
    rw [hrew, abs_mul, abs_div, abs_neg, abs_of_pos hF_pos]
    have hRL_diff := sqrt_inv_diff_le hL_pos hL_le hL_ge
    have hq_diff : t₀ - L = q := by linarith [hL_eq]
    rw [hq_diff] at hRL_diff
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    calc
      (|(j : ℝ)| / F) * |RL - R|
          ≤ |(j : ℝ)| * (R * (2 * q / t₀)) := by
            refine mul_le_mul ?_ hRL_diff (abs_nonneg _) (abs_nonneg _)
            exact div_le_self (abs_nonneg _) (le_of_lt hF_gt1)
      _ ≤ (10 * s) * (R * (2 * (9 * s) / s ^ 8)) := by
            refine mul_le_mul hj_abs ?_ (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hR_nn
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = R * (180 / s ^ 6) := by field_simp [ne_of_gt hs_pos]; ring
      _ ≤ R * (180 / s ^ 5) := by
            refine mul_le_mul_of_nonneg_left ?_ hR_nn
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            calc
              s ^ 5 = s ^ 5 * 1 := (mul_one _).symm
              _ ≤ s ^ 5 * s := mul_le_mul_of_nonneg_left (by linarith only [hs_ge2]) (by positivity)
              _ = s ^ 6 := by ring
  -- Combine by triangle inequality
  calc
    |δ * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * R / F)|
        = |(δ * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL / F)) +
           (-(j : ℝ) * RL / F - (-(j : ℝ) * R / F))| := by ring_nf
    _ ≤ |δ * (constThreshSum a k α - constThreshSum a K₀ α) - (-(j : ℝ) * RL / F)| +
        |-(j : ℝ) * RL / F - (-(j : ℝ) * R / F)| := abs_add_le _ _
    _ ≤ R * (72016 * K_asymp / s ^ 5) + R * (180 / s ^ 5) :=
          add_le_add (le_trans hdiv_asymp herr1) herr2
    _ = R * ((72016 * K_asymp + 180) / s ^ 5) := by ring

private lemma poly_sum_asymp
    (a : ℕ → ℕ) (C_a c v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {K_asymp : ℝ} (hK_pos : 0 < K_asymp)
    (hAsymp : ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
      |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
          ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
        K_asymp * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) /
          (Real.log (1 / α)) ^ ((3 : ℝ) / 2))
    {D : ℕ} (p : Fin D → ℝ) (K₀ : ℕ)
    (s : ℝ) (hs_ge : max 2 (max (|c| + 1) (|Real.log (8 * (D : ℝ) + 1)| + 1)) ≤ s)
    (hs_CD : 40 * (8 * (D : ℝ) + 1) ≤ s ^ 8)
    (ht₀_eq : (K₀ : ℝ) + v - c = s ^ 8)
    (j : ℤ) (hj_abs : |(j : ℝ)| ≤ 10 * s)
    (hj_B : (j : ℝ) ≥ -(Real.log (s ^ 8) + 2))
    (hj_pos : 0 ≤ (K₀ : ℤ) + j) :
    let t₀ := s ^ 8
    let δ := Real.exp (-t₀)
    let k : ℕ := ((K₀ : ℤ) + j).toNat
    let d : ℝ := Real.exp (-((k : ℝ) + 1 - c))
    let R := Real.sqrt (2 / (Real.pi * t₀))
    |δ * (∑ m : Fin D, p m *
        (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
         constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) -
      (-(j : ℝ) * R * polyInt p v j)| ≤
      (∑ m : Fin D, |p m|) * (R * ((72016 * K_asymp + 180) / s ^ 5)) := by
  intro t₀ δ k d R
  have hrew : δ * (∑ m : Fin D, p m *
      (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
       constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))) -
      (-(j : ℝ) * R * polyInt p v j) =
      ∑ m : Fin D, p m *
        (δ * (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
              constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) -
         (-(j : ℝ) * R / (1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1)))) := by
    simp only [polyInt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hrew, Finset.sum_mul]
  calc
    |∑ m : Fin D, p m *
        (δ * (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
              constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) -
         (-(j : ℝ) * R / (1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1))))|
        ≤ ∑ m : Fin D, |p m *
            (δ * (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
                  constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d)) -
             (-(j : ℝ) * R / (1 + ((m.1 + 1 : ℕ) : ℝ) * Real.exp (v - (j : ℝ) - 1))))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin D, |p m| * (R * ((72016 * K_asymp + 180) / s ^ 5)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (single_diff_asymp a C_a c v hv hK_pos hAsymp K₀ s hs_ge hs_CD ht₀_eq
              j hj_abs hj_B hj_pos m)
            (abs_nonneg _)

private lemma blockSum_asymp
    (a : ℕ → ℕ) (C_a c v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {K_asymp : ℝ} (hK_pos : 0 < K_asymp)
    (hAsymp : ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
      |α * constThreshSum a k α -
        (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
          ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
        K_asymp * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) /
          (Real.log (1 / α)) ^ ((3 : ℝ) / 2))
    {D : ℕ} {pLo pHi : Fin D → ℝ}
    (hLo : ∀ u ∈ Set.Icc (0 : ℝ) 1, polyEval pLo u ≤ indBlock u)
    (hHi : ∀ u ∈ Set.Icc (0 : ℝ) 1, indBlock u ≤ polyEval pHi u)
    (hInt : ∀ j : ℤ, polyInt pLo v j ≤ blockWeight j v ∧ blockWeight j v ≤ polyInt pHi v j)
    (K₀ : ℕ)
    (s : ℝ) (hs_ge : max 2 (max (|c| + 1) (|Real.log (8 * (D : ℝ) + 1)| + 1)) ≤ s)
    (hs_CD : 40 * (8 * (D : ℝ) + 1) ≤ s ^ 8)
    (ht₀_eq : (K₀ : ℝ) + v - c = s ^ 8)
    (j : ℤ) (hj_abs : |(j : ℝ)| ≤ 10 * s)
    (hj_B : (j : ℝ) ≥ -(Real.log (s ^ 8) + 2))
    (hj_pos : 0 ≤ (K₀ : ℤ) + j) :
    let t₀ := s ^ 8
    let δ := Real.exp (-t₀)
    let R := Real.sqrt (2 / (Real.pi * t₀))
    let Pmax := ∑ m : Fin D, (|pLo m| + |pHi m|)
    let bSum : ℝ := ∑' n : ℕ, if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0
    |δ * bSum - (-(j : ℝ) * R * blockWeight j v)| ≤
      |(j : ℝ)| * R * (polyInt pHi v j - polyInt pLo v j) +
        Pmax * (R * ((72016 * K_asymp + 180) / s ^ 5)) := by
  intro t₀ δ R Pmax bSum
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  set E1 : ℝ := R * ((72016 * K_asymp + 180) / s ^ 5)
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ s := le_trans (le_max_left _ _) hs_ge
    linarith
  have hE1_nn : 0 ≤ E1 := by positivity
  have hLo_sum_le : (∑ m : Fin D, |pLo m|) ≤ Pmax :=
    Finset.sum_le_sum fun m _ => by linarith [abs_nonneg (pHi m)]
  have hHi_sum_le : (∑ m : Fin D, |pHi m|) ≤ Pmax :=
    Finset.sum_le_sum fun m _ => by linarith [abs_nonneg (pLo m)]
  set k : ℕ := ((K₀ : ℤ) + j).toNat
  set d : ℝ := Real.exp (-((k : ℝ) + 1 - c))
  set sLo : ℝ := ∑ m : Fin D, pLo m *
    (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
     constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))
  set sHi : ℝ := ∑ m : Fin D, pHi m *
    (constThreshSum a k (δ + ((m.1 + 1 : ℕ) : ℝ) * d) -
     constThreshSum a K₀ (δ + ((m.1 + 1 : ℕ) : ℝ) * d))
  have hasLo : |δ * sLo - (-(j : ℝ) * R * polyInt pLo v j)| ≤ Pmax * E1 := by
    refine le_trans (poly_sum_asymp a C_a c v hv hK_pos hAsymp pLo K₀ s hs_ge hs_CD ht₀_eq
      j hj_abs hj_B hj_pos) ?_
    exact mul_le_mul_of_nonneg_right hLo_sum_le hE1_nn
  have hasHi : |δ * sHi - (-(j : ℝ) * R * polyInt pHi v j)| ≤ Pmax * E1 := by
    refine le_trans (poly_sum_asymp a C_a c v hv hK_pos hAsymp pHi K₀ s hs_ge hs_CD ht₀_eq
      j hj_abs hj_B hj_pos) ?_
    exact mul_le_mul_of_nonneg_right hHi_sum_le hE1_nn
  have hsand := blockSum_sandwich a hLo hHi c K₀ j hj_pos hδ_pos
  rcases hInt j with ⟨hW_lo, hW_hi⟩
  rcases abs_le.mp hasLo with ⟨hLo_lb, hLo_ub⟩
  rcases abs_le.mp hasHi with ⟨hHi_lb, hHi_ub⟩
  refine abs_le.mpr ?_
  by_cases hj0 : j ≤ 0
  · rcases hsand.1 hj0 with ⟨hb_lo, hb_hi⟩
    have hj_r : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
    have habs_j : |(j : ℝ)| = -(j : ℝ) := abs_of_nonpos hj_r
    have hmul_lo : δ * sLo ≤ δ * bSum := mul_le_mul_of_nonneg_left hb_lo (le_of_lt hδ_pos)
    have hmul_hi : δ * bSum ≤ δ * sHi := mul_le_mul_of_nonneg_left hb_hi (le_of_lt hδ_pos)
    have hJR_nn : 0 ≤ (-(j : ℝ)) * R := mul_nonneg (by linarith only [hj_r]) hR_nn
    have hgap1 : (-(j : ℝ)) * R * (blockWeight j v - polyInt pLo v j) ≤
        (-(j : ℝ)) * R * (polyInt pHi v j - polyInt pLo v j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hW_hi]) hJR_nn
    have hgap2 : (-(j : ℝ)) * R * (polyInt pHi v j - blockWeight j v) ≤
        (-(j : ℝ)) * R * (polyInt pHi v j - polyInt pLo v j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hW_lo]) hJR_nn
    rw [habs_j]
    constructor
    · linarith only [hmul_lo, hLo_lb, hgap1]
    · linarith only [hmul_hi, hHi_ub, hgap2]
  · have hj_ge : 0 ≤ j := by omega
    rcases hsand.2 hj_ge with ⟨hb_lo, hb_hi⟩
    have hj_r : 0 ≤ (j : ℝ) := by exact_mod_cast hj_ge
    have habs_j : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg hj_r
    have hmul_lo : δ * sHi ≤ δ * bSum := mul_le_mul_of_nonneg_left hb_lo (le_of_lt hδ_pos)
    have hmul_hi : δ * bSum ≤ δ * sLo := mul_le_mul_of_nonneg_left hb_hi (le_of_lt hδ_pos)
    have hJR_nn : 0 ≤ (j : ℝ) * R := mul_nonneg hj_r hR_nn
    have hgap1 : (j : ℝ) * R * (polyInt pHi v j - blockWeight j v) ≤
        (j : ℝ) * R * (polyInt pHi v j - polyInt pLo v j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hW_lo]) hJR_nn
    have hgap2 : (j : ℝ) * R * (blockWeight j v - polyInt pLo v j) ≤
        (j : ℝ) * R * (polyInt pHi v j - polyInt pLo v j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hW_hi]) hJR_nn
    rw [habs_j]
    constructor
    · linarith only [hmul_lo, hHi_lb, hgap1]
    · linarith only [hmul_hi, hLo_ub, hgap2]

/-! ### Section F: Main asymptotic theorem -/

private lemma main_asymp
    (a : ℕ → ℕ) (C_a c v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ : ∀ {α : ℝ}, 0 < α → 1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1)
    (hAsymp : ∃ K : ℝ, 0 < K ∧
      ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
        |α * constThreshSum a k α -
          (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
            ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
          K * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) / (Real.log (1 / α)) ^ ((3 : ℝ) / 2))
    (hPsiSum : Filter.Tendsto
      (fun N : ℕ => v - ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v)
      Filter.atTop (nhds (psiFunc v)))
    (hSand : ∀ ε : ℝ, 0 < ε →
      ∃ (D : ℕ) (pLo pHi : Fin D → ℝ),
        (∀ u ∈ Set.Icc (0 : ℝ) 1, polyEval pLo u ≤ indBlock u) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, indBlock u ≤ polyEval pHi u) ∧
        (∀ v' ∈ Set.Icc (0 : ℝ) 1, ∀ B : ℕ,
          ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            |(j : ℝ)| *
              (∫ w in Set.Ioi (0 : ℝ),
                Real.exp (-w) *
                  (polyEval pHi (Real.exp (-Real.exp (v' - (j : ℝ) - 1) * w)) -
                   polyEval pLo (Real.exp (-Real.exp (v' - (j : ℝ) - 1) * w)))) ≤ ε))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K_min : ℕ, ∀ K₀ : ℕ, K_min ≤ K₀ →
      let t₀ := (K₀ : ℝ) + v - c
      let δ := Real.exp (-t₀)
      1 ≤ t₀ ∧
      |δ * dirichletSign a c δ -
        Real.sqrt (2 / (Real.pi * t₀)) * (psiFunc v - (c + 2 / 3 - C_a))| ≤
        ε₀ * Real.sqrt (2 / (Real.pi * t₀)) := by
  rcases hAsymp with ⟨K_asymp, hK_pos, hAsymp⟩
  rcases hSand (ε₀ / 4) (by linarith) with ⟨D, pLo, pHi, hLo, hHi, hGap⟩
  rcases sand_bounds hLo hHi hGap v hv with ⟨hInt, hSandSum⟩
  -- Pick B_psi from hPsiSum
  have hPsi_ev : ∀ᶠ N : ℕ in Filter.atTop,
      |(v - ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v) - psiFunc v| <
        ε₀ / 4 := by
    have hmem : Metric.ball (psiFunc v) (ε₀ / 4) ∈ nhds (psiFunc v) :=
      Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [hPsiSum.eventually hmem] with N hN
    rw [Real.dist_eq] at hN
    exact hN
  rw [Filter.eventually_atTop] at hPsi_ev
  rcases hPsi_ev with ⟨B_psi, hB_psi⟩
  -- Define constants to set S₀
  set Pmax : ℝ := ∑ m : Fin D, (|pLo m| + |pHi m|)
  have hPmax_nn : 0 ≤ Pmax := Finset.sum_nonneg fun m _ => by positivity
  set M_err : ℝ :=
    max (32 * K_asymp * (1 + (|c| + 1) ^ 3) / ε₀)
    (max (32 * 6 / ε₀)
    (max (4 * 21 * Pmax * (72016 * K_asymp + 180) / ε₀)
    (max (40 * (8 * (D : ℝ) + 1)) (Real.exp (B_psi : ℝ)))))
  set S₀ : ℝ :=
    max 2 (max (|c| + 1) (max (|Real.log (8 * (D : ℝ) + 1)| + 1) (max M_err 16)))
  have hS₀_ge2 : (2 : ℝ) ≤ S₀ := le_max_left _ _
  have hS₀_pos : 0 < S₀ := by linarith
  refine ⟨Nat.ceil (S₀ ^ 8 + |c| + 2), fun K₀ hK₀ => ?_⟩
  intro t₀ δ
  have ht₀_ge_S₀8 : S₀ ^ 8 ≤ t₀ := by
    have h1 : S₀ ^ 8 + |c| + 2 ≤ (K₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK₀)
    have h2 : -|c| ≤ -c := neg_le_neg (le_abs_self c)
    have hv0 : 0 ≤ v := hv.1
    simp only [t₀]
    linarith
  have ht₀_ge16 : 16 ≤ t₀ := by
    have h1 : (2 : ℝ) ^ 8 ≤ S₀ ^ 8 := pow_le_pow_left₀ (by norm_num) hS₀_ge2 8
    norm_num at h1
    linarith
  have ht₀_ge1 : 1 ≤ t₀ := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  refine ⟨ht₀_ge1, ?_⟩
  -- Set s = sqrt(sqrt(sqrt t₀))
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt t₀))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht₀_pos))
  have hs2 : s ^ 2 = Real.sqrt (Real.sqrt t₀) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = Real.sqrt t₀ := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs2, Real.sq_sqrt (Real.sqrt_nonneg t₀)]
  have hs8 : s ^ 8 = t₀ := by
    have : s ^ 8 = (s ^ 4) ^ 2 := by ring
    rw [this, hs4, Real.sq_sqrt (le_of_lt ht₀_pos)]
  have hs_ge_S₀ : S₀ ≤ s := by
    by_contra hlt
    push Not at hlt
    have h8 : s ^ 8 < S₀ ^ 8 := pow_lt_pow_left₀ hlt (le_of_lt hs_pos) (by norm_num)
    linarith only [h8, hs8, ht₀_ge_S₀8]
  have hs_ge2 : (2 : ℝ) ≤ s := le_trans hS₀_ge2 hs_ge_S₀
  have hs_ge_c : |c| + 1 ≤ s :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge_S₀
  have hs_ge_CDlog : |Real.log (8 * (D : ℝ) + 1)| + 1 ≤ s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hs_ge_S₀
  have hs_ge_Merr : M_err ≤ s :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hs_ge_S₀
  have hs_ge_main : max 2 (max (|c| + 1) (|Real.log (8 * (D : ℝ) + 1)| + 1)) ≤ s :=
    max_le hs_ge2 (max_le hs_ge_c hs_ge_CDlog)
  have hs_le_s4 : s ≤ s ^ 4 := by
    have h1 : (1 : ℝ) ≤ s ^ 3 := by
      have : (1 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      simpa using this
    nlinarith
  have hs_le_s8 : s ≤ s ^ 8 := by
    have h1 : (1 : ℝ) ≤ s ^ 7 := by
      have : (1 : ℝ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
      simpa using this
    nlinarith
  have hs_CD : 40 * (8 * (D : ℝ) + 1) ≤ s ^ 8 := by
    have h1 : 40 * (8 * (D : ℝ) + 1) ≤ M_err :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith
  -- Set B = ceil(log t₀) + 1
  set B : ℕ := Nat.ceil (Real.log t₀) + 1
  have hlog_t₀_pos : 0 < Real.log t₀ := Real.log_pos (by linarith)
  have hlog_t₀_le : Real.log t₀ ≤ 8 * s := by
    have h1 : Real.log t₀ = 8 * Real.log s := by
      rw [← hs8, Real.log_pow]; ring
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    linarith
  have hB_lb : Real.log t₀ + 1 ≤ (B : ℝ) := by
    simp only [B]; push_cast; linarith [Nat.le_ceil (Real.log t₀)]
  have hB_ub : (B : ℝ) ≤ Real.log t₀ + 2 := by
    simp only [B]; push_cast
    have := Nat.ceil_lt_add_one (le_of_lt hlog_t₀_pos)
    linarith
  have hB_le_10s : (B : ℝ) ≤ 10 * s := by linarith
  have hB_ge_psi : B_psi ≤ B := by
    have hexp_le : Real.exp (B_psi : ℝ) ≤ t₀ := by
      have h1 : Real.exp (B_psi : ℝ) ≤ M_err :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith
    have hlog_ge : (B_psi : ℝ) ≤ Real.log t₀ := by
      rw [← Real.log_exp (B_psi : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have : (B_psi : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hB_lt_K₀ : (B : ℝ) ≤ (K₀ : ℝ) := by
    have hK_ge : s ^ 8 - 1 - |c| ≤ (K₀ : ℝ) := by
      have hv1 : v ≤ 1 := hv.2
      have hc : -|c| ≤ c := neg_abs_le c
      simp only [t₀] at hs8
      linarith only [hs8, hv1, hc]
    have hs8_ge : 11 * s ≤ s ^ 8 := by
      have h1 : (2 : ℝ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (by norm_num) hs_ge2 7
      norm_num at h1
      have h2 : 11 * s ≤ s ^ 7 * s := by nlinarith only [h1, hs_pos]
      linarith only [h2, show s ^ 7 * s = s ^ 8 by ring]
    linarith only [hK_ge, hs8_ge, hB_le_10s, hs_ge_c]
  -- Decomposition
  have hδ_pos : 0 < δ := Real.exp_pos _
  set R : ℝ := Real.sqrt (2 / (Real.pi * t₀))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_lb : 1 / (2 * s ^ 4) ≤ R := by
    simpa [R, hs8] using (sqrt_two_div_pi_bounds hs_pos).1
  have hdecomp := dirichletSign_sub_constThreshSum a c K₀ B hδ_pos
  set lowT : ℝ := ∑' n : ℕ, if 2 ≤ n ∧ kThresh c n < (K₀ : ℤ) - (B : ℤ)
    then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0
  set highT : ℝ := ∑' n : ℕ, if 2 ≤ n ∧ (K₀ : ℤ) + (B : ℤ) < kThresh c n
    then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0
  set blkSum : ℤ → ℝ := fun j =>
    ∑' n : ℕ, if 2 ≤ n ∧ kThresh c n = (K₀ : ℤ) + j
      then (signFn a c n - constSign a K₀ n) / (n : ℝ) ^ (1 + δ) else 0
  -- Piece 1: constThreshSum a K₀ δ
  have hP1 : |δ * constThreshSum a K₀ δ - R * (v - (c + 2 / 3 - C_a))| ≤
      (ε₀ / 16) * R := by
    have hδ_le : δ ≤ 1 / 10 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h1 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
        have h2 : (Real.exp 1) ^ 4 = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        norm_num at h1
        linarith
      have hexp_t₀ : (10 : ℝ) ≤ Real.exp t₀ := by
        have : Real.exp 4 ≤ Real.exp t₀ := Real.exp_le_exp.mpr (by linarith)
        linarith
      simp only [δ, Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_t₀
    have hlog_inv : Real.log (1 / δ) = t₀ := by
      simp only [δ, one_div, Real.exp_neg, inv_inv, Real.log_exp]
    have ha := hAsymp δ hδ_pos hδ_le K₀
    rw [hlog_inv] at ha
    have hmain : -R * ((K₀ : ℝ) + 2 / 3 - t₀ - C_a) = R * (v - (c + 2 / 3 - C_a)) := by
      simp only [t₀]; ring
    rw [hmain] at ha
    have hK_t₀ : |(K₀ : ℝ) - t₀| ≤ |c| + 1 := by
      have h1 : (K₀ : ℝ) - t₀ = c - v := by simp only [t₀]; ring
      rw [h1]
      have hv0 : 0 ≤ v := hv.1
      have hv1 : v ≤ 1 := hv.2
      calc
        |c - v| ≤ |c| + |v| := abs_sub c v
        _ = |c| + v := by rw [abs_of_nonneg hv0]
        _ ≤ |c| + 1 := by linarith
    have ht32 : t₀ ^ ((3 : ℝ) / 2) = s ^ 12 := by
      rw [rpow_three_halves (le_of_lt ht₀_pos), ← hs4, ← hs8]; ring
    rw [ht32] at ha
    have hM1 : 32 * K_asymp * (1 + (|c| + 1) ^ 3) / ε₀ ≤ s :=
      le_trans (le_max_left _ _) hs_ge_Merr
    have hM1' : 32 * K_asymp * (1 + (|c| + 1) ^ 3) ≤ ε₀ * s ^ 8 := by
      have h1 : 32 * K_asymp * (1 + (|c| + 1) ^ 3) ≤ ε₀ * s := by
        have := (div_le_iff₀ hε₀).mp hM1
        linarith only [this]
      nlinarith only [h1, hs_le_s8, hε₀]
    refine le_trans ha ?_
    have hcube : |(K₀ : ℝ) - t₀| ^ 3 ≤ (|c| + 1) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hK_t₀ 3
    calc
      K_asymp * (1 + |(K₀ : ℝ) - t₀| ^ 3) / s ^ 12
          ≤ K_asymp * (1 + (|c| + 1) ^ 3) / s ^ 12 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith only [hcube]) (le_of_lt hK_pos)
      _ = (1 / (2 * s ^ 4)) * (2 * K_asymp * (1 + (|c| + 1) ^ 3) / s ^ 8) := by
            field_simp [ne_of_gt hs_pos]
      _ ≤ R * (ε₀ / 16) := by
            refine mul_le_mul hR_lb ?_ (by positivity) (le_of_lt hR_pos)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hM1']
      _ = (ε₀ / 16) * R := by ring
  -- Helper bound: 1 / t₀ ≤ (ε₀ / (16 * 6)) * R
  have h_inv_t₀ : 6 / t₀ ≤ (ε₀ / 16) * R := by
    have hM2 : 32 * 6 / ε₀ ≤ s :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge_Merr
    have hM2' : 192 ≤ ε₀ * s ^ 4 := by
      have h1 : 32 * 6 ≤ ε₀ * s := by
        have := (div_le_iff₀ hε₀).mp hM2
        linarith only [this]
      nlinarith only [h1, hs_le_s4, hε₀]
    calc
      6 / t₀ = (1 / (2 * s ^ 4)) * (12 / s ^ 4) := by
        rw [← hs8]; field_simp [ne_of_gt hs_pos]; ring
      _ ≤ R * (ε₀ / 16) := by
        refine mul_le_mul hR_lb ?_ (by positivity) (le_of_lt hR_pos)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hM2']
      _ = (ε₀ / 16) * R := by ring
  -- Piece 2: δ * (-constSign a K₀ 1)
  have hP2 : |δ * (-constSign a K₀ 1)| ≤ (ε₀ / 16) * R := by
    rw [abs_mul, abs_of_pos hδ_pos, abs_neg, constSign_abs, mul_one]
    have hδ_inv : δ ≤ 1 / t₀ := by
      simp only [δ, Real.exp_neg, inv_eq_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) ht₀_pos ?_
      linarith [Real.add_one_le_exp t₀]
    have : 1 / t₀ ≤ 6 / t₀ := by
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt ht₀_pos)
    linarith
  -- Piece 3: δ * lowT
  have hP3 : |δ * lowT| ≤ (ε₀ / 16) * R := by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hlo := lowTail_bound a c v hv.1 K₀ B ht₀_ge1 (by linarith)
    have : 2 / t₀ ≤ 6 / t₀ := div_le_div_of_nonneg_right (by norm_num) (le_of_lt ht₀_pos)
    linarith
  -- Piece 4: δ * highT
  have hP4 : |δ * highT| ≤ (ε₀ / 16) * R := by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hhi := highTail_bound a c v hv.2 hZ K₀ B ht₀_ge1 hB_lb
    linarith
  -- Piece 5: middle blocks
  have hP5 : |δ * (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), blkSum j) -
      R * (-(∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v))| ≤
      (ε₀ / 2) * R := by
    have hrew : δ * (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), blkSum j) -
        R * (-(∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v)) =
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          (δ * blkSum j - (-(j : ℝ) * R * blockWeight j v)) := by
      rw [Finset.mul_sum, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    set E1 : ℝ := R * ((72016 * K_asymp + 180) / s ^ 5)
    have hsum_le : |∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (δ * blkSum j - (-(j : ℝ) * R * blockWeight j v))| ≤
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          (|(j : ℝ)| * R * (polyInt pHi v j - polyInt pLo v j) + Pmax * E1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      have hj_abs : |(j : ℝ)| ≤ 10 * s := by
        rw [abs_le]
        have h1 : -((B : ℝ)) ≤ (j : ℝ) := by exact_mod_cast hj.1
        have h2 : (j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hj.2
        constructor <;> linarith only [h1, h2, hB_le_10s]
      have hj_B : (j : ℝ) ≥ -(Real.log (s ^ 8) + 2) := by
        have h1 : -((B : ℝ)) ≤ (j : ℝ) := by exact_mod_cast hj.1
        rw [hs8]; linarith only [h1, hB_ub]
      have hj_pos : 0 ≤ (K₀ : ℤ) + j := by
        have hB_le_K : (B : ℤ) ≤ (K₀ : ℤ) := by exact_mod_cast hB_lt_K₀
        omega
      have hba := blockSum_asymp a C_a c v hv hK_pos hAsymp hLo hHi hInt K₀ s
        hs_ge_main hs_CD hs8.symm j hj_abs hj_B hj_pos
      dsimp only at hba
      simpa only [hs8] using hba
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard : ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) ≤ 21 * s := by
      have hc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
        rw [Int.card_Icc]; omega
      rw [hc]; push_cast; linarith only [hB_le_10s, hs_ge2]
    have hterm1 : (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        |(j : ℝ)| * R * (polyInt pHi v j - polyInt pLo v j)) ≤ (ε₀ / 4) * R := by
      have hfactor : (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          |(j : ℝ)| * R * (polyInt pHi v j - polyInt pLo v j)) =
          (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            |(j : ℝ)| * (polyInt pHi v j - polyInt pLo v j)) * R := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right (hSandSum B) (le_of_lt hR_pos)
    have hterm2 : ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) * (Pmax * E1) ≤ (ε₀ / 4) * R := by
      have hM3 : 4 * 21 * Pmax * (72016 * K_asymp + 180) / ε₀ ≤ s :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hs_ge_Merr))
      have hM3' : 4 * 21 * Pmax * (72016 * K_asymp + 180) ≤ ε₀ * s ^ 4 := by
        have h1 : 4 * 21 * Pmax * (72016 * K_asymp + 180) ≤ ε₀ * s := by
          have := (div_le_iff₀ hε₀).mp hM3
          linarith only [this]
        nlinarith only [h1, hs_le_s4, hε₀]
      calc
        ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) * (Pmax * E1)
            ≤ (21 * s) * (Pmax * E1) := by
              refine mul_le_mul_of_nonneg_right hcard ?_
              have : 0 ≤ E1 := by positivity
              exact mul_nonneg hPmax_nn this
        _ = R * (21 * Pmax * (72016 * K_asymp + 180) / s ^ 4) := by
              simp only [E1]; field_simp [ne_of_gt hs_pos]
        _ ≤ R * (ε₀ / 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR_pos)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith only [hM3']
        _ = (ε₀ / 4) * R := by ring
    linarith only [hsum_le, hterm1, hterm2]
  -- Piece 6: psiFunc tail from hPsiSum
  have hP6 : |R * ((v - ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v) -
      psiFunc v)| ≤ (ε₀ / 4) * R := by
    rw [abs_mul, abs_of_pos hR_pos]
    have hlt := hB_psi B hB_ge_psi
    nlinarith only [hlt, hR_pos]
  -- Final triangle inequality
  have htotal : δ * dirichletSign a c δ - R * (psiFunc v - (c + 2 / 3 - C_a)) =
      (δ * constThreshSum a K₀ δ - R * (v - (c + 2 / 3 - C_a))) +
      (δ * (-constSign a K₀ 1)) +
      (δ * lowT) +
      (δ * highT) +
      (δ * (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), blkSum j) -
        R * (-(∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v))) +
      R * ((v - ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v) - psiFunc v) := by
    have hdir : dirichletSign a c δ =
        constThreshSum a K₀ δ + (-constSign a K₀ 1) + lowT +
        (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), blkSum j) + highT := by
      linarith [hdecomp]
    rw [hdir]
    ring
  rw [htotal]
  have habs6 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      |x1 + x2 + x3 + x4 + x5 + x6| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
    intro x1 x2 x3 x4 x5 x6
    linarith [abs_add_le (x1 + x2 + x3 + x4 + x5) x6,
      abs_add_le (x1 + x2 + x3 + x4) x5,
      abs_add_le (x1 + x2 + x3) x4,
      abs_add_le (x1 + x2) x3,
      abs_add_le x1 x2]
  have hsum6 := habs6
    (δ * constThreshSum a K₀ δ - R * (v - (c + 2 / 3 - C_a)))
    (δ * (-constSign a K₀ 1))
    (δ * lowT)
    (δ * highT)
    (δ * (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), blkSum j) -
      R * (-(∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v)))
    (R * ((v - ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (j : ℝ) * blockWeight j v) - psiFunc v))
  linarith

private lemma sqrt_mul_exp_ge {t : ℝ} (ht : 1 ≤ t) :
    t / 54 ≤ Real.sqrt (2 / (Real.pi * t)) * Real.exp t := by
  have ht_pos : 0 < t := by linarith
  have hsqrt : 1 / (2 * t) ≤ Real.sqrt (2 / (Real.pi * t)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * t))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hexp : t ^ 3 / 27 ≤ Real.exp t := by
    have h1 : t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
    have h2 : (t / 3) ^ 3 ≤ (Real.exp (t / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h3 : (Real.exp (t / 3)) ^ 3 = Real.exp t := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h3] at h2
    linarith [show (t / 3) ^ 3 = t ^ 3 / 27 by ring]
  calc
    t / 54 ≤ t ^ 2 / 54 := by nlinarith
    _ = (1 / (2 * t)) * (t ^ 3 / 27) := by field_simp [ne_of_gt ht_pos]; ring
    _ ≤ Real.sqrt (2 / (Real.pi * t)) * Real.exp t :=
          mul_le_mul hsqrt hexp (by positivity) (Real.sqrt_nonneg _)

end Part4

theorem exists_infinitelyManySignChanges_of_all
    (a : ℕ → ℕ) (C_a : ℝ)
    (hZ : ∀ {α : ℝ}, 0 < α → 1 / α ≤ realZeta α ∧ realZeta α ≤ 1 / α + 1)
    (hAsymp : ∃ K : ℝ, 0 < K ∧
      ∀ (α : ℝ), 0 < α → α ≤ 1 / 10 → ∀ (k : ℕ),
        |α * constThreshSum a k α -
          (-Real.sqrt (2 / (Real.pi * Real.log (1 / α))) *
            ((k : ℝ) + 2 / 3 - Real.log (1 / α) - C_a))| ≤
          K * (1 + |(k : ℝ) - Real.log (1 / α)| ^ 3) / (Real.log (1 / α)) ^ ((3 : ℝ) / 2))
    (hAbel : ∀ c : ℝ,
      (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ M < dirichletSign a c δ) →
      (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ dirichletSign a c δ < -M) →
      InfinitelyManySignChanges (harmSum a c))
    (hPsiSum : ∀ v : ℝ,
      Filter.Tendsto
        (fun N : ℕ => v - ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (j : ℝ) * blockWeight j v)
        Filter.atTop (nhds (psiFunc v)))
    (hPsiGap : (1 : ℝ) / 10000 < psiFunc (4 / 5) - psiFunc (3 / 10))
    (hSand : ∀ ε : ℝ, 0 < ε →
      ∃ (D : ℕ) (pLo pHi : Fin D → ℝ),
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          (∑ m : Fin D, pLo m * u ^ (m.1 + 1)) ≤
            (if Real.exp (-1) ≤ u ∧ u < Real.exp (-Real.exp (-1)) then (1 : ℝ) else 0)) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          (if Real.exp (-1) ≤ u ∧ u < Real.exp (-Real.exp (-1)) then (1 : ℝ) else 0) ≤
            (∑ m : Fin D, pHi m * u ^ (m.1 + 1))) ∧
        (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ B : ℕ,
          ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            |(j : ℝ)| *
              (∫ w in Set.Ioi (0 : ℝ),
                Real.exp (-w) *
                  ((∑ m : Fin D, pHi m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)) -
                   (∑ m : Fin D, pLo m * (Real.exp (-Real.exp (v - (j : ℝ) - 1) * w)) ^ (m.1 + 1)))) ≤ ε)) :
    ∃ c : ℝ, InfinitelyManySignChanges (harmSum a c) := by
  set c : ℝ := C_a - 2 / 3 + (psiFunc (3 / 10) + psiFunc (4 / 5)) / 2
  set γ : ℝ := (psiFunc (4 / 5) - psiFunc (3 / 10)) / 2
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  have hgap_pos : psiFunc (4 / 5) - (c + 2 / 3 - C_a) = γ := by simp only [c, γ]; ring
  have hgap_neg : psiFunc (3 / 10) - (c + 2 / 3 - C_a) = -γ := by simp only [c, γ]; ring
  refine ⟨c, hAbel c ?_ ?_⟩
  · -- Unbounded above via v = 4 / 5
    have h45_mem : (4 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rcases Part4.main_asymp a C_a c (4 / 5) h45_mem hZ hAsymp (hPsiSum (4 / 5)) hSand
      (ε₀ := γ / 2) (by linarith) with ⟨K_min, hK_min⟩
    intro M
    set K₀ : ℕ := max K_min (Nat.ceil (|c| + 1 + 108 * (max M 0 + 1) / γ))
    rcases hK_min K₀ (le_max_left _ _) with ⟨ht1, hasymp⟩
    set t₀ : ℝ := (K₀ : ℝ) + 4 / 5 - c
    set δ : ℝ := Real.exp (-t₀)
    have hδ_pos : 0 < δ := Real.exp_pos _
    refine ⟨δ, hδ_pos, ?_⟩
    rw [hgap_pos] at hasymp
    have hlb : (γ / 2) * Real.sqrt (2 / (Real.pi * t₀)) ≤ δ * dirichletSign a c δ := by
      have := (abs_le.mp hasymp).1
      linarith
    have hdiv : (γ / 2) * (Real.sqrt (2 / (Real.pi * t₀)) * Real.exp t₀) ≤
        dirichletSign a c δ := by
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt (Real.exp_pos t₀))
      have hcancel : δ * dirichletSign a c δ * Real.exp t₀ = dirichletSign a c δ := by
        simp only [δ]
        calc
          Real.exp (-t₀) * dirichletSign a c δ * Real.exp t₀
              = dirichletSign a c δ * (Real.exp (-t₀) * Real.exp t₀) := by ring
          _ = dirichletSign a c δ * Real.exp (-t₀ + t₀) := by rw [← Real.exp_add]
          _ = dirichletSign a c δ := by simp
      linarith
    have hgrow := Part4.sqrt_mul_exp_ge ht1
    have ht_big : 108 * (max M 0 + 1) / γ ≤ t₀ := by
      have h1 : |c| + 1 + 108 * (max M 0 + 1) / γ ≤ (K₀ : ℝ) := by
        have hle : Nat.ceil (|c| + 1 + 108 * (max M 0 + 1) / γ) ≤ K₀ := le_max_right _ _
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have hc : -|c| ≤ -c := neg_le_neg (le_abs_self c)
      simp only [t₀]
      linarith
    have hgt : max M 0 + 1 ≤ (γ / 2) * (t₀ / 54) := by
      have h1 : 108 * (max M 0 + 1) ≤ γ * t₀ := by
        have := (div_le_iff₀ hγ_pos).mp ht_big
        linarith
      linarith
    have hM_le : M ≤ max M 0 := le_max_left M 0
    have h2 : (γ / 2) * (t₀ / 54) ≤ dirichletSign a c δ := by
      have := mul_le_mul_of_nonneg_left hgrow (by linarith : 0 ≤ γ / 2)
      linarith
    linarith
  · -- Unbounded below via v = 3 / 10
    have h310_mem : (3 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rcases Part4.main_asymp a C_a c (3 / 10) h310_mem hZ hAsymp (hPsiSum (3 / 10)) hSand
      (ε₀ := γ / 2) (by linarith) with ⟨K_min, hK_min⟩
    intro M
    set K₀ : ℕ := max K_min (Nat.ceil (|c| + 1 + 108 * (max M 0 + 1) / γ))
    rcases hK_min K₀ (le_max_left _ _) with ⟨ht1, hasymp⟩
    set t₀ : ℝ := (K₀ : ℝ) + 3 / 10 - c
    set δ : ℝ := Real.exp (-t₀)
    have hδ_pos : 0 < δ := Real.exp_pos _
    refine ⟨δ, hδ_pos, ?_⟩
    rw [hgap_neg] at hasymp
    have hub : δ * dirichletSign a c δ ≤ -(γ / 2) * Real.sqrt (2 / (Real.pi * t₀)) := by
      have := (abs_le.mp hasymp).2
      linarith
    have hdiv : dirichletSign a c δ ≤
        -(γ / 2) * (Real.sqrt (2 / (Real.pi * t₀)) * Real.exp t₀) := by
      have hmul := mul_le_mul_of_nonneg_right hub (le_of_lt (Real.exp_pos t₀))
      have hcancel : δ * dirichletSign a c δ * Real.exp t₀ = dirichletSign a c δ := by
        simp only [δ]
        calc
          Real.exp (-t₀) * dirichletSign a c δ * Real.exp t₀
              = dirichletSign a c δ * (Real.exp (-t₀) * Real.exp t₀) := by ring
          _ = dirichletSign a c δ * Real.exp (-t₀ + t₀) := by rw [← Real.exp_add]
          _ = dirichletSign a c δ := by simp
      linarith
    have hgrow := Part4.sqrt_mul_exp_ge ht1
    have ht_big : 108 * (max M 0 + 1) / γ ≤ t₀ := by
      have h1 : |c| + 1 + 108 * (max M 0 + 1) / γ ≤ (K₀ : ℝ) := by
        have hle : Nat.ceil (|c| + 1 + 108 * (max M 0 + 1) / γ) ≤ K₀ := le_max_right _ _
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have hc : -|c| ≤ -c := neg_le_neg (le_abs_self c)
      simp only [t₀]
      linarith
    have hgt : max M 0 + 1 ≤ (γ / 2) * (t₀ / 54) := by
      have h1 : 108 * (max M 0 + 1) ≤ γ * t₀ := by
        have := (div_le_iff₀ hγ_pos).mp ht_big
        linarith
      linarith
    have hM_le : M ≤ max M 0 := le_max_left M 0
    have h2 : dirichletSign a c δ ≤ -(γ / 2) * (t₀ / 54) := by
      have := mul_le_mul_of_nonneg_left hgrow (by linarith : 0 ≤ γ / 2)
      linarith
    linarith

end MO497052

namespace MO497052

private lemma two_pow_length_le_prod : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | p :: ps, h => by
    have hp : 2 ≤ p := h p (by simp)
    have hps : 2 ^ ps.length ≤ ps.prod := two_pow_length_le_prod ps (fun q hq => h q (by simp [hq]))
    simpa [List.length_cons, List.prod_cons, pow_succ'] using Nat.mul_le_mul hp hps

lemma two_pow_cardFactors_le (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (ArithmeticFunction.cardFactors n) ≤ n := by
  have hne : n ≠ 0 := by omega
  have hlen : ArithmeticFunction.cardFactors n = n.primeFactorsList.length :=
    ArithmeticFunction.cardFactors_apply
  rw [hlen]
  calc 2 ^ n.primeFactorsList.length
      ≤ n.primeFactorsList.prod := two_pow_length_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    _ = n := Nat.prod_primeFactorsList hne

lemma two_pow_cardDistinctFactors_le (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (ArithmeticFunction.cardDistinctFactors n) ≤ n := by
  have hle : ArithmeticFunction.cardDistinctFactors n ≤ ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
    exact List.Sublist.length_le (List.dedup_sublist _)
  calc 2 ^ (ArithmeticFunction.cardDistinctFactors n)
      ≤ 2 ^ (ArithmeticFunction.cardFactors n) :=
        Nat.pow_le_pow_right (by norm_num) hle
    _ ≤ n := two_pow_cardFactors_le n hn

end MO497052

theorem OMA.solution : type_of% @OMA.S_mo_497052.main := by
  constructor
  · obtain ⟨C, hG⟩ := MO497052.exists_goodEulerFactor_omega
    have hAsymp := MO497052.constThreshSum_asymptotic hG MO497052.realZeta_bounds
      MO497052.two_pow_cardDistinctFactors_le
    exact MO497052.exists_infinitelyManySignChanges_of_all
      (fun n => ArithmeticFunction.cardDistinctFactors n) C
      MO497052.realZeta_bounds hAsymp
      (MO497052.infinitelyManySignChanges_of_dirichletSign _)
      MO497052.psiFunc_eq_blockWeight_sum MO497052.psiFunc_gap
      MO497052.exists_indicator_poly_sandwich
  · obtain ⟨C, hG⟩ := MO497052.exists_goodEulerFactor_Omega
    have hAsymp := MO497052.constThreshSum_asymptotic hG MO497052.realZeta_bounds
      MO497052.two_pow_cardFactors_le
    exact MO497052.exists_infinitelyManySignChanges_of_all
      (fun n => ArithmeticFunction.cardFactors n) C
      MO497052.realZeta_bounds hAsymp
      (MO497052.infinitelyManySignChanges_of_dirichletSign _)
      MO497052.psiFunc_eq_blockWeight_sum MO497052.psiFunc_gap
      MO497052.exists_indicator_poly_sandwich
