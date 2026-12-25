import OMAStatements.S_mse_3632156_pratt_join_lcm

namespace OMA.S_mse_3632156_pratt_join_lcm_proof

open OMA.S_mse_3632156_pratt_join_lcm

private def prattC (M : ℕ) (v : ℕ → ℕ) (p : ℕ) : ℕ :=
  if h : p ≤ M ∧ p.Prime then
    v p + ∑ r ∈ ((Finset.Ioc p M).filter Nat.Prime).attach,
      (r.1 - 1).factorization p * prattC M v r.1
  else 0
termination_by M + 1 - p
decreasing_by
  have hr : r.1 ∈ Finset.Ioc p M := (Finset.mem_filter.mp r.2).1
  have hr1 : p < r.1 := (Finset.mem_Ioc.mp hr).1
  have hr2 : r.1 ≤ M := (Finset.mem_Ioc.mp hr).2
  omega

private lemma prattC_eq_zero (M : ℕ) (v : ℕ → ℕ) {p : ℕ} (h : ¬ (p ≤ M ∧ p.Prime)) :
    prattC M v p = 0 := by
  rw [prattC, dif_neg h]

private lemma prattC_eq (M : ℕ) (v : ℕ → ℕ) {p : ℕ} (hpM : p ≤ M) (hp : p.Prime) :
    prattC M v p = v p + ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
      (r - 1).factorization p * prattC M v r := by
  rw [prattC, dif_pos ⟨hpM, hp⟩]
  congr 1
  exact Finset.sum_attach ((Finset.Ioc p M).filter Nat.Prime)
    (fun r => (r - 1).factorization p * prattC M v r)

private lemma prattC_eq_zero_of_gt (M₁ M₂ : ℕ) (v : ℕ → ℕ)
    (hv : ∀ r, M₁ < r → r.Prime → v r = 0) :
    ∀ k p, M₂ + 1 - p = k → M₁ < p → prattC M₂ v p = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hk hp
    by_cases hcond : p ≤ M₂ ∧ p.Prime
    · rw [prattC_eq M₂ v hcond.1 hcond.2, hv p hp hcond.2, zero_add]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrIoc := (Finset.mem_filter.mp hr).1
      have hpr : p < r := (Finset.mem_Ioc.mp hrIoc).1
      have hrM : r ≤ M₂ := (Finset.mem_Ioc.mp hrIoc).2
      have hzero : prattC M₂ v r = 0 :=
        ih (M₂ + 1 - r) (by omega) r rfl (by omega)
      rw [hzero, mul_zero]
    · exact prattC_eq_zero M₂ v hcond

private lemma prattC_indep (M₁ M₂ : ℕ) (v : ℕ → ℕ) (hM : M₁ ≤ M₂)
    (hv : ∀ r, M₁ < r → r.Prime → v r = 0) :
    ∀ k p, M₁ + 1 - p = k → prattC M₂ v p = prattC M₁ v p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hk
    by_cases hp : p.Prime
    · by_cases hpM₁ : p ≤ M₁
      · rw [prattC_eq M₂ v (le_trans hpM₁ hM) hp, prattC_eq M₁ v hpM₁ hp]
        congr 1
        have hsub : (Finset.Ioc p M₁).filter Nat.Prime ⊆ (Finset.Ioc p M₂).filter Nat.Prime := by
          intro r hr
          rw [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
          exact ⟨⟨hr.1.1, le_trans hr.1.2 hM⟩, hr.2⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hrIoc := (Finset.mem_filter.mp hr).1
          have hpr : p < r := (Finset.mem_Ioc.mp hrIoc).1
          have hrM₁ : r ≤ M₁ := (Finset.mem_Ioc.mp hrIoc).2
          rw [ih (M₁ + 1 - r) (by omega) r rfl]
        · intro r hr hnot
          rw [Finset.mem_filter, Finset.mem_Ioc] at hr hnot
          have hgt : M₁ < r := by
            by_contra hle
            exact hnot ⟨⟨hr.1.1, Nat.le_of_not_lt hle⟩, hr.2⟩
          rw [prattC_eq_zero_of_gt M₁ M₂ v hv (M₂ + 1 - r) r rfl hgt, mul_zero]
      · have hgt : M₁ < p := Nat.lt_of_not_ge hpM₁
        rw [prattC_eq_zero_of_gt M₁ M₂ v hv (M₂ + 1 - p) p rfl hgt,
            prattC_eq_zero M₁ v (fun h => hpM₁ h.1)]
    · rw [prattC_eq_zero M₂ v (fun h => hp h.2), prattC_eq_zero M₁ v (fun h => hp h.2)]

private def pratt (n : ℕ+) (p : ℕ) : ℕ :=
  prattC (n : ℕ) (n : ℕ).factorization p

private lemma factorization_eq_zero_of_gt (n : ℕ+) {r : ℕ} (hr : (n : ℕ) < r) :
    (n : ℕ).factorization r = 0 := by
  by_cases hp : r.Prime
  · rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    have := Nat.le_of_dvd n.pos hdvd
    omega
  · exact Nat.factorization_eq_zero_of_not_prime (n : ℕ) hp

private lemma pratt_eq_prattC (n : ℕ+) {M : ℕ} (hM : (n : ℕ) ≤ M) (p : ℕ) :
    pratt n p = prattC M (n : ℕ).factorization p :=
  (prattC_indep (n : ℕ) M (n : ℕ).factorization hM
    (fun r hr _ => factorization_eq_zero_of_gt n hr) ((n : ℕ) + 1 - p) p rfl).symm

private lemma pratt_eq (n : ℕ+) {M : ℕ} (hM : (n : ℕ) ≤ M) {p : ℕ} (hpM : p ≤ M) (hp : p.Prime) :
    pratt n p = (n : ℕ).factorization p +
      ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt n r := by
  rw [pratt_eq_prattC n hM p, prattC_eq M _ hpM hp]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pratt_eq_prattC n hM r]

private lemma pratt_eq_zero_of_gt (n : ℕ+) {p : ℕ} (hp : (n : ℕ) < p) : pratt n p = 0 :=
  prattC_eq_zero (n : ℕ) _ (fun h => by omega)

private lemma pratt_eq_zero_of_not_prime (n : ℕ+) {p : ℕ} (hp : ¬ p.Prime) : pratt n p = 0 :=
  prattC_eq_zero (n : ℕ) _ (fun h => hp h.2)

private lemma pratt_cover_prime {m n : ℕ+} {q : ℕ} (hq : q.Prime) (hqdvd : q ∣ (n : ℕ))
    (hmeq : (m : ℕ) = (n : ℕ) - (n : ℕ) / q) :
    pratt n q = pratt m q + 1 ∧ ∀ p, p ≠ q → pratt n p = pratt m p := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqle : q ≤ (n : ℕ) := Nat.le_of_dvd n.pos hqdvd
  have hmul : q * (m : ℕ) = (q - 1) * (n : ℕ) := by
    rcases hqdvd with ⟨k, hk⟩
    have hdiv : (n : ℕ) / q = k := by
      rw [hk, Nat.mul_div_cancel_left k hq.pos]
    rw [hmeq, hdiv, hk]
    have h1 : q * k - k = (q - 1) * k := by
      rw [Nat.sub_mul, one_mul]
    rw [h1]
    ring
  have hmn : (m : ℕ) ≤ (n : ℕ) := by
    have : 0 < q := hq.pos
    have : (q - 1) * (n : ℕ) ≤ q * (n : ℕ) := Nat.mul_le_mul_right _ (Nat.sub_le q 1)
    nlinarith
  have hfac_eq : ∀ p : ℕ, p.Prime →
      q.factorization p + (m : ℕ).factorization p =
        (q - 1).factorization p + (n : ℕ).factorization p := by
    intro p _
    have hqne : q ≠ 0 := hq.ne_zero
    have hq1ne : q - 1 ≠ 0 := by omega
    have h1 := congrArg (fun x => x.factorization p) hmul
    simp only [Nat.factorization_mul hqne m.pos.ne', Nat.factorization_mul hq1ne n.pos.ne',
      Finsupp.coe_add, Pi.add_apply] at h1
    exact h1
  have hmain : ∀ k p, (n : ℕ) + 1 - p = k →
      (p = q → pratt n p = pratt m p + 1) ∧ (p ≠ q → pratt n p = pratt m p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk
      by_cases hcond : p ≤ (n : ℕ) ∧ p.Prime
      · rcases hcond with ⟨hpM, hp⟩
        have hsum_rel :
            ∀ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime,
              (r = q → pratt n r = pratt m r + 1) ∧ (r ≠ q → pratt n r = pratt m r) := by
          intro r hr
          have hrIoc := (Finset.mem_filter.mp hr).1
          have hpr : p < r := (Finset.mem_Ioc.mp hrIoc).1
          have hrM : r ≤ (n : ℕ) := (Finset.mem_Ioc.mp hrIoc).2
          exact ih ((n : ℕ) + 1 - r) (by omega) r rfl
        have hfacp := hfac_eq p hp
        constructor
        · intro hpq
          subst hpq
          have hqf : p.factorization p = 1 := p.prime_iff.mp hp |> fun _ => by
            rw [Nat.Prime.factorization_self hp]
          have hq1f : (p - 1).factorization p = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            right; left
            intro hdvd
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          rw [hqf, hq1f, zero_add] at hfacp
          rw [pratt_eq n le_rfl hpM hp, pratt_eq m hmn hpM hp]
          have hsum_eq :
              ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime, (r - 1).factorization p * pratt n r =
              ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime, (r - 1).factorization p * pratt m r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hpr : p < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
            rw [(hsum_rel r hr).2 (ne_of_gt hpr)]
          rw [hsum_eq]
          omega
        · intro hpne
          have hqf : q.factorization p = 0 := by
            rw [Nat.Prime.factorization hq]
            simp [hpne.symm]
          rw [hqf, zero_add] at hfacp
          rw [pratt_eq n le_rfl hpM hp, pratt_eq m hmn hpM hp]
          by_cases hpq : p < q
          · have hqmem : q ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpq, hqle⟩, hq⟩
            have hsum_diff :
                ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime,
                  (r - 1).factorization p * pratt n r =
                (q - 1).factorization p +
                  ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime,
                    (r - 1).factorization p * pratt m r := by
              rw [← Finset.add_sum_erase _ _ hqmem, ← Finset.add_sum_erase _ _ hqmem]
              have hqstep : pratt n q = pratt m q + 1 := (hsum_rel q hqmem).1 rfl
              have herase :
                  ∑ r ∈ ((Finset.Ioc p (n : ℕ)).filter Nat.Prime).erase q,
                    (r - 1).factorization p * pratt n r =
                  ∑ r ∈ ((Finset.Ioc p (n : ℕ)).filter Nat.Prime).erase q,
                    (r - 1).factorization p * pratt m r := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
                have hrmem : r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime :=
                  (Finset.mem_erase.mp hr).2
                rw [(hsum_rel r hrmem).2 hrne]
              rw [hqstep, herase]
              ring
            rw [hsum_diff]
            omega
          · have hqp : q < p := by omega
            have hq1f : (q - 1).factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              right; left
              intro hdvd
              have hle := Nat.le_of_dvd (by omega) hdvd
              omega
            rw [hq1f, zero_add] at hfacp
            have hsum_eq :
                ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime,
                  (r - 1).factorization p * pratt n r =
                ∑ r ∈ (Finset.Ioc p (n : ℕ)).filter Nat.Prime,
                  (r - 1).factorization p * pratt m r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hpr : p < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
              rw [(hsum_rel r hr).2 (by omega)]
            rw [hsum_eq, hfacp]
      · constructor
        · intro hpq
          exact absurd ⟨hpq ▸ hqle, hpq ▸ hq⟩ hcond
        · intro _
          rw [pratt_eq_prattC n le_rfl p, pratt_eq_prattC m hmn p,
              prattC_eq_zero _ _ hcond, prattC_eq_zero _ _ hcond]
  refine ⟨(hmain ((n : ℕ) + 1 - q) q rfl).1 rfl, fun p hp => ?_⟩
  exact (hmain ((n : ℕ) + 1 - p) p rfl).2 hp

private lemma pratt_cover {m n : ℕ+} (hcov : Cover m n) :
    ∃ q : ℕ, q.Prime ∧ pratt n q = pratt m q + 1 ∧ ∀ p, p ≠ q → pratt n p = pratt m p := by
  rcases hcov with ⟨q, hq, hqdvd, hmeq⟩
  rcases pratt_cover_prime hq hqdvd hmeq with ⟨h1, h2⟩
  exact ⟨q, hq, h1, h2⟩

private lemma pratt_le_of_below {a b : ℕ+} (h : Below a b) : ∀ p, pratt a p ≤ pratt b p := by
  induction h with
  | refl => intro p; exact le_rfl
  | @tail c d _ hcov ih =>
    rcases pratt_cover hcov with ⟨q, _, hq, hne⟩
    intro p
    by_cases hpq : p = q
    · subst hpq; have := ih p; omega
    · rw [hne p hpq]; exact ih p

private lemma eq_of_pratt_eq {a b : ℕ+} (h : ∀ p, pratt a p = pratt b p) : a = b := by
  let M := max (a : ℕ) (b : ℕ)
  have haM : (a : ℕ) ≤ M := le_max_left _ _
  have hbM : (b : ℕ) ≤ M := le_max_right _ _
  have hfac : (a : ℕ).factorization = (b : ℕ).factorization := by
    ext p
    by_cases hp : p.Prime
    · by_cases hpM : p ≤ M
      · have h1 := pratt_eq a haM hpM hp
        have h2 := pratt_eq b hbM hpM hp
        have hsum :
            ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt a r =
            ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt b r := by
          refine Finset.sum_congr rfl fun r _ => by rw [h r]
        have hp_eq := h p
        omega
      · have hgt_a : (a : ℕ) < p := by omega
        have hgt_b : (b : ℕ) < p := by omega
        rw [factorization_eq_zero_of_gt a hgt_a, factorization_eq_zero_of_gt b hgt_b]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
          Nat.factorization_eq_zero_of_not_prime _ hp]
  exact PNat.eq (Nat.eq_of_factorization_eq a.pos.ne' b.pos.ne' (fun p => congrArg (fun f => f p) hfac))

private lemma below_of_pratt_le_aux (a : ℕ+) (M : ℕ) (haM : (a : ℕ) ≤ M) :
    ∀ k (b : ℕ+), (b : ℕ) ≤ M → (∀ p, pratt a p ≤ pratt b p) →
      (∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (pratt b p - pratt a p)) = k →
      Below a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hbM hle hsum
    by_cases hk : k = 0
    · subst hk
      have hall : ∀ p, pratt a p = pratt b p := by
        intro p
        by_cases hp : p.Prime
        · by_cases hpM : p ≤ M
          · have hmem : p ∈ (Finset.range (M + 1)).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
            have hzero := (Finset.sum_eq_zero_iff.mp hsum) p hmem
            have := hle p
            omega
          · rw [pratt_eq_zero_of_gt a (by omega), pratt_eq_zero_of_gt b (by omega)]
        · rw [pratt_eq_zero_of_not_prime a hp, pratt_eq_zero_of_not_prime b hp]
      rw [eq_of_pratt_eq hall]
      exact Relation.ReflTransGen.refl
    · let S := (Finset.range (M + 1)).filter Nat.Prime
      let D := S.filter (fun p => pratt a p < pratt b p)
      have hD : D.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∑ p ∈ S, (pratt b p - pratt a p) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hnot : p ∉ D := by rw [hempty]; exact Finset.notMem_empty p
          rw [Finset.mem_filter] at hnot
          have : ¬ pratt a p < pratt b p := fun hlt => hnot ⟨hp, hlt⟩
          omega
        exact hk (by rw [← hsum]; exact hzero)
      let q := D.max' hD
      have hqD : q ∈ D := Finset.max'_mem D hD
      have hqS : q ∈ S := (Finset.mem_filter.mp hqD).1
      have hqlt : pratt a q < pratt b q := (Finset.mem_filter.mp hqD).2
      have hqM : q ≤ M := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hqS).1
        omega
      have hq : q.Prime := (Finset.mem_filter.mp hqS).2
      have hgt_eq : ∀ r ∈ (Finset.Ioc q M).filter Nat.Prime, pratt a r = pratt b r := by
        intro r hr
        have hrIoc := (Finset.mem_filter.mp hr).1
        have hqr : q < r := (Finset.mem_Ioc.mp hrIoc).1
        have hrM : r ≤ M := (Finset.mem_Ioc.mp hrIoc).2
        have hrP : r.Prime := (Finset.mem_filter.mp hr).2
        have hrnotD : r ∉ D := fun hrD => by
          have := Finset.le_max' D r hrD
          omega
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrP⟩
        have hnotlt : ¬ pratt a r < pratt b r := fun hlt => hrnotD (Finset.mem_filter.mpr ⟨hrS, hlt⟩)
        have := hle r
        omega
      have hbfac_pos : 0 < (b : ℕ).factorization q := by
        have h1 := pratt_eq a haM hqM hq
        have h2 := pratt_eq b hbM hqM hq
        have hseq :
            ∑ r ∈ (Finset.Ioc q M).filter Nat.Prime, (r - 1).factorization q * pratt a r =
            ∑ r ∈ (Finset.Ioc q M).filter Nat.Prime, (r - 1).factorization q * pratt b r := by
          refine Finset.sum_congr rfl fun r hr => by rw [hgt_eq r hr]
        omega
      have hqdvd : q ∣ (b : ℕ) := (hq.dvd_iff_one_le_factorization b.pos.ne').mpr hbfac_pos
      have hb'_pos : 0 < (b : ℕ) - (b : ℕ) / q := by
        rcases hqdvd with ⟨t, ht⟩
        have htpos : 0 < t := by
          by_contra ht0
          have : t = 0 := by omega
          rw [this, mul_zero] at ht
          exact b.pos.ne' ht
        have hdiv : (b : ℕ) / q = t := by rw [ht, Nat.mul_div_cancel_left t hq.pos]
        have hq2 : 2 ≤ q := hq.two_le
        rw [hdiv, ht]
        have : t < q * t := by nlinarith
        omega
      let b' : ℕ+ := ⟨(b : ℕ) - (b : ℕ) / q, hb'_pos⟩
      have hcov : Cover b' b := ⟨q, hq, hqdvd, rfl⟩
      have hb'M : (b' : ℕ) ≤ M := le_trans (Nat.sub_le _ _) hbM
      rcases pratt_cover_prime hq hqdvd (m := b') rfl with ⟨hqeq, hqne⟩
      have hle' : ∀ p, pratt a p ≤ pratt b' p := by
        intro p
        by_cases hp : p = q
        · subst hp; omega
        · rw [← hqne p hp]; exact hle p
      have hsum' : (∑ p ∈ S, (pratt b' p - pratt a p)) = k - 1 := by
        rw [← Finset.add_sum_erase _ _ hqS] at hsum
        rw [← Finset.add_sum_erase _ _ hqS]
        have herase :
            ∑ p ∈ S.erase q, (pratt b' p - pratt a p) =
            ∑ p ∈ S.erase q, (pratt b p - pratt a p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpne : p ≠ q := (Finset.mem_erase.mp hp).1
          rw [hqne p hpne]
        rw [herase]
        omega
      have hbel' : Below a b' := ih (k - 1) (by omega) b' hb'M hle' hsum'
      exact Relation.ReflTransGen.tail hbel' hcov

private lemma below_of_pratt_le {a b : ℕ+} (h : ∀ p, pratt a p ≤ pratt b p) : Below a b := by
  let M := max (a : ℕ) (b : ℕ)
  exact below_of_pratt_le_aux a M (le_max_left _ _) _ b (le_max_right _ _) h rfl

private def joinD (a b : ℕ+) (M : ℕ) (p : ℕ) : ℕ :=
  if h : p ≤ M ∧ p.Prime then
    max (max (pratt a p) (pratt b p))
      (∑ r ∈ ((Finset.Ioc p M).filter Nat.Prime).attach,
        (r.1 - 1).factorization p * joinD a b M r.1)
  else 0
termination_by M + 1 - p
decreasing_by
  have hr : r.1 ∈ Finset.Ioc p M := (Finset.mem_filter.mp r.2).1
  have hr1 : p < r.1 := (Finset.mem_Ioc.mp hr).1
  have hr2 : r.1 ≤ M := (Finset.mem_Ioc.mp hr).2
  omega

private lemma joinD_eq_zero (a b : ℕ+) (M : ℕ) {p : ℕ} (h : ¬ (p ≤ M ∧ p.Prime)) :
    joinD a b M p = 0 := by
  rw [joinD, dif_neg h]

private lemma joinD_eq (a b : ℕ+) (M : ℕ) {p : ℕ} (hpM : p ≤ M) (hp : p.Prime) :
    joinD a b M p =
      max (max (pratt a p) (pratt b p))
        (∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
          (r - 1).factorization p * joinD a b M r) := by
  rw [joinD, dif_pos ⟨hpM, hp⟩]
  congr 1
  exact Finset.sum_attach ((Finset.Ioc p M).filter Nat.Prime)
    (fun r => (r - 1).factorization p * joinD a b M r)

private lemma factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    ∀ q : ℕ, (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro q
    simp
  | @insert p s hps ih =>
    intro q
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ s, r ^ e r) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hs r hr).ne_zero
    rw [Finset.prod_insert hps,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hprod_ne,
        Finsupp.coe_add, Pi.add_apply, ih hs q]
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
    by_cases hqp : p = q
    · subst hqp
      simp [hps]
    · simp [hqp, Ne.symm hqp]

private lemma pratt_join_dvd_lcm (a b j : ℕ+) (hj : IsJoin a b j) :
    (j : ℕ) ∣ Nat.lcm (a : ℕ) (b : ℕ) := by
  let M := max (a : ℕ) (b : ℕ)
  have haM : (a : ℕ) ≤ M := le_max_left _ _
  have hbM : (b : ℕ) ≤ M := le_max_right _ _
  let S := (Finset.range (M + 1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p =>
    joinD a b M p - ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
      (r - 1).factorization p * joinD a b M r
  have hu_pos : 0 < ∏ p ∈ S, p ^ e p :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  let u₀ : ℕ+ := ⟨∏ p ∈ S, p ^ e p, hu_pos⟩
  have hu₀_fac : ∀ p, (u₀ : ℕ).factorization p = if p ≤ M ∧ p.Prime then e p else 0 := by
    intro p
    have h1 := factorization_prod_prime_pow S (fun r hr => (Finset.mem_filter.mp hr).2) e p
    change (∏ r ∈ S, r ^ e r).factorization p = _
    rw [h1]
    have hiff : p ∈ S ↔ p ≤ M ∧ p.Prime := by
      simp [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases h : p ≤ M ∧ p.Prime
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h]
  have hu₀_prattC : ∀ k p, M + 1 - p = k → prattC M (u₀ : ℕ).factorization p = joinD a b M p := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk
      by_cases hcond : p ≤ M ∧ p.Prime
      · rcases hcond with ⟨hpM, hp⟩
        rw [prattC_eq M _ hpM hp, hu₀_fac p, if_pos ⟨hpM, hp⟩]
        have hsum :
            ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
              (r - 1).factorization p * prattC M (u₀ : ℕ).factorization r =
            ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
              (r - 1).factorization p * joinD a b M r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrIoc := (Finset.mem_filter.mp hr).1
          have hpr : p < r := (Finset.mem_Ioc.mp hrIoc).1
          have hrM : r ≤ M := (Finset.mem_Ioc.mp hrIoc).2
          rw [ih (M + 1 - r) (by omega) r rfl]
        rw [hsum]
        have hge : ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime,
            (r - 1).factorization p * joinD a b M r ≤ joinD a b M p := by
          rw [joinD_eq a b M hpM hp]
          exact le_max_right _ _
        exact Nat.sub_add_cancel hge
      · rw [prattC_eq_zero M _ hcond, joinD_eq_zero a b M hcond]
  have hu₀_pratt : ∀ p, pratt u₀ p = joinD a b M p := by
    intro p
    let M' := max M (u₀ : ℕ)
    have h1 := pratt_eq_prattC u₀ (le_max_right M (u₀ : ℕ)) p
    have h2 := prattC_indep M M' (u₀ : ℕ).factorization (le_max_left M (u₀ : ℕ))
      (fun r hr _ => by rw [hu₀_fac r, if_neg (fun h => by omega)]) (M + 1 - p) p rfl
    rw [h1, h2, hu₀_prattC (M + 1 - p) p rfl]
  have ha_le_D : ∀ p, pratt a p ≤ joinD a b M p := by
    intro p
    by_cases hcond : p ≤ M ∧ p.Prime
    · rw [joinD_eq a b M hcond.1 hcond.2]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · by_cases hp : p.Prime
      · have hpM : M < p := Nat.lt_of_not_ge (fun h => hcond ⟨h, hp⟩)
        rw [pratt_eq_zero_of_gt a (lt_of_le_of_lt haM hpM)]; exact Nat.zero_le _
      · rw [pratt_eq_zero_of_not_prime a hp]; exact Nat.zero_le _
  have hb_le_D : ∀ p, pratt b p ≤ joinD a b M p := by
    intro p
    by_cases hcond : p ≤ M ∧ p.Prime
    · rw [joinD_eq a b M hcond.1 hcond.2]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    · by_cases hp : p.Prime
      · have hpM : M < p := Nat.lt_of_not_ge (fun h => hcond ⟨h, hp⟩)
        rw [pratt_eq_zero_of_gt b (lt_of_le_of_lt hbM hpM)]; exact Nat.zero_le _
      · rw [pratt_eq_zero_of_not_prime b hp]; exact Nat.zero_le _
  have hau₀ : Below a u₀ := below_of_pratt_le (fun p => by rw [hu₀_pratt]; exact ha_le_D p)
  have hbu₀ : Below b u₀ := below_of_pratt_le (fun p => by rw [hu₀_pratt]; exact hb_le_D p)
  have hju₀ : Below j u₀ := hj.2.2 u₀ hau₀ hbu₀
  have haj_p := pratt_le_of_below hj.1
  have hbj_p := pratt_le_of_below hj.2.1
  have hju_p := pratt_le_of_below hju₀
  have hj_eq_D : ∀ k p, M + 1 - p = k → pratt j p = joinD a b M p := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk
      have hle_D : pratt j p ≤ joinD a b M p := by
        rw [← hu₀_pratt p]; exact hju_p p
      by_cases hcond : p ≤ M ∧ p.Prime
      · rcases hcond with ⟨hpM, hp⟩
        have hM' := le_max_left M (j : ℕ)
        have h1 := pratt_eq j (le_max_right M (j : ℕ)) (le_trans hpM hM') hp
        have hsum_le :
            ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * joinD a b M r ≤
            pratt j p := by
          have hsub : (Finset.Ioc p M).filter Nat.Prime ⊆
              (Finset.Ioc p (max M (j : ℕ))).filter Nat.Prime := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
            exact ⟨⟨hr.1.1, le_trans hr.1.2 hM'⟩, hr.2⟩
          have hsum_eq :
              ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * joinD a b M r =
              ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt j r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrIoc := (Finset.mem_filter.mp hr).1
            have hpr : p < r := (Finset.mem_Ioc.mp hrIoc).1
            have hrM : r ≤ M := (Finset.mem_Ioc.mp hrIoc).2
            rw [ih (M + 1 - r) (by omega) r rfl]
          rw [hsum_eq, h1]
          exact le_trans (Finset.sum_le_sum_of_subset hsub) (Nat.le_add_left _ _)
        have hge_D : joinD a b M p ≤ pratt j p := by
          rw [joinD_eq a b M hpM hp]
          exact max_le (max_le (haj_p p) (hbj_p p)) hsum_le
        exact le_antisymm hle_D hge_D
      · rw [joinD_eq_zero a b M hcond] at hle_D ⊢
        omega
  have hj_eq_u₀ : j = u₀ := eq_of_pratt_eq fun p => by
    rw [hu₀_pratt p, hj_eq_D (M + 1 - p) p rfl]
  rw [hj_eq_u₀]
  have hlcm_ne : Nat.lcm (a : ℕ) (b : ℕ) ≠ 0 := Nat.lcm_ne_zero a.pos.ne' b.pos.ne'
  rw [← Nat.factorization_le_iff_dvd u₀.pos.ne' hlcm_ne]
  intro p
  rw [Nat.factorization_lcm a.pos.ne' b.pos.ne', Finsupp.sup_apply, hu₀_fac p]
  by_cases hcond : p ≤ M ∧ p.Prime
  · rcases hcond with ⟨hpM, hp⟩
    rw [if_pos ⟨hpM, hp⟩]
    change joinD a b M p -
      ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * joinD a b M r ≤ _
    rw [joinD_eq a b M hpM hp]
    set SD := ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * joinD a b M r
    have hSa : ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt a r ≤ SD :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (ha_le_D r)
    have hSb : ∑ r ∈ (Finset.Ioc p M).filter Nat.Prime, (r - 1).factorization p * pratt b r ≤ SD :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (hb_le_D r)
    have hpa := pratt_eq a haM hpM hp
    have hpb := pratt_eq b hbM hpM hp
    rcases le_total (max (pratt a p) (pratt b p)) SD with h1 | h1
    · rw [max_eq_right h1, Nat.sub_self]
      exact Nat.zero_le _
    · rw [max_eq_left h1]
      rcases le_total (pratt a p) (pratt b p) with h2 | h2
      · rw [max_eq_right h2]
        have : pratt b p - SD ≤ (b : ℕ).factorization p := by omega
        exact le_trans this (le_sup_right)
      · rw [max_eq_left h2]
        have : pratt a p - SD ≤ (a : ℕ).factorization p := by omega
        exact le_trans this (le_sup_left)
  · rw [if_neg hcond]
    exact Nat.zero_le _

end OMA.S_mse_3632156_pratt_join_lcm_proof

theorem OMA.solution : type_of% @OMA.S_mse_3632156_pratt_join_lcm.main :=
  OMA.S_mse_3632156_pratt_join_lcm_proof.pratt_join_dvd_lcm
