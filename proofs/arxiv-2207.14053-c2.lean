import OMAStatements.S_arxiv_2207_14053_c2
import Mathlib

namespace C2Proof_2207_14053

open OMA.S_arxiv_2207_14053_c2
open Filter MeasureTheory Polynomial Set
open scoped Topology Interval

theorem hbv (c a b : ℕ) :
    (binaryValue 1 (C (c : ℤ) + X) (a : ℤ) (b : ℤ)).toNat = c * a + b := by
  have : binaryValue 1 (C (c : ℤ) + X) (a : ℤ) (b : ℤ) = ((c * a + b : ℕ) : ℤ) := by
    simp [binaryValue, Finset.sum_range_succ, coeff_X]
  rw [this, Int.toNat_natCast]

theorem mass (c : ℕ) (hc : 1 ≤ c) (T : ℝ) (hT : 0 < T) :
    slopeMass 1 (C (c : ℤ) + X) T = 1 / c - 1 / (c + T) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold slopeMass
  have h1 : ∫ t in (0 : ℝ)..T, slopeWeight 1 (C (c : ℤ) + X) t =
      ∫ t in (0 : ℝ)..T, (t + c) ^ (-2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    have : (0 : ℝ) < c + t := by linarith [ht.1]
    simp only [slopeWeight, eval₂_add, eval₂_C, eval₂_X, Int.coe_castRingHom, Int.cast_natCast]
    rw [if_pos this]
    norm_num
    ring_nf
  rw [h1, intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-2 : ℝ)),
    integral_rpow]
  · norm_num
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp
    ring
  · right
    refine ⟨by norm_num, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]

theorem mem_Ioo_iff (c q a : ℕ) (hc : 1 ≤ c) (T : ℝ) (hT : 0 < T) :
    a ∈ Finset.Ioo ⌊(q : ℝ) / (c + T)⌋₊ ⌈(q : ℝ) / c⌉₊ ↔ (q : ℝ) < a * (c + T) ∧ c * a < q := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Finset.mem_Ioo, Nat.floor_lt (by positivity), Nat.lt_ceil, div_lt_iff₀ (by positivity),
    lt_div_iff₀ hc']
  have e : ((c * a : ℕ) : ℝ) = a * c := by push_cast; ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : ((c * a : ℕ) : ℝ) < q := by rw [e]; exact h2
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : ((c * a : ℕ) : ℝ) < q := by exact_mod_cast h2
    rw [e] at this; exact this

theorem count_eq (c : ℕ) (hc : 1 ≤ c) (T : ℝ) (hT : 0 < T) (M : ℕ) :
    (primeCount 1 (C (c : ℤ) + X) M T : ℝ) =
      ∑ q ∈ (Finset.range M).filter Nat.Prime,
        ((Finset.Ioo ⌊(q : ℝ) / (c + T)⌋₊ ⌈(q : ℝ) / c⌉₊).card : ℝ) := by
  unfold primeCount
  have hset : {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
      (binaryValue 1 (C (c : ℤ) + X) x.1 x.2).toNat.Prime ∧
      (binaryValue 1 (C (c : ℤ) + X) x.1 x.2).toNat < M ∧ (x.2 : ℝ) / x.1 < T} =
      ↑((((Finset.range M).filter Nat.Prime).sigma
        (fun q => Finset.Ioo ⌊(q : ℝ) / (c + T)⌋₊ ⌈(q : ℝ) / c⌉₊)).image
          (fun z => (z.2, z.1 - c * z.2))) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, hbv, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha, hb, hp, hM, hT'⟩
      refine ⟨⟨c * a + b, a⟩, ⟨⟨hM, hp⟩, (mem_Ioo_iff c _ a hc T hT).2 ⟨?_, ?_⟩⟩, ?_⟩
      · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        rw [div_lt_iff₀ ha'] at hT'
        push_cast
        nlinarith
      · show c * a < c * a + b
        omega
      · show (a, c * a + b - c * a) = (a, b)
        rw [Nat.add_sub_cancel_left]
    · rintro ⟨⟨q, a'⟩, ⟨⟨hM, hp⟩, hI⟩, heq⟩
      rw [mem_Ioo_iff c q a' hc T hT] at hI
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨h1, h2⟩ := hI
      have hq : c * a' + (q - c * a') = q := by omega
      refine ⟨?_, by omega, by rw [hq]; exact hp, by rw [hq]; exact hM, ?_⟩
      · rcases Nat.eq_zero_or_pos a' with h0 | h0
        · subst h0
          have : (0 : ℝ) < q := by exact_mod_cast hp.pos
          simp at h1; linarith
        · exact h0
      · have ha : 0 < a' := by
          rcases Nat.eq_zero_or_pos a' with h0 | h0
          · subst h0
            have : (0 : ℝ) < q := by exact_mod_cast hp.pos
            simp at h1; linarith
          · exact h0
        have ha' : (0 : ℝ) < a' := by exact_mod_cast ha
        rw [div_lt_iff₀ ha', Nat.cast_sub (by omega)]
        push_cast
        nlinarith
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_sigma]
  · push_cast; rfl
  · rintro ⟨q, a⟩ hz ⟨q', a'⟩ hz' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hz hz'
    rw [mem_Ioo_iff c q a hc T hT] at hz
    rw [mem_Ioo_iff c q' a' hc T hT] at hz'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have : q = q' := by omega
    subst this
    rfl

theorem card_Ioo_bound (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    |((Finset.Ioo ⌊α⌋₊ ⌈β⌉₊).card : ℝ) - (β - α)| ≤ 1 := by
  rw [Nat.card_Ioo]
  have hm1 : β ≤ (⌈β⌉₊ : ℝ) := Nat.le_ceil β
  have hm2 : (⌈β⌉₊ : ℝ) < β + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le hα
  have hk2 : α - 1 < (⌊α⌋₊ : ℝ) := Nat.sub_one_lt_floor α
  rw [abs_le]
  by_cases h : ⌊α⌋₊ + 1 ≤ ⌈β⌉₊
  · have e : ((⌈β⌉₊ - ⌊α⌋₊ - 1 : ℕ) : ℝ) = (⌈β⌉₊ : ℝ) - ⌊α⌋₊ - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub h]; push_cast; ring
    rw [e]; constructor <;> linarith
  · have e : ⌈β⌉₊ - ⌊α⌋₊ - 1 = 0 := by omega
    have : (⌈β⌉₊ : ℝ) ≤ ⌊α⌋₊ := by exact_mod_cast (by omega : ⌈β⌉₊ ≤ ⌊α⌋₊)
    rw [e]; push_cast; constructor <;> linarith

/-- primes below `M` -/
def P (M : ℕ) : Finset ℕ := (Finset.range M).filter Nat.Prime

noncomputable def S (M : ℕ) : ℝ := ∑ q ∈ P M, (q : ℝ)

theorem count_bound (c : ℕ) (hc : 1 ≤ c) (T : ℝ) (hT : 0 < T) (M : ℕ) :
    |(primeCount 1 (C (c : ℤ) + X) M T : ℝ) - (1 / c - 1 / (c + T)) * S M| ≤ (P M).card := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [count_eq c hc T hT M, S]
  simp only [P]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : (1 / c - 1 / (c + T)) * (q : ℝ) = q / c - q / (c + T) := by ring
  rw [e]
  push_cast
  have hq : (0 : ℝ) ≤ q := by positivity
  have := card_Ioo_bound ((q : ℝ) / (c + T)) ((q : ℝ) / c) (by positivity)
    (div_le_div_of_nonneg_left hq hc' (by linarith))
  exact this

theorem S_lower (M K : ℕ) : (K : ℝ) * ((P M).card - K) ≤ S M := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := P M) (fun q => K ≤ q)
  have hsmall : ((P M).filter fun q => ¬ K ≤ q).card ≤ K := by
    have := Finset.card_le_card (s := (P M).filter fun q => ¬ K ≤ q) (t := Finset.range K)
      (by intro q hq; simp only [Finset.mem_filter] at hq; simp; omega)
    simpa using this
  have h1 : (K : ℝ) * ((P M).filter fun q => K ≤ q).card ≤
      ∑ q ∈ (P M).filter (fun q => K ≤ q), (q : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun q hq => by
      simp only [Finset.mem_filter] at hq; exact_mod_cast hq.2
  have h2 : ∑ q ∈ (P M).filter (fun q => K ≤ q), (q : ℝ) ≤ S M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have h3 : ((P M).card : ℝ) - K ≤ ((P M).filter fun q => K ≤ q).card := by
    have : ((P M).card : ℝ) = ((P M).filter fun q => K ≤ q).card +
        ((P M).filter fun q => ¬ K ≤ q).card := by exact_mod_cast hsplit.symm
    have h' : (((P M).filter fun q => ¬ K ≤ q).card : ℝ) ≤ K := by exact_mod_cast hsmall
    linarith
  have hK : (0 : ℝ) ≤ K := by positivity
  nlinarith

theorem P_card_eq (M : ℕ) : (P M).card = Nat.primeCounting' M := by
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range]; rfl

theorem pi_div_S : Tendsto (fun M => ((P M).card : ℝ) / S M) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε + 1)
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < 2 / ε := by positivity
    linarith
  refine ⟨Nat.nth Nat.Prime (2 * K), fun M hM => ?_⟩
  have hpi : 2 * K ≤ (P M).card := by
    rw [P_card_eq, ← Nat.primeCounting'_nth_eq (2 * K)]
    exact Nat.monotone_primeCounting' hM
  have hpiR : 2 * (K : ℝ) ≤ (P M).card := by exact_mod_cast hpi
  have hlow := S_lower M K
  have hKpos : (0 : ℝ) < K := by linarith
  have hpipos : (0 : ℝ) < (P M).card := by linarith
  have hSpos : 0 < S M := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hSpos]
  have : 2 / ε < K := by linarith
  rw [div_lt_iff₀ hε] at this
  nlinarith

theorem S_pos_eventually : ∀ᶠ M in atTop, 0 < S M := by
  filter_upwards [eventually_ge_atTop 3] with M hM
  have h2 : 2 ∈ P M := by
    simp only [P, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Nat.prime_two⟩
  have := Finset.single_le_sum (f := fun q : ℕ => (q : ℝ)) (fun _ _ => by positivity) h2
  simp only [S]
  push_cast at this
  linarith

theorem ratio_S (c : ℕ) (hc : 1 ≤ c) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun M => (primeCount 1 (C (c : ℤ) + X) M T : ℝ) / S M) atTop
      (𝓝 (1 / c - 1 / (c + T))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ pi_div_S
  filter_upwards [S_pos_eventually] with M hM
  rw [Real.norm_eq_abs]
  have e : (primeCount 1 (C (c : ℤ) + X) M T : ℝ) / S M - (1 / c - 1 / (c + T)) =
      ((primeCount 1 (C (c : ℤ) + X) M T : ℝ) - (1 / c - 1 / (c + T)) * S M) / S M := by
    field_simp
  rw [e, abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right (count_bound c hc T hT M) hM.le

theorem limit (c : ℕ) (hc : 1 ≤ c) (T T₀ : ℝ) (hT : 0 < T) (hTT : T < T₀) :
    Tendsto (fun M : ℕ ↦ (primeCount 1 (C (c : ℤ) + X) M T : ℝ) /
          primeCount 1 (C (c : ℤ) + X) M T₀)
        atTop (𝓝 (slopeMass 1 (C (c : ℤ) + X) T / slopeMass 1 (C (c : ℤ) + X) T₀)) := by
  have hT0 : 0 < T₀ := by linarith
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [mass c hc T hT, mass c hc T₀ hT0]
  have hw : (1 / c - 1 / (c + T₀) : ℝ) ≠ 0 := by
    have : 1 / (c + T₀) < 1 / (c : ℝ) := one_div_lt_one_div_of_lt hc' (by linarith)
    linarith
  have := (ratio_S c hc T hT).div (ratio_S c hc T₀ hT0) hw
  refine this.congr' ?_
  filter_upwards [S_pos_eventually] with M hM
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hM.ne']

end C2Proof_2207_14053

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_14053_c2.main := by
  intro c hc
  refine ⟨?_, C2Proof_2207_14053.mass c hc, C2Proof_2207_14053.limit c hc⟩
  apply Polynomial.Monic.irreducible_of_degree_eq_one
  · rw [add_comm]; exact Polynomial.degree_X_add_C _
  · rw [add_comm]; exact Polynomial.monic_X_add_C _
