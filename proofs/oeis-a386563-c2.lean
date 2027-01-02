import OMAStatements.S_oeis_a386563_c2
import Mathlib

open OMA.S_oeis_a386563_c2

namespace OMA_P_a386563

/-- One factor. -/
noncomputable def g (m : ℕ) : ℝ := (1 - 1 / (m : ℝ) ^ 2)⁻¹

theorem g_ge_one (m : ℕ) (hm : 2 ≤ m) : 1 ≤ g m := by
  unfold g
  have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 0 < 1 / (m : ℝ) ^ 2 := by positivity
  have h3 : 1 / (m : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  rw [one_le_inv₀ (by linarith)]
  linarith

theorem one_le_prod (s : Finset ℕ) (h : ∀ m ∈ s, 2 ≤ m) : 1 ≤ ∏ m ∈ s, g m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (g_ge_one a (h a (by simp)))
      (ih (fun m hm => h m (by simp [hm])))

theorem prod_mono {s t : Finset ℕ} (hst : s ⊆ t) (h : ∀ m ∈ t, 2 ≤ m) :
    ∏ m ∈ s, g m ≤ ∏ m ∈ t, g m := by
  rw [← Finset.prod_sdiff hst]
  have h1 := one_le_prod (t \ s) (fun m hm => h m (Finset.mem_sdiff.mp hm).1)
  have h2 := one_le_prod s (fun m hm => h m (hst hm))
  nlinarith

/-- The telescoping weight `1 + 1/(5(x - 3))`. -/
noncomputable def φ (x : ℝ) : ℝ := (5 * x - 14) / (5 * x - 15)

theorem g_le (m : ℕ) (hm : 5 ≤ m) : g m ≤ φ m / φ (m + 6) := by
  have hx : (5 : ℝ) ≤ m := by exact_mod_cast hm
  unfold g φ
  generalize (m : ℝ) = x at hx ⊢
  have e1 : (1 - 1 / x ^ 2)⁻¹ = x ^ 2 / (x ^ 2 - 1) := by
    field_simp
  rw [e1, div_div_div_eq, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [sq_nonneg x]

theorem φ_ge_one (x : ℝ) (hx : 5 ≤ x) : 1 ≤ φ x := by
  unfold φ
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem tele (K : ℕ) : ∏ j ∈ Finset.range K, g (251 + 6 * j) ≤ φ 251 / φ (251 + 6 * K) := by
  induction K with
  | zero => simp [div_self (show φ 251 ≠ 0 by unfold φ; norm_num)]
  | succ K ih =>
    rw [Finset.prod_range_succ]
    have hg := g_le (251 + 6 * K) (by omega)
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hpos : 0 < φ (251 + 6 * K) := by
      have := φ_ge_one (251 + 6 * K) (by linarith); linarith
    have hg0 : 0 ≤ g (251 + 6 * K) := by linarith [g_ge_one (251 + 6 * K) (by omega)]
    calc (∏ j ∈ Finset.range K, g (251 + 6 * j)) * g (251 + 6 * K)
        ≤ φ 251 / φ (251 + 6 * K) * (φ ((251 + 6 * K : ℕ) : ℝ) / φ ((251 + 6 * K : ℕ) + 6)) :=
          mul_le_mul ih hg hg0 (div_nonneg (by unfold φ; norm_num) hpos.le)
      _ = φ 251 / φ (251 + 6 * (K + 1 : ℕ)) := by
          have e : ((251 + 6 * K : ℕ) : ℝ) = 251 + 6 * (K : ℝ) := by push_cast; ring
          have e2 : ((251 + 6 * K : ℕ) : ℝ) + 6 = 251 + 6 * ((K + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [e2, e, div_mul_div_comm, mul_comm (φ 251), mul_div_mul_left _ _ hpos.ne']

theorem tail (K : ℕ) : ∏ j ∈ Finset.range K, g (251 + 6 * j) ≤ 1241 / 1240 := by
  have h1 := tele K
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2 := φ_ge_one (251 + 6 * K) (by linarith)
  have h3 : φ 251 = 1241 / 1240 := by unfold φ; norm_num
  have h4 : φ 251 / φ (251 + 6 * K) ≤ φ 251 := by
    apply div_le_self (by rw [h3]; norm_num) h2
  linarith

theorem mod6 (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p) : p % 6 = 5 := by
  have e1 : p = 2 ∨ p % 2 = 1 := hp.eq_two_or_odd
  have t1 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have t2 : (p + 2) % 3 ≠ 0 := by
    intro h
    rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hm : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 6
  all_goals first | rfl | (exfalso; rcases e1 with e1 | e1 <;> omega)

/-- Primality test by the primes up to 13 (exact below 289). -/
def sp (x : ℕ) : Prop := ∀ d ∈ [2, 3, 5, 7, 11, 13], d ∣ x → d = x

instance (x : ℕ) : Decidable (sp x) := by unfold sp; infer_instance

/-- Lesser twin test below 250. -/
def T (m : ℕ) : Prop := 2 ≤ m ∧ sp m ∧ sp (m + 2)

instance : DecidablePred T := fun m => by unfold T; infer_instance

theorem sp_of_prime (x : ℕ) (hx : x.Prime) : sp x := by
  intro d hd hdx
  rcases hx.eq_one_or_self_of_dvd d hdx with h | h
  · simp at hd; omega
  · exact h

theorem Tset : (Finset.range 250).filter T =
    {3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239} := by
  decide +kernel

theorem head_val : (∏ m ∈ (Finset.range 250).filter T, g m) * (1241 / 1240) < 1.19 := by
  rw [Tset]
  simp only [g, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton]
  norm_num

theorem bound (M : ℕ) : Q M ≤ (∏ m ∈ (Finset.range 250).filter T, g m) * (1241 / 1240) := by
  set F := (Finset.range M).filter (fun p => p.Prime ∧ (p + 2).Prime)
  have hQ : Q M = ∏ p ∈ F, g p := rfl
  rw [hQ, ← Finset.prod_filter_mul_prod_filter_not F (fun p => p < 250)]
  have hF1 : F.filter (fun p => p < 250) ⊆ (Finset.range 250).filter T := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.2, hp.1.2.1.two_le, sp_of_prime p hp.1.2.1, sp_of_prime _ hp.1.2.2⟩
  have hF2 : F.filter (fun p => ¬ p < 250) ⊆
      (Finset.range M).image (fun j => 251 + 6 * j) := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hp ⊢
    obtain ⟨⟨hpM, hp1, hp2⟩, hlt⟩ := hp
    have h6 := mod6 p hp1 hp2 (by omega)
    have h250 : p ≠ 250 := by rintro rfl; norm_num at hp1
    exact ⟨(p - 251) / 6, by omega, by omega⟩
  have hA := prod_mono hF1 (fun m hm => (Finset.mem_filter.mp hm).2.1)
  have hB := prod_mono hF2 (fun m hm => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm; omega)
  rw [Finset.prod_image (fun a _ b _ h => by omega)] at hB
  have hT := tail M
  have hA0 : 0 ≤ ∏ p ∈ F.filter (fun p => p < 250), g p :=
    le_trans zero_le_one (one_le_prod _ (fun m hm => by
      simp only [F, Finset.mem_filter] at hm; exact hm.1.2.1.two_le))
  have hB0 : 0 ≤ ∏ m ∈ (Finset.range 250).filter T, g m :=
    le_trans zero_le_one (one_le_prod _ (fun m hm => (Finset.mem_filter.mp hm).2.1))
  exact mul_le_mul hA (hB.trans hT) (le_trans zero_le_one (one_le_prod _ (fun m hm => by
      simp only [F, Finset.mem_filter] at hm; exact hm.1.2.1.two_le))) hB0

theorem mono : Monotone Q := by
  intro a b hab
  apply prod_mono
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro m hm
    exact (Finset.mem_filter.mp hm).2.1.two_le

theorem low : 1.18 ≤ Q 20 := by
  have hs : ({3, 5, 11, 17} : Finset ℕ) ⊆
      (Finset.range 20).filter (fun p => p.Prime ∧ (p + 2).Prime) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have h := prod_mono hs (fun m hm => (Finset.mem_filter.mp hm).2.1.two_le)
  have hv : ∏ m ∈ ({3, 5, 11, 17} : Finset ℕ), g m = 9 / 8 * (25 / 24) * (121 / 120) * (289 / 288) := by
    simp [g]
    norm_num
  change _ ≤ ∏ m ∈ (Finset.range 20).filter (fun p => p.Prime ∧ (p + 2).Prime), g m
  linarith [hv ▸ h, show (1.18 : ℝ) ≤ 9 / 8 * (25 / 24) * (121 / 120) * (289 / 288) by norm_num]

end OMA_P_a386563

open OMA_P_a386563 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386563_c2.main := by
  have hbdd : BddAbove (Set.range Q) := ⟨_, by rintro _ ⟨M, rfl⟩; exact bound M⟩
  refine ⟨⟨_, tendsto_atTop_ciSup mono hbdd⟩, fun L hL => ?_⟩
  have hlo : 1.18 ≤ L := le_trans low (mono.ge_of_tendsto hL 20)
  have hhi : L < 1.19 := lt_of_le_of_lt (le_of_tendsto' hL bound) head_val
  refine ⟨hlo, hhi, ?_, ?_, ?_⟩
  · have : ⌊L * 10 ^ (1 - 1)⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    unfold digit
    rw [this]
    rfl
  · have : ⌊L * 10 ^ (2 - 1)⌋ = 11 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    unfold digit
    rw [this]
    rfl
  · have : ⌊L * 10 ^ (3 - 1)⌋ = 118 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    unfold digit
    rw [this]
    rfl
