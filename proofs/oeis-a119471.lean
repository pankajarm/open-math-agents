import OMAStatements.S_oeis_a119471
import Mathlib

namespace OMA.W208b

open OMA.S_oeis_a119471 Polynomial Filter Topology

theorem G_def (m : ℕ) : G (m + 1) = G m + G m ^ (m + 2) := rfl

theorem orbit_succ (t : ℝ) (m : ℕ) : orbit t (m + 1) = orbit t m + orbit t m ^ (m + 2) := rfl

theorem X_dvd_G (m : ℕ) : (X : ℕ[X]) ∣ G m := by
  induction m with
  | zero => exact dvd_refl _
  | succ m ih => rw [G_def]; exact dvd_add ih (dvd_pow ih (by omega))

theorem coeff_mono (m k : ℕ) : (G m).coeff k ≤ (G (m + 1)).coeff k := by
  rw [G_def, coeff_add]; omega

theorem coeff_stable (m k : ℕ) (hk : k ≤ m + 1) : (G (m + 1)).coeff k = (G m).coeff k := by
  rw [G_def, coeff_add]
  obtain ⟨q, hq⟩ := X_dvd_G m
  rw [hq, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  simp

theorem coeff_eq_a (k m : ℕ) (h : k ≤ m) : (G m).coeff k = a k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [coeff_stable m k (by omega), ih]

theorem coeff_mono' (k m m' : ℕ) (h : m ≤ m') : (G m).coeff k ≤ (G m').coeff k := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m' hm ih => exact ih.trans (coeff_mono m' k)

theorem coeff_le_a (k m : ℕ) : (G m).coeff k ≤ a k := by
  rcases le_total k m with h | h
  · rw [coeff_eq_a k m h]
  · exact coeff_mono' k m k h

theorem orbit_eq (t : ℝ) (m : ℕ) : orbit t m = aeval t (G m) := by
  induction m with
  | zero => simp [orbit, G]
  | succ m ih => rw [orbit_succ, G_def, map_add, map_pow, ih]

theorem orbit_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ orbit t m := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [orbit_succ]; positivity

theorem orbit_mono_m {t : ℝ} (ht : 0 ≤ t) : Monotone (orbit t) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [orbit_succ]
  have := orbit_nonneg ht m
  have : 0 ≤ orbit t m ^ (m + 2) := by positivity
  linarith

theorem orbit_mono_t {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (m : ℕ) : orbit s m ≤ orbit t m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [orbit_succ, orbit_succ]
    have := pow_le_pow_left₀ (orbit_nonneg hs m) ih (m + 2)
    linarith

theorem orbit_cont (m : ℕ) : Continuous (fun t => orbit t m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    simp only [orbit_succ]
    exact ih.add (ih.pow _)

theorem psum_le_orbit {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * t ^ k ≤ orbit t m := by
  rw [orbit_eq, aeval_eq_sum_range' (n := max (m + 1) ((G m).natDegree + 1)) (by omega)]
  calc ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * t ^ k
      = ∑ k ∈ Finset.range (m + 1), (G m).coeff k • t ^ k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [coeff_eq_a k m (by simp at hk; omega), nsmul_eq_mul]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (le_max_left _ _)
        · intro i _ _; positivity

theorem orbit_le_psum {t : ℝ} (_ht : 0 ≤ t) (m : ℕ) : ∃ N,
    orbit t m ≤ ∑ k ∈ Finset.range N, (a k : ℝ) * t ^ k := by
  refine ⟨(G m).natDegree + 1, ?_⟩
  rw [orbit_eq, aeval_eq_sum_range]
  apply Finset.sum_le_sum
  intro k _
  rw [nsmul_eq_mul]
  have : ((G m).coeff k : ℝ) ≤ a k := by exact_mod_cast coeff_le_a k m
  have : 0 ≤ t ^ k := by positivity
  nlinarith

theorem term_le_orbit {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : (a k : ℝ) * t ^ k ≤ orbit t k := by
  refine le_trans ?_ (psum_le_orbit ht k)
  apply Finset.single_le_sum (f := fun k => (a k : ℝ) * t ^ k) (fun i _ => by positivity)
  simp

theorem escape {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (h : 1 < orbit t m) (j : ℕ) :
    orbit t m + j ≤ orbit t (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, orbit_succ]
    have h1 : 1 ≤ orbit t (m + j) := by linarith [orbit_mono_m ht (Nat.le_add_right m j)]
    have : 1 ≤ orbit t (m + j) ^ (m + j + 2) := one_le_pow₀ h1
    push_cast; linarith

theorem eighth (m : ℕ) : orbit (1/8) m ≤ 1/3 - (1/2) * (1/3 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp [orbit]; norm_num
  | succ m ih =>
    rw [orbit_succ]
    have h0 := orbit_nonneg (t := 1/8) (by norm_num) m
    have hp : 0 ≤ (1/3 : ℝ) ^ (m + 1) := by positivity
    have h1 : orbit (1/8) m ≤ 1/3 := by linarith
    have h2 := pow_le_pow_left₀ h0 h1 (m + 2)
    have e1 : (1/3 : ℝ) ^ (m + 2) = (1/3) ^ (m + 1) * (1/3) := pow_succ _ _
    have e2 : (1/3 : ℝ) ^ (m + 1 + 1) = (1/3) ^ (m + 1) * (1/3) := pow_succ _ _
    rw [e2]
    linarith

theorem below_S {t s : ℝ} (htS : 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k))
    (hs : 0 ≤ s) (hst : s < t) (m : ℕ) : orbit s m ≤ 1 := by
  obtain ⟨ht0, B, hB⟩ := htS
  have htpos : 0 < t := by linarith
  have hB' : ∀ k, (a k : ℝ) * t ^ k ≤ B := fun k => hB ⟨k, rfl⟩
  have hsum : Summable (fun k => (a k : ℝ) * s ^ k) := by
    have hg : Summable (fun k : ℕ => B * (s / t) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one htpos).mpr hst)).mul_left B
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
    have e : (a k : ℝ) * s ^ k = (a k * t ^ k) * (s / t) ^ k := by
      rw [div_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hB' k) (by positivity)
  have hle : ∀ m, orbit s m ≤ ∑' k, (a k : ℝ) * s ^ k := fun m => by
    obtain ⟨N, hN⟩ := orbit_le_psum hs m
    exact hN.trans (hsum.sum_le_tsum _ (fun i _ => by positivity))
  by_contra hgt
  push Not at hgt
  obtain ⟨j, hj⟩ := exists_nat_gt (∑' k, (a k : ℝ) * s ^ k)
  have := escape hs m hgt j
  have := hle (m + j)
  linarith

theorem main' : HasSum (fun k : ℕ => (a k : ℝ) * radius ^ k) 1 ∧
    Tendsto (orbit radius) atTop (nhds 1) := by
  set S := {t : ℝ | 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k)} with hS
  have hr : radius = sSup S := rfl
  have T_sub : ∀ t, 0 ≤ t → (∀ m, orbit t m ≤ 1) → t ∈ S := fun t ht h =>
    ⟨ht, ⟨1, by rintro _ ⟨k, rfl⟩; exact (term_le_orbit ht k).trans (h k)⟩⟩
  have hq : (1/8 : ℝ) ∈ S := T_sub _ (by norm_num) (fun m => (eighth m).trans (by
    have : 0 ≤ (1/3 : ℝ) ^ (m + 1) := by positivity
    linarith))
  have hbdd : BddAbove S := ⟨1, fun t ht => by
    by_contra h
    push Not at h
    have := below_S ht (s := (1 + t) / 2) (by linarith) (by linarith) 0
    simp only [orbit] at this
    linarith⟩
  have hne : S.Nonempty := ⟨_, hq⟩
  have hr_pos : 1/8 ≤ radius := le_csSup hbdd hq
  have hr0 : 0 ≤ radius := by linarith
  have hbelow : ∀ s, 0 ≤ s → s < radius → ∀ m, orbit s m ≤ 1 := by
    intro s hs hsr m
    obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hbdd hne).mp hsr
    exact below_S htS hs hst m
  have hrT : ∀ m, orbit radius m ≤ 1 := by
    intro m
    by_contra hgt
    push Not at hgt
    have hev := ((orbit_cont m).continuousAt (x := radius)).eventually (lt_mem_nhds hgt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hmin : 0 < min ε radius := lt_min hε (by linarith)
    have h1 := hball (y := radius - min ε radius / 2) (by
      rw [Real.dist_eq, show radius - min ε radius / 2 - radius = -(min ε radius / 2) by ring,
        abs_neg, abs_of_pos (by linarith)]
      linarith [min_le_left ε radius])
    have h2 := hbelow (radius - min ε radius / 2) (by linarith [min_le_right ε radius])
      (by linarith) m
    linarith
  have hpsum : ∀ n, ∑ k ∈ Finset.range n, (a k : ℝ) * radius ^ k ≤ 1 := by
    intro n
    rcases n with _ | n
    · simp
    · exact (psum_le_orbit hr0 n).trans (hrT n)
  have hsum : Summable (fun k => (a k : ℝ) * radius ^ k) :=
    summable_of_sum_range_le (fun k => by positivity) hpsum
  set F := ∑' k, (a k : ℝ) * radius ^ k with hFdef
  have hF1 : F ≤ 1 := Real.tsum_le_of_sum_range_le (fun k => by positivity) hpsum
  have hF0 : 0 ≤ F := tsum_nonneg (fun k => by positivity)
  have hle : ∀ m, orbit radius m ≤ F := fun m => by
    obtain ⟨N, hN⟩ := orbit_le_psum hr0 m
    exact hN.trans (hsum.sum_le_tsum _ (fun i _ => by positivity))
  have htend : Tendsto (orbit radius) atTop (nhds F) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m => ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * radius ^ k) (h := fun _ => F)
    · exact (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    · exact tendsto_const_nhds
    · intro m; exact psum_le_orbit hr0 m
    · intro m; exact hle m
  have hF : F = 1 := by
    refine le_antisymm hF1 ?_
    by_contra hlt
    push Not at hlt
    set q := (F + 1) / 2 with hqdef
    set δ := (1 - F) / 2 with hδdef
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hδ : 0 < δ := by linarith
    obtain ⟨M, hM⟩ : ∃ M : ℕ, q ^ M < δ / 2 * (1 - q) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).eventually
        (gt_mem_nhds (by have : 0 < 1 - q := by linarith
                         positivity))).exists
    have hev := ((orbit_cont M).continuousAt (x := radius)).eventually
      (gt_mem_nhds (show orbit radius M < F + δ / 2 by linarith [hle M]))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have ht : orbit (radius + ε / 2) M < F + δ / 2 := hball (by
      rw [Real.dist_eq, show radius + ε / 2 - radius = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith)
    set t := radius + ε / 2 with htdef
    have ht0 : 0 ≤ t := by linarith
    have hgeo : ∀ j, q ^ M * ∑ i ∈ Finset.range j, q ^ i < δ / 2 := by
      intro j
      have h1 : ∑ i ∈ Finset.range j, q ^ i ≤ (1 - q)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq0.le hq1]
        exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun i _ => by positivity)
      have h2 : 0 < 1 - q := by linarith
      have h3 : q ^ M * ∑ i ∈ Finset.range j, q ^ i ≤ q ^ M * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : q ^ M * (1 - q)⁻¹ < δ / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ h2]; exact hM
      linarith
    have key : ∀ j, orbit t (M + j) ≤ F + δ / 2 + q ^ M * ∑ i ∈ Finset.range j, q ^ i := by
      intro j
      induction j with
      | zero => simp; exact ht.le
      | succ j ih =>
        rw [← add_assoc, orbit_succ, Finset.sum_range_succ, mul_add]
        have hy0 := orbit_nonneg ht0 (M + j)
        have hyq : orbit t (M + j) ≤ q := by linarith [hgeo j]
        have h1 := pow_le_pow_left₀ hy0 hyq (M + j + 2)
        have h2 : q ^ (M + j + 2) ≤ q ^ M * q ^ j := by
          rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        linarith
    have hall : ∀ m, orbit t m ≤ 1 := by
      intro m
      rcases le_total m M with h | h
      · have := orbit_mono_m ht0 h
        linarith
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        have := key j
        have := hgeo j
        linarith
    have := le_csSup hbdd (T_sub t ht0 hall)
    rw [← hr] at this
    linarith
  rw [← hF]
  exact ⟨hsum.hasSum, htend⟩

end OMA.W208b

theorem OMA.solution : type_of% @OMA.S_oeis_a119471.main := OMA.W208b.main'
