import OMAStatements.S_mo_490216_c2
import Mathlib

/-!
INTERFACE (slice ARCH) for the disproof of mo-490216-c2.

Counterexample: d = 2, C = fat Cantor set avoiding all dyadic rationals,
K = C × C, R M = (-M,M)² \ K (M ≥ 3, chosen after the Brownian motion), x = 0,
f = continuous bump (≥ 1 on K, = 0 as soon as some |coordinate| ≥ 2), eps_n = (1/2)^n.
-/


namespace MO490216C

open MeasureTheory Set

/-- radius of the removed neighbourhoods at level `n`: `4^-(n+2)`. -/
noncomputable def del (n : ℕ) : ℝ := 1 / (16 * 4 ^ n)

/-- the removed open set: a neighbourhood of radius `del n` around every point of `2^-n ℤ`, all `n`. -/
def U : Set ℝ :=
  ⋃ (n : ℕ), ⋃ (k : ℤ), Set.Ioo ((k:ℝ) / 2 ^ n - del n) ((k:ℝ) / 2 ^ n + del n)

/-- the fat Cantor set avoiding all dyadic rationals. -/
def C : Set ℝ := Set.Icc 0 1 \ U

theorem del_pos (n : ℕ) : 0 < del n := by unfold del; positivity

theorem isOpen_U : IsOpen U := by
  unfold U
  exact isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_Ioo

theorem isClosed_C : IsClosed C := by
  unfold C
  exact isClosed_Icc.sdiff isOpen_U

theorem isCompact_C : IsCompact C := by
  unfold C
  exact isCompact_Icc.diff isOpen_U

theorem measurableSet_C : MeasurableSet C := isClosed_C.measurableSet

theorem mem_U_of (n : ℕ) (k : ℤ) {x : ℝ} (h1 : (k:ℝ) / 2 ^ n - del n < x)
    (h2 : x < (k:ℝ) / 2 ^ n + del n) : x ∈ U := by
  unfold U
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, h1, h2⟩⟩

theorem dyadic_mem_U (n : ℕ) (k : ℤ) : (k:ℝ) / 2 ^ n ∈ U :=
  mem_U_of n k (by linarith [del_pos n]) (by linarith [del_pos n])

theorem dyadic_not_mem_C (n : ℕ) (k : ℤ) : (k:ℝ) / 2 ^ n ∉ C :=
  fun h => h.2 (dyadic_mem_U n k)

theorem del_zero : del 0 = 1 / 16 := by norm_num [del]

theorem C_subset : C ⊆ Set.Icc (1/16) (15/16) := by
  intro x hx
  obtain ⟨⟨h0, h1⟩, hU⟩ := hx
  constructor
  · by_contra h
    rw [not_le] at h
    apply hU
    refine mem_U_of 0 0 ?_ ?_
    · rw [del_zero]; push_cast; linarith
    · rw [del_zero]; push_cast; linarith
  · by_contra h
    rw [not_le] at h
    apply hU
    refine mem_U_of 0 1 ?_ ?_
    · rw [del_zero]; push_cast; linarith
    · rw [del_zero]; push_cast; linarith

theorem C_subset_Icc : C ⊆ Set.Icc 0 1 := fun _ hx => hx.1

theorem zero_not_mem_C : (0:ℝ) ∉ C := by
  intro h
  have := (C_subset h).1
  norm_num at this

/-! ### Uniform lower density -/

theorem del_mul (n : ℕ) : del n * 2 ^ n = 1 / (16 * 2 ^ n) := by
  unfold del
  have h4 : (4:ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4]
  have : (0:ℝ) < 2 ^ n := by positivity
  field_simp

/-- scaled description of the removed intervals -/
theorem mem_Ioo_scaled (n : ℕ) (k : ℤ) (x : ℝ) :
    x ∈ Set.Ioo ((k:ℝ) / 2 ^ n - del n) ((k:ℝ) / 2 ^ n + del n) ↔
      (k:ℝ) - 1 / (16 * 2 ^ n) < x * 2 ^ n ∧ x * 2 ^ n < (k:ℝ) + 1 / (16 * 2 ^ n) := by
  have hP : (0:ℝ) < 2 ^ n := by positivity
  have h1 : ((k:ℝ) / 2 ^ n - del n) * 2 ^ n = (k:ℝ) - 1 / (16 * 2 ^ n) := by
    rw [sub_mul, div_mul_cancel₀ _ hP.ne', del_mul]
  have h2 : ((k:ℝ) / 2 ^ n + del n) * 2 ^ n = (k:ℝ) + 1 / (16 * 2 ^ n) := by
    rw [add_mul, div_mul_cancel₀ _ hP.ne', del_mul]
  rw [Set.mem_Ioo, ← h1, ← h2]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨mul_lt_mul_of_pos_right h hP, mul_lt_mul_of_pos_right h' hP⟩
  · rintro ⟨h, h'⟩
    exact ⟨lt_of_mul_lt_mul_right h hP.le, lt_of_mul_lt_mul_right h' hP.le⟩

/-- Inside a dyadic cell of even level `2M` whose interior contains a point `c ∉ U`, the removed
set consists of two end pieces (a quarter of the cell each) and intervals of finer levels. -/
theorem cell_point (c : ℝ) (hc : c ∉ U) (M : ℕ) (a : ℤ)
    (ha1 : (a:ℝ) < c * 2 ^ (2 * M)) (ha2 : c * 2 ^ (2 * M) < a + 1)
    (x : ℝ) (hx1 : (a:ℝ) ≤ x * 2 ^ (2 * M)) (hx2 : x * 2 ^ (2 * M) ≤ a + 1) (hxU : x ∈ U) :
    x * 2 ^ (2 * M) < a + 1/4 ∨ (a:ℝ) + 3/4 < x * 2 ^ (2 * M) ∨
    ∃ j : ℕ, ∃ k : ℤ, a * 2 ^ (j + 1) ≤ k ∧ k ≤ (a + 1) * 2 ^ (j + 1) ∧
      x ∈ Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j)) := by
  unfold U at hxU
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
  obtain ⟨k, hk⟩ := mem_iUnion.1 hn
  have hcU : c ∉ Set.Ioo ((k:ℝ) / 2 ^ n - del n) ((k:ℝ) / 2 ^ n + del n) :=
    fun h => hc (mem_U_of n k h.1 h.2)
  rw [mem_Ioo_scaled] at hcU
  obtain ⟨hk1, hk2⟩ := (mem_Ioo_scaled n k x).1 hk
  have hP : (0:ℝ) < 2 ^ n := by positivity
  have heps : (0:ℝ) < 1 / (16 * 2 ^ n) := by positivity
  have heps' : 1 / (16 * (2:ℝ) ^ n) ≤ 1 / 16 := by
    have h1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rcases lt_or_ge (2 * M) n with hlt | hge
  · -- fine level
    right; right
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * M + 1 + j := ⟨n - (2 * M + 1), by omega⟩
    have hpow : (2:ℝ) ^ (2 * M + 1 + j) = 2 ^ (2 * M) * 2 ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hQ : (0:ℝ) < 2 ^ (j + 1) := by positivity
    refine ⟨j, k, ?_, ?_, hk⟩
    · by_contra hcon
      have h' : k + 1 ≤ a * 2 ^ (j + 1) := Int.add_one_le_iff.2 (not_le.1 hcon)
      have h'' : (k:ℝ) + 1 ≤ (a:ℝ) * 2 ^ (j + 1) := by exact_mod_cast h'
      have h3 : (a:ℝ) * 2 ^ (j + 1) ≤ x * 2 ^ (2 * M + 1 + j) := by
        rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hx1 hQ.le
      linarith
    · by_contra hcon
      have h' : (a + 1) * 2 ^ (j + 1) + 1 ≤ k := Int.add_one_le_iff.2 (not_le.1 hcon)
      have h'' : ((a:ℝ) + 1) * 2 ^ (j + 1) + 1 ≤ (k:ℝ) := by exact_mod_cast h'
      have h3 : x * 2 ^ (2 * M + 1 + j) ≤ ((a:ℝ) + 1) * 2 ^ (j + 1) := by
        rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hx2 hQ.le
      linarith
  · -- n ≤ 2M
    obtain ⟨i, hi⟩ : ∃ i, 2 * M = n + i := ⟨2 * M - n, by omega⟩
    have hpow : (2:ℝ) ^ (2 * M) = 2 ^ n * 2 ^ i := by rw [hi, pow_add]
    have hI : (0:ℝ) < 2 ^ i := by positivity
    have hxq1 : ((k:ℝ) - 1 / (16 * 2 ^ n)) * 2 ^ i < x * 2 ^ (2 * M) := by
      rw [hpow, ← mul_assoc]; exact mul_lt_mul_of_pos_right hk1 hI
    have hxq2 : x * 2 ^ (2 * M) < ((k:ℝ) + 1 / (16 * 2 ^ n)) * 2 ^ i := by
      rw [hpow, ← mul_assoc]; exact mul_lt_mul_of_pos_right hk2 hI
    have hKr : ((k * 2 ^ i : ℤ) : ℝ) = (k:ℝ) * 2 ^ i := by push_cast; ring
    rcases le_or_gt (n + 4) i with hcoarse | hstr
    · -- coarse level: the scaled removed interval has integer endpoints
      exfalso
      obtain ⟨w, hw⟩ : ∃ w, i = n + 4 + w := ⟨i - (n + 4), by omega⟩
      have hepsI : 1 / (16 * (2:ℝ) ^ n) * 2 ^ i = 2 ^ w := by
        rw [hw, pow_add, pow_add]; field_simp; norm_num
      have e1 : ((k:ℝ) - 1 / (16 * 2 ^ n)) * 2 ^ i = ((k * 2 ^ i - 2 ^ w : ℤ) : ℝ) := by
        push_cast; rw [sub_mul, hepsI]
      have e2 : ((k:ℝ) + 1 / (16 * 2 ^ n)) * 2 ^ i = ((k * 2 ^ i + 2 ^ w : ℤ) : ℝ) := by
        push_cast; rw [add_mul, hepsI]
      have i1 : k * 2 ^ i - 2 ^ w ≤ a := by
        have h1 : ((k * 2 ^ i - 2 ^ w : ℤ) : ℝ) < ((a + 1 : ℤ) : ℝ) := by
          rw [← e1]; push_cast; linarith
        have h2 : k * 2 ^ i - 2 ^ w < a + 1 := by exact_mod_cast h1
        exact Int.lt_add_one_iff.1 h2
      have i2 : a + 1 ≤ k * 2 ^ i + 2 ^ w := by
        have h1 : ((a : ℤ) : ℝ) < ((k * 2 ^ i + 2 ^ w : ℤ) : ℝ) := by
          rw [← e2]; linarith
        have h2 : a < k * 2 ^ i + 2 ^ w := by exact_mod_cast h1
        exact Int.add_one_le_iff.2 h2
      have i1' : ((k * 2 ^ i - 2 ^ w : ℤ) : ℝ) ≤ (a:ℝ) := by exact_mod_cast i1
      have i2' : (a:ℝ) + 1 ≤ ((k * 2 ^ i + 2 ^ w : ℤ) : ℝ) := by exact_mod_cast i2
      apply hcU
      constructor
      · have : ((k:ℝ) - 1 / (16 * 2 ^ n)) * 2 ^ i < c * 2 ^ n * 2 ^ i := by
          rw [e1, mul_assoc, ← hpow]; linarith
        exact lt_of_mul_lt_mul_right this hI.le
      · have : c * 2 ^ n * 2 ^ i < ((k:ℝ) + 1 / (16 * 2 ^ n)) * 2 ^ i := by
          rw [e2, mul_assoc, ← hpow]; linarith
        exact lt_of_mul_lt_mul_right this hI.le
    · -- straddling level: only the end quarters of the cell are affected
      have hi2 : i ≤ n + 2 := by omega
      have hepsI : 1 / (16 * (2:ℝ) ^ n) * 2 ^ i ≤ 1 / 4 := by
        have h1 : (2:ℝ) ^ i ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) hi2
        rw [pow_add] at h1
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      rw [sub_mul] at hxq1
      rw [add_mul] at hxq2
      rcases le_or_gt (k * 2 ^ i) a with hKa | hKa
      · left
        have h1 : ((k * 2 ^ i : ℤ) : ℝ) ≤ (a:ℝ) := by exact_mod_cast hKa
        rw [hKr] at h1
        linarith
      · right; left
        have h' : a + 1 ≤ k * 2 ^ i := Int.add_one_le_iff.2 hKa
        have h1 : ((a:ℝ) + 1) ≤ ((k * 2 ^ i : ℤ) : ℝ) := by exact_mod_cast h'
        rw [hKr] at h1
        linarith

theorem fine_real (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (2 * A + 1) * (2 * (1 / (16 * (B ^ 2 * 4 * A ^ 2)))) ≤ 3 / 32 * (1 / B) * (1 / A) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have key : (2 * A + 1) * (2 * (1 / (16 * (B ^ 2 * 4 * A ^ 2)))) =
      (3 / 32 * (1 / B) * (1 / A)) * ((2 * A + 1) / (3 * A * B)) := by
    field_simp
    ring
  rw [key]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB hA0.le]

theorem fine_measure (M : ℕ) (a : ℤ) :
    volume (⋃ j : ℕ, ⋃ k ∈ Finset.Icc (a * 2 ^ (j + 1)) ((a + 1) * 2 ^ (j + 1)),
      Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j)))
      ≤ ENNReal.ofReal (3 / 16 * (1 / 2) ^ (2 * M)) := by
  have hterm : ∀ j : ℕ, volume (⋃ k ∈ Finset.Icc (a * 2 ^ (j + 1)) ((a + 1) * 2 ^ (j + 1)),
      Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j)))
      ≤ ENNReal.ofReal (3 / 32 * (1 / 2) ^ (2 * M) * (1 / 2) ^ j) := by
    intro j
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hlen : ∀ k : ℤ, (k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j) -
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j)) = 2 * del (2 * M + 1 + j) :=
      fun k => by ring
    simp only [Real.volume_Ioo, hlen]
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : ((a + 1) * 2 ^ (j + 1) + 1 - a * 2 ^ (j + 1) : ℤ) = ((2 ^ (j + 1) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcard, Int.toNat_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hA : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hB : (1:ℝ) ≤ 2 ^ (2 * M) := one_le_pow₀ (by norm_num)
    have hB2 : (4:ℝ) ^ (2 * M) = (2 ^ (2 * M)) ^ 2 := by
      rw [← pow_mul, mul_comm (2 * M) 2, pow_mul 2 2 (2 * M)]; norm_num
    have hA2 : (4:ℝ) ^ j = (2 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have h1 : (((2 ^ (j + 1) + 1 : ℕ) : ℝ)) = 2 * 2 ^ j + 1 := by push_cast; ring
    have h2 : del (2 * M + 1 + j) = 1 / (16 * ((2 ^ (2 * M)) ^ 2 * 4 * (2 ^ j) ^ 2)) := by
      unfold del
      rw [pow_add, pow_add, pow_one, hB2, hA2]
    rw [h1, h2, one_div_pow, one_div_pow]
    exact fine_real _ _ hA hB
  calc volume (⋃ j : ℕ, ⋃ k ∈ Finset.Icc (a * 2 ^ (j + 1)) ((a + 1) * 2 ^ (j + 1)),
      Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j)))
      ≤ ∑' j : ℕ, volume (⋃ k ∈ Finset.Icc (a * 2 ^ (j + 1)) ((a + 1) * 2 ^ (j + 1)),
      Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j))) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (3 / 32 * (1 / 2) ^ (2 * M) * (1 / 2) ^ j) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, 3 / 32 * (1 / 2) ^ (2 * M) * (1 / 2) ^ j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          (summable_geometric_two.mul_left _)]
    _ = ENNReal.ofReal (3 / 16 * (1 / 2) ^ (2 * M)) := by
        rw [tsum_mul_left, tsum_geometric_two]; congr 1; ring

/-- density in the centred interval of radius `2^-(2M)`. -/
theorem cell_density (c : ℝ) (hc : c ∈ C) (M : ℕ) :
    5 / 16 * (1 / 2 : ℝ) ^ (2 * M) ≤
      (volume (C ∩ Set.Icc (c - (1 / 2) ^ (2 * M)) (c + (1 / 2) ^ (2 * M)))).toReal := by
  have hqpos : (0:ℝ) < 2 ^ (2 * M) := by positivity
  have hq' : (1 / 2 : ℝ) ^ (2 * M) = 1 / 2 ^ (2 * M) := by rw [one_div_pow]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌊c * 2 ^ (2 * M)⌋ := ⟨_, rfl⟩
  have ha2 : c * 2 ^ (2 * M) < a + 1 := by rw [ha]; exact Int.lt_floor_add_one _
  have ha1' : (a:ℝ) ≤ c * 2 ^ (2 * M) := by rw [ha]; exact Int.floor_le _
  have ha1 : (a:ℝ) < c * 2 ^ (2 * M) := by
    rcases ha1'.lt_or_eq with h | h
    · exact h
    · exfalso
      apply dyadic_not_mem_C (2 * M) a
      have : (a:ℝ) / 2 ^ (2 * M) = c := by rw [h]; exact mul_div_cancel_right₀ c hqpos.ne'
      rw [this]; exact hc
  have hcU := hc.2
  have hc0 : 0 < c := by have := (C_subset hc).1; linarith
  have hc1 : c < 1 := by have := (C_subset hc).2; linarith
  have ha0 : (0:ℝ) ≤ a := by
    have h1 : (0:ℝ) < (a:ℝ) + 1 := lt_trans (mul_pos hc0 hqpos) ha2
    have h2 : (0:ℤ) < a + 1 := by exact_mod_cast h1
    have h3 : (0:ℤ) ≤ a := Int.lt_add_one_iff.1 h2
    exact_mod_cast h3
  have haq : (a:ℝ) + 1 ≤ 2 ^ (2 * M) := by
    have h1 : (a:ℝ) < 2 ^ (2 * M) := by nlinarith
    have h2 : a < 2 ^ (2 * M) := by exact_mod_cast h1
    have h3 : a + 1 ≤ 2 ^ (2 * M) := Int.add_one_le_iff.2 h2
    exact_mod_cast h3
  obtain ⟨D, hD⟩ : ∃ D : Set ℝ, D = Set.Icc ((a:ℝ) / 2 ^ (2 * M)) (((a:ℝ) + 1) / 2 ^ (2 * M)) :=
    ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E : Set ℝ,
      E = Set.Ico ((a:ℝ) / 2 ^ (2 * M)) (((a:ℝ) + 1 / 4) / 2 ^ (2 * M)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E : Set ℝ,
      E = Set.Ioc (((a:ℝ) + 3 / 4) / 2 ^ (2 * M)) (((a:ℝ) + 1) / 2 ^ (2 * M)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Set ℝ, F = ⋃ j : ℕ,
      ⋃ k ∈ Finset.Icc (a * 2 ^ (j + 1)) ((a + 1) * 2 ^ (j + 1)),
      Set.Ioo ((k:ℝ) / 2 ^ (2 * M + 1 + j) - del (2 * M + 1 + j))
        ((k:ℝ) / 2 ^ (2 * M + 1 + j) + del (2 * M + 1 + j)) := ⟨_, rfl⟩
  have hsub : D ⊆ (((C ∩ D) ∪ E1) ∪ E2) ∪ F := by
    intro x hx
    have hx' := hx
    rw [hD] at hx'
    have hx1 : (a:ℝ) ≤ x * 2 ^ (2 * M) := (div_le_iff₀ hqpos).1 hx'.1
    have hx2 : x * 2 ^ (2 * M) ≤ a + 1 := (le_div_iff₀ hqpos).1 hx'.2
    by_cases hxU : x ∈ U
    · rcases cell_point c hcU M a ha1 ha2 x hx1 hx2 hxU with h | h | ⟨j, k, hk1, hk2, hk⟩
      · left; left; right
        rw [hE1]
        exact ⟨hx'.1, (lt_div_iff₀ hqpos).2 h⟩
      · left; right
        rw [hE2]
        exact ⟨(div_lt_iff₀ hqpos).2 h, hx'.2⟩
      · right
        rw [hF]
        exact mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩, hk⟩⟩
    · left; left; left
      refine ⟨⟨⟨?_, ?_⟩, hxU⟩, hx⟩
      · exact le_trans (div_nonneg ha0 hqpos.le) hx'.1
      · exact le_trans hx'.2 ((div_le_one hqpos).2 haq)
  have hm2 : volume D ≤ volume (C ∩ D) + volume E1 + volume E2 + volume F := by
    calc volume D ≤ volume ((((C ∩ D) ∪ E1) ∪ E2) ∪ F) := measure_mono hsub
      _ ≤ volume (((C ∩ D) ∪ E1) ∪ E2) + volume F := measure_union_le _ _
      _ ≤ (volume ((C ∩ D) ∪ E1) + volume E2) + volume F := by
          gcongr; exact measure_union_le _ _
      _ ≤ ((volume (C ∩ D) + volume E1) + volume E2) + volume F := by
          gcongr; exact measure_union_le _ _
  have hvD : volume D = ENNReal.ofReal (1 / 2 ^ (2 * M)) := by
    rw [hD, Real.volume_Icc]; congr 1; ring
  have hvE1 : volume E1 = ENNReal.ofReal (1 / 4 * (1 / 2 ^ (2 * M))) := by
    rw [hE1, Real.volume_Ico]; congr 1; ring
  have hvE2 : volume E2 = ENNReal.ofReal (1 / 4 * (1 / 2 ^ (2 * M))) := by
    rw [hE2, Real.volume_Ioc]; congr 1; ring
  have hvF : volume F ≤ ENNReal.ofReal (3 / 16 * (1 / 2 ^ (2 * M))) := by
    rw [hF, ← hq']; exact fine_measure M a
  have hfin : volume (C ∩ D) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvD]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have h5 : ENNReal.ofReal (1 / 2 ^ (2 * M)) ≤
      ENNReal.ofReal ((volume (C ∩ D)).toReal + 1 / 4 * (1 / 2 ^ (2 * M)) +
        1 / 4 * (1 / 2 ^ (2 * M)) + 3 / 16 * (1 / 2 ^ (2 * M))) := by
    calc ENNReal.ofReal (1 / 2 ^ (2 * M)) = volume D := hvD.symm
      _ ≤ volume (C ∩ D) + volume E1 + volume E2 + volume F := hm2
      _ = ENNReal.ofReal (volume (C ∩ D)).toReal + volume E1 + volume E2 + volume F := by
          rw [ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (volume (C ∩ D)).toReal + ENNReal.ofReal (1 / 4 * (1 / 2 ^ (2 * M))) +
          ENNReal.ofReal (1 / 4 * (1 / 2 ^ (2 * M))) +
          ENNReal.ofReal (3 / 16 * (1 / 2 ^ (2 * M))) := by
          rw [hvE1, hvE2]; gcongr
      _ = ENNReal.ofReal ((volume (C ∩ D)).toReal + 1 / 4 * (1 / 2 ^ (2 * M)) +
        1 / 4 * (1 / 2 ^ (2 * M)) + 3 / 16 * (1 / 2 ^ (2 * M))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have hDsub : D ⊆ Set.Icc (c - (1 / 2) ^ (2 * M)) (c + (1 / 2) ^ (2 * M)) := by
    rw [hD, hq']
    intro x hx
    constructor
    · have : c - 1 / 2 ^ (2 * M) ≤ (a:ℝ) / 2 ^ (2 * M) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hqpos]; linarith
      exact this.trans hx.1
    · have : ((a:ℝ) + 1) / 2 ^ (2 * M) ≤ c + 1 / 2 ^ (2 * M) := by
        rw [div_le_iff₀ hqpos, add_mul, div_mul_cancel₀ _ hqpos.ne']; linarith
      exact hx.2.trans this
  have hmono : (volume (C ∩ D)).toReal ≤
      (volume (C ∩ Set.Icc (c - (1 / 2) ^ (2 * M)) (c + (1 / 2) ^ (2 * M)))).toReal := by
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    · exact measure_mono (Set.inter_subset_inter_right _ hDsub)
  linarith [hq']

/-- **Uniform lower density** of `C` at each of its points, at every dyadic scale (centred form). -/
theorem density_C : ∀ c ∈ C, ∀ m : ℕ,
    (1 / 8) * (1 / 2 : ℝ) ^ m ≤
      (volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m))).toReal := by
  intro c hc m
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, m ≤ 2 * M ∧ 2 * M ≤ m + 1 := ⟨(m + 1) / 2, by omega, by omega⟩
  have h := cell_density c hc M
  have hpos : (0:ℝ) < (1 / 2) ^ m := by positivity
  have hle : (1 / 2 : ℝ) ^ (2 * M) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM1
  have hge : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ (2 * M) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM2
  have hmono : (volume (C ∩ Set.Icc (c - (1 / 2) ^ (2 * M)) (c + (1 / 2) ^ (2 * M)))).toReal ≤
      (volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m))).toReal := by
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    · apply measure_mono
      apply Set.inter_subset_inter_right
      apply Set.Icc_subset_Icc <;> linarith
  rw [pow_succ] at hge
  linarith

theorem density_C_exists : ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ C, ∀ m : ℕ,
    κ * (1 / 2 : ℝ) ^ m ≤ (volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m))).toReal :=
  ⟨1 / 8, by norm_num, density_C⟩

/-- the same lower density bound, stated in `ℝ≥0∞`. -/
theorem density_C_ennreal : ∀ c ∈ C, ∀ m : ℕ,
    ENNReal.ofReal ((1 / 8) * (1 / 2 : ℝ) ^ m) ≤
      volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m)) := by
  intro c hc m
  have hfin : volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (density_C c hc m)

/-- `1/3` is a point of `C` (so `C` is nonempty). -/
theorem third_mem_C : (1 / 3 : ℝ) ∈ C := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro h
  unfold U at h
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  obtain ⟨k, hk⟩ := mem_iUnion.1 hn
  obtain ⟨h1, h2⟩ := (mem_Ioo_scaled n k _).1 hk
  have heps' : 1 / (16 * (2:ℝ) ^ n) ≤ 1 / 16 := by
    have h1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz : (2:ℤ) ^ n - 3 * k = 0 := by
    have ha : ((2:ℤ) ^ n - 3 * k : ℤ) < 1 := by
      have : (((2:ℤ) ^ n - 3 * k : ℤ) : ℝ) < ((1:ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hb : (-1 : ℤ) < (2:ℤ) ^ n - 3 * k := by
      have : (((-1:ℤ)) : ℝ) < (((2:ℤ) ^ n - 3 * k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have h3 : (3:ℤ) ∣ 2 ^ n := ⟨k, by linarith⟩
  have h3' : (3:ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow h3
  norm_num at h3'

theorem C_nonempty : C.Nonempty := ⟨1 / 3, third_mem_C⟩

theorem volume_C_pos : 0 < volume C := by
  have h := density_C (1 / 3) third_mem_C 0
  have hpos : 0 < volume (C ∩ Set.Icc ((1:ℝ) / 3 - (1 / 2) ^ 0) (1 / 3 + (1 / 2) ^ 0)) := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0] at h
    norm_num at h
  exact lt_of_lt_of_le hpos (measure_mono Set.inter_subset_left)

theorem volume_C_lt_top : volume C < ⊤ :=
  lt_of_le_of_lt (measure_mono C_subset_Icc) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- two-dimensional form: for `z ∈ C × C` (as a point of `Fin 2 → ℝ`) the box of radius `2^-m`
around `z` contains a product subset of `C × C` of volume at least `(2^-m/8)^2`. -/
theorem density_pi (z : Fin 2 → ℝ) (hz : ∀ i, z i ∈ C) (m : ℕ) :
    ENNReal.ofReal ((1 / 8) * (1 / 2 : ℝ) ^ m) ^ 2 ≤
      volume (Set.pi Set.univ
        (fun i : Fin 2 => C ∩ Set.Icc (z i - (1 / 2) ^ m) (z i + (1 / 2) ^ m))) := by
  rw [volume_pi_pi, Fin.prod_univ_two, pow_two]
  exact mul_le_mul' (density_C_ennreal _ (hz 0) m) (density_C_ennreal _ (hz 1) m)

end MO490216C

namespace MO490216

open MeasureTheory Filter Topology
open OMA.S_mo_490216_c2

/-- Level exponents: `A 0 = 0`, `A (n+1) = A n + n + 4` (so `A n = n (n+7) / 2`). -/
def A : ℕ → ℕ
  | 0 => 0
  | (n + 1) => A n + n + 4

/-- Fat Cantor set avoiding all dyadic rationals (the set of slice CANTOR): `[0,1]` minus the
open `1/(16·4^n)`-neighbourhoods of all points of `2^-n ℤ`, all `n`. -/
def C : Set ℝ := MO490216C.C

/-- Cantor dust `C × C`. -/
def K : Set (Point 2) := {p | ∀ i, p i ∈ C}

/-- Open square `(-M, M)²`. -/
def S (M : ℝ) : Set (Point 2) := {p | ∀ i, |p i| < M}

/-- The domain. -/
def R (M : ℝ) : Set (Point 2) := S M \ K

/-- Boundary data: continuous on the whole plane, `≥ 1` on `K ⊆ [0,1]²`, `≥ 0` everywhere,
and `= 0` as soon as one coordinate has absolute value `≥ 2`. -/
noncomputable def f : Point 2 → ℝ := fun p => max 0 (2 - |p 0|) * max 0 (2 - |p 1|)

/-! ### Hypothesis Props for the slices -/

/-- Slice CANTOR. -/
def HCantor : Prop :=
  IsCompact C ∧ C ⊆ Set.Icc 0 1 ∧
  (∀ t ∈ C, ∀ (n : ℕ) (k : ℤ), t ≠ k / (2 : ℝ) ^ n) ∧
  0 < volume C ∧
  ∀ c ∈ C, ∀ m : ℕ, ENNReal.ofReal ((1 / 8) * (1 / 2 : ℝ) ^ m) ≤
    volume (C ∩ Set.Icc (c - (1 / 2) ^ m) (c + (1 / 2) ^ m))

/-- Slice BM: existence of a planar Brownian motion in the statement's sense. -/
def HBM : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ B : Ω → ℝ → Point 2, brownianLaw P B

/-- Slice WALK: existence of the iid uniform step measure. -/
def HWalk : Prop :=
  ∃ μ : Measure (Steps 2), IsProbabilityMeasure μ ∧ walkLaw μ

/-- Slice REG: every frontier point of `R M` is regular, for every Brownian motion. -/
def HReg : Prop :=
  ∀ M : ℝ, 3 ≤ M → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ B : Ω → ℝ → Point 2, brownianLaw P B → regularBoundary (R M) P B

/-- Slice HIT: for a suitable size `M` of the square (allowed to depend on the Brownian
motion: soft argument, no maximal inequality needed) the Brownian payoff has positive
expectation.  Integrability is provided by `main` itself. -/
def HHit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ B : Ω → ℝ → Point 2, brownianLaw P B →
      ∃ M : ℝ, 3 ≤ M ∧
        (Integrable (fun ω => payoff (R M) f (fun t => (0 : Point 2) + B ω t)) P →
          0 < ∫ ω, payoff (R M) f (fun t => (0 : Point 2) + B ω t) ∂P)

/-- Slice DET: the walk with mesh `(1/2)^n` from `0` has payoff `0` for every `ω`. -/
def HDet : Prop :=
  ∀ M : ℝ, 3 ≤ M → ∀ (n : ℕ) (ω : Steps 2),
    payoff (R M) f (segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω) = 0

/-! ### Optional sub-interfaces (suggested decomposition of REG and HIT) -/

/-- One-time marginal of a Brownian motion: two independent `N(0,t)` coordinates. -/
def HLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ B : Ω → ℝ → Point 2, brownianLaw P B → ∀ t : ℝ, 0 < t →
      Measure.map (fun ω => B ω t) P =
        Measure.pi (fun _ : Fin 2 => ProbabilityTheory.gaussianReal 0 (Real.toNNReal t))

/-- Zero-one law at time `0` along a sequence of times (Kolmogorov 0-1 applied to the
independent increments `B (s k) - B (s (k+1))`, plus `B (s k) → B 0 = 0`). -/
def HZeroOne : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ B : Ω → ℝ → Point 2, brownianLaw P B →
      ∀ F : Set (Point 2), MeasurableSet F →
        ∀ s : ℕ → ℝ, StrictAnti s → (∀ k, 0 < s k) → Tendsto s atTop (𝓝 0) →
          ∀ p : ℝ, 0 < p → (∀ k, ENNReal.ofReal p ≤ P {ω | B ω (s k) ∈ F}) →
            ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo 0 δ, B ω t ∈ F

/-! ### Elementary facts proved here -/

theorem isClosed_C : IsClosed C := MO490216C.isClosed_C

theorem zero_notMem_C : (0 : ℝ) ∉ C := MO490216C.zero_not_mem_C

theorem isClosed_K : IsClosed K := by
  have : K = ⋂ i : Fin 2, (fun p : Point 2 => p i) ⁻¹' C := by
    ext p; simp [K]
  rw [this]
  exact isClosed_iInter fun i => isClosed_C.preimage (continuous_apply i)

theorem isOpen_S (M : ℝ) : IsOpen (S M) := by
  have : S M = ⋂ i : Fin 2, (fun p : Point 2 => |p i|) ⁻¹' Set.Iio M := by
    ext p; simp [S]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply i))

theorem isOpen_R (M : ℝ) : IsOpen (R M) := (isOpen_S M).sdiff isClosed_K

theorem isBounded_R (M : ℝ) : Bornology.IsBounded (R M) := by
  refine (Metric.isBounded_closedBall (x := (0 : Point 2)) (r := |M|)).subset ?_
  intro p hp
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg M)]
  intro i
  rw [Real.norm_eq_abs]
  exact (hp.1 i).le.trans (le_abs_self M)

theorem zero_mem_R {M : ℝ} (hM : 3 ≤ M) : (0 : Point 2) ∈ R M := by
  refine ⟨fun i => ?_, fun h => zero_notMem_C (h 0)⟩
  simp only [Pi.zero_apply, abs_zero]
  linarith

theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- Final assembly. -/
theorem disproof_of (_hC : HCantor) (hBM : HBM) (hW : HWalk) (hReg : HReg) (hHit : HHit)
    (hDet : HDet) : ¬ (type_of% @OMA.S_mo_490216_c2.main) := by
  intro hmain
  obtain ⟨Ω, _, P, hP, B, hB⟩ := hBM
  obtain ⟨μ, hμ, hwalk⟩ := hW
  obtain ⟨M, hM, hpos⟩ := hHit Ω P hP B hB
  have h := hmain 2 (by norm_num) (R M) (isOpen_R M) (isBounded_R M) Ω P hP B hB
    (hReg M hM Ω P hP B hB) f continuous_f.continuousOn μ hμ hwalk 0 (zero_mem_R hM)
  dsimp only at h
  obtain ⟨-, hH, hT⟩ := h
  have hpos' := hpos hH
  have hseq : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    exact Eventually.of_forall fun n => by
      show (0 : ℝ) < (1 / 2 : ℝ) ^ n
      positivity
  have h1 := hT.comp hseq
  have h0 : ((fun ε => ∫ ω, payoff (R M) f (segmentPath (0 : Point 2) ε ω) ∂μ) ∘
      fun n : ℕ => (1 / 2 : ℝ) ^ n) = fun _ => (0 : ℝ) := by
    funext n
    simp only [Function.comp_apply, hDet M hM n, integral_zero]
  rw [h0] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith

/-! ### Slice DET: the deterministic part and the walk measure -/

theorem A_ge (n : ℕ) : n ≤ A n := by
  induction n with
  | zero => simp [A]
  | succ n ih => simp only [A]; omega

/-- `C` contains no dyadic rational. -/
theorem not_dyadic {t : ℝ} (ht : t ∈ C) (n : ℕ) (k : ℤ) : t ≠ k / (2 : ℝ) ^ n :=
  fun h => MO490216C.dyadic_not_mem_C n k (h ▸ ht)

/-- The `k`-th step of the walk. -/
noncomputable def stp (ε : ℝ) (ω : Steps 2) (k : ℕ) : Point 2 :=
  (if (ω k).2 then ε else -ε) • axis (ω k).1

theorem segmentPath_eq (ε : ℝ) (ω : Steps 2) (t : ℝ) :
    segmentPath (0 : Point 2) ε ω t =
      0 + (∑ k ∈ Finset.range ⌊t⌋₊, stp ε ω k) + (t - (⌊t⌋₊ : ℝ)) • stp ε ω ⌊t⌋₊ := rfl

theorem stp_apply (ε : ℝ) (ω : Steps 2) (k : ℕ) (i : Fin 2) :
    stp ε ω k i = (if (ω k).2 then ε else -ε) * (if i = (ω k).1 then 1 else 0) := by
  simp [stp, axis]

theorem abs_stp_le (ε : ℝ) (ω : Steps 2) (k : ℕ) (i : Fin 2) : |stp ε ω k i| ≤ |ε| := by
  rw [stp_apply]
  split_ifs <;> simp

theorem sum_stp_int (ε : ℝ) (ω : Steps 2) (i : Fin 2) (n : ℕ) :
    ∃ m : ℤ, (∑ k ∈ Finset.range n, stp ε ω k) i = m * ε := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    rw [Finset.sum_range_succ, Pi.add_apply, hm, stp_apply]
    split_ifs
    · exact ⟨m + 1, by push_cast; ring⟩
    · exact ⟨m, by ring⟩
    · exact ⟨m - 1, by push_cast; ring⟩
    · exact ⟨m, by ring⟩

/-- Every point of the interpolated lattice path from `0` has a coordinate in `ε ℤ`. -/
theorem path_coord (ε : ℝ) (ω : Steps 2) (t : ℝ) :
    ∃ (i : Fin 2) (m : ℤ), segmentPath (0 : Point 2) ε ω t i = m * ε := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ (ω ⌊t⌋₊).1 := by
    by_cases h : (ω ⌊t⌋₊).1 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, fun h' => h h'.symm⟩
  obtain ⟨m, hm⟩ := sum_stp_int ε ω i ⌊t⌋₊
  refine ⟨i, m, ?_⟩
  rw [segmentPath_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
  rw [hm, stp_apply, if_neg hi]
  ring

theorem path_notMem_K (n : ℕ) (ω : Steps 2) (t : ℝ) :
    segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t ∉ K := by
  intro hK
  obtain ⟨i, m, hm⟩ := path_coord ((1 / 2 : ℝ) ^ n) ω t
  refine not_dyadic (hK i) n m ?_
  rw [hm, one_div, inv_pow, div_eq_mul_inv]

theorem f_eq_zero {p : Point 2} (h : ∃ i : Fin 2, 2 ≤ |p i|) : f p = 0 := by
  unfold f
  rcases Fin.exists_fin_two.1 h with h | h
  · rw [max_eq_left (by linarith : 2 - |p 0| ≤ 0), zero_mul]
  · rw [max_eq_left (by linarith : 2 - |p 1| ≤ 0), mul_zero]

theorem hDet : HDet := by
  intro M hM n ω
  unfold payoff
  dsimp only
  split_ifs with hne
  swap
  · rfl
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t ∉ R M} :=
    ⟨0, fun t ht => ht.1⟩
  generalize hA' : {t : ℝ | 0 ≤ t ∧ segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t ∉ R M} = A'
    at hne hbdd ⊢
  have h0 : 0 ≤ sInf A' := le_csInf hne fun t ht => by
    rw [← hA'] at ht
    exact ht.1
  have hlt : sInf A' < (⌊sInf A'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hle : sInf A' ≤ t := csInf_le hbdd htA
  have hfl : ⌊t⌋₊ = ⌊sInf A'⌋₊ := by
    rw [Nat.floor_eq_iff (h0.trans hle)]
    exact ⟨(Nat.floor_le h0).trans hle, htlt⟩
  rw [← hA'] at htA
  have hK : segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t ∉ K := path_notMem_K n ω t
  have hS : segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t ∉ S M := fun hS => htA.2 ⟨hS, hK⟩
  simp only [S, Set.mem_ofPred_eq, not_forall, not_lt] at hS
  obtain ⟨i, hi⟩ := hS
  have hdiff : segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t i -
      segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω (sInf A') i =
      (t - sInf A') * stp ((1 / 2 : ℝ) ^ n) ω ⌊sInf A'⌋₊ i := by
    rw [segmentPath_eq, segmentPath_eq, hfl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstp : |stp ((1 / 2 : ℝ) ^ n) ω ⌊sInf A'⌋₊ i| ≤ 1 := by
    refine (abs_stp_le _ _ _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsmall : |segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t i -
      segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω (sInf A') i| ≤ 1 := by
    rw [hdiff, abs_mul]
    have h1 : |t - sInf A'| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith [Nat.floor_le h0]
    calc |t - sInf A'| * |stp ((1 / 2 : ℝ) ^ n) ω ⌊sInf A'⌋₊ i| ≤ 1 * 1 :=
          mul_le_mul h1 hstp (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbig : 2 ≤ |segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω (sInf A') i| := by
    have := abs_sub_abs_le_abs_sub (segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω t i)
      (segmentPath (0 : Point 2) ((1 / 2 : ℝ) ^ n) ω (sInf A') i)
    linarith
  exact f_eq_zero ⟨i, hbig⟩

/-- Uniform measure on the four steps. -/
noncomputable def ν : Measure (Fin 2 × Bool) := (PMF.uniformOfFintype (Fin 2 × Bool)).toMeasure

instance : IsProbabilityMeasure ν := by
  unfold ν
  infer_instance

theorem ν_singleton (a : Fin 2 × Bool) : ν {a} = (4 : ENNReal)⁻¹ := by
  rw [ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformOfFintype_apply]
  norm_num [Fintype.card_prod]

theorem hWalk : HWalk := by
  refine ⟨Measure.infinitePi (fun _ : ℕ => ν), inferInstance, ?_⟩
  intro n w
  have hset : {ω : Steps 2 | ∀ i : Fin n, ω i.val = w i} =
      Set.pi (Finset.range n : Set ℕ)
        (fun k => if h : k < n then {w ⟨k, h⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h k hk
      rw [dif_pos hk]
      exact h ⟨k, hk⟩
    · intro h i
      have := h i.val i.isLt
      rw [dif_pos i.isLt] at this
      exact this
  rw [hset, Measure.infinitePi_pi]
  · refine (Finset.prod_congr rfl (g := fun _ => (4 : ENNReal)⁻¹) fun k hk => ?_).trans ?_
    · show ν (if h : k < n then {w ⟨k, h⟩} else Set.univ) = _
      rw [dif_pos (Finset.mem_range.1 hk), ν_singleton]
    · rw [Finset.prod_const, Finset.card_range, ← ENNReal.inv_pow]
      norm_num
  · intro k hk
    split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ

/-! ### Deterministic helpers for the slices CANTOR, REG and HIT -/

theorem isCompact_C : IsCompact C :=
  isCompact_Icc.of_isClosed_subset isClosed_C (fun _ ht => ht.1)

/-- Slice CANTOR, from the standalone lemmas of namespace `MO490216C`. -/
theorem hCantor : HCantor :=
  ⟨isCompact_C, fun _ ht => ht.1, fun _ ht n k => not_dyadic ht n k, MO490216C.volume_C_pos,
    MO490216C.density_C_ennreal⟩

theorem f_nonneg (p : Point 2) : 0 ≤ f p :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

theorem one_le_f_of_mem_K {p : Point 2} (hp : p ∈ K) : 1 ≤ f p := by
  unfold f
  have h0 := (hp 0).1
  have h1 := (hp 1).1
  have a0 : |p 0| ≤ 1 := abs_le.2 ⟨by linarith [h0.1], h0.2⟩
  have a1 : |p 1| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], h1.2⟩
  have b0 : 1 ≤ max 0 (2 - |p 0|) := le_max_of_le_right (by linarith)
  have b1 : 1 ≤ max 0 (2 - |p 1|) := le_max_of_le_right (by linarith)
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ max 0 (2 - |p 0|) * max 0 (2 - |p 1|) :=
      mul_le_mul b0 b1 zero_le_one (le_trans zero_le_one b0)

theorem K_subset_S {M : ℝ} (hM : 3 ≤ M) : K ⊆ S M := by
  intro p hp i
  have h := (hp i).1
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- A frontier point of `R M` lies in `K` or on the boundary of the square. -/
theorem frontier_R_subset {M : ℝ} {z : Point 2} (hz : z ∈ frontier (R M)) :
    z ∈ K ∨ ∃ i, |z i| = M := by
  have h1 : z ∉ R M := by
    rw [(isOpen_R M).frontier_eq] at hz
    exact hz.2
  have h2 : z ∈ closure (R M) := frontier_subset_closure hz
  have h3 : ∀ i, |z i| ≤ M := by
    have hcl : IsClosed (⋂ i : Fin 2, {p : Point 2 | |p i| ≤ M}) :=
      isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
    have hsub : R M ⊆ ⋂ i : Fin 2, {p : Point 2 | |p i| ≤ M} := fun p hp =>
      Set.mem_iInter.2 fun i => (hp.1 i).le
    exact fun i => Set.mem_iInter.1 (closure_minimal hsub hcl h2) i
  by_cases hK : z ∈ K
  · exact Or.inl hK
  · right
    by_contra hne
    exact h1 ⟨fun i => lt_of_le_of_ne (h3 i) (fun h => hne ⟨i, h⟩), hK⟩

theorem payoff_nonneg (M : ℝ) (γ : ℝ → Point 2) : 0 ≤ payoff (R M) f γ := by
  unfold payoff
  dsimp only
  split_ifs
  · exact f_nonneg _
  · exact le_rfl

/-- A path that is continuous on `[0,∞)`, stays in the open square up to time `1` and sits in
`K` at time `1` has payoff `≥ 1` (its first exit point from `R M` lies in `K`). -/
theorem one_le_payoff {M : ℝ} {γ : ℝ → Point 2} (hc : ContinuousOn γ (Set.Ici 0))
    (h1 : γ 1 ∈ K) (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S M) : 1 ≤ payoff (R M) f γ := by
  unfold payoff
  dsimp only
  have hA : {t : ℝ | 0 ≤ t ∧ γ t ∉ R M} = Set.Ici 0 ∩ γ ⁻¹' (R M)ᶜ := by
    ext t
    simp
  have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ γ t ∉ R M} := by
    rw [hA]
    exact hc.preimage_isClosed_of_isClosed isClosed_Ici (isOpen_R M).isClosed_compl
  have h1A : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ γ t ∉ R M} := ⟨zero_le_one, fun h => h.2 h1⟩
  have hne : {t : ℝ | 0 ≤ t ∧ γ t ∉ R M}.Nonempty := ⟨1, h1A⟩
  rw [if_pos hne]
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ γ t ∉ R M} := ⟨0, fun t ht => ht.1⟩
  have hmem := hcl.csInf_mem hne hbdd
  have hle : sInf {t : ℝ | 0 ≤ t ∧ γ t ∉ R M} ≤ 1 := csInf_le hbdd h1A
  have hK : γ (sInf {t : ℝ | 0 ≤ t ∧ γ t ∉ R M}) ∈ K := by
    by_contra hK
    exact hmem.2 ⟨hS _ ⟨hmem.1, hle⟩, hK⟩
  exact one_le_f_of_mem_K hK

open ProbabilityTheory in
theorem hLaw : HLaw := by
  intro Ω _ P hP B hB t ht
  have hmeas : Measurable (fun ω => B ω t) := hB.2.1 t ht.le
  have : IsProbabilityMeasure (Measure.map (fun ω => B ω t) P) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine charFun_eq_pi_iff.mp fun a => ?_
  have h3 := hB.2.2 1 (fun _ => t) (fun _ => ht.le) (fun _ k => a k)
  simp only [Finset.univ_unique, Finset.sum_singleton, min_self, Fin.sum_univ_two] at h3
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hmeas.aemeasurable (by fun_prop)]
  have hint : ∀ ω, Complex.exp (((inner ℝ (WithLp.toLp 2 (B ω t)) a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((a 0 * B ω t 0 + a 1 * B ω t 1 : ℝ) : ℂ)) := by
    intro ω
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  simp only [hint, h3]
  simp only [Fin.prod_univ_two, charFun_gaussianReal, Real.coe_toNNReal t ht.le]
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

open ProbabilityTheory in
/-- `HHit` from the Cantor slice (only `0 < volume C` is used). -/
theorem hHit_of (hC : HCantor) : HHit := by
  intro Ω _ P hP B hB
  obtain ⟨-, -, -, hCpos, -⟩ := hC
  have hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => B ω t) := hB.2.1
  have hKpos : 0 < P {ω | B ω 1 ∈ K} := by
    have h1 : P ((fun ω => B ω 1) ⁻¹' K) = Measure.map (fun ω => B ω 1) P K :=
      (Measure.map_apply (hmeas 1 zero_le_one) isClosed_K.measurableSet).symm
    have h2 : K = Set.pi Set.univ (fun _ : Fin 2 => C) := by
      ext p
      simp [K]
    show 0 < P ((fun ω => B ω 1) ⁻¹' K)
    rw [h1, hLaw Ω P hP B hB 1 one_pos, h2, Measure.pi_pi]
    have h3 : gaussianReal 0 (Real.toNNReal 1) C ≠ 0 := by
      intro h0
      have h4 := gaussianReal_absolutelyContinuous' 0 (v := Real.toNNReal 1) (by simp) h0
      exact hCpos.ne' h4
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => h3)
  have hbound : ∀ ω, ∃ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |B ω t i| ≤ m := by
    intro ω
    have hc : ContinuousOn (B ω) (Set.Icc 0 1) := (hB.1 ω).2.mono (fun t ht => ht.1)
    obtain ⟨c, hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨⌈c⌉₊, fun t ht i => ?_⟩
    calc |B ω t i| = ‖B ω t i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B ω t‖ := norm_le_pi_norm _ i
      _ ≤ c := hc' t ht
      _ ≤ ⌈c⌉₊ := Nat.le_ceil c
  have hcover : {ω | B ω 1 ∈ K} ⊆
      ⋃ m : ℕ, {ω | B ω 1 ∈ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |B ω t i| ≤ m} := by
    intro ω hω
    obtain ⟨m, hm⟩ := hbound ω
    exact Set.mem_iUnion.2 ⟨m, hω, hm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      P {ω | B ω 1 ∈ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |B ω t i| ≤ m} ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ m : ℕ,
        P {ω | B ω 1 ∈ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |B ω t i| ≤ m} = 0 := fun m =>
      by_contra fun h => hcon ⟨m, h⟩
    exact hKpos.ne' (measure_mono_null hcover (measure_iUnion_null hcon'))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨m + 3, by linarith, fun hint => ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun ω => payoff_nonneg _ _) hint]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hm) (measure_mono ?_)
  intro ω hω
  have h1 : 1 ≤ payoff (R (m + 3)) f (fun t => (0 : Point 2) + B ω t) := by
    refine one_le_payoff ?_ ?_ ?_
    · simpa using (hB.1 ω).2
    · simpa using hω.1
    · intro t ht i
      have h5 := hω.2 t ht i
      simp only [zero_add]
      linarith
  rw [Function.mem_support]
  linarith

/-! ### Small facts about the level exponents (for CANTOR and REG) -/

theorem A_succ (n : ℕ) : A (n + 1) = A n + n + 4 := rfl

theorem A_strictMono : StrictMono A :=
  strictMono_nat_of_lt_succ fun n => by
    rw [A_succ]
    omega

/-- The times `s k = (1 / 2 ^ A k) ^ 2` used for the regularity of the points of `K`. -/
theorem times_strictAnti : StrictAnti (fun k : ℕ => (1 / (2 : ℝ) ^ A k) ^ 2) := by
  intro a b hab
  have h1 : (2 : ℝ) ^ A a < 2 ^ A b := pow_lt_pow_right₀ (by norm_num) (A_strictMono hab)
  have h2 : 1 / (2 : ℝ) ^ A b < 1 / 2 ^ A a := one_div_lt_one_div_of_lt (by positivity) h1
  exact pow_lt_pow_left₀ h2 (by positivity) (by norm_num)

theorem times_pos (k : ℕ) : 0 < (1 / (2 : ℝ) ^ A k) ^ 2 := by positivity

theorem times_tendsto : Tendsto (fun k : ℕ => (1 / (2 : ℝ) ^ A k) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun k => (times_pos k).le) (fun k => ?_) h1
  have h2 : (1 / (2 : ℝ) ^ A k) ^ 2 = (1 / 2 : ℝ) ^ (2 * A k) := by
    rw [one_div_pow, ← pow_mul, mul_comm, one_div, one_div, inv_pow]
  rw [h2]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := A_ge k; omega)

open ProbabilityTheory in
/-- (G1) A centred real Gaussian gives mass `≥ 1/2` to each closed half-line at `0`. -/
theorem gauss_half (v : NNReal) : (1 / 2 : ENNReal) ≤ gaussianReal 0 v (Set.Ici 0) ∧
    (1 / 2 : ENNReal) ≤ gaussianReal 0 v (Set.Iic 0) := by
  have hsym : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have hun : (1 : ENNReal) ≤ gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Iic 0) := by
    have hsub : (Set.univ : Set ℝ) ⊆ Set.Ici 0 ∪ Set.Iic 0 := fun x _ => le_total 0 x
    calc (1 : ENNReal) = gaussianReal 0 v Set.univ := measure_univ.symm
      _ ≤ gaussianReal 0 v (Set.Ici 0 ∪ Set.Iic 0) := measure_mono hsub
      _ ≤ gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Iic 0) := measure_union_le _ _
  rw [hsym] at hun
  have key : (1 / 2 : ENNReal) ≤ gaussianReal 0 v (Set.Ici 0) := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 : gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Ici 0) < 1 := by
      calc gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Ici 0)
          < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hlt hlt
        _ = 1 := ENNReal.add_halves 1
    exact absurd hun (not_le.2 h2)
  exact ⟨key, hsym ▸ key⟩

/-- Slice HIT (outright, since slice CANTOR is available here). -/
theorem hHit : HHit := hHit_of hCantor

/-- The times `((1/2)^k)^2` matching the scales `(1/2)^k` of the density clause. -/
theorem timesB_strictAnti : StrictAnti (fun k : ℕ => ((1 / 2 : ℝ) ^ k) ^ 2) := by
  intro a b hab
  have h1 : (1 / 2 : ℝ) ^ b < (1 / 2) ^ a :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
  exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)

theorem timesB_pos (k : ℕ) : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity

theorem timesB_tendsto : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.pow 2

end MO490216

namespace MO490216

open MeasureTheory Filter Topology
open OMA.S_mo_490216_c2

/-! ### Slice REG: every frontier point of `R M` is regular -/

open ProbabilityTheory in
/-- A centred Gaussian of standard deviation `r`, shifted to `c`, charges a measurable set `D`
of density at least `q` in `[c - r, c + r]` with mass at least `q e^(-1/2) / √(2π)`. -/
theorem reg_gauss_ball {c r : ℝ} (hr : 0 < r) {q : ℝ} (D : Set ℝ) (hD : MeasurableSet D)
    (hdens : ENNReal.ofReal (q * r) ≤ volume (D ∩ Set.Icc (c - r) (c + r))) :
    ENNReal.ofReal (q * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi))) ≤
      gaussianReal 0 (Real.toNNReal (r ^ 2)) {y | c + y ∈ D} := by
  have hvr : ((Real.toNNReal (r ^ 2) : NNReal) : ℝ) = r ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg r)
  have hv0 : Real.toNNReal (r ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hr' : r ≠ 0 := hr.ne'
  have hTmeas : MeasurableSet ((fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r))) :=
    (measurable_const_add c) (hD.inter measurableSet_Icc)
  have hTvol : volume ((fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r))) =
      volume (D ∩ Set.Icc (c - r) (c + r)) := measure_preimage_add volume c _
  have hsq : Real.sqrt (2 * Real.pi * r ^ 2) = Real.sqrt (2 * Real.pi) * r := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have hs0 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hpdf : ∀ y ∈ (fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r)),
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * r)⁻¹ * Real.exp (-1 / 2)) ≤
        gaussianPDF 0 (Real.toNNReal (r ^ 2)) y := by
    intro y hy
    have hy2 : c - r ≤ c + y ∧ c + y ≤ c + r := hy.2
    show ENNReal.ofReal _ ≤ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (r ^ 2)) y)
    apply ENNReal.ofReal_le_ofReal
    show _ ≤ (Real.sqrt (2 * Real.pi * ((Real.toNNReal (r ^ 2) : NNReal) : ℝ)))⁻¹ *
      Real.exp (-(y - 0) ^ 2 / (2 * ((Real.toNNReal (r ^ 2) : NNReal) : ℝ)))
    rw [hvr, hsq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - y by linarith [hy2.2])
      (show (0 : ℝ) ≤ r + y by linarith [hy2.1])]
  calc ENNReal.ofReal (q * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi)))
      = ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * r)⁻¹ * Real.exp (-1 / 2)) *
          ENNReal.ofReal (q * r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * r)⁻¹ * Real.exp (-1 / 2)) *
          volume ((fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r))) := by
        rw [hTvol]
        gcongr
    _ = ∫⁻ _ in (fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r)),
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * r)⁻¹ * Real.exp (-1 / 2)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in (fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r)),
          gaussianPDF 0 (Real.toNNReal (r ^ 2)) y := setLIntegral_mono' hTmeas hpdf
    _ = gaussianReal 0 (Real.toNNReal (r ^ 2))
          ((fun y => c + y) ⁻¹' (D ∩ Set.Icc (c - r) (c + r))) :=
        (gaussianReal_apply 0 hv0 _).symm
    _ ≤ gaussianReal 0 (Real.toNNReal (r ^ 2)) {y | c + y ∈ D} :=
        measure_mono (fun y hy => hy.1)

open ProbabilityTheory in
/-- (G2) The Gaussian `N(0, ((1/2)^k)^2)` shifted to a point `c ∈ C` charges `C` with mass at
least `e^(-1/2) / (8 √(2π))`, uniformly in `k`. -/
theorem reg_gauss_C {c : ℝ} (hc : c ∈ C) (k : ℕ) :
    ENNReal.ofReal (Real.exp (-1 / 2) / (8 * Real.sqrt (2 * Real.pi))) ≤
      gaussianReal 0 (Real.toNNReal (((1 / 2 : ℝ) ^ k) ^ 2)) {y | c + y ∈ C} := by
  have h := reg_gauss_ball (c := c) (r := (1 / 2 : ℝ) ^ k) (by positivity) (q := 1 / 8) C
    isClosed_C.measurableSet (hCantor.2.2.2.2 c hc k)
  have he : Real.exp (-1 / 2) / (8 * Real.sqrt (2 * Real.pi)) =
      1 / 8 * (Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi)) := by ring
  rw [he]
  exact h

/-- Coordinate marginal of a product of two copies of a probability measure. -/
theorem reg_pi_coord (g : Measure ℝ) [IsProbabilityMeasure g] (i : Fin 2) (H : Set ℝ)
    (hH : MeasurableSet H) :
    Measure.pi (fun _ : Fin 2 => g) ((fun v : Point 2 => v i) ⁻¹' H) = g H :=
  (measurePreserving_eval (fun _ : Fin 2 => g) i).measure_preimage hH.nullMeasurableSet

open ProbabilityTheory in
/-- Slice REG, from the zero-one law. -/
theorem hReg_of (hZO : HZeroOne) : HReg := by
  intro M hM Ω _ P hP B hB z hz
  have hlaw : ∀ (t : ℝ), 0 < t → ∀ F : Set (Point 2), MeasurableSet F →
      P {ω | B ω t ∈ F} =
        Measure.pi (fun _ : Fin 2 => gaussianReal 0 (Real.toNNReal t)) F := by
    intro t ht F hF
    rw [← hLaw Ω P hP B hB t ht, Measure.map_apply (hB.2.1 t ht.le) hF]
    rfl
  rcases frontier_R_subset hz with hK | ⟨i, hi⟩
  · -- `z ∈ K`: `z + B ω t` lies in `K` (hence outside `R M`) at arbitrarily small times
    have hF : MeasurableSet {v : Point 2 | z + v ∈ K} :=
      (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet
    have hq : 0 < Real.exp (-1 / 2) / (8 * Real.sqrt (2 * Real.pi)) := by positivity
    have hbound : ∀ k : ℕ,
        ENNReal.ofReal (Real.exp (-1 / 2) / (8 * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-1 / 2) / (8 * Real.sqrt (2 * Real.pi)))) ≤
          P {ω | B ω (((1 / 2 : ℝ) ^ k) ^ 2) ∈ {v : Point 2 | z + v ∈ K}} := by
      intro k
      rw [hlaw _ (timesB_pos k) _ hF]
      have hpi : {v : Point 2 | z + v ∈ K} =
          Set.pi Set.univ (fun i : Fin 2 => {y : ℝ | z i + y ∈ C}) := by
        ext v
        constructor
        · intro h i _
          exact h i
        · intro h i
          exact h i (Set.mem_univ i)
      rw [hpi, Measure.pi_pi, Fin.prod_univ_two, ENNReal.ofReal_mul hq.le]
      exact mul_le_mul' (reg_gauss_C (hK 0) k) (reg_gauss_C (hK 1) k)
    have h := hZO Ω P hP B hB _ hF (fun k : ℕ => ((1 / 2 : ℝ) ^ k) ^ 2) timesB_strictAnti
      timesB_pos timesB_tendsto _ (mul_pos hq hq) hbound
    filter_upwards [h] with ω hω δ hδ
    obtain ⟨t, ht, htF⟩ := hω δ hδ
    exact ⟨t, ht, fun hR => hR.2 htF⟩
  · -- `|z i| = M`: `z + B ω t` lies outside the open square `S M` at arbitrarily small times
    have hF : MeasurableSet {v : Point 2 | M ≤ |z i + v i|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.add (continuous_apply i)))).measurableSet
    have hbound : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤
        P {ω | B ω (((1 / 2 : ℝ) ^ k) ^ 2) ∈ {v : Point 2 | M ≤ |z i + v i|}} := by
      intro k
      rw [hlaw _ (timesB_pos k) _ hF]
      have h12 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      rw [h12]
      have key : ∀ H : Set ℝ, MeasurableSet H →
          (1 / 2 : ENNReal) ≤ gaussianReal 0 (Real.toNNReal (((1 / 2 : ℝ) ^ k) ^ 2)) H →
          (∀ v : Point 2, v i ∈ H → M ≤ |z i + v i|) →
          (1 / 2 : ENNReal) ≤
            Measure.pi (fun _ : Fin 2 => gaussianReal 0 (Real.toNNReal (((1 / 2 : ℝ) ^ k) ^ 2)))
              {v : Point 2 | M ≤ |z i + v i|} := by
        intro H hH h1 h2
        have e2 : Measure.pi
            (fun _ : Fin 2 => gaussianReal 0 (Real.toNNReal (((1 / 2 : ℝ) ^ k) ^ 2)))
              ((fun v : Point 2 => v i) ⁻¹' H) ≤
            Measure.pi (fun _ : Fin 2 => gaussianReal 0 (Real.toNNReal (((1 / 2 : ℝ) ^ k) ^ 2)))
              {v : Point 2 | M ≤ |z i + v i|} :=
          measure_mono (fun v hv => h2 v hv)
        rw [reg_pi_coord _ i H hH] at e2
        exact le_trans h1 e2
      rcases (abs_eq (by linarith : (0 : ℝ) ≤ M)).1 hi with h | h
      · refine key (Set.Ici 0) measurableSet_Ici (gauss_half _).1 (fun v hv => ?_)
        have hv' : (0 : ℝ) ≤ v i := hv
        rw [h]
        exact le_trans (by linarith) (le_abs_self _)
      · refine key (Set.Iic 0) measurableSet_Iic (gauss_half _).2 (fun v hv => ?_)
        have hv' : v i ≤ 0 := hv
        rw [h]
        exact le_trans (by linarith) (neg_le_abs _)
    have h := hZO Ω P hP B hB _ hF (fun k : ℕ => ((1 / 2 : ℝ) ^ k) ^ 2) timesB_strictAnti
      timesB_pos timesB_tendsto (1 / 2) (by norm_num) hbound
    filter_upwards [h] with ω hω δ hδ
    obtain ⟨t, ht, htF⟩ := hω δ hδ
    refine ⟨t, ht, fun hR => ?_⟩
    have h1 : |(z + B ω t) i| < M := hR.1 i
    have h2 : M ≤ |z i + B ω t i| := htF
    rw [Pi.add_apply] at h1
    linarith

end MO490216

namespace MO490216

open MeasureTheory Filter Topology
open OMA.S_mo_490216_c2

/-- `B (s k)` is measurable w.r.t. any σ-algebra making the increments `B (s j) - B (s (j+1))`,
`j ≥ n`, measurable (`k ≥ n`): `B (s k) = lim_N (B (s k) - B (s (k+N)))` by continuity at `0`. -/
theorem tail_meas {Ω : Type} [MeasurableSpace Ω] (B : Ω → ℝ → Point 2)
    (hcont : ∀ ω, B ω 0 = 0 ∧ ContinuousOn (B ω) (Set.Ici 0))
    (s : ℕ → ℝ) (hpos : ∀ k, 0 < s k) (hlim : Tendsto s atTop (𝓝 0)) (n : ℕ)
    (hX : ∀ j, n ≤ j → Measurable (fun ω => B ω (s j) - B ω (s (j + 1))))
    (k : ℕ) (hk : n ≤ k) : Measurable (fun ω => B ω (s k)) := by
  have hg : ∀ N : ℕ, Measurable (fun ω => B ω (s k) - B ω (s (k + N))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h := ih.add (hX (k + N) (by omega))
      have e : (fun ω => B ω (s k) - B ω (s (k + (N + 1)))) =
          fun ω => (B ω (s k) - B ω (s (k + N))) + (B ω (s (k + N)) - B ω (s (k + N + 1))) := by
        funext ω
        rw [← add_assoc]
        abel
      rw [e]
      exact h
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun ω => ?_)
  have h0 : Tendsto (fun N : ℕ => s (k + N)) atTop (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun N => (hpos _).le⟩
    have := hlim.comp (tendsto_add_atTop_nat k)
    refine this.congr fun N => ?_
    simp [add_comm]
  have h1 : Tendsto (fun N : ℕ => B ω (s (k + N))) atTop (𝓝 (B ω 0)) :=
    ((hcont ω).2 0 Set.self_mem_Ici).tendsto.comp h0
  have h2 : Tendsto (fun N : ℕ => B ω (s k) - B ω (s (k + N))) atTop
      (𝓝 (B ω (s k) - B ω 0)) := tendsto_const_nhds.sub h1
  simpa [(hcont ω).1] using h2

open ProbabilityTheory in
/-- Kolmogorov's 0-1 law part: `HZeroOne` for one process, given independence of the increments
along the sequence. -/
theorem zeroOne_of_indep {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → Point 2) (hB : brownianLaw P B)
    (F : Set (Point 2)) (hF : MeasurableSet F)
    (s : ℕ → ℝ) (hpos : ∀ k, 0 < s k) (hlim : Tendsto s atTop (𝓝 0))
    (p : ℝ) (hp : 0 < p) (hE : ∀ k, ENNReal.ofReal p ≤ P {ω | B ω (s k) ∈ F})
    (hind : iIndepFun (fun (k : ℕ) (ω : Ω) => B ω (s k) - B ω (s (k + 1))) P) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo 0 δ, B ω t ∈ F := by
  have hBm : ∀ k, Measurable (fun ω => B ω (s k)) := fun k => hB.2.1 _ (hpos k).le
  have hXm : ∀ k, Measurable (fun ω => B ω (s k) - B ω (s (k + 1))) :=
    fun k => (hBm k).sub (hBm (k + 1))
  let m : ℕ → MeasurableSpace Ω := fun k =>
    MeasurableSpace.comap (fun ω => B ω (s k) - B ω (s (k + 1))) inferInstance
  have h_le : ∀ k, m k ≤ ‹MeasurableSpace Ω› := fun k => (hXm k).comap_le
  have h_indep : iIndep m P := hind
  let E : ℕ → Set Ω := fun k => {ω | B ω (s k) ∈ F}
  have hEm : ∀ k, MeasurableSet (E k) := fun k => hBm k hF
  have key : ∀ n, MeasurableSet[⨆ i, ⨆ (_ : i ≥ n), m i] (limsup E atTop) := by
    intro n
    rw [← limsup_nat_add E n]
    refine @MeasurableSet.measurableSet_limsup Ω (⨆ i, ⨆ (_ : i ≥ n), m i) _ (fun j => ?_)
    have hmeas : Measurable[⨆ i, ⨆ (_ : i ≥ n), m i] (fun ω => B ω (s (j + n))) :=
      @tail_meas Ω (⨆ i, ⨆ (_ : i ≥ n), m i) B hB.1 s hpos hlim n
        (fun i hi => measurable_iff_comap_le.mpr
          (le_iSup₂ (f := fun i (_ : i ≥ n) => m i) i hi))
        (j + n) (Nat.le_add_left n j)
    exact hmeas hF
  have htail : MeasurableSet[limsup m atTop] (limsup E atTop) := by
    rw [show limsup m atTop = ⨅ n, ⨆ i ≥ n, m i from limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSpace.measurableSet_iInf.mpr key
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep htail
  have hTeq : limsup E atTop = ⋂ n, ⋃ i ≥ n, E i := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  have hT_ge : ENNReal.ofReal p ≤ P (limsup E atTop) := by
    rw [hTeq]
    have hanti : Antitone (fun n => ⋃ i ≥ n, E i) := by
      intro a b hab ω hω
      simp only [Set.mem_iUnion] at hω ⊢
      obtain ⟨i, hi, h⟩ := hω
      exact ⟨i, le_trans hab hi, h⟩
    have hlimit := tendsto_measure_iInter_atTop (μ := P) (s := fun n => ⋃ i ≥ n, E i)
      (fun n => (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        hEm i).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    refine ge_of_tendsto' hlimit (fun n => ?_)
    exact (hE n).trans (measure_mono
      (Set.subset_iUnion₂ (s := fun i (_ : i ≥ n) => E i) n le_rfl))
  have hT1 : P (limsup E atTop) = 1 := by
    rcases h01 with h0 | h1
    · exfalso
      rw [h0] at hT_ge
      exact absurd hT_ge (not_le.mpr (ENNReal.ofReal_pos.mpr hp))
    · exact h1
  have hTm : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := (mem_ae_iff_prob_eq_one hTm).mpr hT1
  filter_upwards [hae] with ω hω δ hδ
  have hfreq : ∃ᶠ k in atTop, ω ∈ E k := mem_limsup_iff_frequently_mem.mp hω
  have hev : ∀ᶠ k in atTop, s k < δ := (tendsto_order.1 hlim).2 δ hδ
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  exact ⟨s k, ⟨hpos k, hk2⟩, hk1⟩

theorem G_eq {s : ℕ → ℝ} (hs : StrictAnti s) (m n : ℕ) :
    min (s m) (s n) - min (s m) (s (n + 1)) - min (s (m + 1)) (s n)
      + min (s (m + 1)) (s (n + 1)) = if m = n then s m - s (m + 1) else 0 := by
  rcases lt_trichotomy m n with h | h | h
  · have h1 : s n ≤ s m := (hs h).le
    have h2 : s (n + 1) ≤ s m := (hs (by omega : m < n + 1)).le
    have h3 : s n ≤ s (m + 1) := hs.antitone (by omega)
    have h4 : s (n + 1) ≤ s (m + 1) := hs.antitone (by omega)
    rw [min_eq_right h1, min_eq_right h2, min_eq_right h3, min_eq_right h4,
      if_neg (by omega : ¬ m = n)]
    ring
  · subst h
    have h2 : s (m + 1) ≤ s m := (hs (by omega : m < m + 1)).le
    simp only [min_self, min_eq_right h2, min_eq_left h2, if_true]
    ring
  · have h1 : s m ≤ s n := (hs h).le
    have h2 : s m ≤ s (n + 1) := hs.antitone (by omega)
    have h3 : s (m + 1) ≤ s n := (hs (by omega : n < m + 1)).le
    have h4 : s (m + 1) ≤ s (n + 1) := hs.antitone (by omega)
    rw [min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4,
      if_neg (by omega : ¬ m = n)]
    ring

theorem charFun_incr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → Point 2) (hB : brownianLaw P B)
    (s : ℕ → ℝ) (hs : StrictAnti s) (hpos : ∀ k, 0 < s k)
    (N : ℕ) (σ : Fin N → ℕ) (hσ : Function.Injective σ) (c : Fin N → Point 2) :
    (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin N, ∑ k : Fin 2,
        c i k * (B ω (s (σ i)) k - B ω (s (σ i + 1)) k) : ℝ) : ℂ)) ∂P) =
      (Real.exp (-(∑ i : Fin N, (s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, c i k * c i k) / 2) : ℂ) := by
  obtain ⟨t, htt⟩ : ∃ t : Fin (N + N) → ℝ,
      t = Fin.append (fun i : Fin N => s (σ i)) (fun i : Fin N => s (σ i + 1)) := ⟨_, rfl⟩
  obtain ⟨a, hta⟩ : ∃ a : Fin (N + N) → Point 2,
      a = Fin.append (fun i : Fin N => c i) (fun i : Fin N => -c i) := ⟨_, rfl⟩
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    rw [htt]
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact (hpos _).le
    | right j => rw [Fin.append_right]; exact (hpos _).le
  have h := hB.2.2 (N + N) t ht0 a
  have hL : ∀ ω, (∑ i : Fin (N + N), ∑ k : Fin 2, a i k * B ω (t i) k) =
      ∑ i : Fin N, ∑ k : Fin 2, c i k * (B ω (s (σ i)) k - B ω (s (σ i + 1)) k) := by
    intro ω
    simp only [Fin.sum_univ_add, hta, htt, Fin.append_left, Fin.append_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_two, Pi.neg_apply]
    ring
  have hR : (∑ i : Fin (N + N), ∑ j : Fin (N + N), min (t i) (t j) * ∑ k : Fin 2, a i k * a j k) =
      ∑ i : Fin N, (s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, c i k * c i k := by
    simp only [Fin.sum_univ_add, hta, htt, Fin.append_left, Fin.append_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, c i k * c i k =
        ∑ j : Fin N, (if σ i = σ j then s (σ i) - s (σ i + 1) else 0) *
          ∑ k : Fin 2, c i k * c j k := by
      have : ∀ j : Fin N, (if σ i = σ j then s (σ i) - s (σ i + 1) else 0) *
          ∑ k : Fin 2, c i k * c j k =
          if i = j then (s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, c i k * c i k else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (fun h => hij (hσ h)), if_neg hij, zero_mul]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hi, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← G_eq hs (σ i) (σ j)]
    simp only [Fin.sum_univ_two, Pi.neg_apply]
    ring
  rw [← hR, ← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [hL ω])

open ProbabilityTheory in
/-- Independence of the increments of a Brownian motion along a strictly decreasing sequence. -/
theorem indep_incr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → Point 2) (hB : brownianLaw P B)
    (s : ℕ → ℝ) (hs : StrictAnti s) (hpos : ∀ k, 0 < s k) :
    iIndepFun (fun (k : ℕ) (ω : Ω) => B ω (s k) - B ω (s (k + 1))) P := by
  have hXm : ∀ k, Measurable (fun ω => B ω (s k) - B ω (s (k + 1))) :=
    fun k => (hB.2.1 _ (hpos k).le).sub (hB.2.1 _ (hpos (k + 1)).le)
  have hin2 : ∀ (x : Point 2) (u : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)) u = ∑ k : Fin 2, u k * x k := by
    intro x u
    simp [PiLp.inner_apply, mul_comm]
  have hfin : ∀ (N : ℕ) (σ : Fin N → ℕ), Function.Injective σ →
      iIndepFun (fun (i : Fin N) (ω : Ω) => B ω (s (σ i)) - B ω (s (σ i + 1))) P := by
    intro N σ hσ
    obtain ⟨Y, hYdef⟩ : ∃ Y : Fin N → Ω → EuclideanSpace ℝ (Fin 2),
        Y = fun i ω => WithLp.toLp 2 (B ω (s (σ i)) - B ω (s (σ i + 1))) := ⟨_, rfl⟩
    have hYm : ∀ i, Measurable (Y i) := by
      intro i
      have hYi : Y i = fun ω => WithLp.toLp 2 (B ω (s (σ i)) - B ω (s (σ i + 1))) := by
        rw [hYdef]
      rw [hYi]
      exact (WithLp.measurable_toLp 2 (Point 2)).comp (hXm (σ i))
    have hY : iIndepFun Y P := by
      rw [iIndepFun_iff_charFun_pi (fun i => (hYm i).aemeasurable)]
      intro t
      have hjm : Measurable (fun ω => WithLp.toLp 2 (fun i => Y i ω)) := by fun_prop
      have hmarg : ∀ i, charFun (P.map (Y i)) (t i) =
          (Real.exp (-((s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, t i k * t i k) / 2) : ℂ) := by
        intro i
        rw [charFun_apply, integral_map (hYm i).aemeasurable (by fun_prop)]
        have h1 := charFun_incr P B hB s hs hpos 1 (fun _ => σ i)
          (fun a b _ => Subsingleton.elim a b) (fun _ k => t i k)
        simp only [Finset.univ_unique, Finset.sum_singleton] at h1
        rw [← h1]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        have hreal : inner ℝ (Y i ω) (t i) =
            ∑ k : Fin 2, t i k * (B ω (s (σ i)) k - B ω (s (σ i + 1)) k) := by
          rw [hYdef]
          exact hin2 _ _
        simp only [hreal, mul_comm]
      rw [charFun_apply, integral_map hjm.aemeasurable (by fun_prop)]
      have h2 := charFun_incr P B hB s hs hpos N σ hσ (fun i k => t i k)
      simp only [hmarg]
      rw [← Complex.ofReal_prod, ← Real.exp_sum]
      have e3 : ∑ i : Fin N, -((s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, t i k * t i k) / 2 =
          -(∑ i : Fin N, (s (σ i) - s (σ i + 1)) * ∑ k : Fin 2, t i k * t i k) / 2 := by
        simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
      rw [e3, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hreal : inner ℝ (WithLp.toLp 2 fun i => Y i ω) t =
          ∑ i : Fin N, ∑ k : Fin 2, t i k * (B ω (s (σ i)) k - B ω (s (σ i + 1)) k) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hYdef]
        exact hin2 _ _
      simp only [hreal, mul_comm]
    have h3 := hY.comp (fun _ => (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Point 2))
      (fun _ => WithLp.measurable_ofLp 2 (Point 2))
    subst hYdef
    exact h3
  rw [iIndepFun_iff_finset]
  intro S
  have h := hfin S.card (fun j => ((S.equivFin.symm j : ↥S) : ℕ))
    (fun a b hab => S.equivFin.symm.injective (Subtype.ext hab))
  have h2 := h.precomp S.equivFin.injective
  have e : (S.restrict fun (k : ℕ) (ω : Ω) => B ω (s k) - B ω (s (k + 1))) =
      fun (i : ↥S) (ω : Ω) => B ω (s ((S.equivFin.symm (S.equivFin i) : ↥S) : ℕ)) -
        B ω (s (((S.equivFin.symm (S.equivFin i) : ↥S) : ℕ) + 1)) := by
    funext i ω
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [e]
  exact h2

/-- Slice ZO: the zero-one law at time `0` along a sequence of times. -/
theorem hZeroOne : HZeroOne := by
  intro Ω _ P hP B hB F hF s hs hpos hlim p hp hE
  exact zeroOne_of_indep P B hB F hF s hpos hlim p hp hE (indep_incr P B hB s hs hpos)

end MO490216


/-!
SLICE BM of the disproof of mo-490216-c2: existence of a planar Brownian motion in the
exact sense of `OMA.S_mo_490216_c2.brownianLaw`.

Route: Levy--Ciesielski Brownian bridge on `[0,1)` from iid standard Gaussians, deterministic
time change `t ↦ (1+t) * bridge (t/(1+t))`, exact kernel identity by telescoping.
-/

namespace MO490216BM

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## A. deterministic part: hat functions and the bridge kernel -/

/-- The tent function on `[0,1]` with peak `1` at `1/2`, zero outside. -/
noncomputable def hat (x : ℝ) : ℝ := max 0 (min (2 * x) (2 - 2 * x))

/-- The `1`-periodic tent. -/
noncomputable def tent (x : ℝ) : ℝ := min (2 * Int.fract x) (2 - 2 * Int.fract x)

/-- Closed form of the cell-wise Brownian bridge kernel. -/
noncomputable def g (x y : ℝ) : ℝ :=
  if ⌊x⌋ = ⌊y⌋ then min (Int.fract x) (Int.fract y) - Int.fract x * Int.fract y else 0

lemma hat_nonneg (x : ℝ) : 0 ≤ hat x := le_max_left _ _

lemma hat_le_one (x : ℝ) : hat x ≤ 1 := by
  unfold hat
  apply max_le (by norm_num)
  rcases le_total x (1/2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma continuous_hat : Continuous hat := by
  unfold hat
  exact continuous_const.max ((continuous_const.mul continuous_id).min
    (continuous_const.sub (continuous_const.mul continuous_id)))

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := by
  unfold tent
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  exact le_min (by linarith) (by linarith)

lemma tent_le_one (x : ℝ) : tent x ≤ 1 := by
  unfold tent
  rcases le_total (Int.fract x) (1/2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma hat_sub_eq (x : ℝ) (m : ℤ) : hat (x - m) = if ⌊x⌋ = m then tent x else 0 := by
  split_ifs with h
  · have hx : x - m = Int.fract x := by rw [← h]; exact Int.self_sub_floor x
    rw [hx]
    have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    unfold hat tent
    exact max_eq_right (le_min (by linarith) (by linarith))
  · unfold hat
    apply max_eq_left
    rcases lt_or_gt_of_ne h with h' | h'
    · have h2 : x < m := Int.floor_lt.mp h'
      exact (min_le_left _ _).trans (by linarith)
    · have h2 : ((m + 1 : ℤ) : ℝ) ≤ x := Int.le_floor.mp h'
      push_cast at h2
      exact (min_le_right _ _).trans (by linarith)

lemma hat_sub_nat (x : ℝ) (m : ℕ) : hat (x - m) = if ⌊x⌋ = (m : ℤ) then tent x else 0 := by
  have := hat_sub_eq x (m : ℤ)
  rwa [Int.cast_natCast] at this

lemma sum_hat_le_one (M : ℕ) (x : ℝ) : ∑ m ∈ Finset.range M, hat (x - m) ≤ 1 := by
  simp_rw [hat_sub_nat]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range M).filter (fun m : ℕ => ⌊x⌋ = (m : ℤ))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have := ha.2.symm.trans hb.2
    exact_mod_cast this
  have hc : (((Finset.range M).filter (fun m : ℕ => ⌊x⌋ = (m : ℤ))).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  exact mul_le_one₀ hc (tent_nonneg x) (tent_le_one x)

lemma sum_hat_mul (M : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxM : x < M) :
    ∑ m ∈ Finset.range M, hat (x - m) * hat (y - m) =
      if ⌊x⌋ = ⌊y⌋ then tent x * tent y else 0 := by
  have hn : ((⌊x⌋₊ : ℕ) : ℤ) = ⌊x⌋ := Int.natCast_floor_eq_floor hx
  have hnM : ⌊x⌋₊ < M := (Nat.floor_lt hx).mpr hxM
  rw [Finset.sum_eq_single ⌊x⌋₊]
  · rw [hat_sub_nat, hat_sub_nat, if_pos hn.symm]
    by_cases h : ⌊x⌋ = ⌊y⌋
    · rw [if_pos h, if_pos (h.symm.trans hn.symm)]
    · rw [if_neg h, if_neg (fun h' => h (hn.symm.trans h'.symm)), mul_zero]
  · intro m _ hm
    rw [hat_sub_nat, if_neg, zero_mul]
    intro h'
    apply hm
    have : ((m : ℕ) : ℤ) = (⌊x⌋₊ : ℤ) := by rw [hn, h']
    exact_mod_cast this
  · intro h
    exact absurd (Finset.mem_range.mpr hnM) h

lemma floor_two_mul_lt (x : ℝ) (h : Int.fract x < 1/2) :
    ⌊2 * x⌋ = 2 * ⌊x⌋ ∧ Int.fract (2 * x) = 2 * Int.fract x := by
  have h0 := Int.fract_nonneg x
  have hx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨hf, ?_⟩
  rw [← Int.self_sub_floor (2 * x), hf]
  push_cast
  linarith

lemma floor_two_mul_ge (x : ℝ) (h : 1/2 ≤ Int.fract x) :
    ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 ∧ Int.fract (2 * x) = 2 * Int.fract x - 1 := by
  have h1 := Int.fract_lt_one x
  have hx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨hf, ?_⟩
  rw [← Int.self_sub_floor (2 * x), hf]
  push_cast
  linarith

lemma g_step (x y : ℝ) :
    g x y - g (2 * x) (2 * y) / 2 = if ⌊x⌋ = ⌊y⌋ then tent x * tent y / 4 else 0 := by
  have hu0 := Int.fract_nonneg x
  have hu1 := Int.fract_lt_one x
  have hv0 := Int.fract_nonneg y
  have hv1 := Int.fract_lt_one y
  unfold g tent
  rcases lt_or_ge (Int.fract x) (1/2) with hx | hx <;>
    rcases lt_or_ge (Int.fract y) (1/2) with hy | hy
  · obtain ⟨fx, rx⟩ := floor_two_mul_lt x hx
    obtain ⟨fy, ry⟩ := floor_two_mul_lt y hy
    rw [fx, fy, rx, ry]
    by_cases h : ⌊x⌋ = ⌊y⌋
    · rw [if_pos h, if_pos (by rw [h]), if_pos h,
        min_eq_left (by linarith : 2 * Int.fract x ≤ 2 - 2 * Int.fract x),
        min_eq_left (by linarith : 2 * Int.fract y ≤ 2 - 2 * Int.fract y)]
      rcases le_total (Int.fract x) (Int.fract y) with huv | huv
      · rw [min_eq_left huv, min_eq_left (by linarith)]; ring
      · rw [min_eq_right huv, min_eq_right (by linarith)]; ring
    · rw [if_neg h, if_neg (by omega), if_neg h]; ring
  · obtain ⟨fx, rx⟩ := floor_two_mul_lt x hx
    obtain ⟨fy, ry⟩ := floor_two_mul_ge y hy
    rw [fx, fy, rx, ry]
    by_cases h : ⌊x⌋ = ⌊y⌋
    · rw [if_pos h, if_neg (by omega), if_pos h,
        min_eq_left (by linarith : 2 * Int.fract x ≤ 2 - 2 * Int.fract x),
        min_eq_right (by linarith : 2 - 2 * Int.fract y ≤ 2 * Int.fract y),
        min_eq_left (by linarith : Int.fract x ≤ Int.fract y)]
      ring
    · rw [if_neg h, if_neg (by omega), if_neg h]; ring
  · obtain ⟨fx, rx⟩ := floor_two_mul_ge x hx
    obtain ⟨fy, ry⟩ := floor_two_mul_lt y hy
    rw [fx, fy, rx, ry]
    by_cases h : ⌊x⌋ = ⌊y⌋
    · rw [if_pos h, if_neg (by omega), if_pos h,
        min_eq_right (by linarith : 2 - 2 * Int.fract x ≤ 2 * Int.fract x),
        min_eq_left (by linarith : 2 * Int.fract y ≤ 2 - 2 * Int.fract y),
        min_eq_right (by linarith : Int.fract y ≤ Int.fract x)]
      ring
    · rw [if_neg h, if_neg (by omega), if_neg h]; ring
  · obtain ⟨fx, rx⟩ := floor_two_mul_ge x hx
    obtain ⟨fy, ry⟩ := floor_two_mul_ge y hy
    rw [fx, fy, rx, ry]
    by_cases h : ⌊x⌋ = ⌊y⌋
    · rw [if_pos h, if_pos (by rw [h]), if_pos h,
        min_eq_right (by linarith : 2 - 2 * Int.fract x ≤ 2 * Int.fract x),
        min_eq_right (by linarith : 2 - 2 * Int.fract y ≤ 2 * Int.fract y)]
      rcases le_total (Int.fract x) (Int.fract y) with huv | huv
      · rw [min_eq_left huv, min_eq_left (by linarith)]; ring
      · rw [min_eq_right huv, min_eq_right (by linarith)]; ring
    · rw [if_neg h, if_neg (by omega), if_neg h]; ring

lemma g_nonneg (x y : ℝ) : 0 ≤ g x y := by
  have hu0 := Int.fract_nonneg x
  have hu1 := Int.fract_lt_one x
  have hv0 := Int.fract_nonneg y
  have hv1 := Int.fract_lt_one y
  unfold g
  split_ifs
  · rcases le_total (Int.fract x) (Int.fract y) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · exact le_rfl

lemma g_le_one (x y : ℝ) : g x y ≤ 1 := by
  have hu0 := Int.fract_nonneg x
  have hu1 := Int.fract_lt_one x
  have hv0 := Int.fract_nonneg y
  unfold g
  split_ifs
  · have := min_le_left (Int.fract x) (Int.fract y)
    nlinarith [mul_nonneg hu0 hv0]
  · norm_num

lemma g_unit {u v : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1) :
    g u v = min u v - u * v := by
  have h1 : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr hu
  have h2 : ⌊v⌋ = 0 := Int.floor_eq_zero_iff.mpr hv
  have h3 : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1, hu.2⟩
  have h4 : Int.fract v = v := Int.fract_eq_self.mpr ⟨hv.1, hv.2⟩
  unfold g
  rw [if_pos (h1.trans h2.symm), h3, h4]

/-- `2^(-1/2)`. -/
noncomputable def sg : ℝ := Real.sqrt (1/2)

lemma sg_sq : sg * sg = 1/2 := Real.mul_self_sqrt (by norm_num)

lemma sg_pos : 0 < sg := Real.sqrt_pos.mpr (by norm_num)

lemma sg_lt_one : sg < 1 := by
  unfold sg
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Schauder function of level `j`, cell `m`. -/
noncomputable def w (j m : ℕ) (u : ℝ) : ℝ := sg ^ j / 2 * hat (2 ^ j * u - m)

lemma continuous_w (j m : ℕ) : Continuous (w j m) := by
  unfold w
  exact continuous_const.mul (continuous_hat.comp
    ((continuous_const.mul continuous_id).sub continuous_const))

lemma w_nonneg (j m : ℕ) (u : ℝ) : 0 ≤ w j m u :=
  mul_nonneg (div_nonneg (pow_nonneg sg_pos.le _) (by norm_num)) (hat_nonneg _)

/-- Truncated bridge kernel. -/
noncomputable def R (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), w j m u * w j m v

lemma R_level (j : ℕ) (u v : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∑ m ∈ Finset.range (2 ^ j), w j m u * w j m v =
      (1/2:ℝ) ^ j * (if ⌊(2:ℝ) ^ j * u⌋ = ⌊(2:ℝ) ^ j * v⌋
        then tent (2 ^ j * u) * tent (2 ^ j * v) / 4 else 0) := by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  have hx : (0:ℝ) ≤ 2 ^ j * u := mul_nonneg h2.le hu.1
  have hxM : (2:ℝ) ^ j * u < ((2 ^ j : ℕ) : ℝ) := by
    push_cast
    nlinarith [hu.2]
  have hsg : sg ^ j * sg ^ j = (1/2:ℝ) ^ j := by rw [← mul_pow, sg_sq]
  have key := sum_hat_mul (2 ^ j) (2 ^ j * u) (2 ^ j * v) hx hxM
  calc ∑ m ∈ Finset.range (2 ^ j), w j m u * w j m v
      = (1/2:ℝ) ^ j / 4 * ∑ m ∈ Finset.range (2 ^ j),
          hat (2 ^ j * u - m) * hat (2 ^ j * v - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        unfold w
        rw [← hsg]
        ring
    _ = _ := by
        rw [key]
        split_ifs <;> ring

lemma R_eq (N : ℕ) (u v : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    R N u v = g u v - (1/2:ℝ) ^ N * g (2 ^ N * u) (2 ^ N * v) := by
  induction N with
  | zero => simp [R]
  | succ N ih =>
    have hstep := g_step (2 ^ N * u) (2 ^ N * v)
    have e1 : (2:ℝ) ^ (N + 1) * u = 2 * (2 ^ N * u) := by ring
    have e2 : (2:ℝ) ^ (N + 1) * v = 2 * (2 ^ N * v) := by ring
    have hR : R (N + 1) u v = R N u v + ∑ m ∈ Finset.range (2 ^ N), w N m u * w N m v := by
      unfold R
      rw [Finset.sum_range_succ]
    rw [hR, ih, R_level N u v hu, ← hstep, e1, e2]
    ring

lemma tendsto_R {u v : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun N => R N u v) atTop (𝓝 (min u v - u * v)) := by
  have h0 : Tendsto (fun N : ℕ => (1/2:ℝ) ^ N * g (2 ^ N * u) (2 ^ N * v)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (g_nonneg _ _)) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact mul_le_of_le_one_right (by positivity) (g_le_one _ _)
  have h1 : Tendsto (fun N : ℕ => g u v - (1/2:ℝ) ^ N * g (2 ^ N * u) (2 ^ N * v)) atTop
      (𝓝 (g u v - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  rw [← g_unit hu hv]
  refine h1.congr (fun N => ?_)
  rw [R_eq N u v hu]

lemma time_change {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 + s) * (1 + t) * (min (s / (1 + s)) (t / (1 + t)) - s / (1 + s) * (t / (1 + t))) =
      min s t := by
  have hs' : (1 + s) ≠ 0 := by positivity
  have ht' : (1 + t) ≠ 0 := by positivity
  rcases le_total s t with h | h
  · have hle : s / (1 + s) ≤ t / (1 + t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [min_eq_left hle, min_eq_left h]
    field_simp
    ring
  · have hle : t / (1 + t) ≤ s / (1 + s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [min_eq_right hle, min_eq_right h]
    field_simp
    ring

lemma time_change_mem {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ∈ Set.Ico (0:ℝ) 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

/-! ## B. the probability space and Gaussian linear combinations -/

/-- Index set: (coordinate, ⟨level, cell⟩). -/
abbrev Idx := Fin 2 × (Σ _ : ℕ, ℕ)

/-- Sample space: sequences of reals indexed by `Idx`. -/
abbrev Om := Idx → ℝ

/-- iid standard Gaussian coordinates. -/
noncomputable def P : Measure Om := Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

lemma charFun_lincomb (S : Finset Idx) (C : Idx → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ p ∈ S, C p * ω p : ℝ) : ℂ)) ∂P =
      (Real.exp (-(∑ p ∈ S, C p ^ 2) / 2) : ℂ) := by
  have h1 : ∀ ω : Om, Complex.exp (Complex.I * ((∑ p ∈ S, C p * ω p : ℝ) : ℂ)) =
      (fun y : (S → ℝ) => ∏ p : S, Complex.exp (Complex.I * ((C p * y p : ℝ) : ℂ)))
        (S.restrict ω) := by
    intro ω
    simp only [Finset.restrict]
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    exact (Finset.sum_coe_sort S (fun p => (C p : ℂ) * (ω p : ℂ))).symm
  have h3 := integral_restrict_infinitePi (μ := fun _ : Idx => gaussianReal 0 1) (s := S)
    (f := fun y : (S → ℝ) => ∏ p : S, Complex.exp (Complex.I * ((C p * y p : ℝ) : ℂ)))
    (Measurable.aestronglyMeasurable (by fun_prop))
  have h2 : ∀ p : S, ∫ x, Complex.exp (Complex.I * ((C p * x : ℝ) : ℂ)) ∂(gaussianReal 0 1) =
      Complex.exp (((-(C p ^ 2) / 2 : ℝ)) : ℂ) := by
    intro p
    have h := charFun_gaussianReal (μ := 0) (v := 1) (C p)
    rw [charFun_apply_real] at h
    have e : ∀ x : ℝ, Complex.exp (Complex.I * ((C p * x : ℝ) : ℂ)) =
        Complex.exp ((C p : ℂ) * (x : ℂ) * Complex.I) := by
      intro x
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [h]
    congr 1
    push_cast
    simp
    ring
  calc ∫ ω, Complex.exp (Complex.I * ((∑ p ∈ S, C p * ω p : ℝ) : ℂ)) ∂P
      = ∫ ω, (fun y : (S → ℝ) => ∏ p : S, Complex.exp (Complex.I * ((C p * y p : ℝ) : ℂ)))
          (S.restrict ω) ∂P := integral_congr_ae (ae_of_all _ h1)
    _ = ∫ y : (S → ℝ), ∏ p : S, Complex.exp (Complex.I * ((C p * y p : ℝ) : ℂ))
          ∂Measure.pi (fun _ : S => gaussianReal 0 1) := h3
    _ = ∏ p : S, ∫ x, Complex.exp (Complex.I * ((C p * x : ℝ) : ℂ)) ∂(gaussianReal 0 1) :=
        integral_fintype_prod_eq_prod
          (fun (p : S) (x : ℝ) => Complex.exp (Complex.I * ((C p * x : ℝ) : ℂ)))
    _ = (Real.exp (-(∑ p ∈ S, C p ^ 2) / 2) : ℂ) := by
        simp_rw [h2]
        rw [← Complex.exp_sum, ← Complex.ofReal_sum,
          Finset.sum_coe_sort S (fun p => -(C p ^ 2) / 2), ← Complex.ofReal_exp]
        congr 2
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        ring

/-! ## C/D. paths: levels, the good event, the bridge and the process -/

/-- Level-`j` Schauder sum of coordinate `k`. -/
noncomputable def lev (ω : Om) (k : Fin 2) (j : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ j), ω (k, ⟨j, m⟩) * w j m u

/-- The good event: linear growth of the coefficients in the level. -/
def G : Set Om :=
  {ω | ∃ D : ℕ, ∀ (k : Fin 2) (j m : ℕ), m < 2 ^ j → |ω (k, ⟨j, m⟩)| ≤ (D : ℝ) + j}

/-- Brownian bridge (series of Schauder levels). -/
noncomputable def bridge (ω : Om) (k : Fin 2) (u : ℝ) : ℝ := ∑' j, lev ω k j u

open Classical in
/-- The planar Brownian motion. -/
noncomputable def B (ω : Om) (t : ℝ) : Fin 2 → ℝ := fun k =>
  if ω ∈ G then (1 + t) * bridge ω k (t / (1 + t)) else 0

lemma hat_of_nonpos {x : ℝ} (hx : x ≤ 0) : hat x = 0 := by
  unfold hat
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

lemma lev_zero (ω : Om) (k : Fin 2) (j : ℕ) : lev ω k j 0 = 0 := by
  unfold lev
  refine Finset.sum_eq_zero (fun m _ => ?_)
  unfold w
  rw [hat_of_nonpos (by simp), mul_zero, mul_zero]

lemma lev_abs_le {ω : Om} {k : Fin 2} {j : ℕ} {D : ℝ}
    (h : ∀ m < 2 ^ j, |ω (k, ⟨j, m⟩)| ≤ D + j) (u : ℝ) :
    |lev ω k j u| ≤ (D + j) * (sg ^ j / 2) := by
  unfold lev
  have hD : 0 ≤ D + j := (abs_nonneg _).trans (h 0 (by positivity))
  have hs : 0 ≤ sg ^ j / 2 := div_nonneg (pow_nonneg sg_pos.le _) (by norm_num)
  calc |∑ m ∈ Finset.range (2 ^ j), ω (k, ⟨j, m⟩) * w j m u|
      ≤ ∑ m ∈ Finset.range (2 ^ j), |ω (k, ⟨j, m⟩) * w j m u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (2 ^ j), (D + j) * w j m u := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [abs_mul, abs_of_nonneg (w_nonneg j m u)]
        exact mul_le_mul_of_nonneg_right (h m (Finset.mem_range.mp hm)) (w_nonneg j m u)
    _ = (D + j) * (sg ^ j / 2) * ∑ m ∈ Finset.range (2 ^ j), hat (2 ^ j * u - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        unfold w
        ring
    _ ≤ (D + j) * (sg ^ j / 2) * 1 :=
        mul_le_mul_of_nonneg_left (sum_hat_le_one _ _) (mul_nonneg hD hs)
    _ = _ := mul_one _

lemma summable_bound (D : ℝ) : Summable fun j : ℕ => (D + j) * (sg ^ j / 2) := by
  have h1 : Summable fun j : ℕ => D / 2 * sg ^ j :=
    (summable_geometric_of_lt_one sg_pos.le sg_lt_one).mul_left _
  have hn : ‖sg‖ < 1 := by
    rw [Real.norm_of_nonneg sg_pos.le]
    exact sg_lt_one
  have h2 : Summable fun j : ℕ => (1/2:ℝ) * ((j : ℝ) ^ 1 * sg ^ j) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left _
  refine (h1.add h2).congr (fun j => ?_)
  ring

lemma continuous_lev (ω : Om) (k : Fin 2) (j : ℕ) : Continuous (lev ω k j) := by
  unfold lev
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul (continuous_w j m))

lemma measurable_lev (k : Fin 2) (j : ℕ) (u : ℝ) : Measurable (fun ω : Om => lev ω k j u) := by
  unfold lev
  exact Finset.measurable_sum _ (fun m _ => (measurable_pi_apply _).mul_const _)

lemma summable_lev {ω : Om} (hω : ω ∈ G) (k : Fin 2) (u : ℝ) :
    Summable (fun j => lev ω k j u) := by
  obtain ⟨D, hD⟩ := hω
  refine Summable.of_norm_bounded (summable_bound D) (fun j => ?_)
  rw [Real.norm_eq_abs]
  exact lev_abs_le (fun m hm => hD k j m hm) u

lemma continuous_bridge {ω : Om} (hω : ω ∈ G) (k : Fin 2) : Continuous (bridge ω k) := by
  obtain ⟨D, hD⟩ := hω
  unfold bridge
  refine continuous_tsum (fun j => continuous_lev ω k j) (summable_bound D) (fun j u => ?_)
  rw [Real.norm_eq_abs]
  exact lev_abs_le (fun m hm => hD k j m hm) u

lemma B_of_mem {ω : Om} (hω : ω ∈ G) (t : ℝ) (k : Fin 2) :
    B ω t k = (1 + t) * bridge ω k (t / (1 + t)) := by
  unfold B
  rw [if_pos hω]

lemma B_of_notMem {ω : Om} (hω : ω ∉ G) (t : ℝ) (k : Fin 2) : B ω t k = 0 := by
  unfold B
  rw [if_neg hω]

lemma B_zero (ω : Om) : B ω 0 = 0 := by
  funext k
  by_cases hω : ω ∈ G
  · rw [B_of_mem hω]
    unfold bridge
    simp [lev_zero]
  · rw [B_of_notMem hω]
    rfl

lemma continuousOn_B (ω : Om) : ContinuousOn (B ω) (Set.Ici 0) := by
  refine continuousOn_pi.mpr (fun k => ?_)
  by_cases hω : ω ∈ G
  · have h1 : ContinuousOn (fun t : ℝ => t / (1 + t)) (Set.Ici 0) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id)
        (fun t ht => by have : (0:ℝ) ≤ t := ht; positivity)
    have h2 : ContinuousOn (fun t : ℝ => (1 + t) * bridge ω k (t / (1 + t))) (Set.Ici 0) :=
      (continuousOn_const.add continuousOn_id).mul
        ((continuous_bridge hω k).comp_continuousOn h1)
    refine h2.congr (fun t _ => ?_)
    exact B_of_mem hω t k
  · have : (fun t : ℝ => B ω t k) = fun _ => 0 := by
      funext t
      exact B_of_notMem hω t k
    rw [this]
    exact continuousOn_const

lemma measurableSet_G : MeasurableSet G := by
  have hG : G = ⋃ D : ℕ, ⋂ (k : Fin 2), ⋂ (j : ℕ), ⋂ (m : ℕ), ⋂ (_ : m < 2 ^ j),
      {ω : Om | |ω (k, ⟨j, m⟩)| ≤ (D : ℝ) + j} := by
    ext ω
    simp [G]
  rw [hG]
  refine MeasurableSet.iUnion (fun D => MeasurableSet.iInter (fun k => MeasurableSet.iInter
    (fun j => MeasurableSet.iInter (fun m => MeasurableSet.iInter (fun _ => ?_)))))
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

lemma measurable_B (t : ℝ) : Measurable (fun ω : Om => B ω t) := by
  classical
  refine measurable_pi_iff.mpr (fun k => ?_)
  let f : ℕ → Om → ℝ := fun N ω =>
    if ω ∈ G then (1 + t) * ∑ j ∈ Finset.range N, lev ω k j (t / (1 + t)) else 0
  have hf : ∀ N, Measurable (f N) := fun N =>
    Measurable.ite measurableSet_G
      (measurable_const.mul (Finset.measurable_sum _ (fun j _ => measurable_lev k j _)))
      measurable_const
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr (fun ω => ?_))
  by_cases hω : ω ∈ G
  · have h := ((summable_lev hω k (t / (1 + t))).hasSum.tendsto_sum_nat).const_mul (1 + t)
    simp only [f, if_pos hω]
    rw [B_of_mem hω]
    exact h
  · simp only [f, if_neg hω]
    rw [B_of_notMem hω]
    exact tendsto_const_nhds

lemma tail_bound (p : Idx) (x : ℝ) :
    P {ω : Om | x < |ω p|} ≤ ENNReal.ofReal (2 * Real.exp (1/2 - x)) := by
  have hmap : P.map (fun ω : Om => ω p) = gaussianReal 0 1 := by
    unfold P
    exact Measure.infinitePi_map_eval _ p
  have hint : ∀ t : ℝ, Integrable (fun ω : Om => Real.exp (t * ω p)) P := by
    intro t
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    rw [← hmap] at h
    exact (integrable_map_measure
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (t * x))).aestronglyMeasurable
      (measurable_pi_apply p).aemeasurable).mp h
  have hmgf : ∀ t : ℝ, mgf (fun ω : Om => ω p) P t = Real.exp (t ^ 2 / 2) := by
    intro t
    rw [mgf_gaussianReal hmap]
    simp
  have h1 : P.real {ω : Om | x ≤ ω p} ≤ Real.exp (1/2 - x) := by
    have h := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω : Om => ω p) (t := 1) x
      zero_le_one (hint 1)
    rw [hmgf] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : P.real {ω : Om | ω p ≤ -x} ≤ Real.exp (1/2 - x) := by
    have h := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω : Om => ω p) (t := -1) (-x)
      (by norm_num) (hint (-1))
    rw [hmgf] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : {ω : Om | x < |ω p|} ⊆ {ω : Om | x ≤ ω p} ∪ {ω : Om | ω p ≤ -x} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    rcases lt_abs.mp hω with h | h
    · left; exact h.le
    · right; linarith
  calc P {ω : Om | x < |ω p|} ≤ P ({ω : Om | x ≤ ω p} ∪ {ω : Om | ω p ≤ -x}) := measure_mono hsub
    _ ≤ P {ω : Om | x ≤ ω p} + P {ω : Om | ω p ≤ -x} := measure_union_le _ _
    _ = ENNReal.ofReal (P.real {ω : Om | x ≤ ω p}) +
          ENNReal.ofReal (P.real {ω : Om | ω p ≤ -x}) := by
        rw [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (1/2 - x)) + ENNReal.ofReal (Real.exp (1/2 - x)) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (1/2 - x)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

lemma ae_mem_G : ∀ᵐ ω ∂P, ω ∈ G := by
  let E : ℕ → Set Om := fun j =>
    ⋃ k : Fin 2, ⋃ m ∈ Finset.range (2 ^ j), {ω : Om | (j : ℝ) < |ω (k, ⟨j, m⟩)|}
  let c : ℕ → ℝ := fun j => 2 * (2 ^ j * (2 * Real.exp (1/2 - j)))
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hcs : Summable c := by
    have hr : 2 * Real.exp (-1) < 1 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      linarith
    have hs : Summable fun j : ℕ => 4 * Real.exp (1/2) * (2 * Real.exp (-1)) ^ j :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine hs.congr (fun j => ?_)
    simp only [c]
    rw [mul_pow, ← Real.exp_nat_mul, show (1/2 - (j:ℝ)) = 1/2 + j * (-1) by ring, Real.exp_add]
    ring
  have hE : ∀ j, P (E j) ≤ ENNReal.ofReal (c j) := by
    intro j
    calc P (E j)
        ≤ ∑ k : Fin 2, P (⋃ m ∈ Finset.range (2 ^ j), {ω : Om | (j : ℝ) < |ω (k, ⟨j, m⟩)|}) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ k : Fin 2, ∑ m ∈ Finset.range (2 ^ j), P {ω : Om | (j : ℝ) < |ω (k, ⟨j, m⟩)|} :=
          Finset.sum_le_sum (fun k _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ _k : Fin 2, ∑ _m ∈ Finset.range (2 ^ j), ENNReal.ofReal (2 * Real.exp (1/2 - j)) :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun m _ => tail_bound _ _))
      _ = ENNReal.ofReal (c j) := by
          simp only [c]
          have e2 : ((2:ℕ) : ENNReal) = ENNReal.ofReal 2 := by simp
          have e3 : ((2 ^ j : ℕ) : ENNReal) = ENNReal.ofReal (2 ^ j) := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            simp
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, e2, e3,
            ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 ^ j),
            ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hsum : ∑' j, P (E j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hcs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hω
  let T : Finset Idx := Finset.univ ×ˢ (Finset.range J).sigma (fun j => Finset.range (2 ^ j))
  obtain ⟨M, hM⟩ := (T.image (fun p => |ω p|)).exists_le
  refine ⟨⌈M⌉₊, fun k j m hm => ?_⟩
  by_cases hj : j < J
  · have hp : (k, (⟨j, m⟩ : Σ _ : ℕ, ℕ)) ∈ T := by
      simp [T, hj, hm]
    have h1 := hM _ (Finset.mem_image_of_mem _ hp)
    have h2 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h3 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · have hnot := hJ j (not_lt.mp hj)
    have h1 : |ω (k, ⟨j, m⟩)| ≤ j := by
      by_contra hcon
      apply hnot
      simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨k, m, Finset.mem_range.mpr hm, not_le.mp hcon⟩
    have h2 : (0:ℝ) ≤ (⌈M⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith

/-! ## E. finite-dimensional distributions -/

section fdd

variable {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin 2 → ℝ)

/-- Coefficient of the coordinate `p` in the truncated linear combination. -/
noncomputable def coefC (p : Idx) : ℝ :=
  ∑ i, a i p.1 * ((1 + t i) * w p.2.1 p.2.2 (t i / (1 + t i)))

/-- Index set of the coordinates of level `< N`. -/
def SN (N : ℕ) : Finset Idx :=
  Finset.univ ×ˢ (Finset.range N).sigma (fun j => Finset.range (2 ^ j))

lemma trunc_eq (N : ℕ) (ω : Om) :
    ∑ i, ∑ k, a i k * ((1 + t i) * ∑ j ∈ Finset.range N, lev ω k j (t i / (1 + t i))) =
      ∑ p ∈ SN N, coefC t a p * ω p := by
  unfold SN coefC lev
  rw [Finset.sum_product]
  simp only [Finset.sum_sigma, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

lemma sum_sq_coefC (N : ℕ) :
    ∑ p ∈ SN N, coefC t a p ^ 2 =
      ∑ i, ∑ i', (∑ k, a i k * a i' k) *
        ((1 + t i) * (1 + t i') * R N (t i / (1 + t i)) (t i' / (1 + t i'))) := by
  have h1 : ∀ p : Idx, coefC t a p ^ 2 = ∑ i, ∑ i',
      (a i p.1 * ((1 + t i) * w p.2.1 p.2.2 (t i / (1 + t i)))) *
      (a i' p.1 * ((1 + t i') * w p.2.1 p.2.2 (t i' / (1 + t i')))) := by
    intro p
    unfold coefC
    rw [sq, Finset.sum_mul_sum]
  simp_rw [h1]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  unfold SN R
  rw [Finset.sum_product]
  simp only [Finset.sum_sigma, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma tendsto_var (ht : ∀ i, 0 ≤ t i) :
    Tendsto (fun N => ∑ p ∈ SN N, coefC t a p ^ 2) atTop
      (𝓝 (∑ i, ∑ j, min (t i) (t j) * ∑ k, a i k * a j k)) := by
  simp_rw [sum_sq_coefC]
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun i' _ => ?_))
  have h := ((tendsto_R (time_change_mem (ht i)) (time_change_mem (ht i'))).const_mul
    ((1 + t i) * (1 + t i'))).const_mul (∑ k, a i k * a i' k)
  rw [time_change (ht i) (ht i')] at h
  rw [mul_comm (min (t i) (t i'))]
  exact h

lemma charFun_B (ht : ∀ i, 0 ≤ t i) :
    ∫ ω, Complex.exp (Complex.I * ((∑ i, ∑ k, a i k * B ω (t i) k : ℝ) : ℂ)) ∂P =
      (Real.exp (-(∑ i, ∑ j, min (t i) (t j) * ∑ k, a i k * a j k) / 2) : ℂ) := by
  let L : ℕ → Om → ℝ := fun N ω =>
    ∑ i, ∑ k, a i k * ((1 + t i) * ∑ j ∈ Finset.range N, lev ω k j (t i / (1 + t i)))
  have hL : ∀ N, Measurable (L N) := by
    intro N
    refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun k _ => ?_))
    exact measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ (fun j _ => measurable_lev k j _)))
  have hint : ∀ N, ∫ ω, Complex.exp (Complex.I * ((L N ω : ℝ) : ℂ)) ∂P =
      (Real.exp (-(∑ p ∈ SN N, coefC t a p ^ 2) / 2) : ℂ) := by
    intro N
    rw [← charFun_lincomb (SN N) (coefC t a)]
    refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
    simp only [L]
    rw [trunc_eq]
  have hlim1 : Tendsto (fun N => ∫ ω, Complex.exp (Complex.I * ((L N ω : ℝ) : ℂ)) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ i, ∑ k, a i k * B ω (t i) k : ℝ) : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun N => ?_)
      (integrable_const _) (fun N => ?_) ?_
    · exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (hL N)))).aestronglyMeasurable
    · refine ae_of_all _ (fun ω => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_mem_G] with ω hω
      have hconv : Tendsto (fun N => L N ω) atTop (𝓝 (∑ i, ∑ k, a i k * B ω (t i) k)) := by
        refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun k _ => ?_))
        rw [B_of_mem hω]
        exact (((summable_lev hω k _).hasSum.tendsto_sum_nat).const_mul _).const_mul _
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).tendsto _).comp hconv
  have hlim2 : Tendsto (fun N => ((Real.exp (-(∑ p ∈ SN N, coefC t a p ^ 2) / 2) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(∑ i, ∑ j, min (t i) (t j) * ∑ k, a i k * a j k) / 2) : ℝ) : ℂ)) := by
    have h := tendsto_var t a ht
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp ((h.neg).div_const 2))
  simp_rw [hint] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end fdd

/-- The concrete process `B` on `(Om, P)` is a planar Brownian motion in the exact sense of the
statement. -/
theorem brownianLaw_B : OMA.S_mo_490216_c2.brownianLaw (d := 2) P B := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun ω => ⟨B_zero ω, continuousOn_B ω⟩
  · exact fun t _ => measurable_B t
  · intro n t ht a
    exact charFun_B t a ht

/-- **Slice BM**: a planar Brownian motion in the exact sense of the statement exists. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ B : Ω → ℝ → OMA.S_mo_490216_c2.Point 2,
      OMA.S_mo_490216_c2.brownianLaw P B :=
  ⟨Om, inferInstance, P, inferInstance, B, brownianLaw_B⟩

end MO490216BM

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490216_c2.main) :=
  MO490216.disproof_of MO490216.hCantor MO490216BM.exists_brownian MO490216.hWalk
    (MO490216.hReg_of MO490216.hZeroOne) MO490216.hHit MO490216.hDet
