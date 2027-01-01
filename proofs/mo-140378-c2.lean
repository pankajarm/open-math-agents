import OMAStatements.S_mo_140378_c2

namespace MO140378
open PowerSeries Finset OMA.S_mo_140378_c2
open scoped PowerSeries.WithPiTopology

/-! ### infinite sums of power series -/

theorem summ {f : ℕ → ℤ⟦X⟧} (h : ∀ n, X ^ n ∣ f n) : Summable f := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦
    Filter.eventually_atTop.mpr ⟨n + 1, fun m hm => ?_⟩
  have h1 : (m : ℕ∞) ≤ (f m).order := by
    apply PowerSeries.nat_le_order
    exact X_pow_dvd_iff.mp (h m)
  exact lt_of_lt_of_le (by exact_mod_cast hm) h1

theorem coeff_tsum' {f : ℕ → ℤ⟦X⟧} (h : ∀ n, X ^ n ∣ f n) (m N : ℕ) (hN : m < N) :
    coeff m (∑' n, f n) = ∑ n ∈ range N, coeff m (f n) := by
  rw [(summ h).map_tsum _ (WithPiTopology.continuous_coeff _ _)]
  apply tsum_eq_sum
  intro n hn
  have : m < n := by simp at hn; omega
  exact X_pow_dvd_iff.mp (h n) m this

theorem dvd_tsum' {f : ℕ → ℤ⟦X⟧} (h : ∀ n, X ^ n ∣ f n) {N : ℕ} (h2 : ∀ n, X ^ N ∣ f n) :
    X ^ N ∣ ∑' n, f n := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [coeff_tsum' h m (m + 1) (by omega)]
  exact sum_eq_zero fun n _ => X_pow_dvd_iff.mp (h2 n) m hm

/-! ### the recurrence for partitions with a given number of parts -/

theorem p_rec (m k : ℕ) :
    p (m + 1) ((k : ℤ) + 1) = p m k + (if k + 1 ≤ m + 1 then p (m + 1 - (k + 1)) ((k : ℤ) + 1) else 0) := by
  classical
  have h0 : p (m + 1) ((k : ℤ) + 1) =
      (univ.filter (fun P : Nat.Partition (m + 1) => P.parts.card = k + 1 ∧ 1 ∈ P.parts)).card +
      (univ.filter (fun P : Nat.Partition (m + 1) => P.parts.card = k + 1 ∧ 1 ∉ P.parts)).card := by
    rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
    unfold p
    congr 1
    ext P
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [h0]
  congr 1
  · unfold p
    refine card_bij' (fun P hP => ⟨P.parts.erase 1, ?_, ?_⟩) (fun Q _ => ⟨1 ::ₘ Q.parts, ?_, ?_⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      exact P.parts_pos (Multiset.mem_of_mem_erase hi)
    · simp only [mem_filter] at hP
      have := Multiset.sum_erase hP.2.2
      have := P.parts_sum
      omega
    · intro i hi
      rcases Multiset.mem_cons.mp hi with h | h
      · omega
      · exact Q.parts_pos h
    · rw [Multiset.sum_cons, Q.parts_sum]; omega
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP ⊢
      have := Multiset.card_erase_of_mem hP.2
      simp only [this, hP.1]; simp
    · intro Q hQ
      simp only [mem_filter, mem_univ, true_and] at hQ ⊢
      refine ⟨?_, Multiset.mem_cons_self _ _⟩
      rw [Multiset.card_cons]; omega
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      apply Nat.Partition.ext
      exact Multiset.cons_erase hP.2
    · intro Q hQ
      apply Nat.Partition.ext
      simp
  · split_ifs with hk
    · unfold p
      refine card_bij' (fun P hP => ⟨P.parts.map (fun x => x - 1), ?_, ?_⟩)
        (fun Q hQ => ⟨Q.parts.map (fun x => x + 1), ?_, ?_⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hP
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
        have := P.parts_pos ha
        have : a ≠ 1 := fun h => hP.2 (h ▸ ha)
        omega
      · simp only [mem_filter, mem_univ, true_and] at hP
        have h1 : (P.parts.map (fun x => x - 1 + 1)).sum = m + 1 := by
          refine Eq.trans ?_ P.parts_sum
          congr 1
          conv_rhs => rw [← Multiset.map_id P.parts]
          apply Multiset.map_congr rfl
          intro x hx
          have := P.parts_pos hx
          simp; omega
        rw [Multiset.sum_map_add] at h1
        simp only [Multiset.map_const', Multiset.sum_replicate, hP.1, smul_eq_mul, mul_one] at h1
        omega
      · intro i hi
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hi
        omega
      · simp only [mem_filter, mem_univ, true_and] at hQ
        rw [Multiset.sum_map_add]
        simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
          Multiset.map_id', Q.parts_sum]
        omega
      · intro P hP
        simp only [mem_filter, mem_univ, true_and] at hP ⊢
        simp [hP.1]
      · intro Q hQ
        simp only [mem_filter, mem_univ, true_and] at hQ ⊢
        refine ⟨by rw [Multiset.card_map]; omega, ?_⟩
        intro h
        obtain ⟨a, ha, h⟩ := Multiset.mem_map.mp h
        have := Q.parts_pos ha
        omega
      · intro P hP
        apply Nat.Partition.ext
        simp only [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id P.parts]
        apply Multiset.map_congr rfl
        intro x hx
        have := P.parts_pos hx
        simp; omega
      · intro Q hQ
        apply Nat.Partition.ext
        simp [Multiset.map_map]
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro P - ⟨h1, -⟩
      have : P.parts.card • 1 ≤ P.parts.sum :=
        Multiset.card_nsmul_le_sum fun x hx => P.parts_pos hx
      rw [P.parts_sum, h1] at this
      simp at this; omega

theorem card_le {m : ℕ} (P : Nat.Partition m) : P.parts.card ≤ m := by
  have : P.parts.card • 1 ≤ P.parts.sum :=
    Multiset.card_nsmul_le_sum fun x hx => P.parts_pos hx
  rw [P.parts_sum] at this
  simpa using this

theorem p_zero_of_lt {m : ℕ} {k : ℤ} (h : (m : ℤ) < k) : p m k = 0 := by
  unfold p
  rw [card_eq_zero, filter_eq_empty_iff]
  intro P _ h1
  have := card_le P
  omega

theorem p_succ_zero (m : ℕ) : p (m + 1) 0 = 0 := by
  unfold p
  rw [card_eq_zero, filter_eq_empty_iff]
  intro P _ h1
  have h2 : P.parts = 0 := by simpa using h1
  have := P.parts_sum
  rw [h2] at this
  simp at this

theorem p_zero_zero : p 0 0 = 1 := by
  unfold p
  rw [filter_true_of_mem] <;> simp

/-- generating function of the partitions with `k` parts -/
noncomputable def A (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun m => (p m k : ℤ)

theorem A_zero : A 0 = 1 := by
  ext m
  rw [A, coeff_mk, coeff_one]
  cases m with
  | zero => simpa using p_zero_zero
  | succ m => simpa using p_succ_zero m

theorem coeff_A_lt {m k : ℕ} (h : m < k) : coeff m (A k) = 0 := by
  rw [A, coeff_mk, p_zero_of_lt (by exact_mod_cast h)]; rfl

theorem X_dvd_A (k : ℕ) : X ^ k ∣ A k := X_pow_dvd_iff.mpr fun _ h => coeff_A_lt h

theorem A_succ (k : ℕ) : (1 - X ^ (k + 1)) * A (k + 1) = X * A k := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  cases m with
  | zero =>
    rw [coeff_A_lt (by omega)]
    simp
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [A, coeff_mk]
    push_cast
    rw [p_rec]
    push_cast
    split_ifs <;> ring

/-! ### the series of the numbers `c m k` -/

noncomputable def C' (k : ℕ) : ℤ⟦X⟧ := ∑' j, A j * A (j + k)

theorem C_dvd (k j : ℕ) : X ^ j ∣ A j * A (j + k) := (X_dvd_A j).mul_right _

theorem coeff_C' (m k : ℕ) : coeff m (C' k) = c m k := by
  rw [C', coeff_tsum' (C_dvd k) m (m + 1) (by omega), c, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  simp only [A, coeff_mk]
  push_cast
  rw [add_comm (j : ℤ) k]

theorem dvd_C' (k : ℕ) : X ^ k ∣ C' k :=
  dvd_tsum' (C_dvd k) fun n => ((pow_dvd_pow X (by omega)).trans (X_dvd_A (n + k))).mul_left _

theorem C_rec (k : ℕ) :
    X * C' k = (1 - X ^ (k + 1)) * C' (k + 1) + X ^ (k + 2) * C' (k + 2) := by
  have h2 : C' (k + 1) = A 0 * A (0 + (k + 1)) + ∑' j, A (j + 1) * A (j + 1 + (k + 1)) :=
    (summ (C_dvd (k + 1))).tsum_eq_zero_add
  have s1 := summ (C_dvd k)
  have s2 := summ (C_dvd (k + 1))
  have s3 := summ (C_dvd (k + 2))
  have s4 : Summable fun j => X ^ j * (A j * A (j + (k + 1))) :=
    summ fun n => Dvd.intro _ rfl
  have e1 : X * C' k = C' (k + 1) - X ^ (k + 1) * ∑' j, X ^ j * (A j * A (j + (k + 1))) := by
    rw [C', C', ← s1.tsum_mul_left, ← s4.tsum_mul_left, ← s2.tsum_sub (s4.mul_left _)]
    refine tsum_congr fun j => ?_
    have := A_succ (j + k)
    rw [show j + (k + 1) = j + k + 1 by ring]
    linear_combination (- A j) * this
  have e2 : ∑' j, X ^ j * (A j * A (j + (k + 1))) = C' (k + 1) - X * C' (k + 2) := by
    rw [s4.tsum_eq_zero_add, h2]
    have s5 : Summable fun j => A (j + 1) * A (j + 1 + (k + 1)) :=
      (summable_nat_add_iff 1).mpr s2
    rw [C', ← s3.tsum_mul_left, add_sub_assoc, ← s5.tsum_sub (s3.mul_left _)]
    congr 1
    · simp
    refine tsum_congr fun j => ?_
    have := A_succ j
    rw [show j + 1 + (k + 1) = j + (k + 2) by ring]
    linear_combination (- A (j + (k + 2))) * this
  rw [e1, e2]; ring

/-! ### the explicit side -/

noncomputable def t (k n : ℕ) : ℤ⟦X⟧ :=
  (-1) ^ n * X ^ (n * (n + 1) / 2 + (n + 1) * k) * (1 - X ^ (n + 1))

theorem tri_ge (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases n with _ | n
  · simp
  · nlinarith

theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring]
  rw [Nat.add_mul_div_right _ _ (by norm_num)]

theorem t_dvd (k n : ℕ) : X ^ n ∣ t k n := by
  have := tri_ge n
  exact ((pow_dvd_pow X (by omega)).mul_left _).mul_right _

noncomputable def T' (k : ℕ) : ℤ⟦X⟧ := ∑' n, t k n

theorem T_rec (k : ℕ) :
    X * T' k = (1 - X ^ (k + 1)) * T' (k + 1) + X ^ (k + 2) * T' (k + 2) := by
  have s1 := summ (t_dvd k)
  have s2 := summ (t_dvd (k + 1))
  have s3 := summ (t_dvd (k + 2))
  have sH : Summable fun n => X * t k n - t (k + 1) n := (s1.mul_left _).sub s2
  have h := sH.tsum_eq_zero_add
  have hs : ∀ n, X * t k (n + 1) - t (k + 1) (n + 1) =
      -(X ^ (k + 1) * t (k + 1) n - X ^ (k + 2) * t (k + 2) n) := by
    intro n
    simp only [t, tri_succ]
    generalize n * (n + 1) / 2 = u
    ring
  have h0 : X * t k 0 - t (k + 1) 0 = 0 := by simp only [t]; ring_nf
  simp only [hs, h0] at h
  rw [(s1.mul_left _).tsum_sub s2, s1.tsum_mul_left, tsum_neg,
    (s2.mul_left _).tsum_sub (s3.mul_left _), s2.tsum_mul_left, s3.tsum_mul_left] at h
  simp only [T']
  linear_combination h

theorem T_dvd (k : ℕ) : X ^ k ∣ T' k :=
  dvd_tsum' (t_dvd k) fun n =>
    ((pow_dvd_pow X (by nlinarith [Nat.zero_le (n * (n + 1) / 2), Nat.zero_le (n*k)])).mul_left _).mul_right _

theorem T_lim (k : ℕ) : X ^ (2 * k) ∣ T' k - X ^ k * (1 - X) := by
  have h := (summ (t_dvd k)).tsum_eq_zero_add
  have h0 : t k 0 = X ^ k * (1 - X) := by simp [t]
  rw [T', h, h0, add_sub_cancel_left]
  refine dvd_tsum' (fun n => (pow_dvd_pow X (by omega)).trans (t_dvd k (n + 1))) fun n => ?_
  exact ((pow_dvd_pow X (by nlinarith [Nat.zero_le ((n+1) * (n + 1+1) / 2), Nat.zero_le (n*k)])).mul_left _).mul_right _

/-! ### uniqueness of the solution of the three term recurrence -/

theorem rec_unique (D : ℕ → ℤ⟦X⟧) (h1 : ∀ k, X ^ k ∣ D k)
    (h2 : ∀ k, X * D k = (1 - X ^ (k + 1)) * D (k + 1) + X ^ (k + 2) * D (k + 2))
    (h3 : ∀ k, X ^ (2 * k) ∣ D k) : ∀ k, D k = 0 := by
  have key : ∀ m k, coeff (m + k) (D k) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have step : ∀ k, coeff (m + k) (D k) = coeff (m + (k + 1)) (D (k + 1)) := by
        intro k
        have h := congrArg (coeff (m + k + 1)) (h2 k)
        rw [coeff_succ_X_mul, sub_mul, one_mul, map_add, map_sub, coeff_X_pow_mul',
          coeff_X_pow_mul'] at h
        have e1 : (if k + 1 ≤ m + k + 1 then coeff (m + k + 1 - (k + 1)) (D (k + 1)) else 0) = 0 := by
          split_ifs
          · by_cases hm : k + 1 ≤ m
            · have := ih (m - (k + 1)) (by omega) (k + 1)
              rwa [show m - (k + 1) + (k + 1) = m + k + 1 - (k + 1) by omega] at this
            · exact X_pow_dvd_iff.mp (h1 (k + 1)) _ (by omega)
          · rfl
        have e2 : (if k + 2 ≤ m + k + 1 then coeff (m + k + 1 - (k + 2)) (D (k + 2)) else 0) = 0 := by
          split_ifs
          · by_cases hm : k + 3 ≤ m
            · have := ih (m - (k + 3)) (by omega) (k + 2)
              rwa [show m - (k + 3) + (k + 2) = m + k + 1 - (k + 2) by omega] at this
            · exact X_pow_dvd_iff.mp (h1 (k + 2)) _ (by omega)
          · rfl
        rw [e1, e2] at h
        rw [h]; simp [add_assoc]
      have all : ∀ d k, coeff (m + k) (D k) = coeff (m + (k + d)) (D (k + d)) := by
        intro d
        induction d with
        | zero => intro k; rfl
        | succ d ihd => intro k; rw [ihd k, step (k + d)]; rfl
      intro k
      rw [all (m + 1) k]
      exact X_pow_dvd_iff.mp (h3 _) _ (by omega)
  intro k
  ext n
  by_cases hn : n < k
  · rw [X_pow_dvd_iff.mp (h1 k) n hn, map_zero]
  · have := key (n - k) k
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this, map_zero]

/-! ### the limit for the `C` side -/

noncomputable def Q (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 - X ^ (i + 1))

theorem A_mul_Q (n : ℕ) : A n * Q n = X ^ n := by
  induction n with
  | zero => simp [A_zero, Q]
  | succ n ih =>
    have := A_succ n
    rw [Q, prod_range_succ, ← Q]
    linear_combination Q n * this + X * ih

noncomputable def E : ℤ⟦X⟧ := pentagonalSeries ℤ

theorem Q_add (n d : ℕ) : X ^ (n + 1) ∣ Q (n + d) - Q n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Q, prod_range_succ, ← Q]
    have h : X ^ (n + 1) ∣ Q (n + d) * X ^ (n + d + 1) := (pow_dvd_pow X (by omega)).mul_left _
    have := dvd_sub ih h
    convert this using 1
    ring

theorem E_Q (n : ℕ) : X ^ (n + 1) ∣ E - Q n := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := coeff_prod_one_sub_X_pow_eventually_eq ℤ m
  obtain ⟨d, hd⟩ := ((Filter.tendsto_finset_range.eventually h).and
    (Filter.eventually_ge_atTop n)).exists
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd.2
  have h2 := X_pow_dvd_iff.mp (Q_add n e) m hm
  rw [map_sub] at h2 ⊢
  rw [E, ← hd.1]
  exact h2

noncomputable def B (r : ℕ) : ℤ⟦X⟧ := ∑' j, X ^ (r * j) * A j

theorem B_dvd (r j : ℕ) : X ^ j ∣ X ^ (r * j) * A j := (X_dvd_A j).mul_left _

theorem B_succ (r : ℕ) : B (r + 1) = (1 - X ^ (r + 1)) * B r := by
  have s1 := summ (B_dvd r)
  have s2 := summ (B_dvd (r + 1))
  have s3 : Summable fun j => X ^ (r * (j + 1)) * A (j + 1) := (summable_nat_add_iff 1).mpr s1
  have h1 : B r = X ^ (r * 0) * A 0 + ∑' j, X ^ (r * (j + 1)) * A (j + 1) := s1.tsum_eq_zero_add
  have h : B (r + 1) = B r - X ^ (r + 1) * B r := by
    rw [B, s2.tsum_eq_zero_add]
    nth_rewrite 1 [h1]
    rw [B, ← s1.tsum_mul_left, add_sub_assoc, ← s3.tsum_sub (s1.mul_left _)]
    congr 1
    refine tsum_congr fun j => ?_
    have := A_succ j
    linear_combination (-X ^ (r * (j + 1))) * this
  rw [h]; ring

theorem B_Q (r : ℕ) : B r = Q r * B 0 := by
  induction r with
  | zero => simp [Q]
  | succ r ih => rw [B_succ, ih, Q, Q, prod_range_succ]; ring

theorem B_lim (r : ℕ) : X ^ r ∣ B r - 1 := by
  have h := (summ (B_dvd r)).tsum_eq_zero_add
  rw [B, h]
  simp only [mul_zero, pow_zero, A_zero, mul_one, add_sub_cancel_left]
  exact dvd_tsum' (fun n => (pow_dvd_pow X (by omega)).trans (B_dvd r (n + 1)))
    fun n => (pow_dvd_pow X (by nlinarith [Nat.zero_le (r * n)])).mul_right _

theorem eq_zero_of_dvd {F : ℤ⟦X⟧} (h : ∀ n, X ^ n ∣ F) : F = 0 := by
  ext m
  rw [X_pow_dvd_iff.mp (h (m + 1)) m (by omega), map_zero]

theorem E_B : E * B 0 = 1 := by
  rw [← sub_eq_zero]
  apply eq_zero_of_dvd
  intro n
  have h1 := ((pow_dvd_pow X (Nat.le_succ n)).trans (E_Q n)).mul_right (B 0)
  have h2 := B_lim n
  rw [B_Q] at h2
  have := dvd_add h1 h2
  convert this using 1
  ring

theorem A_E (n : ℕ) : X ^ (2 * n) ∣ A n * E - X ^ n := by
  have h := mul_dvd_mul (X_dvd_A n) ((pow_dvd_pow X (Nat.le_succ n)).trans (E_Q n))
  rwa [mul_sub, A_mul_Q, ← pow_add, ← two_mul] at h

theorem C_lim (k : ℕ) : X ^ (2 * k) ∣ E * E * C' k - X ^ k * (1 - X) := by
  have s0 := summ (C_dvd k)
  have s1 := summ (B_dvd 1)
  have h1 : X ^ (2 * k) ∣ E * C' k - X ^ k * B 1 := by
    rw [C', B, ← s0.tsum_mul_left, ← s1.tsum_mul_left,
      ← (s0.mul_left _).tsum_sub (s1.mul_left _)]
    have e : ∀ j, E * (A j * A (j + k)) - X ^ k * (X ^ (1 * j) * A j)
        = A j * (A (j + k) * E - X ^ (j + k)) := by intro j; ring
    simp only [e]
    exact dvd_tsum' (fun n => (X_dvd_A n).mul_right _)
      fun n => ((pow_dvd_pow X (by omega)).trans (A_E (n + k))).mul_left _
  have h2 : B 1 = (1 - X) * B 0 := by rw [B_Q]; simp [Q]
  have := h1.mul_left E
  convert this using 1
  rw [h2]
  linear_combination (X ^ k * (1 - X)) * E_B

theorem main_series (k : ℕ) : E * E * C' k = T' k := by
  have := rec_unique (fun k => E * E * C' k - T' k)
    (fun k => dvd_sub ((dvd_C' k).mul_left _) (T_dvd k))
    (fun k => by linear_combination E * E * C_rec k - T_rec k)
    (fun k => by
      have := dvd_sub (C_lim k) (T_lim k)
      convert this using 1
      ring) k
  exact sub_eq_zero.mp this

/-! ### coefficients of the two sides -/

theorem sign_eq (i : ℤ) : ((i.negOnePow : ℤˣ) : ℤ) = (-1) ^ i.natAbs := by
  rcases Int.even_or_odd i with h | h
  · rw [Int.negOnePow_even i h, (Int.natAbs_even.mpr h).neg_one_pow]; rfl
  · rw [Int.negOnePow_odd i h, (Int.natAbs_odd.mpr h).neg_one_pow]; rfl

theorem g_eq (i : ℤ) : g i = pentagonal i := by rw [g, pentagonal_def]

theorem natAbs_le_g (i : ℤ) : i.natAbs ≤ g i := by
  have h := two_mul_natCast_pentagonal i
  rw [← g_eq] at h
  zify
  rcases abs_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    rcases h2.eq_or_lt with h3 | h3
    · subst h3; simp
    · nlinarith
  · rw [h1]; nlinarith

theorem coeff_E (n M : ℕ) (h : n ≤ M) :
    coeff n E = ∑ i ∈ Icc (-(M : ℤ)) M, if g i = n then (-1) ^ i.natAbs else 0 := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    have hk := natAbs_le_g k
    rw [g_eq] at hk
    rw [E, coeff_pentagonalSeries_pentagonal, sum_eq_single k]
    · rw [if_pos (g_eq k)]
      simp [← sign_eq]
    · intro b _ hb
      rw [if_neg]
      rw [g_eq, pentagonal_inj]; exact hb
    · intro h1
      exact absurd (mem_Icc.mpr (by omega)) h1
  · rw [E, coeff_pentagonalSeries_eq_zero ℤ hn, sum_eq_zero]
    intro i _
    rw [if_neg]
    intro h1
    exact hn ⟨i, by rw [← g_eq, h1]⟩

theorem coeff_E_mul (F : ℤ⟦X⟧) (m M : ℕ) (h : m ≤ M) :
    coeff m (E * F) = ∑ i ∈ Icc (-(M : ℤ)) M,
      if g i ≤ m then (-1) ^ i.natAbs * coeff (m - g i) F else 0 := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ n ∈ range (m + 1), coeff n E * coeff (m - n) F =
      ∑ i ∈ Icc (-(M : ℤ)) M, if g i = n then (-1) ^ i.natAbs * coeff (m - g i) F else 0 := by
    intro n hn
    rw [coeff_E n M (by simp at hn; omega), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h2
    · rw [h2]
    · simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

theorem coeff_T (m : ℕ) : coeff m (T' 0) = rhs m := by
  have h1 : ∀ n, coeff m (t 0 n) = (if n * (n + 1) / 2 = m then (-1) ^ n else 0)
      + (if (n + 1) * (n + 1 + 1) / 2 = m then (-1) ^ (n + 1) else 0) := by
    intro n
    have : t 0 n = C ((-1) ^ n) * X ^ (n * (n + 1) / 2)
        + C ((-1) ^ (n + 1)) * X ^ ((n + 1) * (n + 1 + 1) / 2) := by
      rw [t, tri_succ]; simp; ring
    rw [this, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero, eq_comm]
  rw [T', coeff_tsum' (t_dvd 0) m (m + 1) (by omega), sum_congr rfl fun n _ => h1 n,
    sum_add_distrib, rhs]
  rcases m with _ | m
  · simp
  rw [if_neg (by omega), sum_range_succ' (n := m + 1), sum_range_succ (n := m + 1)]
  have h2 := tri_ge (m + 1)
  have h3 := tri_succ (m + 1)
  rw [if_neg (by simp), if_neg (by omega), add_zero, ← sum_add_distrib]
  rw [range_eq_Ico, sum_Ico_add' (fun n => (if n * (n + 1) / 2 = m + 1 then (-1 : ℤ) ^ n else 0)
      + (if n * (n + 1) / 2 = m + 1 then (-1) ^ n else 0))]
  refine sum_congr (by ext x; simp) fun k _ => ?_
  split_ifs <;> ring

theorem full_sum (m : ℕ) :
    c m 0 + ∑ x ∈ pairs m, (-1) ^ (x.1 + x.2).natAbs * c (m - (g x.1 + g x.2)) 0 = rhs m := by
  have h := congrArg (coeff m) (main_series 0)
  rw [coeff_T, mul_assoc, coeff_E_mul _ m m le_rfl] at h
  rw [← h]
  have h1 : ∀ i ∈ Icc (-(m : ℤ)) m,
      (if g i ≤ m then (-1) ^ i.natAbs * coeff (m - g i) (E * C' 0) else 0) =
      ∑ j ∈ Icc (-(m : ℤ)) m, if g i + g j ≤ m then
        (-1) ^ (i + j).natAbs * c (m - (g i + g j)) 0 else 0 := by
    intro i _
    split_ifs with hi
    · rw [coeff_E_mul _ (m - g i) m (by omega), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : g i + g j ≤ m
      · rw [if_pos hj, if_pos (by omega), coeff_C', ← mul_assoc, Nat.sub_sub, ← sign_eq,
          ← sign_eq, ← sign_eq, Int.negOnePow_add]
        push_cast
        rfl
      · rw [if_neg hj, if_neg (by omega), mul_zero]
    · rw [sum_eq_zero]
      intro j _
      rw [if_neg (by omega)]
  have g0 : g 0 = 0 := by simp [g]
  rw [sum_congr rfl h1, ← sum_product', ← sum_filter]
  have h2 : (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter (fun x => g x.1 + g x.2 ≤ m)
      = insert (0, 0) (pairs m) := by
    ext x
    simp only [pairs, mem_filter, mem_insert, mem_product, mem_Icc]
    constructor
    · intro hx
      by_cases h0 : x = (0, 0)
      · exact Or.inl h0
      · exact Or.inr ⟨hx.1, h0, hx.2⟩
    · rintro (rfl | hx)
      · simp [g0]
      · exact ⟨hx.1, hx.2.2⟩
  rw [h2, sum_insert (by simp [pairs])]
  simp [g0]

theorem rec_c : Recurrence (fun m => c m 0) := fun m => by
  have := full_sum m
  simp only
  linarith

theorem rec_det (a : ℕ → ℤ) (h : Recurrence a) (m : ℕ) : a m = c m 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hc := rec_c m
    simp only at hc
    rw [h m, hc]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [ih]
    simp only [pairs, mem_filter, ne_eq, Prod.ext_iff] at hx
    have h1 := natAbs_le_g x.1
    have h2 := natAbs_le_g x.2
    have h3 : ¬ (x.1 = 0 ∧ x.2 = 0) := hx.2.1
    have h4 := hx.2.2
    omega

theorem asker (m k : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    c m k = c (m - 1) ((k : ℤ) - 1) + c (m - k) k
        - (if k + 1 ≤ m then c (m - k - 1) ((k : ℤ) + 1) else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := congrArg (coeff (m + 1)) (C_rec k)
  rw [coeff_succ_X_mul, sub_mul, one_mul, map_add, map_sub, coeff_X_pow_mul',
    coeff_X_pow_mul', if_pos hm] at h
  simp only [coeff_C'] at h
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Nat.sub_sub, show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) + 1 = (k + 2 : ℕ) by push_cast; ring, h]
  ring

/-! ### pairs of partitions -/

theorem c_pairs (m : ℕ) (k : ℤ) : c m k = ∑ a ∈ antidiagonal m,
    ∑ P : Nat.Partition a.1, ∑ Q : Nat.Partition a.2,
      if (Q.parts.card : ℤ) - P.parts.card = k then 1 else 0 := by
  rw [c, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a ha => ?_
  simp only [p, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  have h1 := card_le P
  simp only [mem_range] at ha
  rw [sum_eq_single P.parts.card]
  · simp only [if_true, one_mul]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  · intro b _ hb
    rw [if_neg (by omega), zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem c_symm (m : ℕ) (k : ℤ) : c m (-k) = c m k := by
  rw [c_pairs, c_pairs, ← Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun a _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> omega

theorem c_zero (m : ℕ) (k : ℤ) (h : (m : ℤ) < |k|) : c m k = 0 := by
  rw [c_pairs]
  refine sum_eq_zero fun a ha => sum_eq_zero fun P _ => sum_eq_zero fun Q _ => ?_
  have h1 := card_le P
  have h2 := card_le Q
  have h3 := mem_antidiagonal.mp ha
  rw [if_neg]
  intro h4
  rcases abs_cases k with h5 | h5 <;> omega

/-! ### the product -/

section product
variable {R : Type} [CommRing R]

noncomputable def fac (x : R) (n : ℕ) : R⟦X⟧ := invOfUnit (1 - C x * X ^ n) 1

theorem fac_mul (x : R) (n : ℕ) (hn : n ≠ 0) : (1 - C x * X ^ n) * fac x n = 1 := by
  apply mul_invOfUnit
  simp [hn]

theorem fac_dvd (x : R) (n : ℕ) (hn : n ≠ 0) : X ^ n ∣ fac x n - 1 :=
  ⟨C x * fac x n, by linear_combination fac_mul x n hn⟩

noncomputable def Z (x : R) : R⟦X⟧ := Nat.Partition.genFun fun _ c => x ^ c

theorem coeff_Z (x : R) (m : ℕ) : coeff m (Z x) = ∑ P : Nat.Partition m, x ^ P.parts.card := by
  rw [Z, Nat.Partition.coeff_genFun]
  refine sum_congr rfl fun P _ => ?_
  rw [Finsupp.prod, prod_pow_eq_pow_sum]
  congr 1
  simp

theorem prod_stable (x : R) (m N : ℕ) (h : m ≤ N) :
    coeff m (∏ n ∈ range N, fac x (n + 1)) = coeff m (∏ n ∈ range m, fac x (n + 1)) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih, prod_range_succ, ← sub_eq_zero, ← map_sub]
    have h1 := (fac_dvd x (N + 1) (by omega)).mul_left (∏ n ∈ range N, fac x (n + 1))
    rw [mul_sub, mul_one] at h1
    exact X_pow_dvd_iff.mp h1 m (by omega)

theorem coeff_prod_fac (x : R) (m N : ℕ) (h : m ≤ N) :
    coeff m (∏ n ∈ Icc 1 N, fac x n) = ∑ P : Nat.Partition m, x ^ P.parts.card := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_genFun (fun _ c => x ^ c : ℕ → ℕ → R)
  have h2 : ∀ i : ℕ, (1 : R⟦X⟧) + ∑' j : ℕ, x ^ (j + 1) • X ^ ((i + 1) * (j + 1)) = fac x (i + 1) := by
    intro i
    have s := Nat.Partition.summable_genFun_term (fun _ c => x ^ c : ℕ → ℕ → R) i
    have s2 := s.tsum_eq_zero_add
    have s3 : ∑' j : ℕ, x ^ (j + 1 + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1 + 1)) =
        C x * X ^ (i + 1) * ∑' j : ℕ, x ^ (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      rw [← s.tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [smul_eq_C_mul, map_pow]
      ring
    simp only [s3] at s2
    have s4 : x ^ (0 + 1) • (X : R⟦X⟧) ^ ((i + 1) * (0 + 1)) = C x * X ^ (i + 1) := by
      simp [smul_eq_C_mul]
    rw [s4] at s2
    have h3 := fac_mul x (i + 1) (by omega)
    generalize (∑' j : ℕ, x ^ (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = S at s2 ⊢
    linear_combination (- (1 + S)) * h3 + fac x (i + 1) * s2
  simp only [h2] at h1
  have h3 := h1.tendsto_prod_nat
  rw [WithPiTopology.tendsto_iff_coeff_tendsto] at h3
  have h4 := h3 m
  rw [nhds_discrete, Filter.tendsto_pure] at h4
  obtain ⟨M, hM, hM2⟩ := (h4.and (Filter.eventually_ge_atTop m)).exists
  rw [← coeff_Z, Z, ← hM, prod_stable x m M hM2, ← prod_stable x m N h]
  congr 1
  rw [range_eq_Ico, prod_Ico_add' (fun n => fac x n)]
  rfl

end product

/-- the coefficient of `x^k` as an additive map -/
noncomputable def ev (k : ℤ) : LaurentPolynomial ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.coeff k) fun _ _ => rfl

theorem ev_T (k n : ℤ) : ev k (LaurentPolynomial.T n) = if n = k then 1 else 0 :=
  LaurentPolynomial.T_apply k n

theorem product_c (m N : ℕ) (k : ℤ) (h : m ≤ N) :
    (coeff m (∏ n ∈ Icc 1 N, (factor 1 n * factor (-1) n))).coeff k = c m k := by
  have e : ∀ s n, factor s n = fac (LaurentPolynomial.T s) n := fun _ _ => rfl
  simp only [e]
  rw [prod_mul_distrib, mul_comm, coeff_mul, c_pairs]
  change ev k _ = _
  rw [map_sum]
  refine sum_congr rfl fun a ha => ?_
  have h3 := mem_antidiagonal.mp ha
  rw [coeff_prod_fac _ _ N (by omega), coeff_prod_fac _ _ N (by omega), sum_mul_sum, map_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun Q _ => ?_
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, ev_T]
  congr 1
  apply propext
  constructor <;> intro h <;> omega

end MO140378

theorem OMA.solution : type_of% @OMA.S_mo_140378_c2.main :=
  ⟨MO140378.rec_c, MO140378.rec_det, MO140378.asker, MO140378.c_symm, MO140378.c_zero, MO140378.product_c⟩
