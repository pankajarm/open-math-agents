import OMAStatements.S_mo_328751
import Mathlib
-- Credit: @pankajarm

namespace OMA.X328751

open OMA.S_mo_328751

theorem ri_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    radicalInverse b n = ((n % b : ℕ) : ℝ) / (b : ℝ) + radicalInverse b (n / b) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [radicalInverse]; simp [hb]
    rw [radicalInverse]; simp
  · rw [radicalInverse]; simp [hb, hn.ne']

theorem ri_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  rw [radicalInverse]; simp

theorem ds_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [digitSum]; simp [hb]
    rw [digitSum]; simp
  · rw [digitSum]; simp [hb, hn.ne']

/-- digit reversal on `j` digits -/
def rev (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => (t % b) * b ^ j + rev b j (t / b)

theorem rev_lt {b : ℕ} (hb : 2 ≤ b) (j t : ℕ) : rev b j t < b ^ j := by
  induction j generalizing t with
  | zero => simp [rev]
  | succ j ih =>
    simp only [rev]
    have h1 := ih (t / b)
    have h2 : t % b < b := Nat.mod_lt _ (by omega)
    have h3 : (t % b) * b ^ j + b ^ j ≤ b ^ (j + 1) := by
      rw [pow_succ]; nlinarith
    omega

theorem rev_inj {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    ∀ t₁ t₂, t₁ < b ^ j → t₂ < b ^ j → rev b j t₁ = rev b j t₂ → t₁ = t₂ := by
  induction j with
  | zero => intro t₁ t₂ h1 h2 _; simp at h1 h2; omega
  | succ j ih =>
    intro t₁ t₂ h1 h2 h
    simp only [rev] at h
    have hp : 0 < b ^ j := by positivity
    have e1 := rev_lt hb j (t₁ / b)
    have e2 := rev_lt hb j (t₂ / b)
    have hm : t₁ % b = t₂ % b := by
      have : (t₁ % b * b ^ j + rev b j (t₁ / b)) / b ^ j =
          (t₂ % b * b ^ j + rev b j (t₂ / b)) / b ^ j := by rw [h]
      have a1 : (t₁ % b * b ^ j + rev b j (t₁ / b)) / b ^ j = t₁ % b := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt e1]; simp
      have a2 : (t₂ % b * b ^ j + rev b j (t₂ / b)) / b ^ j = t₂ % b := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt e2]; simp
      omega
    rw [hm] at h
    have hd : t₁ / b = t₂ / b := by
      refine ih _ _ ?_ ?_ (by omega)
      · rw [pow_succ] at h1; exact Nat.div_lt_of_lt_mul (by linarith)
      · rw [pow_succ] at h2; exact Nat.div_lt_of_lt_mul (by linarith)
    rw [← Nat.div_add_mod t₁ b, ← Nat.div_add_mod t₂ b, hd, hm]

theorem ri_rev {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    ∀ t, t < b ^ j → radicalInverse b t = (rev b j t : ℝ) / ((b : ℝ) ^ j) := by
  induction j with
  | zero =>
    intro t ht
    simp at ht; subst ht
    rw [radicalInverse]; simp [rev]
  | succ j ih =>
    intro t ht
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [ri_eq hb, ih (t / b) (by rw [pow_succ] at ht; exact Nat.div_lt_of_lt_mul (by linarith))]
    simp only [rev]
    push_cast
    field_simp
    ring

theorem ri_shift {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    ∀ q t, t < b ^ j →
      radicalInverse b (q * b ^ j + t) = radicalInverse b t + radicalInverse b q / ((b : ℝ) ^ j) := by
  induction j with
  | zero => intro q t ht; simp at ht; subst ht; rw [ri_zero]; simp
  | succ j ih =>
    intro q t ht
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hb0 : 0 < b := by omega
    have htb : t / b < b ^ j := by
      rw [pow_succ] at ht; exact Nat.div_lt_of_lt_mul (by linarith)
    have e1 : (q * b ^ (j + 1) + t) % b = t % b := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    have e2 : (q * b ^ (j + 1) + t) / b = q * b ^ j + t / b := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.add_comm]
    rw [ri_eq hb (q * b ^ (j + 1) + t), e1, e2, ih q _ htb, ri_eq hb t]
    rw [pow_succ]
    field_simp
    ring

theorem ri_nonneg {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : 0 ≤ radicalInverse b n := by
  have hn : n < b ^ n := Nat.lt_pow_self (by omega)
  rw [ri_rev hb n n hn]; positivity

theorem ri_lt_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : radicalInverse b n < 1 := by
  have hn : n < b ^ n := Nat.lt_pow_self (by omega)
  rw [ri_rev hb n n hn]
  have hbpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  rw [div_lt_one hbpos]
  exact_mod_cast rev_lt hb n n

theorem ri_inj {b : ℕ} (hb : 2 ≤ b) : Function.Injective (radicalInverse b) := by
  intro n m h
  have hn : n < b ^ (n + m) := lt_of_lt_of_le (Nat.lt_pow_self (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hm : m < b ^ (n + m) := lt_of_lt_of_le (Nat.lt_pow_self (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega))
  rw [ri_rev hb _ n hn, ri_rev hb _ m hm] at h
  have hbpos : (0 : ℝ) < (b : ℝ) ^ (n + m) := by positivity
  rw [div_left_inj' hbpos.ne'] at h
  exact rev_inj hb _ n m hn hm (by exact_mod_cast h)

theorem rev_image {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    (Finset.range (b ^ j)).image (rev b j) = Finset.range (b ^ j) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨t, _, rfl⟩ := hx
    exact rev_lt hb j t
  · rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact rev_inj hb j x y (by simpa using hx) (by simpa using hy) hxy


theorem ds_top {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    ∀ d R, d < b → R < b ^ j → digitSum b (d * b ^ j + R) = d + digitSum b R := by
  have hb0 : 0 < b := by omega
  have hds0 : digitSum b 0 = 0 := by rw [digitSum]; simp
  induction j with
  | zero =>
    intro d R hd hR
    simp at hR; subst hR
    rw [ds_eq hb]; simp [Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, hds0]
  | succ j ih =>
    intro d R hd hR
    have hRb : R / b < b ^ j := by
      rw [pow_succ] at hR; exact Nat.div_lt_of_lt_mul (by linarith)
    have e1 : (d * b ^ (j + 1) + R) % b = R % b := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    have e2 : (d * b ^ (j + 1) + R) / b = d * b ^ j + R / b := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.add_comm]
    rw [ds_eq hb, e1, e2, ih d _ hd hRb, ds_eq hb R]
    ring

theorem ds_bound {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : ∀ N, N < b ^ m → digitSum b N ≤ (b - 1) * m := by
  have hb0 : 0 < b := by omega
  induction m with
  | zero => intro N hN; simp at hN; subst hN; rw [digitSum]; simp
  | succ m ih =>
    intro N hN
    have h1 : N / b < b ^ m := by
      rw [pow_succ] at hN; exact Nat.div_lt_of_lt_mul (by linarith)
    have h2 : N % b < b := Nat.mod_lt _ hb0
    rw [ds_eq hb]
    have := ih _ h1
    rw [Nat.mul_succ]
    omega

theorem boxCount_one (N : ℕ) (f : ℕ → ℝ) (u : Fin 1 → ℝ) :
    (boxCount (fun n : Fin N => fun _ : Fin 1 => f n.val) u : ℝ) =
      ∑ n ∈ Finset.range N, (if f n < u 0 then (1 : ℝ) else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => if f n < u 0 then (1 : ℝ) else 0)]
  simp only [boxCount]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have : (∀ i : Fin 1, f n.val < u i) ↔ f n.val < u 0 := by
    constructor
    · intro h; exact h 0
    · intro h i; rw [Subsingleton.elim i 0]; exact h
  by_cases hh : f n.val < u 0
  · rw [if_pos hh, if_pos (this.2 hh)]
  · rw [if_neg hh, if_neg (fun h => hh (this.1 h))]

theorem disc_mem_le (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) (E : ℝ)
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      |(∑ n ∈ Finset.range N, (if f n < v then (1 : ℝ) else 0)) - N * v| ≤ E) :
    ∀ d ∈ { d : ℝ | ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      d = |(boxCount (fun n : Fin N => fun _ : Fin 1 => f n.val) u : ℝ) / (N : ℝ) -
        ∏ i : Fin 1, u i| }, d ≤ E / N := by
  rintro d ⟨u, hu, rfl⟩
  rw [boxCount_one, Fin.prod_univ_one]
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h (u 0) (hu 0).1 (hu 0).2
  have e : (∑ n ∈ Finset.range N, (if f n < u 0 then (1 : ℝ) else 0)) / N - u 0 =
      ((∑ n ∈ Finset.range N, (if f n < u 0 then (1 : ℝ) else 0)) - N * u 0) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hNp]
  exact div_le_div_of_nonneg_right h1 hNp.le

theorem disc_le (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) (E : ℝ)
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      |(∑ n ∈ Finset.range N, (if f n < v then (1 : ℝ) else 0)) - N * v| ≤ E) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => f n.val) ≤ E / N := by
  unfold starDiscrepancy
  refine csSup_le ⟨_, ⟨fun _ => 0, fun _ => ⟨le_refl _, zero_le_one⟩, rfl⟩⟩ ?_
  exact disc_mem_le N hN f E h

theorem ceil_count (M : ℕ) (hM : 1 ≤ M) (δ v : ℝ) (hv : (M : ℝ) * (v - δ) ≤ M) :
    (∑ k ∈ Finset.range M, (if (k : ℝ) / M + δ < v then (1 : ℝ) else 0)) =
      (⌈(M : ℝ) * (v - δ)⌉₊ : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.sum_boole]
  congr 1
  have hc : ⌈(M : ℝ) * (v - δ)⌉₊ ≤ M := Nat.ceil_le.2 hv
  have : Finset.filter (fun k : ℕ => (k : ℝ) / M + δ < v) (Finset.range M) =
      Finset.range ⌈(M : ℝ) * (v - δ)⌉₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have e : (k : ℝ) / M + δ < v ↔ (k : ℝ) < M * (v - δ) := by
      rw [← lt_sub_iff_add_lt, div_lt_iff₀ hMp, mul_comm]
    rw [e, ← Nat.lt_ceil]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [this, Finset.card_range]

theorem ceil_err (y w : ℝ) (hw : 0 ≤ w) (h1 : y ≤ w) (h2 : w < y + 1) :
    |(⌈y⌉₊ : ℝ) - w| ≤ 1 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [Nat.ceil_eq_zero.2 hy]
    rw [abs_le]; constructor <;> push_cast <;> linarith
  · have a1 := Nat.le_ceil y
    have a2 := Nat.ceil_lt_add_one hy.le
    rw [abs_le]; constructor <;> linarith

theorem disc_exact (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ)
    (h : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (∑ n ∈ Finset.range N, (if f n < v then (1 : ℝ) else 0)) = (⌈(N : ℝ) * v⌉₊ : ℝ)) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => f n.val) = 1 / N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      |(∑ n ∈ Finset.range N, (if f n < v then (1 : ℝ) else 0)) - N * v| ≤ 1 := by
    intro v h0 h1
    rw [h v h0 h1]
    exact ceil_err _ _ (by positivity) le_rfl (by linarith)
  apply le_antisymm (disc_le N hN f 1 hE)
  have hmem := disc_mem_le N hN f 1 hE
  have hbdd : BddAbove { d : ℝ | ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      d = |(boxCount (fun n : Fin N => fun _ : Fin 1 => f n.val) u : ℝ) / (N : ℝ) -
        ∏ i : Fin 1, u i| } := ⟨_, hmem⟩
  unfold starDiscrepancy
  by_contra hlt
  push Not at hlt
  set S := sSup { d : ℝ | ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      d = |(boxCount (fun n : Fin N => fun _ : Fin 1 => f n.val) u : ℝ) / (N : ℝ) -
        ∏ i : Fin 1, u i| } with hS
  have hS0 : 0 ≤ S := le_csSup hbdd ⟨fun _ => 0, fun _ => ⟨le_refl _, zero_le_one⟩, by
    rw [boxCount_one, Fin.prod_univ_one]
    have := h 0 le_rfl zero_le_one
    rw [this]; simp⟩
  set v := (1 / N - S) / 2 with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have hv1 : v < 1 / N := by rw [hv]; linarith
  have hN1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNp]; exact_mod_cast hN
  have hc : ⌈(N : ℝ) * v⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · simp; positivity
    · have : (N : ℝ) * v < N * (1 / N) := mul_lt_mul_of_pos_left hv1 hNp
      rw [mul_one_div_cancel hNp.ne'] at this
      push_cast; linarith
  have hin : 1 / (N : ℝ) - v ≤ S := by
    apply le_csSup hbdd
    refine ⟨fun _ => v, fun _ => ⟨hv0.le, by linarith⟩, ?_⟩
    rw [boxCount_one, Fin.prod_univ_one, h v hv0.le (by linarith), hc]
    simp only [Nat.cast_one]
    rw [abs_of_nonneg (by linarith)]
  rw [hv] at hin
  linarith


theorem rev_sum {b : ℕ} (hb : 2 ≤ b) (j : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range (b ^ j), g (rev b j t) = ∑ k ∈ Finset.range (b ^ j), g k := by
  conv_rhs => rw [← rev_image hb j]
  rw [Finset.sum_image]
  intro x hx y hy hxy
  exact rev_inj hb j x y (by simpa using hx) (by simpa using hy) hxy

theorem ri_count {b : ℕ} (hb : 2 ≤ b) (j q : ℕ) (v : ℝ) (hv : v ≤ 1) :
    (∑ t ∈ Finset.range (b ^ j),
      (if radicalInverse b (q * b ^ j + t) < v then (1 : ℝ) else 0)) =
      (⌈((b ^ j : ℕ) : ℝ) * (v - radicalInverse b q / ((b : ℝ) ^ j))⌉₊ : ℝ) := by
  have hM : 1 ≤ b ^ j := Nat.one_le_pow _ _ (by omega)
  have e : ∀ t ∈ Finset.range (b ^ j),
      (if radicalInverse b (q * b ^ j + t) < v then (1 : ℝ) else 0) =
      (fun k : ℕ => if (k : ℝ) / ((b ^ j : ℕ) : ℝ) + radicalInverse b q / ((b : ℝ) ^ j) < v
        then (1 : ℝ) else 0) (rev b j t) := by
    intro t ht
    rw [ri_shift hb j q t (by simpa using ht), ri_rev hb j t (by simpa using ht)]
    push_cast
    rfl
  rw [Finset.sum_congr rfl e]
  refine (rev_sum hb j (fun k : ℕ => if (k : ℝ) / ((b ^ j : ℕ) : ℝ) +
    radicalInverse b q / ((b : ℝ) ^ j) < v then (1 : ℝ) else 0)).trans ?_
  rw [ceil_count _ hM]
  have h0 := ri_nonneg hb q
  have hbp : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  have : 0 ≤ radicalInverse b q / ((b : ℝ) ^ j) := by positivity
  have hMp : (0 : ℝ) < ((b ^ j : ℕ) : ℝ) := by exact_mod_cast (show 0 < b ^ j by omega)
  nlinarith

/-- error functional -/
noncomputable def F (b : ℕ) (v : ℝ) (A L : ℕ) : ℝ :=
  ∑ t ∈ Finset.range L, ((if radicalInverse b (A + t) < v then (1 : ℝ) else 0) - v)

theorem F_eq (b : ℕ) (v : ℝ) (A L : ℕ) :
    F b v A L = (∑ t ∈ Finset.range L, (if radicalInverse b (A + t) < v then (1 : ℝ) else 0))
      - L * v := by
  unfold F
  rw [Finset.sum_sub_distrib]
  simp

theorem F_block {b : ℕ} (hb : 2 ≤ b) (j q : ℕ) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1) :
    |F b v (q * b ^ j) (b ^ j)| ≤ 1 := by
  rw [F_eq, ri_count hb j q v hv]
  have h0 := ri_nonneg hb q
  have h1 := ri_lt_one hb q
  have hbp : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  push_cast
  apply ceil_err _ _ (by positivity)
  · have : 0 ≤ (b : ℝ) ^ j * (radicalInverse b q / (b : ℝ) ^ j) := by positivity
    nlinarith
  · have : (b : ℝ) ^ j * (radicalInverse b q / (b : ℝ) ^ j) = radicalInverse b q := by
      field_simp
    nlinarith

theorem F_add (b : ℕ) (v : ℝ) (A L₁ L₂ : ℕ) :
    F b v A (L₁ + L₂) = F b v A L₁ + F b v (A + L₁) L₂ := by
  unfold F
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Nat.add_assoc]

theorem F_blocks (b : ℕ) (v : ℝ) (A M d : ℕ) :
    F b v A (M * d) = ∑ e ∈ Finset.range d, F b v (A + e * M) M := by
  induction d with
  | zero => simp [F]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, F_add, Nat.mul_comm M d]

theorem F_top {b : ℕ} (hb : 2 ≤ b) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1) (j : ℕ) :
    ∀ Q R, R < b ^ j → |F b v (Q * b ^ j) R| ≤ digitSum b R := by
  have hb0 : 0 < b := by omega
  induction j with
  | zero =>
    intro Q R hR
    simp at hR; subst hR
    simp [F]
  | succ j ih =>
    intro Q R hR
    have hp : 0 < b ^ j := by positivity
    set d := R / b ^ j with hd
    set R' := R % b ^ j with hR'
    have hdb : d < b := by
      rw [hd]; apply Nat.div_lt_of_lt_mul; rw [← pow_succ]; exact hR
    have hR'lt : R' < b ^ j := Nat.mod_lt _ hp
    have hRe : R = b ^ j * d + R' := (Nat.div_add_mod R (b ^ j)).symm
    have hds : digitSum b R = d + digitSum b R' := by
      rw [hRe, Nat.mul_comm]; exact ds_top hb j d R' hdb hR'lt
    rw [hds, hRe, F_add, F_blocks]
    have h1 : |∑ e ∈ Finset.range d, F b v (Q * b ^ (j + 1) + e * b ^ j) (b ^ j)| ≤ d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ e ∈ Finset.range d, |F b v (Q * b ^ (j + 1) + e * b ^ j) (b ^ j)| ≤ 1 := by
        intro e _
        have : Q * b ^ (j + 1) + e * b ^ j = (Q * b + e) * b ^ j := by ring
        rw [this]
        exact F_block hb j _ v hv0 hv
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have h2 : |F b v (Q * b ^ (j + 1) + b ^ j * d) R'| ≤ digitSum b R' := by
      have : Q * b ^ (j + 1) + b ^ j * d = (Q * b + d) * b ^ j := by ring
      rw [this]
      exact ih _ _ hR'lt
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

theorem part3 (b N : ℕ) (hb : 2 ≤ b) (hN : 1 ≤ N) :
    starDiscrepancy (fun n : Fin N => haltonSeq 1 (fun _ => b) n.val) ≤
      (digitSum b N : ℝ) / (N : ℝ) := by
  apply disc_le N hN (fun n => radicalInverse b n)
  intro v hv0 hv1
  have hNl : N < b ^ N := Nat.lt_pow_self (by omega)
  have := F_top hb v hv0 hv1 N 0 N hNl
  rw [F_eq] at this
  simpa using this

theorem part4 (b k : ℕ) (hb : 2 ≤ b) :
    starDiscrepancy (fun n : Fin (b ^ k) => haltonSeq 1 (fun _ => b) n.val) =
      1 / ((b ^ k : ℕ) : ℝ) := by
  apply disc_exact (b ^ k) (Nat.one_le_pow _ _ (by omega)) (fun n => radicalInverse b n)
  intro v hv0 hv1
  have := ri_count hb k 0 v hv1
  simp only [zero_mul, zero_add, ri_zero, zero_div, sub_zero] at this
  exact this

theorem part5 (N : ℕ) (hN : 1 ≤ N) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => (n.val : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
  apply disc_exact N hN (fun n => (n : ℝ) / (N : ℝ))
  intro v hv0 hv1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have := ceil_count N hN 0 v (by rw [sub_zero]; nlinarith)
  simp only [add_zero, sub_zero] at this
  exact this


theorem net_iff {b : ℕ} (hb : 2 ≤ b) (r K a c t₀ : ℕ) (ht₀ : t₀ < b ^ K)
    (hrev : rev b K t₀ = c) (n : ℕ) :
    ((a : ℝ) / (b : ℝ) ^ r ≤ (n : ℝ) / (b : ℝ) ^ (r + K) ∧
      (n : ℝ) / (b : ℝ) ^ (r + K) < ((a : ℝ) + 1) / (b : ℝ) ^ r ∧
      (c : ℝ) / (b : ℝ) ^ K ≤ radicalInverse b n ∧
      radicalInverse b n < ((c : ℝ) + 1) / (b : ℝ) ^ K) ↔ n = a * b ^ K + t₀ := by
  have Bp : (0 : ℝ) < (b : ℝ) ^ K := by positivity
  have Brp : (0 : ℝ) < (b : ℝ) ^ r := by positivity
  have BBp : (0 : ℝ) < (b : ℝ) ^ r * (b : ℝ) ^ K := by positivity
  have ea : (a : ℝ) / (b : ℝ) ^ r = (a * (b : ℝ) ^ K) / ((b : ℝ) ^ r * (b : ℝ) ^ K) := by
    field_simp
  have ea1 : ((a : ℝ) + 1) / (b : ℝ) ^ r =
      (((a : ℝ) + 1) * (b : ℝ) ^ K) / ((b : ℝ) ^ r * (b : ℝ) ^ K) := by
    field_simp
  rw [pow_add, ea, ea1, div_le_div_iff_of_pos_right BBp, div_lt_div_iff_of_pos_right BBp]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have n1 : a * b ^ K ≤ n := by exact_mod_cast h1
    have n2 : n < (a + 1) * b ^ K := by exact_mod_cast h2
    obtain ⟨t, rfl⟩ : ∃ t, n = a * b ^ K + t := ⟨n - a * b ^ K, by omega⟩
    have ht : t < b ^ K := by rw [Nat.add_mul] at n2; omega
    rw [ri_shift hb K a t ht, ri_rev hb K t ht, ← add_div,
      div_le_div_iff_of_pos_right Bp] at h3
    rw [ri_shift hb K a t ht, ri_rev hb K t ht, ← add_div,
      div_lt_div_iff_of_pos_right Bp] at h4
    have p0 := ri_nonneg hb a
    have p1 := ri_lt_one hb a
    have q1 : (rev b K t : ℝ) < c + 1 := by linarith
    have q2 : (c : ℝ) < rev b K t + 1 := by linarith
    have q1' : rev b K t < c + 1 := by exact_mod_cast q1
    have q2' : c < rev b K t + 1 := by exact_mod_cast q2
    have : t = t₀ := rev_inj hb K t t₀ ht ht₀ (by omega)
    rw [this]
  · rintro rfl
    have p0 := ri_nonneg hb a
    have p1 := ri_lt_one hb a
    have ht' : (t₀ : ℝ) < (b : ℝ) ^ K := by exact_mod_cast ht₀
    rw [ri_shift hb K a t₀ ht₀, ri_rev hb K t₀ ht₀, ← add_div, hrev,
      div_le_div_iff_of_pos_right Bp, div_lt_div_iff_of_pos_right Bp]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem part6 (b k r a c : ℕ) (hb : 2 ≤ b) (hrk : r ≤ k) (ha : a < b ^ r) (hc : c < b ^ (k - r)) :
    ∃! n : Fin (b ^ k),
        (a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
        hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
        (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
        hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = r + K := ⟨k - r, by omega⟩
  have hKe : r + K - r = K := by omega
  rw [hKe] at hc ⊢
  obtain ⟨t₀, ht₀, hrev⟩ : ∃ t₀, t₀ < b ^ K ∧ rev b K t₀ = c := by
    have : c ∈ (Finset.range (b ^ K)).image (rev b K) := by
      rw [rev_image hb]; simpa using hc
    simpa using this
  have hlt : a * b ^ K + t₀ < b ^ (r + K) := by
    rw [pow_add]
    have : (a + 1) * b ^ K ≤ b ^ r * b ^ K := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul] at this
    omega
  have hiff := net_iff hb r K a c t₀ ht₀ hrev
  have h0 : ∀ n : Fin (b ^ (r + K)), hammersley2D b (b ^ (r + K)) n 0 =
      (n.val : ℝ) / (b : ℝ) ^ (r + K) := by
    intro n; simp [hammersley2D]
  have h1 : ∀ n : Fin (b ^ (r + K)), hammersley2D b (b ^ (r + K)) n 1 =
      radicalInverse b n.val := by
    intro n; simp [hammersley2D]
  refine ⟨⟨a * b ^ K + t₀, hlt⟩, ?_, ?_⟩
  · show _ ∧ _
    rw [h0, h1]
    have := (hiff (a * b ^ K + t₀)).2 rfl
    push_cast at this ⊢
    exact this
  · intro n hn
    rw [h0, h1] at hn
    push_cast at hn
    apply Fin.ext
    exact (hiff _).1 hn

theorem boxCount_perm {s N : ℕ} (pts : Fin N → Fin s → ℝ) (σ : Equiv.Perm (Fin N))
    (u : Fin s → ℝ) : boxCount (pts ∘ σ) u = boxCount pts u := by
  unfold boxCount
  exact Finset.card_equiv σ (by intro i; simp)

end OMA.X328751

open OMA.S_mo_328751 in
theorem OMA.solution : type_of% @OMA.S_mo_328751.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s bases hs hb
    refine ⟨fun n i => ⟨OMA.X328751.ri_nonneg (hb i) n, OMA.X328751.ri_lt_one (hb i) n⟩, ?_⟩
    intro n m h
    have := congrFun h ⟨0, hs⟩
    exact OMA.X328751.ri_inj (hb _) this
  · intro s N pts σ
    unfold starDiscrepancy
    simp only [OMA.X328751.boxCount_perm]
  · intro b N hb hN
    exact ⟨OMA.X328751.part3 b N hb hN, fun m hm => OMA.X328751.ds_bound hb m N hm⟩
  · intro b k hb
    exact OMA.X328751.part4 b k hb
  · intro N hN
    exact OMA.X328751.part5 N hN
  · intro b k r a c hb hrk ha hc
    exact OMA.X328751.part6 b k r a c hb hrk ha hc
