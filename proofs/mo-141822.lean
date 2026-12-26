import OMAStatements.S_mo_141822
import Mathlib

open Real OMA.S_mo_141822

namespace OMA_H_S

noncomputable def L (d : ℕ) : ℝ := logb 10 d

lemma L1 : L 1 = 0 := by simp [L]
lemma L10 : L 10 = 1 := by
  unfold L; exact_mod_cast logb_self_eq_one (by norm_num : (1:ℝ) < 10)
lemma Lmono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b := by
  unfold L
  exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast h)
lemma Llt {a b : ℕ} (ha : 0 < a) (h : a < b) : L a < L b := by
  unfold L
  exact logb_lt_logb (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast h)
lemma Lnn {a : ℕ} (ha : 0 < a) : 0 ≤ L a := by
  rw [← L1]; exact Lmono one_pos ha

lemma leads_of (d : ℕ) (hd : Digit d) (y : ℝ) (k : ℤ) (h1 : k + L d ≤ y) (h2 : y < k + L (d+1)) :
    Leads d ((10:ℝ) ^ y) := by
  refine ⟨hd, rpow_pos_of_pos (by norm_num) _, k, ?_⟩
  rw [logb_rpow (by norm_num) (by norm_num)]
  exact ⟨h1, h2⟩

lemma mono_of (y : ℕ → ℝ) (h : ∀ i : ℕ, (i:ℝ) ≤ y i ∧ y i < i + 1) :
    StrictMono (fun i => (10:ℝ) ^ y i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply rpow_lt_rpow_of_exponent_lt (by norm_num)
  have := (h (i+1)).1
  push_cast at this
  linarith [(h i).2]

lemma range_y {d : ℕ} (hd : Digit d) (i : ℕ) (y : ℝ) (h1 : (i:ℤ) + L d ≤ y)
    (h2 : y < (i:ℤ) + L (d+1)) : (i:ℝ) ≤ y ∧ y < i + 1 := by
  have a := Lnn (a := d) hd.1
  have b : L (d+1) ≤ 1 := by
    rw [← L10]; exact Lmono (by omega) (by have := hd.2; omega)
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

lemma width (d : ℕ) (hd : Digit d) : 1 ≤ 22 * (L (d+1) - L d) := by
  have h9 : 1 ≤ 22 * (L 10 - L 9) := by
    have h : (10:ℝ) * 9^22 ≤ 10^22 := by norm_num
    have := logb_le_logb_of_le (b := 10) (by norm_num) (by positivity) h
    rw [logb_mul (by norm_num) (by positivity), logb_pow, logb_pow,
      logb_self_eq_one (by norm_num)] at this
    rw [L10]; unfold L; push_cast at this ⊢; linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have : L 10 - L 9 ≤ L (d+1) - L d := by
    unfold L
    rw [← logb_div (by norm_num) (by norm_num), ← logb_div (by positivity) hd0.ne']
    apply logb_le_logb_of_le (by norm_num) (by norm_num)
    push_cast
    rw [div_le_div_iff₀ (by norm_num) hd0]
    have : (d:ℝ) ≤ 9 := by exact_mod_cast hd.2
    linarith
  linarith

lemma part2 (p σ : ℝ) (hp : 22 ≤ p) (hσ : 0 < σ) : CanPrescribe p σ := by
  intro f g hf hg
  have hp0 : 0 < p := by linarith
  have key : ∀ i : ℕ, ∃ y : ℝ, ∃ m : ℤ, ((i:ℤ) + L (f i) ≤ y ∧ y < (i:ℤ) + L (f i + 1)) ∧
      p * (y - logb 10 σ) = m + L (g i) := by
    intro i
    set a := p * ((i:ℤ) + L (f i) - logb 10 σ) with ha
    refine ⟨(⌈a - L (g i)⌉ + L (g i)) / p + logb 10 σ, ⌈a - L (g i)⌉, ?_, ?_⟩
    · have c1 := Int.le_ceil (a - L (g i))
      have c2 := Int.ceil_lt_add_one (a - L (g i))
      have w := width (f i) (hf i)
      have w' : 1 ≤ p * (L (f i + 1) - L (f i)) :=
        le_trans w (mul_le_mul_of_nonneg_right hp (by
          have := Lmono (a := f i) (b := f i + 1) (hf i).1 (by omega); linarith))
      constructor
      · rw [← sub_le_iff_le_add, le_div_iff₀ hp0]
        nlinarith
      · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hp0]
        nlinarith
    · field_simp
      ring
  choose y m h1 h2 using key
  refine ⟨fun i => (10:ℝ)^(y i), mono_of y (fun i => range_y (hf i) i _ (h1 i).1 (h1 i).2), ?_⟩
  intro i
  refine ⟨leads_of _ (hf i) _ i (h1 i).1 (h1 i).2, ?_⟩
  have : ((10:ℝ)^(y i) / σ) ^ p = (10:ℝ) ^ (p * (y i - logb 10 σ)) := by
    conv_lhs => rw [← rpow_logb (b := 10) (by norm_num) (by norm_num) hσ]
    rw [← rpow_sub (by norm_num), ← rpow_mul (by norm_num), mul_comm]
  rw [this, h2 i]
  refine leads_of _ (hg i) _ (m i) le_rfl ?_
  have := Llt (a := g i) (b := g i + 1) (hg i).1 (by omega)
  linarith

lemma logpow (a b j m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a * 10^j < b^m ↔ (j:ℝ) + L a < m * L b := by
  have h1 : (j:ℝ) + L a = logb 10 ((a * 10^j : ℕ) : ℝ) := by
    unfold L
    push_cast
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
    ring
  have h2 : (m:ℝ) * L b = logb 10 ((b^m : ℕ) : ℝ) := by
    unfold L; push_cast; rw [logb_pow]
  rw [h1, h2, logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

lemma fin_good : ∀ m ∈ Finset.Ico 16 22, ∀ f ∈ Finset.Icc 1 9, ∀ g ∈ Finset.Icc 1 9,
    ∃ j ∈ Finset.range 23, g * 10^j < (f+1)^m ∧ f^m < (g+1) * 10^j := by decide

lemma fin_bad : ∀ m ∈ Finset.Icc 1 15, ∃ f ∈ Finset.Icc 1 9, ∃ g ∈ Finset.Icc 1 9,
    ∀ j ∈ Finset.range 17, ¬ (g * 10^j < (f+1)^m ∧ f^m < (g+1) * 10^j) := by decide

lemma part1 (m : ℕ) (hm : 0 < m) : CanPrescribe (m:ℝ) 1 ↔ 16 ≤ m := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨f, hf, g, hg, hbad⟩ := fin_bad m (Finset.mem_Icc.2 ⟨hm, by omega⟩)
    rw [Finset.mem_Icc] at hf hg
    obtain ⟨x, _, hx⟩ := h (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)
    obtain ⟨⟨_, x0, k, a1, a2⟩, ⟨_, _, l, b1, b2⟩⟩ := hx 0
    rw [div_one, rpow_natCast, logb_pow] at b1 b2
    change (k:ℝ) + L f ≤ _ at a1
    change _ < (k:ℝ) + L (f+1) at a2
    change (l:ℝ) + L g ≤ _ at b1
    change _ < (l:ℝ) + L (g+1) at b2
    set t := logb 10 (x 0) - k with ht
    have t1 : L f ≤ t := by linarith
    have t2 : t < L (f+1) := by linarith
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have u1 := mul_le_mul_of_nonneg_left t1 hm0.le
    have u2 := mul_lt_mul_of_pos_left t2 hm0
    have e : (m:ℝ) * logb 10 (x 0) = m * t + ((m:ℤ) * k : ℤ) := by
      rw [ht]; push_cast; ring
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = l - (m:ℤ) * k := ⟨_, rfl⟩
    have v1 : (j:ℝ) + L g ≤ m * t := by rw [hj]; push_cast at e ⊢; linarith
    have v2 : m * t < j + L (g+1) := by rw [hj]; push_cast at e ⊢; linarith
    have j0 : 0 ≤ j := by
      have : L (g+1) ≤ 1 := by
        rw [← L10]; exact Lmono (by omega) (by omega)
      have := mul_nonneg hm0.le (Lnn (a := f) hf.1)
      have : (-1:ℝ) < j := by linarith
      have : (-1:ℤ) < j := by exact_mod_cast this
      omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le j0
    rw [hn] at v1 v2
    push_cast at v1 v2
    have c1 : g * 10^n < (f+1)^m := (logpow _ _ _ _ hg.1 (by omega)).2 (by linarith)
    have c2 : f^m < (g+1) * 10^n := by
      have h1 : (m:ℝ) * L f < n + L (g+1) := by linarith
      have h2 : logb 10 ((f^m : ℕ):ℝ) < logb 10 (((g+1) * 10^n : ℕ):ℝ) := by
        push_cast
        rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow,
          logb_self_eq_one (by norm_num)]
        unfold L at h1; push_cast at h1; linarith
      have f0 : 0 < f := hf.1
      rw [logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)] at h2
      exact_mod_cast h2
    refine hbad n (Finset.mem_range.2 ?_) ⟨c1, c2⟩
    by_contra hn17
    have : (f+1)^m ≤ g * 10^n :=
      calc (f+1)^m ≤ 10^m := Nat.pow_le_pow_left (by omega) _
        _ ≤ 10^n := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ g * 10^n := Nat.le_mul_of_pos_left _ hg.1
    omega
  · intro h
    by_cases h22 : 22 ≤ m
    · exact part2 _ _ (by exact_mod_cast h22) one_pos
    intro f g hf hg
    have key : ∀ i : ℕ, ∃ y : ℝ, ∃ n : ℤ, ((i:ℤ) + L (f i) ≤ y ∧ y < (i:ℤ) + L (f i + 1)) ∧
        ((n:ℝ) + L (g i) ≤ m * y ∧ m * y < n + L (g i + 1)) := by
      intro i
      obtain ⟨j, _, c1, c2⟩ := fin_good m (Finset.mem_Ico.2 ⟨h, by omega⟩) (f i)
        (Finset.mem_Icc.2 (hf i)) (g i) (Finset.mem_Icc.2 (hg i))
      have d1 := (logpow _ _ _ _ (hg i).1 (by omega)).1 c1
      have d2 : (m:ℝ) * L (f i) < j + L (g i + 1) := by
        have f0 : 0 < f i := (hf i).1
        have h2 : logb 10 (((f i)^m : ℕ):ℝ) < logb 10 (((g i+1) * 10^j : ℕ):ℝ) := by
          rw [logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)]
          exact_mod_cast c2
        push_cast at h2
        rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow,
          logb_self_eq_one (by norm_num)] at h2
        unfold L; push_cast; linarith
      have hm0 : (0:ℝ) < m := by exact_mod_cast hm
      have w1 := Llt (a := f i) (b := f i + 1) (hf i).1 (by omega)
      have w2 := Llt (a := g i) (b := g i + 1) (hg i).1 (by omega)
      have w3 := mul_lt_mul_of_pos_left w1 hm0
      set z := max ((m:ℝ) * L (f i)) (j + L (g i)) with hz
      have z1 : (m:ℝ) * L (f i) ≤ z := le_max_left _ _
      have z2 : (j:ℝ) + L (g i) ≤ z := le_max_right _ _
      have z3 : z < m * L (f i + 1) := max_lt w3 d1
      have z4 : z < j + L (g i + 1) := max_lt d2 (by linarith)
      have e : (m:ℝ) * (i + z / m) = m * i + z := by field_simp
      refine ⟨i + z / m, (m:ℤ) * i + j, ?_, ?_⟩
      · push_cast
        constructor
        · have : L (f i) ≤ z / m := by rw [le_div_iff₀ hm0]; linarith
          linarith
        · have : z / m < L (f i + 1) := by rw [div_lt_iff₀ hm0]; linarith
          linarith
      · rw [e]; push_cast; constructor <;> linarith
    choose y n h1 h2 using key
    refine ⟨fun i => (10:ℝ)^(y i), mono_of y (fun i => range_y (hf i) i _ (h1 i).1 (h1 i).2), ?_⟩
    intro i
    refine ⟨leads_of _ (hf i) _ i (h1 i).1 (h1 i).2, ?_⟩
    have : ((10:ℝ)^(y i) / 1) ^ (m:ℝ) = (10:ℝ) ^ ((m:ℝ) * y i) := by
      rw [div_one, ← rpow_mul (by norm_num), mul_comm]
    rw [this]
    exact leads_of _ (hg i) _ (n i) (h2 i).1 (h2 i).2

lemma uniq (d e : ℕ) (z : ℝ) (h : Leads d z) (h' : Leads e z) : d = e := by
  obtain ⟨hd, _, k, a1, a2⟩ := h
  obtain ⟨he, _, l, b1, b2⟩ := h'
  change (k:ℝ) + L d ≤ _ at a1
  change _ < (k:ℝ) + L (d+1) at a2
  change (l:ℝ) + L e ≤ _ at b1
  change _ < (l:ℝ) + L (e+1) at b2
  have B : ∀ d : ℕ, Digit d → 0 ≤ L d ∧ L (d+1) ≤ 1 := fun d hd =>
    ⟨Lnn hd.1, by rw [← L10]; exact Lmono (by omega) (by have := hd.2; omega)⟩
  have kl : k = l := by
    have x1 : (k:ℝ) < l + 1 := by linarith [(B d hd).1, (B e he).2]
    have x2 : (l:ℝ) < k + 1 := by linarith [(B e he).1, (B d hd).2]
    have y1 : k < l + 1 := by exact_mod_cast x1
    have y2 : l < k + 1 := by exact_mod_cast x2
    omega
  subst kl
  rcases lt_trichotomy d e with c | c | c
  · have := Lmono (a := d+1) (b := e) (by omega) c
    linarith
  · exact c
  · have := Lmono (a := e+1) (b := d) (by omega) c
    linarith

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_141822.main := by
  refine ⟨part1, part2, ?_⟩
  intro p σ hC n hn f hf
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set g : ℕ → ℕ := fun i => ⌊(10:ℝ) ^ (((i % n : ℕ) : ℝ) / n)⌋₊ with hg
  have G : ∀ i, Digit (g i) := by
    intro i
    have t0 : (0:ℝ) ≤ ((i % n : ℕ) : ℝ) / n := by positivity
    have t1 : ((i % n : ℕ) : ℝ) / n < 1 := by
      rw [div_lt_one hn0]; exact_mod_cast Nat.mod_lt _ hn
    constructor
    · exact Nat.le_floor (by simpa using one_le_rpow (by norm_num : (1:ℝ) ≤ 10) t0)
    · have : g i < 10 := by
        rw [hg]
        refine (Nat.floor_lt (by positivity)).2 ?_
        have := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 10) t1
        simpa using this
      omega
  obtain ⟨x, hx, h⟩ := hC f g hf G
  refine ⟨x, hx, fun i => (h i).1, ?_⟩
  intro d hd
  have d0 : 0 < d := hd.1
  have hset : ∀ i ∈ Finset.range n, (Leads d ((x i / σ)^p) ↔
      i ∈ Finset.Ico ⌈(n:ℝ) * L d⌉₊ ⌈(n:ℝ) * L (d+1)⌉₊) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e1 : Leads d ((x i / σ)^p) ↔ g i = d :=
      ⟨fun a => uniq _ _ _ (h i).2 a, fun a => a ▸ (h i).2⟩
    rw [e1, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    simp only [hg, Nat.mod_eq_of_lt hi]
    rw [Nat.floor_eq_iff (by positivity)]
    have a : ∀ e : ℕ, 0 < e → (10:ℝ) ^ (L e) = e := fun e he =>
      rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast he)
    have a1 := a d d0
    have a2 := a (d+1) (by omega)
    push_cast at a2
    conv_lhs => rw [← a1, show (10:ℝ) ^ L d + 1 = (10:ℝ) ^ L (d+1) by rw [a1]; exact (a (d+1) (by omega) |>.trans (by push_cast; ring)).symm]
    rw [rpow_le_rpow_left_iff (by norm_num), rpow_lt_rpow_left_iff (by norm_num),
      le_div_iff₀ hn0, div_lt_iff₀ hn0, mul_comm (L d), mul_comm (L (d+1))]
  have hle : L (d+1) ≤ 1 := by
    rw [← L10]; exact Lmono (by omega) (by have := hd.2; omega)
  have hmono : L d ≤ L (d+1) := Lmono d0 (by omega)
  have h0 : 0 ≤ L d := Lnn d0
  have hfr : OMA.S_mo_141822.frequency (fun i => (x i / σ)^p) n d =
      ((⌈(n:ℝ) * L (d+1)⌉₊ - ⌈(n:ℝ) * L d⌉₊ : ℕ) : ℝ) / n := by
    unfold OMA.S_mo_141822.frequency
    dsimp only
    congr 2
    rw [← Nat.card_Ico]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨a, b⟩; exact (hset i a).1 b
    · intro a
      have : i < n := by
        have h1 := (Finset.mem_Ico.1 a).2
        have h2 : ⌈(n:ℝ) * L (d+1)⌉₊ ≤ n :=
          Nat.ceil_le.2 (mul_le_of_le_one_right hn0.le hle)
        omega
      have m := Finset.mem_range.2 this
      exact ⟨m, (hset i m).2 a⟩
  have hb : logb 10 (1 + 1 / (d:ℝ)) = L (d+1) - L d := by
    have : (0:ℝ) < d := by exact_mod_cast d0
    unfold L
    rw [← logb_div (by positivity) this.ne']
    congr 1; push_cast; field_simp
  rw [hfr, hb]
  have le : ⌈(n:ℝ) * L d⌉₊ ≤ ⌈(n:ℝ) * L (d+1)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hmono hn0.le)
  rw [Nat.cast_sub le]
  have c1 := Nat.le_ceil ((n:ℝ) * L d)
  have c2 := Nat.le_ceil ((n:ℝ) * L (d+1))
  have c3 := Nat.ceil_lt_add_one (mul_nonneg hn0.le h0)
  have c4 := Nat.ceil_lt_add_one (mul_nonneg hn0.le (le_trans h0 hmono))
  set A := (⌈(n:ℝ) * L d⌉₊ : ℝ)
  set B := (⌈(n:ℝ) * L (d+1)⌉₊ : ℝ)
  have : (B - A) / n - (L (d+1) - L d) = (B - A - (n * L (d+1) - n * L d)) / n := by
    field_simp
  rw [this, abs_div, abs_of_pos hn0, div_lt_div_iff_of_pos_right hn0, abs_lt]
  constructor <;> linarith
