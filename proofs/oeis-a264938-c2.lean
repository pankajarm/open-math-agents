import OMAStatements.S_oeis_a264938_c2
import Mathlib

/-!
# Proof of A264938 (corrected): both conjectures

Credits: @pankajarm; original statement and first proof of oeis-a264938 by @xor2k
(PR 41226, PR 41235), proof shortening on main by @scipher888 (PR 176873).
Live review check: oeis-a264938 is not listed in open_review.json or community_review.json.

Part 1 proves `A248121 n = a (-n)` for all `n ≥ 1` (preserving the shortened proof on main).
Part 2 proves `A264041 (2 * n - 1) = n * (2 * n - 1) + n / 3 = a n` for all `n ≥ 1`:
* Upper bound: Novozhilov's reduction from admissible diagonal arrangements on `(2*n-1) × (2*n-1)`
  to `2*n^2 - d` monotone paths covering the `n × n` grid, combined with a self-contained
  elementary proof of the Fisher-Fitzpatrick bound `3 * q ≥ 2 * n`.
* Lower bound: Boyland-Pinter-Lauko-Roth-Schoenfield-Wasielewski's 90-degree-symmetric
  construction for `(6*k - 1) × (6*k - 1)` together with the `m → m + 2` L-border extension.
-/

open Filter Topology OMA.S_oeis_a264938_c2

namespace OMA.P_oeis_a264938_c2

/-! ## Part 1: Second conjecture (`A248121 n = a (-n)`) -/

private noncomputable def S (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, 1 / (i : ℝ) ^ 2
private noncomputable def G (x : ℝ) : ℝ := 1 / x - 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)
private noncomputable def g (x : ℝ) : ℝ := G x - 1 / (30 * x ^ 5)

private lemma G_step {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ G x - G (x + 1) := by
  have : G x - G (x + 1) - 1 / (x + 1) ^ 2 = 1 / (6 * x ^ 3 * (x + 1) ^ 3) := by
    unfold G; field_simp; ring
  linarith [show (0 : ℝ) < 1 / (6 * x ^ 3 * (x + 1) ^ 3) by positivity]

private lemma g_step {x : ℝ} (hx : 0 < x) : g x - g (x + 1) ≤ 1 / (x + 1) ^ 2 := by
  have : 1 / (x + 1) ^ 2 - (g x - g (x + 1)) =
      (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) := by
    unfold g G; field_simp; ring
  linarith [show (0 : ℝ) < (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) by positivity]

private lemma tail_bounds {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ Real.pi ^ 2 / 6 - S (n + 1) ∧ Real.pi ^ 2 / 6 - S (n + 1) ≤ G n := by
  have hS : Tendsto S atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have hS_succ (N : ℕ) : S (N + 1) = S N + 1 / (N : ℝ) ^ 2 := Finset.sum_range_succ _ N
  have hup (m : ℕ) : S (m + (n + 1)) - S (n + 1) ≤ G n - G ((m + n : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := G_step (by exact_mod_cast (by omega : 0 < m + n) : (0 : ℝ) < ((m + n : ℕ) : ℝ))
      rw [show m + 1 + (n + 1) = (m + (n + 1)) + 1 by ring, hS_succ,
          show ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring,
          show ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith
  have hlo (m : ℕ) : g n - g ((m + n : ℕ) : ℝ) ≤ S (m + (n + 1)) - S (n + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := g_step (by exact_mod_cast (by omega : 0 < m + n) : (0 : ℝ) < ((m + n : ℕ) : ℝ))
      rw [show m + 1 + (n + 1) = (m + (n + 1)) + 1 by ring, hS_succ,
          show ((m + 1 + n : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring,
          show ((m + (n + 1) : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith
  have ht := ((tendsto_add_atTop_iff_nat (n + 1)).2 hS).sub_const (S (n + 1))
  refine ⟨?_, le_of_tendsto' ht fun m => ?_⟩
  · have h0 : Tendsto (fun m : ℕ => 1 / ((m + n : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat n).2 tendsto_one_div_atTop_nhds_zero_nat
    have ht' := ht.add h0; rw [add_zero] at ht'
    refine ge_of_tendsto' ht' fun m => ?_
    have hx : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have hgle : g ((m + n : ℕ) : ℝ) ≤ 1 / ((m + n : ℕ) : ℝ) := by
      have hx0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
      have : 1 / ((m + n : ℕ) : ℝ) - g ((m + n : ℕ) : ℝ) =
          (15 * ((m + n : ℕ) : ℝ) ^ 3 - 5 * ((m + n : ℕ) : ℝ) ^ 2 + 1) /
            (30 * ((m + n : ℕ) : ℝ) ^ 5) := by unfold g G; field_simp; ring
      have : 0 ≤ (15 * ((m + n : ℕ) : ℝ) ^ 3 - 5 * ((m + n : ℕ) : ℝ) ^ 2 + 1) /
            (30 * ((m + n : ℕ) : ℝ) ^ 5) :=
        div_nonneg (by nlinarith [mul_nonneg (sq_nonneg ((m + n : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ ((m + n : ℕ) : ℝ) - 1)]) (by positivity)
      linarith
    linarith [hlo m]
  · have hx : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have hG0 : 0 ≤ G ((m + n : ℕ) : ℝ) := by
      have hx0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
      rw [show G ((m + n : ℕ) : ℝ) =
          (6 * ((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1) + 3 * ((m + n : ℕ) : ℝ) + 1) /
            (6 * ((m + n : ℕ) : ℝ) ^ 3) by unfold G; field_simp; ring]
      exact div_nonneg (by nlinarith) (by positivity)
    linarith [hup m]

private lemma conj2 : ∀ n : ℕ, 1 ≤ n → A248121 n = a (-(n : ℤ)) := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | hn2
  · obtain rfl : n = 1 := by omega
    unfold A248121 a
    have hp1 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    simp only [one_ne_zero, if_false, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    have hD : 0 < 1 / (1 : ℝ) - Real.pi ^ 2 / 6 + 1 / (1 : ℝ) ^ 2 := by norm_num; linarith
    rw [Int.floor_eq_iff, le_div_iff₀ hD, div_lt_iff₀ hD]; constructor <;> (norm_num; linarith)
  · unfold A248121 a
    have hSeq : ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 = S (n + 1) := by
      unfold S; rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp; rfl
    rw [if_neg (by omega), hSeq]
    set q : ℤ := (-(n : ℤ)) / 3
    have hq1 : 3 * (q : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : 3 * q ≤ -(n : ℤ))
    have hq2 : -(n : ℝ) - 2 ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : -(n : ℤ) - 2 ≤ 3 * q)
    set x : ℝ := (n : ℝ) with hxdef
    have hx : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hn2
    have hx0 : 0 < x := by linarith
    obtain ⟨hL, hU⟩ := tail_bounds (show 1 ≤ n by omega)
    rw [← hxdef] at hL hU
    set D : ℝ := 1 / x - Real.pi ^ 2 / 6 + S (n + 1) with hD
    have hDlo : (3 * x - 1) / (6 * x ^ 3) ≤ D := by
      have : 1 / x - G x = (3 * x - 1) / (6 * x ^ 3) := by unfold G; field_simp; ring
      linarith
    have hDhi : D ≤ (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by
      have : 1 / x - g x = (15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5) := by
        unfold g G; field_simp; ring
      linarith
    have hDpos : 0 < D := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hDlo
    have hF : (((-(n : ℤ)) * (2 * (-(n : ℤ)) - 1) + q : ℤ) : ℝ) = x * (2 * x + 1) + q := by
      push_cast; ring
    rw [Int.floor_eq_iff, hF, le_div_iff₀ hDpos, div_lt_iff₀ hDpos]
    constructor
    · have hhi : (2 * x ^ 2 + 2 * x / 3) * ((15 * x ^ 3 - 5 * x ^ 2 + 1) / (30 * x ^ 5)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]
        nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]
      exact (mul_le_mul_of_nonneg_left hDhi (by nlinarith)).trans
        ((mul_le_mul_of_nonneg_right (by nlinarith) (hDpos.le.trans hDhi)).trans hhi)
    · have hlo : 1 < (2 * x ^ 2 + 2 * x / 3 + 1 / 3) * ((3 * x - 1) / (6 * x ^ 3)) := by
        rw [← mul_div_assoc, one_lt_div (by positivity)]; nlinarith
      exact hlo.trans_le ((mul_le_mul_of_nonneg_left hDlo (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hDpos.le))

/-! ## Part 2A: Fisher-Fitzpatrick bound for monotone path covers of `Fin m × Fin m` -/

private def IsMaxPath (m : ℕ) (p : ℕ → ℕ) : Prop :=
  p 0 = 0 ∧ p (2 * m - 2) = m - 1 ∧
  ∀ c < 2 * m - 2, p c ≤ p (c + 1) ∧ p (c + 1) ≤ p c + 1

private lemma maxPath_bounds {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℕ} (hp : IsMaxPath m p)
    {c : ℕ} (hc : c ≤ 2 * m - 2) : c - (m - 1) ≤ p c ∧ p c ≤ min c (m - 1) := by
  have hup : ∀ k ≤ 2 * m - 2, p k ≤ k := by
    intro k hk
    induction k with
    | zero => have := hp.1; omega
    | succ k ih => have := hp.2.2 k (by omega); have := ih (by omega); omega
  have hdown : ∀ k ≤ 2 * m - 2, p k ≤ m - 1 ∧ m - 1 - p k ≤ (2 * m - 2) - k := by
    intro k hk
    induction h : (2 * m - 2) - k generalizing k with
    | zero =>
      have hk' : k = 2 * m - 2 := by omega
      subst hk'; have := hp.2.1; omega
    | succ d ih =>
      have h1 := hp.2.2 k (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      omega
  have := hup c hc
  have := hdown c hc
  omega

private lemma extend_chain_type1 {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin m × Fin m))
    (hS : ∀ u ∈ S, ∀ v ∈ S, (u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∨ (v.1 ≤ u.1 ∧ v.2 ≤ u.2)) :
    ∃ p : ℕ → ℕ, IsMaxPath m p ∧ ∀ u ∈ S, p (u.1.1 + u.2.1) = u.1.1 := by
  let p : ℕ → ℕ := fun c => max (c - (m - 1)) (S.sup (fun u => min u.1.1 (c - u.2.1)))
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [p]
  · have hle : S.sup (fun u => min u.1.1 ((2 * m - 2) - u.2.1)) ≤ m - 1 := by
      refine Finset.sup_le fun u _ => ?_
      have := u.1.isLt; omega
    have : (2 * m - 2) - (m - 1) = m - 1 := by omega
    simp only [p, this, max_eq_left hle]
  · intro c _
    have h1 : S.sup (fun u => min u.1.1 (c - u.2.1)) ≤
        S.sup (fun u => min u.1.1 (c + 1 - u.2.1)) := by
      refine Finset.sup_mono_fun fun u _ => ?_; omega
    have h2 : S.sup (fun u => min u.1.1 (c + 1 - u.2.1)) ≤
        S.sup (fun u => min u.1.1 (c - u.2.1)) + 1 := by
      refine Finset.sup_le fun u hu => ?_
      have hle := Finset.le_sup (f := fun u : Fin m × Fin m => min u.1.1 (c - u.2.1)) hu
      omega
    simp only [p]; omega
  · intro v hv
    have hge : v.1.1 ≤ S.sup (fun u => min u.1.1 (v.1.1 + v.2.1 - u.2.1)) := by
      have hle := Finset.le_sup (f := fun u : Fin m × Fin m => min u.1.1 (v.1.1 + v.2.1 - u.2.1)) hv
      omega
    have hle : S.sup (fun u => min u.1.1 (v.1.1 + v.2.1 - u.2.1)) ≤ v.1.1 := by
      refine Finset.sup_le fun u hu => ?_
      rcases hS u hu v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hv2 := v.2.isLt
    simp only [p]; omega

private noncomputable def kth {a : ℕ} (f : Fin a → ℕ) (r : ℕ) : ℕ :=
  sInf {v : ℕ | r + 1 ≤ (Finset.univ.filter (fun k => f k ≤ v)).card}

private lemma kth_le_iff {a : ℕ} (f : Fin a → ℕ) {r : ℕ} (hr : r < a) (v : ℕ) :
    kth f r ≤ v ↔ r + 1 ≤ (Finset.univ.filter (fun k => f k ≤ v)).card := by
  have hne : {w : ℕ | r + 1 ≤ (Finset.univ.filter (fun k => f k ≤ w)).card}.Nonempty := by
    refine ⟨Finset.univ.sup f, ?_⟩
    show r + 1 ≤ (Finset.univ.filter (fun k => f k ≤ Finset.univ.sup f)).card
    have : Finset.univ.filter (fun k => f k ≤ Finset.univ.sup f) = Finset.univ := by
      ext k; simp [Finset.le_sup (Finset.mem_univ k)]
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  constructor
  · intro hle
    have hmem : kth f r ∈ {w : ℕ | r + 1 ≤ (Finset.univ.filter (fun k => f k ≤ w)).card} :=
      Nat.sInf_mem hne
    refine le_trans hmem (Finset.card_le_card ?_)
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  · intro hv
    exact Nat.sInf_le hv

private lemma kth_mono {a : ℕ} (f : Fin a → ℕ) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ < a) :
    kth f r₁ ≤ kth f r₂ := by
  rw [kth_le_iff f (by omega)]
  have h := (kth_le_iff f hr₂ (kth f r₂)).mp le_rfl
  omega

private lemma kth_step {a : ℕ} (f g : Fin a → ℕ) (hfg : ∀ k, f k ≤ g k ∧ g k ≤ f k + 1)
    {r : ℕ} (hr : r < a) : kth f r ≤ kth g r ∧ kth g r ≤ kth f r + 1 := by
  constructor
  · rw [kth_le_iff f hr]
    have h := (kth_le_iff g hr (kth g r)).mp le_rfl
    refine le_trans h (Finset.card_le_card ?_)
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := hfg k; omega
  · rw [kth_le_iff g hr]
    have h := (kth_le_iff f hr (kth f r)).mp le_rfl
    refine le_trans h (Finset.card_le_card ?_)
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := hfg k; omega

private lemma kth_covers {a : ℕ} (f : Fin a → ℕ) (k : Fin a) :
    ∃ r < a, kth f r = f k := by
  set S := Finset.univ.filter (fun j : Fin a => f j ≤ f k)
  have hkS : k ∈ S := by simp [S]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
  have hle_a : S.card ≤ a := by
    calc S.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
      _ = a := Fintype.card_fin a
  refine ⟨S.card - 1, by omega, ?_⟩
  apply le_antisymm
  · rw [kth_le_iff f (by omega)]
    change S.card - 1 + 1 ≤ S.card; omega
  · by_contra hlt
    push Not at hlt
    have h1 := (kth_le_iff f (by omega) (kth f (S.card - 1))).mp le_rfl
    set T := Finset.univ.filter (fun j : Fin a => f j ≤ kth f (S.card - 1))
    have hTS : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' : f j ≤ kth f (S.card - 1) := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro heq
        have hkT : k ∈ T := heq ▸ hkS
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hkT
        omega
    have := Finset.card_lt_card hTS
    omega

private noncomputable def sepX {a : ℕ} (P : Fin a → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, c => kth (fun k => P k c) 0
  | r + 1, c => max (kth (fun k => P k c) (r + 1)) (sepX P r c + 1)

private noncomputable def sepJ {m a : ℕ} (P : Fin a → ℕ → ℕ) (r c : ℕ) : ℕ :=
  min (sepX P r c) (min c (m - 1) - (a - 1 - r))

private lemma sepX_step {m a : ℕ} {P : Fin a → ℕ → ℕ} (hP : ∀ k, IsMaxPath m (P k))
    {r c : ℕ} (hr : r < a) (hc : c < 2 * m - 2) :
    sepX P r c ≤ sepX P r (c + 1) ∧ sepX P r (c + 1) ≤ sepX P r c + 1 := by
  induction r with
  | zero =>
    exact kth_step (fun k => P k c) (fun k => P k (c + 1)) (fun k => (hP k).2.2 c hc) hr
  | succ r ih =>
    have h1 := kth_step (fun k => P k c) (fun k => P k (c + 1)) (fun k => (hP k).2.2 c hc) hr
    have h2 := ih (by omega)
    simp only [sepX]; omega

private lemma sepJ_step {m a : ℕ} {P : Fin a → ℕ → ℕ} (hP : ∀ k, IsMaxPath m (P k))
    {r c : ℕ} (hr : r < a) (hc : c < 2 * m - 2) (_hca : a - 1 ≤ c) :
    sepJ (m := m) P r c ≤ sepJ (m := m) P r (c + 1) ∧
    sepJ (m := m) P r (c + 1) ≤ sepJ (m := m) P r c + 1 := by
  have hx := sepX_step hP hr hc
  simp only [sepJ]; omega

private lemma sepX_ge_kth {a : ℕ} (P : Fin a → ℕ → ℕ) (r c : ℕ) :
    kth (fun k => P k c) r ≤ sepX P r c := by
  cases r <;> simp [sepX]

private lemma sepJ_strictMono {m a : ℕ} (P : Fin a → ℕ → ℕ) {r c : ℕ}
    (hr : r + 1 < a) (hca : a - 1 ≤ c) (hcm : c ≤ 2 * m - 1 - a) (ha : a ≤ m) :
    sepJ (m := m) P r c < sepJ (m := m) P (r + 1) c := by
  simp only [sepJ, sepX]; omega

private lemma sepJ_lt_of_lt {m a : ℕ} (P : Fin a → ℕ → ℕ) {r₁ r₂ c : ℕ}
    (hlt : r₁ < r₂) (hr₂ : r₂ < a) (hca : a - 1 ≤ c) (hcm : c ≤ 2 * m - 1 - a) (ha : a ≤ m) :
    sepJ (m := m) P r₁ c < sepJ (m := m) P r₂ c := by
  induction r₂ with
  | zero => omega
  | succ k ih =>
    by_cases h : r₁ = k
    · subst h; exact sepJ_strictMono P hr₂ hca hcm ha
    · exact lt_trans (ih (by omega) (by omega)) (sepJ_strictMono P hr₂ hca hcm ha)

private lemma sepJ_bounds {m a : ℕ} (hm : 1 ≤ m) {P : Fin a → ℕ → ℕ}
    (hP : ∀ k, IsMaxPath m (P k)) {r c : ℕ} (hr : r < a) (_hca : a - 1 ≤ c)
    (hcm : c ≤ 2 * m - 1 - a) (ha : 1 ≤ a) :
    c - (m - 1) ≤ sepJ (m := m) P r c ∧ sepJ (m := m) P r c ≤ min c (m - 1) := by
  have hlo : c - (m - 1) ≤ kth (fun k => P k c) r := by
    by_contra hlt
    push Not at hlt
    have h1 := (kth_le_iff (fun k => P k c) hr (kth (fun k => P k c) r)).mp le_rfl
    have h0 : (Finset.univ.filter (fun k : Fin a => P k c ≤ kth (fun k => P k c) r)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _
      have := (maxPath_bounds hm (hP k) (c := c) (by omega)).1
      omega
    rw [h0, Finset.card_empty] at h1; omega
  have hx := sepX_ge_kth P r c
  simp only [sepJ]; omega

private lemma sepJ_covers {m a : ℕ} (hm : 1 ≤ m) {P : Fin a → ℕ → ℕ}
    (hP : ∀ k, IsMaxPath m (P k)) {c : ℕ} (hca : a - 1 ≤ c) (hcm : c ≤ 2 * m - 1 - a)
    (ha : 1 ≤ a) (k : Fin a) :
    ∃ r < a, sepJ (m := m) P r c = P k c := by
  obtain ⟨r0, hr0, hr0eq⟩ := kth_covers (fun j => P j c) k
  set v := P k c
  have hv_hi : v ≤ min c (m - 1) := (maxPath_bounds hm (hP k) (by omega)).2
  have hS_ne : (Finset.univ.filter (fun r : Fin a => sepJ (m := m) P r.1 c ≤ v)).Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [sepJ, sepX]
    have := kth_mono (fun j => P j c) (Nat.zero_le r0) hr0
    omega
  set rmax := (Finset.univ.filter (fun r : Fin a => sepJ (m := m) P r.1 c ≤ v)).max' hS_ne
  have hrmax_mem : rmax ∈ Finset.univ.filter (fun r : Fin a => sepJ (m := m) P r.1 c ≤ v) :=
    Finset.max'_mem _ hS_ne
  have hle_v : sepJ (m := m) P rmax.1 c ≤ v := (Finset.mem_filter.mp hrmax_mem).2
  refine ⟨rmax.1, rmax.2, le_antisymm hle_v ?_⟩
  by_contra hlt
  push Not at hlt
  by_cases hlast : rmax.1 + 1 < a
  · have hgt : v < sepJ (m := m) P (rmax.1 + 1) c := by
      by_contra hle'
      push Not at hle'
      have hmem' : (⟨rmax.1 + 1, hlast⟩ : Fin a) ∈
          Finset.univ.filter (fun r : Fin a => sepJ (m := m) P r.1 c ≤ v) := by
        simp [hle']
      have := Finset.le_max' _ _ hmem'
      change rmax.1 + 1 ≤ rmax.1 at this
      omega
    simp only [sepJ, sepX] at hle_v hlt hgt
    by_cases hcase : v < sepX P rmax.1 c + 1
    · omega
    · have hkgt : v < kth (fun j => P j c) (rmax.1 + 1) := by omega
      have hr0le : r0 ≤ rmax.1 := by
        by_contra hgt0
        push Not at hgt0
        have := kth_mono (fun j => P j c) (show rmax.1 + 1 ≤ r0 by omega) hr0
        omega
      have h1 := kth_mono (fun j => P j c) hr0le rmax.2
      have h2 := sepX_ge_kth P rmax.1 c
      omega
  · have hreq : rmax.1 = a - 1 := by omega
    rw [hreq] at hlt
    simp only [sepJ] at hlt
    have h1 := kth_mono (fun j => P j c) (show r0 ≤ a - 1 by omega) (by omega)
    have h2 := sepX_ge_kth P (a - 1) c
    omega

private lemma sepJ_endpoints {m a : ℕ} (hm : 1 ≤ m) {P : Fin a → ℕ → ℕ}
    (hP : ∀ k, IsMaxPath m (P k)) {r : ℕ} (hr : r < a) (ha : 1 ≤ a) (ham : a ≤ m) :
    sepJ (m := m) P r (a - 1) = r ∧ sepJ (m := m) P r (2 * m - 1 - a) = m - a + r := by
  have h1 : ∀ k < a, k ≤ sepJ (m := m) P k (a - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have := sepJ_strictMono P (r := k) (c := a - 1) hk (by omega) (by omega) ham
      have := ih (by omega); omega
  have h2 : ∀ k < a, sepJ (m := m) P k (a - 1) ≤ k := by
    intro k hk; simp only [sepJ]; omega
  have h3 : ∀ k < a, m - a + k ≤ sepJ (m := m) P k (2 * m - 1 - a) := by
    intro k hk
    induction k with
    | zero =>
      have := (sepJ_bounds hm hP (r := 0) (c := 2 * m - 1 - a) (by omega) (by omega) (by omega) ha).1
      omega
    | succ k ih =>
      have := sepJ_strictMono P (r := k) (c := 2 * m - 1 - a) hk (by omega) (by omega) ham
      have := ih (by omega); omega
  have h4 : ∀ k < a, sepJ (m := m) P k (2 * m - 1 - a) ≤ m - a + k := by
    intro k hk; simp only [sepJ]; omega
  exact ⟨le_antisymm (h2 r hr) (h1 r hr), le_antisymm (h4 r hr) (h3 r hr)⟩

private lemma discrete_ivt {N : ℕ} (f : ℕ → ℤ)
    (hstep : ∀ k < N, f (k + 1) = f k ∨ f (k + 1) = f k + 1 ∨ (2 ∣ f k ∧ f (k + 1) = f k + 2))
    (h0 : f 0 ≤ 0) (hN : 0 ≤ f N) : ∃ k ≤ N, f k = 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases hle : 0 ≤ f N
    · obtain ⟨k, hk, hfk⟩ := ih (fun t ht => hstep t (by omega)) hle
      exact ⟨k, by omega, hfk⟩
    · have hs := hstep N (by omega)
      rcases hs with h | h | ⟨⟨q, hq⟩, h⟩ <;> exact ⟨N + 1, le_rfl, by omega⟩

private lemma card_U1_bound (m a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m)
    (J : ℕ → ℕ → ℕ)
    (_hJ_lt : ∀ c, a - 1 ≤ c → c ≤ 2 * m - 1 - a → ∀ r < a, J r c < m ∧ c - J r c < m ∧ J r c ≤ c)
    (_hJ_inj : ∀ c, a - 1 ≤ c → c ≤ 2 * m - 1 - a →
      ∀ r₁ < a, ∀ r₂ < a, J r₁ c = J r₂ c → r₁ = r₂) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun v =>
      v.1.1 + v.2.1 < a - 1 ∨ 2 * m - 1 - a < v.1.1 + v.2.1 ∨
      ∃ r < a, J r (v.1.1 + v.2.1) = v.1.1)).card ≤ 2 * m * a - a ^ 2 := by
  set U := (Finset.univ : Finset (Fin m × Fin m)).filter (fun v =>
    v.1.1 + v.2.1 < a - 1 ∨ 2 * m - 1 - a < v.1.1 + v.2.1 ∨
    ∃ r < a, J r (v.1.1 + v.2.1) = v.1.1)
  have hpart : U.card = ∑ c ∈ Finset.range (2 * m - 1),
      (U.filter (fun v => v.1.1 + v.2.1 = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hv => ⟨v.1.1 + v.2.1, by have := v.1.2; have := v.2.2; omega, hv, rfl⟩,
             fun ⟨_, _, hv, _⟩ => hv⟩
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
        simp only [Finset.mem_filter] at hv₁ hv₂; exact hne (hv₁.2.symm.trans hv₂.2)
  rw [hpart]
  have hslice : ∀ c ∈ Finset.range (2 * m - 1),
      (U.filter (fun v => v.1.1 + v.2.1 = c)).card ≤
        if c < a - 1 then c + 1 else if 2 * m - 1 - a < c then 2 * m - 1 - c else a := by
    intro c hc
    rw [Finset.mem_range] at hc
    split_ifs with h1 h2
    · calc (U.filter (fun v => v.1.1 + v.2.1 = c)).card
          ≤ ((Finset.range (c + 1)).image (fun i => i)).card := by
            refine Finset.card_le_card_of_injOn (fun v => v.1.1) ?_ ?_
            · intro v hv
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hv ⊢
              exact ⟨v.1.1, by omega, rfl⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
              dsimp only at heq
              exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        _ ≤ c + 1 := le_trans Finset.card_image_le (by rw [Finset.card_range])
    · calc (U.filter (fun v => v.1.1 + v.2.1 = c)).card
          ≤ (Finset.Ico (c - (m - 1)) m).card := by
            refine Finset.card_le_card_of_injOn (fun v => v.1.1) ?_ ?_
            · intro v hv
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hv ⊢
              have := v.1.2; have := v.2.2; omega
            · intro v₁ hv₁ v₂ hv₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
              dsimp only at heq
              exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        _ = 2 * m - 1 - c := by rw [Nat.card_Ico]; omega
    · calc (U.filter (fun v => v.1.1 + v.2.1 = c)).card
          ≤ ((Finset.range a).image (fun r => J r c)).card := by
            refine Finset.card_le_card_of_injOn (fun v => v.1.1) ?_ ?_
            · intro v hv
              simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_range] at hv ⊢
              rcases hv.1 with hlt | hgt | ⟨r, hr, hreq⟩
              · omega
              · omega
              · exact ⟨r, hr, by rw [hv.2] at hreq; exact hreq⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
              dsimp only at heq
              exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        _ ≤ a := le_trans Finset.card_image_le (by rw [Finset.card_range])
  refine le_trans (Finset.sum_le_sum hslice) ?_
  have hsum : ∀ m a : ℕ, 1 ≤ a → a ≤ m →
      ∑ c ∈ Finset.range (2 * m - 1),
        (if c < a - 1 then c + 1 else if 2 * m - 1 - a < c then 2 * m - 1 - c else a) =
        2 * m * a - a ^ 2 := by
    intro m a ha ham
    have hsplit1 : Finset.range (2 * m - 1) =
        Finset.range (a - 1) ∪ Finset.Ico (a - 1) (2 * m - a) ∪ Finset.Ico (2 * m - a) (2 * m - 1) := by
      ext c; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit1, Finset.sum_union, Finset.sum_union]
    · have s1 : ∑ c ∈ Finset.range (a - 1),
          (if c < a - 1 then c + 1 else if 2 * m - 1 - a < c then 2 * m - 1 - c else a) =
          ∑ c ∈ Finset.range (a - 1), (c + 1) :=
        Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [if_pos hc]
      have s2 : ∑ c ∈ Finset.Ico (a - 1) (2 * m - a),
          (if c < a - 1 then c + 1 else if 2 * m - 1 - a < c then 2 * m - 1 - c else a) =
          ∑ _c ∈ Finset.Ico (a - 1) (2 * m - a), a :=
        Finset.sum_congr rfl fun c hc => by
          rw [Finset.mem_Ico] at hc; rw [if_neg (by omega), if_neg (by omega)]
      have s3 : ∑ c ∈ Finset.Ico (2 * m - a) (2 * m - 1),
          (if c < a - 1 then c + 1 else if 2 * m - 1 - a < c then 2 * m - 1 - c else a) =
          ∑ c ∈ Finset.range (a - 1), (c + 1) := by
        refine Finset.sum_bij (fun c _ => 2 * m - 2 - c) ?_ ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_Ico] at hc; rw [Finset.mem_range]; omega
        · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_Ico] at hc₁ hc₂; omega
        · intro d hd; rw [Finset.mem_range] at hd
          exact ⟨2 * m - 2 - d, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro c hc; rw [Finset.mem_Ico] at hc
          rw [if_neg (by omega), if_pos (by omega)]; omega
      rw [s1, s2, s3, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      have htri : 2 * ∑ c ∈ Finset.range (a - 1), (c + 1) = (a - 1) * a := by
        clear s1 s2 s3 hsplit1
        induction a with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k =>
            rw [show k + 1 + 1 - 1 = k + 1 by omega, Finset.sum_range_succ, mul_add]
            have := ih (by omega) (by omega)
            rw [show k + 1 - 1 = k by omega] at this
            rw [this]; ring
      zify [show a ^ 2 ≤ 2 * m * a by nlinarith, show 1 ≤ a by omega,
            show a - 1 ≤ 2 * m - a by omega, show a ≤ 2 * m by omega] at htri ⊢
      nlinarith
    · rw [Finset.disjoint_left]; intro c hc₁ hc₂
      rw [Finset.mem_range] at hc₁; rw [Finset.mem_Ico] at hc₂; omega
    · rw [Finset.disjoint_left]; intro c hc₁ hc₂
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hc₁ hc₂; omega
  exact le_of_eq (hsum m a ha ham)

set_option maxHeartbeats 800000 in
private lemma monotone_cover_bound (m a b : ℕ) (hm : 1 ≤ m)
    (P : Fin a → ℕ → ℕ) (hP : ∀ k, IsMaxPath m (P k))
    (Q : Fin b → ℕ → ℕ) (hQ : ∀ k, IsMaxPath m (Q k))
    (hcov : ∀ v : Fin m × Fin m,
      (∃ k : Fin a, P k (v.1.1 + v.2.1) = v.1.1) ∨
      (∃ k : Fin b, Q k ((m - 1 - v.1.1) + v.2.1) = m - 1 - v.1.1)) :
    2 * m ≤ 3 * (a + b) := by
  by_cases hab : m ≤ a + b
  · omega
  push Not at hab
  by_cases ha0 : a = 0
  · subst ha0
    -- All vertices covered by b type-2 paths; flip v -> (m-1-v.1, v.2), so on antidiagonal i'+j = m-1
    -- there are m vertices, each Q k hits at most 1, so m ≤ b!
    have hmb : m ≤ b := by
      have hcard : m ≤ ((Finset.univ : Finset (Fin b)).image (fun k => Q k (m - 1))).card := by
        calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
          _ ≤ ((Finset.univ : Finset (Fin b)).image (fun k => Q k (m - 1))).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin m => m - 1 - i.1) ?_ ?_
            · intro i _
              rcases hcov (i, i) with ⟨k, _⟩ | ⟨k, hk⟩
              · exact Fin.elim0 k
              · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨k, by rwa [show m - 1 - i.1 + i.1 = m - 1 by omega] at hk⟩
            · intro i₁ _ i₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
      exact le_trans hcard (le_trans Finset.card_image_le (by simp))
    omega
  by_cases hb0 : b = 0
  · subst hb0
    have hma : m ≤ a := by
      have hcard : m ≤ ((Finset.univ : Finset (Fin a)).image (fun k => P k (m - 1))).card := by
        calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
          _ ≤ ((Finset.univ : Finset (Fin a)).image (fun k => P k (m - 1))).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin m => i.1) ?_ ?_
            · intro i _
              rcases hcov (i, ⟨m - 1 - i.1, by omega⟩) with ⟨k, hk⟩ | ⟨k, _⟩
              · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨k, by rwa [show i.1 + (m - 1 - i.1) = m - 1 by omega] at hk⟩
              · exact Fin.elim0 k
            · intro i₁ _ i₂ _ heq; exact Fin.ext heq
      exact le_trans hcard (le_trans Finset.card_image_le (by simp))
    omega
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have ham : a ≤ m := by omega
  have hbm : b ≤ m := by omega
  -- Separated paths J1 (type 1) and J2 (type 2 in flipped coordinates)
  let J1 : ℕ → ℕ → ℕ := sepJ (m := m) P
  let J2 : ℕ → ℕ → ℕ := sepJ (m := m) Q
  let U1 : Finset (Fin m × Fin m) := Finset.univ.filter (fun v =>
    v.1.1 + v.2.1 < a - 1 ∨ 2 * m - 1 - a < v.1.1 + v.2.1 ∨
    ∃ r < a, J1 r (v.1.1 + v.2.1) = v.1.1)
  let U2 : Finset (Fin m × Fin m) := Finset.univ.filter (fun v =>
    (m - 1 - v.1.1) + v.2.1 < b - 1 ∨ 2 * m - 1 - b < (m - 1 - v.1.1) + v.2.1 ∨
    ∃ s < b, J2 s ((m - 1 - v.1.1) + v.2.1) = m - 1 - v.1.1)
  -- U1 ∪ U2 = univ
  have hunion : U1 ∪ U2 = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcov v with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : v.1.1 + v.2.1 < a - 1
      · exact Or.inl h1
      by_cases h2 : 2 * m - 1 - a < v.1.1 + v.2.1
      · exact Or.inr (Or.inl h2)
      right; right
      obtain ⟨r, hr, hreq⟩ := sepJ_covers hm hP (c := v.1.1 + v.2.1) (by omega) (by omega) ha k
      exact ⟨r, hr, hreq.trans hk⟩
    · right
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : (m - 1 - v.1.1) + v.2.1 < b - 1
      · exact Or.inl h1
      by_cases h2 : 2 * m - 1 - b < (m - 1 - v.1.1) + v.2.1
      · exact Or.inr (Or.inl h2)
      right; right
      obtain ⟨s, hs, hseq⟩ :=
        sepJ_covers hm hQ (c := (m - 1 - v.1.1) + v.2.1) (by omega) (by omega) hb k
      exact ⟨s, hs, hseq.trans hk⟩
  -- Size bounds on U1 and U2
  have hU1_card : U1.card ≤ 2 * m * a - a ^ 2 := by
    refine card_U1_bound m a ha ham J1 ?_ ?_
    · intro c hc1 hc2 r hr
      have hbnd := sepJ_bounds hm hP hr hc1 hc2 ha
      dsimp only [J1]; omega
    · intro c hc1 hc2 r₁ hr₁ r₂ hr₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sepJ_lt_of_lt P hlt hr₂ hc1 hc2 ham
        dsimp only [J1] at heq; omega
      · have := sepJ_lt_of_lt P hgt hr₁ hc1 hc2 ham
        dsimp only [J1] at heq; omega
  have hU2_card : U2.card ≤ 2 * m * b - b ^ 2 := by
    let U2' : Finset (Fin m × Fin m) := Finset.univ.filter (fun v =>
      v.1.1 + v.2.1 < b - 1 ∨ 2 * m - 1 - b < v.1.1 + v.2.1 ∨
      ∃ s < b, J2 s (v.1.1 + v.2.1) = v.1.1)
    have hbij : U2.card = U2'.card := by
      refine Finset.card_bij (fun v _ => (⟨m - 1 - v.1.1, by omega⟩, v.2)) ?_ ?_ ?_
      · intro v hv; simp only [U2, U2', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ heq
        have h1 : m - 1 - v₁.1.1 = m - 1 - v₂.1.1 := congrArg (fun x => x.1.1) heq
        have h2 : v₁.2 = v₂.2 := (Prod.mk.inj heq).2
        exact Prod.ext (Fin.ext (by omega)) h2
      · intro w hw
        refine ⟨(⟨m - 1 - w.1.1, by omega⟩, w.2), ?_, ?_⟩
        · simp only [U2, U2', Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have : m - 1 - (m - 1 - w.1.1) = w.1.1 := by omega
          simpa [this] using hw
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    rw [hbij]
    refine card_U1_bound m b hb hbm J2 ?_ ?_
    · intro c hc1 hc2 s hs
      have hbnd := sepJ_bounds hm hQ hs hc1 hc2 hb
      dsimp only [J2]; omega
    · intro c hc1 hc2 s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sepJ_lt_of_lt Q hlt hs₂ hc1 hc2 hbm
        dsimp only [J2] at heq; omega
      · have := sepJ_lt_of_lt Q hgt hs₁ hc1 hc2 hbm
        dsimp only [J2] at heq; omega
  -- Define C_r ⊆ U1 (r < a) and D_s ⊆ U2 (s < b)
  let inC (r : ℕ) (v : Fin m × Fin m) : Prop :=
    if v.1.1 + v.2.1 < a - 1 ∨ 2 * m - 1 - a < v.1.1 + v.2.1 then
      (v.2.1 : ℤ) - (v.1.1 : ℤ) = (a : ℤ) - 1 - 2 * (r : ℤ)
    else
      J1 r (v.1.1 + v.2.1) = v.1.1
  let inD (s : ℕ) (v : Fin m × Fin m) : Prop :=
    if (m - 1 - v.1.1) + v.2.1 < b - 1 ∨ 2 * m - 1 - b < (m - 1 - v.1.1) + v.2.1 then
      (v.1.1 : ℤ) + (v.2.1 : ℤ) = (m : ℤ) + (b : ℤ) - 2 - 2 * (s : ℤ)
    else
      J2 s ((m - 1 - v.1.1) + v.2.1) = m - 1 - v.1.1
  -- For every (r, s) ∈ Fin a × Fin b, ∃ v ∈ U1 ∩ U2 with inC r v ∧ inD s v
  have hex : ∀ r : Fin a, ∀ s : Fin b, ∃ v : Fin m × Fin m, inC r.1 v ∧ inD s.1 v := by
    intro r s
    -- Signed distance Φ_r(i, j)
    let Φ (i j : ℕ) : ℤ :=
      if i + j < a - 1 ∨ 2 * m - 1 - a < i + j then
        (j : ℤ) - (i : ℤ) - ((a : ℤ) - 1 - 2 * (r.1 : ℤ))
      else
        2 * ((J1 r.1 (i + j) : ℤ) - (i : ℤ))
    have hΦ_zero : ∀ v : Fin m × Fin m, Φ v.1.1 v.2.1 = 0 → inC r.1 v := by
      intro v h0
      simp only [Φ, inC] at h0 ⊢
      split_ifs at h0 ⊢ <;> omega
    -- Endpoints of S_s for d = b - 1 .. 2*m - 1 - b
    -- Along S_s, at parameter t ∈ [0, 2*m - 2*b], d = b - 1 + t,
    -- i'(t) = J2 s.1 (b - 1 + t), i(t) = m - 1 - i'(t), j(t) = (b - 1 + t) - i'(t)
    let iS (t : ℕ) : ℕ := m - 1 - J2 s.1 (b - 1 + t)
    let jS (t : ℕ) : ℕ := (b - 1 + t) - J2 s.1 (b - 1 + t)
    have hS_bounds : ∀ t ≤ 2 * m - 2 * b, iS t < m ∧ jS t < m ∧
        (m - 1 - iS t) + jS t = b - 1 + t ∧ J2 s.1 ((m - 1 - iS t) + jS t) = m - 1 - iS t := by
      intro t ht
      have hbnd := sepJ_bounds hm hQ s.2 (c := b - 1 + t) (by omega) (by omega) hb
      simp only [iS, jS, J2]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show m - 1 - (m - 1 - sepJ (m := m) Q s.1 (b - 1 + t)) +
        (b - 1 + t - sepJ (m := m) Q s.1 (b - 1 + t)) = b - 1 + t by omega]
      omega
    -- Check start w_s = (m - 1 - s, b - 1 - s) and end z_s = (b - 1 - s, m - 1 - s)
    have hJ2_ep := sepJ_endpoints hm hQ s.2 hb hbm
    have hiS0 : iS 0 = m - 1 - s.1 := by simp only [iS, J2, add_zero, hJ2_ep.1]
    have hjS0 : jS 0 = b - 1 - s.1 := by simp only [jS, J2, add_zero, hJ2_ep.1]
    have hiSN : iS (2 * m - 2 * b) = b - 1 - s.1 := by
      simp only [iS, J2, show b - 1 + (2 * m - 2 * b) = 2 * m - 1 - b by omega, hJ2_ep.2]; omega
    have hjSN : jS (2 * m - 2 * b) = m - 1 - s.1 := by
      simp only [jS, J2, show b - 1 + (2 * m - 2 * b) = 2 * m - 1 - b by omega, hJ2_ep.2]; omega
    set cS : ℕ := m + b - 2 - 2 * s.1
    have hcS_mid : a - 1 ≤ cS ∧ cS ≤ 2 * m - 1 - a := by omega
    have hcS_eq0 : iS 0 + jS 0 = cS := by omega
    have hcS_eqN : iS (2 * m - 2 * b) + jS (2 * m - 2 * b) = cS := by omega
    -- Case 1 (Φ(w_s) > 0) => R_r hits cS at i > m - 1 - s, which lies in SW corner of D_s!
    by_cases hstart : 0 < Φ (iS 0) (jS 0)
    · simp only [Φ, hcS_eq0, show ¬(cS < a - 1 ∨ 2 * m - 1 - a < cS) by omega, if_false] at hstart
      dsimp only [J1] at hstart
      have hbnd1 := sepJ_bounds hm hP r.2 hcS_mid.1 hcS_mid.2 ha
      refine ⟨(⟨sepJ (m := m) P r.1 cS, by omega⟩, ⟨cS - sepJ (m := m) P r.1 cS, by omega⟩), ?_, ?_⟩
      · simp only [inC, J1, show sepJ (m := m) P r.1 cS + (cS - sepJ (m := m) P r.1 cS) = cS by omega,
          show ¬(cS < a - 1 ∨ 2 * m - 1 - a < cS) by omega, if_false]
      · simp only [inD]
        rw [if_pos (Or.inl (by omega))]; omega
    -- Case 2 (Φ(z_s) < 0) => R_r hits cS at i < b - 1 - s, which lies in NE corner of D_s!
    by_cases hend : Φ (iS (2 * m - 2 * b)) (jS (2 * m - 2 * b)) < 0
    · simp only [Φ, hcS_eqN, show ¬(cS < a - 1 ∨ 2 * m - 1 - a < cS) by omega, if_false] at hend
      dsimp only [J1] at hend
      have hbnd1 := sepJ_bounds hm hP r.2 hcS_mid.1 hcS_mid.2 ha
      refine ⟨(⟨sepJ (m := m) P r.1 cS, by omega⟩, ⟨cS - sepJ (m := m) P r.1 cS, by omega⟩), ?_, ?_⟩
      · simp only [inC, J1, show sepJ (m := m) P r.1 cS + (cS - sepJ (m := m) P r.1 cS) = cS by omega,
          show ¬(cS < a - 1 ∨ 2 * m - 1 - a < cS) by omega, if_false]
      · simp only [inD]
        rw [if_pos (Or.inr (by omega))]; omega
    -- Case 3 (Φ(w_s) ≤ 0 ≤ Φ(z_s)) => discrete IVT along S_s!
    have hstep : ∀ t < 2 * m - 2 * b,
        Φ (iS (t + 1)) (jS (t + 1)) = Φ (iS t) (jS t) ∨
        Φ (iS (t + 1)) (jS (t + 1)) = Φ (iS t) (jS t) + 1 ∨
        (2 ∣ Φ (iS t) (jS t) ∧ Φ (iS (t + 1)) (jS (t + 1)) = Φ (iS t) (jS t) + 2) := by
      intro t ht
      have hst := sepJ_step hQ s.2 (c := b - 1 + t) (by omega) (by omega)
      have hb1 := sepJ_bounds hm hQ s.2 (c := b - 1 + t) (by omega) (by omega) hb
      have hb2 := sepJ_bounds hm hQ s.2 (c := b - 1 + t + 1) (by omega) (by omega) hb
      have hJ1_ep := sepJ_endpoints hm hP r.2 ha ham
      -- Either (iS(t+1), jS(t+1)) = (iS t - 1, jS t) or (iS t, jS t + 1)
      have hmv : (iS (t + 1) + 1 = iS t ∧ jS (t + 1) = jS t) ∨
                 (iS (t + 1) = iS t ∧ jS (t + 1) = jS t + 1) := by
        simp only [iS, jS, J2, show b - 1 + (t + 1) = (b - 1 + t) + 1 by omega]
        omega
      -- Φ agrees with (j - i) - (a - 1 - 2r) at the boundaries c = a - 1 and c = 2m - 1 - a
      simp only [Φ]
      split_ifs with hA hB
      · rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (right; left; omega)
      · -- t+1 in corner (hA true), t in middle (hB false)
        dsimp only [J1]
        rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : iS t + jS t = a - 1 := by omega
          rw [heq, hJ1_ep.1]; right; left; omega
        · have heq : iS t + jS t = 2 * m - 1 - a := by omega
          rw [heq, hJ1_ep.2]; right; left; omega
      · -- t+1 in middle (hA false), t in corner (hB true)
        dsimp only [J1]
        rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : iS (t + 1) + jS (t + 1) = 2 * m - 1 - a := by omega
          rw [heq, hJ1_ep.2]; right; left; omega
        · have heq : iS (t + 1) + jS (t + 1) = a - 1 := by omega
          rw [heq, hJ1_ep.1]; right; left; omega
      · -- Middle to middle: use sepJ_step for J1
        rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hJ1s := sepJ_step hP r.2 (c := iS (t + 1) + jS (t + 1)) (by omega) (by omega)
          rw [show iS t + jS t = (iS (t + 1) + jS (t + 1)) + 1 by omega]
          dsimp only [J1]
          by_cases he : sepJ (m := m) P r.1 (iS (t + 1) + jS (t + 1) + 1) =
              sepJ (m := m) P r.1 (iS (t + 1) + jS (t + 1))
          · right; right; exact ⟨⟨_, rfl⟩, by omega⟩
          · left; omega
        · have hJ1s := sepJ_step hP r.2 (c := iS t + jS t) (by omega) (by omega)
          rw [show iS (t + 1) + jS (t + 1) = (iS t + jS t) + 1 by omega]
          dsimp only [J1]
          by_cases he : sepJ (m := m) P r.1 (iS t + jS t + 1) = sepJ (m := m) P r.1 (iS t + jS t)
          · left; omega
          · right; right; exact ⟨⟨_, rfl⟩, by omega⟩
    obtain ⟨t, ht, h0⟩ := discrete_ivt (fun t => Φ (iS t) (jS t)) hstep (by omega) (by omega)
    have htb := hS_bounds t ht
    refine ⟨(⟨iS t, htb.1⟩, ⟨jS t, htb.2.1⟩), hΦ_zero _ h0, ?_⟩
    simp only [inD]
    rw [if_neg (by rw [htb.2.2.1]; omega)]
    exact htb.2.2.2
  -- Choose witness f(r, s) ∈ U1 ∩ U2 for each (r, s) ∈ Fin a × Fin b; prove f is injective!
  choose f hfC hfD using hex
  have hf_mem : ∀ p : Fin a × Fin b, f p.1 p.2 ∈ U1 ∩ U2 := by
    intro ⟨r, s⟩
    rw [Finset.mem_inter]
    constructor
    · have hc := hfC r s
      simp only [U1, inC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      split_ifs at hc with h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨r.1, r.2, hc⟩)
    · have hd := hfD r s
      simp only [U2, inD, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      split_ifs at hd with h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨s.1, s.2, hd⟩)
  have hf_inj : Function.Injective (fun p : Fin a × Fin b => f p.1 p.2) := by
    intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
    dsimp only at heq
    have hc1 := hfC r₁ s₁; have hc2 := hfC r₂ s₂; rw [heq] at hc1
    have hd1 := hfD r₁ s₁; have hd2 := hfD r₂ s₂; rw [heq] at hd1
    have hr : r₁ = r₂ := by
      simp only [inC] at hc1 hc2
      split_ifs at hc1 hc2 with h
      · exact Fin.ext (by omega)
      · by_contra hne
        have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have := sepJ_lt_of_lt P hlt r₂.2 (c := (f r₂ s₂).1.1 + (f r₂ s₂).2.1) (by omega) (by omega) ham
          change J1 r₁.1 _ < J1 r₂.1 _ at this; omega
        · have := sepJ_lt_of_lt P hgt r₁.2 (c := (f r₂ s₂).1.1 + (f r₂ s₂).2.1) (by omega) (by omega) ham
          change J1 r₂.1 _ < J1 r₁.1 _ at this; omega
    have hs : s₁ = s₂ := by
      simp only [inD] at hd1 hd2
      split_ifs at hd1 hd2 with h
      · exact Fin.ext (by omega)
      · by_contra hne
        have hne' : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have := sepJ_lt_of_lt Q hlt s₂.2 (c := m - 1 - (f r₂ s₂).1.1 + (f r₂ s₂).2.1) (by omega) (by omega) hbm
          change J2 s₁.1 _ < J2 s₂.1 _ at this; omega
        · have := sepJ_lt_of_lt Q hgt s₁.2 (c := m - 1 - (f r₂ s₂).1.1 + (f r₂ s₂).2.1) (by omega) (by omega) hbm
          change J2 s₂.1 _ < J2 s₁.1 _ at this; omega
    exact Prod.ext hr hs
  have hinter : a * b ≤ (U1 ∩ U2).card := by
    calc a * b = (Finset.univ : Finset (Fin a × Fin b)).card := by simp
      _ ≤ (U1 ∩ U2).card := Finset.card_le_card_of_injOn (fun p => f p.1 p.2)
          (fun p _ => hf_mem p) (fun p₁ _ p₂ _ h => hf_inj h)
  have htot : m * m = (U1 ∪ U2).card := by rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hie := Finset.card_union_add_card_inter U1 U2
  zify [show a ^ 2 ≤ 2 * m * a by nlinarith, show b ^ 2 ≤ 2 * m * b by nlinarith] at hU1_card hU2_card hinter htot hie
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

/-! ## Part 2B: Novozhilov's reduction and upper bound on `A264041 (2 * n - 1)` -/

private def blkDiag (n : ℕ) (v : Fin n × Fin n × Bool) :
    Fin (2 * n - 1) × Fin (2 * n - 1) × Bool :=
  (⟨2 * v.1.1, by omega⟩, ⟨2 * v.2.1.1, by omega⟩, v.2.2)

private def auxSrc (n : ℕ) (d : Fin (2 * n - 1) × Fin (2 * n - 1) × Bool) :
    Fin n × Fin n × Bool :=
  if h1 : d.1.1 % 2 = 0 then
    if h2 : d.2.1.1 % 2 = 1 then
      (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, !d.2.2)
    else (⟨0, by have := d.1.2; omega⟩, ⟨0, by have := d.1.2; omega⟩, false)
  else
    if h2 : d.2.1.1 % 2 = 0 then
      if d.2.2 then (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, false)
      else (⟨d.1.1 / 2 + 1, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, true)
    else
      if d.2.2 then (⟨d.1.1 / 2 + 1, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, true)
      else (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, false)

private def auxDst (n : ℕ) (d : Fin (2 * n - 1) × Fin (2 * n - 1) × Bool) :
    Fin n × Fin n × Bool :=
  if h1 : d.1.1 % 2 = 0 then
    if h2 : d.2.1.1 % 2 = 1 then
      (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2 + 1, by omega⟩, !d.2.2)
    else (⟨0, by have := d.1.2; omega⟩, ⟨0, by have := d.1.2; omega⟩, false)
  else
    if h2 : d.2.1.1 % 2 = 0 then
      if d.2.2 then (⟨d.1.1 / 2 + 1, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, false)
      else (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, true)
    else
      if d.2.2 then (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2 + 1, by omega⟩, true)
      else (⟨d.1.1 / 2 + 1, by omega⟩, ⟨d.2.1.1 / 2 + 1, by omega⟩, false)

private def blkRightPt (v : Fin n × Fin n × Bool) : ℕ × ℕ :=
  if v.2.2 then (2 * v.1.1, 2 * v.2.1.1 + 1) else (2 * v.1.1 + 1, 2 * v.2.1.1 + 1)

private def blkLeftPt (v : Fin n × Fin n × Bool) : ℕ × ℕ :=
  if v.2.2 then (2 * v.1.1 + 1, 2 * v.2.1.1) else (2 * v.1.1, 2 * v.2.1.1)

private lemma blkRightPt_mem (n : ℕ) (v : Fin n × Fin n × Bool) :
    blkRightPt v ∈ diagEndpoints (blkDiag n v) := by
  cases hb : v.2.2 <;> simp [blkRightPt, diagEndpoints, blkDiag, hb]

private lemma blkLeftPt_mem (n : ℕ) (v : Fin n × Fin n × Bool) :
    blkLeftPt v ∈ diagEndpoints (blkDiag n v) := by
  cases hb : v.2.2 <;> simp [blkLeftPt, diagEndpoints, blkDiag, hb]

private lemma auxSrc_pt_mem {n : ℕ} (d : Fin (2 * n - 1) × Fin (2 * n - 1) × Bool)
    (hnon : ¬(d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0)) :
    blkRightPt (auxSrc n d) ∈ diagEndpoints d := by
  have hr : d.1.1 % 2 = 0 ∨ d.1.1 % 2 = 1 := by omega
  have hc : d.2.1.1 % 2 = 0 ∨ d.2.1.1 % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hc with hc | hc <;> cases hb : d.2.2
  · exact (hnon ⟨hr, hc⟩).elim
  · exact (hnon ⟨hr, hc⟩).elim
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; left; omega
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; right; omega
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; right; omega
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; left; omega
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; left; omega
  · simp [auxSrc, blkRightPt, diagEndpoints, hr, hc, hb]; right; omega

private lemma auxDst_pt_mem {n : ℕ} (d : Fin (2 * n - 1) × Fin (2 * n - 1) × Bool)
    (hnon : ¬(d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0)) :
    blkLeftPt (auxDst n d) ∈ diagEndpoints d := by
  have hr : d.1.1 % 2 = 0 ∨ d.1.1 % 2 = 1 := by omega
  have hc : d.2.1.1 % 2 = 0 ∨ d.2.1.1 % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hc with hc | hc <;> cases hb : d.2.2
  · exact (hnon ⟨hr, hc⟩).elim
  · exact (hnon ⟨hr, hc⟩).elim
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; right; omega
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; left; omega
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; left; omega
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; right; omega
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; right; omega
  · simp [auxDst, blkLeftPt, diagEndpoints, hr, hc, hb]; left; omega

private lemma auxEdge_mono {n : ℕ} (d : Fin (2 * n - 1) × Fin (2 * n - 1) × Bool)
    (hnon : ¬(d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0)) :
    (auxSrc n d).2.2 = (auxDst n d).2.2 ∧
    ((auxSrc n d).2.2 = false →
      (auxSrc n d).1.1 ≤ (auxDst n d).1.1 ∧
      (auxSrc n d).2.1.1 ≤ (auxDst n d).2.1.1 ∧
      (auxSrc n d).1.1 + (auxSrc n d).2.1.1 < (auxDst n d).1.1 + (auxDst n d).2.1.1) ∧
    ((auxSrc n d).2.2 = true →
      (auxDst n d).1.1 ≤ (auxSrc n d).1.1 ∧
      (auxSrc n d).2.1.1 ≤ (auxDst n d).2.1.1 ∧
      (n - 1 - (auxSrc n d).1.1) + (auxSrc n d).2.1.1 <
        (n - 1 - (auxDst n d).1.1) + (auxDst n d).2.1.1) := by
  have hr : d.1.1 % 2 = 0 ∨ d.1.1 % 2 = 1 := by omega
  have hc : d.2.1.1 % 2 = 0 ∨ d.2.1.1 % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hc with hc | hc <;> cases hb : d.2.2
  · exact (hnon ⟨hr, hc⟩).elim
  · exact (hnon ⟨hr, hc⟩).elim
  · simp [auxSrc, auxDst, hr, hc, hb]
  · simp [auxSrc, auxDst, hr, hc, hb]
  · simp [auxSrc, auxDst, hr, hc, hb]; omega
  · simp [auxSrc, auxDst, hr, hc, hb]
  · simp [auxSrc, auxDst, hr, hc, hb]; omega
  · simp [auxSrc, auxDst, hr, hc, hb]; omega

private def auxPot (n : ℕ) (v : Fin n × Fin n × Bool) : ℕ :=
  if v.2.2 then (n - 1 - v.1.1) + v.2.1.1 else v.1.1 + v.2.1.1

private lemma admissible_upper_bound {n : ℕ} (hn : 1 ≤ n)
    (D : Finset (Fin (2 * n - 1) × Fin (2 * n - 1) × Bool)) (hD : IsAdmissible D) :
    3 * D.card ≤ 6 * n ^ 2 - 2 * n := by
  classical
  let Dblk := D.filter (fun d => d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0)
  let Dnon := D.filter (fun d => ¬(d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0))
  have hD_split : D.card = Dblk.card + Dnon.card := by
    simpa [Dblk, Dnon] using (Finset.card_filter_add_card_filter_not
      (s := D) (p := fun d => d.1.1 % 2 = 0 ∧ d.2.1.1 % 2 = 0)).symm
  let VH : Finset (Fin n × Fin n × Bool) := Finset.univ.filter (fun v => blkDiag n v ∉ D)
  have hVH_card : VH.card + Dblk.card = 2 * n ^ 2 := by
    have hDblk_eq : Dblk.card = (Finset.univ.filter (fun v : Fin n × Fin n × Bool => blkDiag n v ∈ D)).card := by
      refine Finset.card_bij (fun d _ => (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, d.2.2))
        ?_ ?_ ?_
      · intro d hd
        simp only [Dblk, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        have h1 : blkDiag n (⟨d.1.1 / 2, by omega⟩, ⟨d.2.1.1 / 2, by omega⟩, d.2.2) = d := by
          rcases d with ⟨⟨r, hr⟩, ⟨c, hc⟩, b⟩
          dsimp only at hd
          simp only [blkDiag, Prod.mk.injEq, Fin.mk.injEq]
          exact ⟨by omega, by omega, trivial⟩
        rw [h1]; exact hd.1
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Dblk, Finset.mem_filter] at hd₁ hd₂
        rcases d₁ with ⟨⟨r₁, _⟩, ⟨c₁, _⟩, b₁⟩
        rcases d₂ with ⟨⟨r₂, _⟩, ⟨c₂, _⟩, b₂⟩
        dsimp only at hd₁ hd₂ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) heq.2.2)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨blkDiag n v, ?_, ?_⟩
        · simp [Dblk, blkDiag]; exact hv
        · rcases v with ⟨⟨i, _⟩, ⟨j, _⟩, b⟩
          simp [blkDiag]
    rw [hDblk_eq, add_comm]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n × Bool))) (p := fun v => blkDiag n v ∈ D)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at htot
    linarith
  -- Endpoints of non-block diagonals lie in VH
  have hsrc_mem : ∀ d ∈ Dnon, auxSrc n d ∈ VH := by
    intro d hd
    simp only [Dnon, VH, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    intro hmem
    have hne : d ≠ blkDiag n (auxSrc n d) := by
      intro heq; apply hd.2; rw [heq]; simp [blkDiag]
    have hdisj := (hD d hd.1 (blkDiag n (auxSrc n d)) hmem hne).2
    exact Finset.disjoint_left.mp hdisj (auxSrc_pt_mem d hd.2) (blkRightPt_mem n (auxSrc n d))
  have hdst_mem : ∀ d ∈ Dnon, auxDst n d ∈ VH := by
    intro d hd
    simp only [Dnon, VH, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    intro hmem
    have hne : d ≠ blkDiag n (auxDst n d) := by
      intro heq; apply hd.2; rw [heq]; simp [blkDiag]
    have hdisj := (hD d hd.1 (blkDiag n (auxDst n d)) hmem hne).2
    exact Finset.disjoint_left.mp hdisj (auxDst_pt_mem d hd.2) (blkLeftPt_mem n (auxDst n d))
  -- auxSrc and auxDst are injective on Dnon
  have hsrc_inj : Set.InjOn (auxSrc n) (Dnon : Set _) := by
    intro d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    simp only [Finset.mem_coe, Dnon, Finset.mem_filter] at hd₁ hd₂
    have hdisj := (hD d₁ hd₁.1 d₂ hd₂.1 hne).2
    have h1 := auxSrc_pt_mem d₁ hd₁.2
    have h2 := auxSrc_pt_mem d₂ hd₂.2
    rw [heq] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hdst_inj : Set.InjOn (auxDst n) (Dnon : Set _) := by
    intro d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    simp only [Finset.mem_coe, Dnon, Finset.mem_filter] at hd₁ hd₂
    have hdisj := (hD d₁ hd₁.1 d₂ hd₂.1 hne).2
    have h1 := auxDst_pt_mem d₁ hd₁.2
    have h2 := auxDst_pt_mem d₂ hd₂.2
    rw [heq] at h1
    exact Finset.disjoint_left.mp hdisj h1 h2
  -- Sources = VH \ Dnon.image (auxDst n)
  let Sources := VH \ Dnon.image (auxDst n)
  have himg_sub : Dnon.image (auxDst n) ⊆ VH := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨d, hd, rfl⟩; exact hdst_mem d hd
  have hSrc_card : Sources.card + D.card = 2 * n ^ 2 := by
    have h1 : Sources.card + (Dnon.image (auxDst n)).card = VH.card := by
      rw [Finset.card_sdiff_of_subset himg_sub]
      have := Finset.card_le_card himg_sub; omega
    have h2 : (Dnon.image (auxDst n)).card = Dnon.card := Finset.card_image_of_injOn hdst_inj
    omega
  -- Reachability relation u →* v along edges of Dnon
  let Reach : (Fin n × Fin n × Bool) → (Fin n × Fin n × Bool) → Prop :=
    Relation.ReflTransGen (fun x y => ∃ d ∈ Dnon, auxSrc n d = x ∧ auxDst n d = y)
  -- Every vertex in VH is reachable from some source in Sources
  have hreach_src : ∀ v ∈ VH, ∃ u ∈ Sources, Reach u v := by
    intro v
    induction hpot : auxPot n v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      intro hv
      by_cases hmem : v ∈ Dnon.image (auxDst n)
      · rcases Finset.mem_image.mp hmem with ⟨d, hd, hdv⟩
        have hnon := (Finset.mem_filter.mp hd).2
        have hm := auxEdge_mono d hnon
        have hlt : auxPot n (auxSrc n d) < auxPot n v := by
          rw [← hdv]; simp only [auxPot]
          cases hb : (auxSrc n d).2.2
          · rw [← hm.1, hb]; simp; exact (hm.2.1 hb).2.2
          · rw [← hm.1, hb]; simp; exact (hm.2.2 hb).2.2
        obtain ⟨u, hu, hru⟩ := ih (auxPot n (auxSrc n d)) (by omega) (auxSrc n d) rfl (hsrc_mem d hd)
        exact ⟨u, hu, hru.tail ⟨d, hd, rfl, hdv⟩⟩
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hmem⟩, Relation.ReflTransGen.refl⟩
  -- Forward determinism (if Reach u v₁ and Reach u v₂, then Reach v₁ v₂ ∨ Reach v₂ v₁)
  have hdet : ∀ {x y₁ y₂}, (∃ d ∈ Dnon, auxSrc n d = x ∧ auxDst n d = y₁) →
      (∃ d ∈ Dnon, auxSrc n d = x ∧ auxDst n d = y₂) → y₁ = y₂ := by
    rintro x y₁ y₂ ⟨d₁, hd₁, h1s, rfl⟩ ⟨d₂, hd₂, h2s, rfl⟩
    rw [hsrc_inj hd₁ hd₂ (h1s.trans h2s.symm)]
  have hchain : ∀ {u v₁ v₂}, Reach u v₁ → Reach u v₂ → Reach v₁ v₂ ∨ Reach v₂ v₁ := by
    intro u v₁ v₂ h1
    induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl => intro h2; exact Or.inl h2
    | head hstep _ ih =>
      intro h2
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inr (Relation.ReflTransGen.head hstep ‹_›)
      | head hstep' hrest =>
        have heq := hdet hstep hstep'
        subst heq
        exact ih hrest
  -- Reach preserves type and respects ≤₁ (for false) and ≤₂ (for true)
  have hreach_ord : ∀ {u v}, Reach u v →
      u.2.2 = v.2.2 ∧
      (u.2.2 = false → u.1.1 ≤ v.1.1 ∧ u.2.1.1 ≤ v.2.1.1) ∧
      (u.2.2 = true → v.1.1 ≤ u.1.1 ∧ u.2.1.1 ≤ v.2.1.1) := by
    intro u v h
    induction h with
    | refl => exact ⟨rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hd, rfl, rfl⟩
      have hm := auxEdge_mono d (Finset.mem_filter.mp hd).2
      refine ⟨ih.1.trans hm.1, fun hf => ?_, fun ht => ?_⟩
      · have := ih.2.1 hf; have := hm.2.1 (ih.1.symm.trans hf); omega
      · have := ih.2.2 ht; have := hm.2.2 (ih.1.symm.trans ht); omega
  -- Split Sources into type 1 (false) and type 2 (true)
  let Src1 := Sources.filter (fun u => u.2.2 = false)
  let Src2 := Sources.filter (fun u => u.2.2 = true)
  have hSrc_split : Sources.card = Src1.card + Src2.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Sources) (p := fun u => u.2.2 = false)
    have h2 : Sources.filter (fun u => ¬u.2.2 = false) = Src2 := by
      ext u; simp [Src2]
    rw [h2] at h; exact h.symm
  -- Extend each source's reachable fiber to a maximal path!
  have hP1 : ∀ u ∈ Src1, ∃ p : ℕ → ℕ, IsMaxPath n p ∧
      ∀ v : Fin n × Fin n, Reach u (v.1, v.2, false) → p (v.1.1 + v.2.1) = v.1.1 := by
    intro u hu
    let fib : Finset (Fin n × Fin n) := Finset.univ.filter (fun v => Reach u (v.1, v.2, false))
    obtain ⟨p, hp, hpf⟩ := extend_chain_type1 hn fib (by
      intro v₁ hv₁ v₂ hv₂
      rw [Finset.mem_filter] at hv₁ hv₂
      rcases hchain hv₁.2 hv₂.2 with h | h
      · left; exact (hreach_ord h).2.1 rfl
      · right; exact (hreach_ord h).2.1 rfl)
    exact ⟨p, hp, fun v hv => hpf v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
  have hP2 : ∀ u ∈ Src2, ∃ q : ℕ → ℕ, IsMaxPath n q ∧
      ∀ v : Fin n × Fin n, Reach u (v.1, v.2, true) →
        q ((n - 1 - v.1.1) + v.2.1) = n - 1 - v.1.1 := by
    intro u hu
    let fib : Finset (Fin n × Fin n) := Finset.univ.filter (fun w =>
      Reach u (⟨n - 1 - w.1.1, by omega⟩, w.2, true))
    obtain ⟨q, hq, hqf⟩ := extend_chain_type1 hn fib (by
      intro w₁ hw₁ w₂ hw₂
      rw [Finset.mem_filter] at hw₁ hw₂
      rcases hchain hw₁.2 hw₂.2 with h | h
      · left; have := (hreach_ord h).2.2 rfl; dsimp only at this; exact ⟨by simp only [Fin.le_def]; omega, this.2⟩
      · right; have := (hreach_ord h).2.2 rfl; dsimp only at this; exact ⟨by simp only [Fin.le_def]; omega, this.2⟩)
    refine ⟨q, hq, fun v hv => ?_⟩
    have hmem : (⟨n - 1 - v.1.1, by omega⟩, v.2) ∈ fib := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : (⟨n - 1 - (n - 1 - v.1.1), by omega⟩ : Fin n) = v.1 := Fin.ext (by dsimp only; omega)
      simpa [this] using hv
    exact hqf _ hmem
  -- Index Src1 by Fin Src1.card and Src2 by Fin Src2.card
  let e1 : Fin Src1.card ≃ {u // u ∈ Src1} := (Fintype.equivFinOfCardEq (Fintype.card_coe Src1)).symm
  let e2 : Fin Src2.card ≃ {u // u ∈ Src2} := (Fintype.equivFinOfCardEq (Fintype.card_coe Src2)).symm
  choose P hP hPcov using fun k : Fin Src1.card => hP1 (e1 k).1 (e1 k).2
  choose Q hQ hQcov using fun k : Fin Src2.card => hP2 (e2 k).1 (e2 k).2
  have hcov : ∀ v : Fin n × Fin n,
      (∃ k : Fin Src1.card, P k (v.1.1 + v.2.1) = v.1.1) ∨
      (∃ k : Fin Src2.card, Q k ((n - 1 - v.1.1) + v.2.1) = n - 1 - v.1.1) := by
    intro v
    -- At least one of (v.1, v.2, false) or (v.1, v.2, true) is in VH
    have hvH : (v.1, v.2, false) ∈ VH ∨ (v.1, v.2, true) ∈ VH := by
      by_contra h
      push Not at h
      simp only [VH, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
      have hne : blkDiag n (v.1, v.2, false) ≠ blkDiag n (v.1, v.2, true) := by simp [blkDiag]
      exact (hD _ h.1 _ h.2 hne).1 rfl
    rcases hvH with hvF | hvT
    · obtain ⟨u, hu, hru⟩ := hreach_src _ hvF
      have huF : u.2.2 = false := (hreach_ord hru).1
      have hu1 : u ∈ Src1 := Finset.mem_filter.mpr ⟨hu, huF⟩
      left
      refine ⟨e1.symm ⟨u, hu1⟩, ?_⟩
      have := hPcov (e1.symm ⟨u, hu1⟩) v
      simp only [Equiv.apply_symm_apply] at this
      exact this hru
    · obtain ⟨u, hu, hru⟩ := hreach_src _ hvT
      have huT : u.2.2 = true := (hreach_ord hru).1
      have hu2 : u ∈ Src2 := Finset.mem_filter.mpr ⟨hu, huT⟩
      right
      refine ⟨e2.symm ⟨u, hu2⟩, ?_⟩
      have := hQcov (e2.symm ⟨u, hu2⟩) v
      simp only [Equiv.apply_symm_apply] at this
      exact this hru
  have hbound := monotone_cover_bound n Src1.card Src2.card hn P hP Q hQ hcov
  omega

private lemma A264041_odd_le {n : ℕ} (hn : 1 ≤ n) :
    A264041 (2 * n - 1) ≤ n * (2 * n - 1) + n / 3 := by
  unfold A264041
  apply csSup_le
  · exact ⟨0, ∅, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
  · rintro k ⟨D, hD, rfl⟩
    have h := admissible_upper_bound hn D hD
    have : 6 * n ^ 2 - 2 * n = 3 * (n * (2 * n - 1)) + n := by
      zify [show 1 ≤ 2 * n by omega, show 2 * n ≤ 6 * n ^ 2 by nlinarith]; ring
    omega

/-! ## Part 3: Lower bound on `A264041 (2 * n - 1)` -/

private lemma A264041_bddAbove (m : ℕ) :
    BddAbove {k : ℕ | ∃ D : Finset (Fin m × Fin m × Bool), IsAdmissible D ∧ D.card = k} := by
  refine ⟨2 * m * m, ?_⟩
  rintro k ⟨D, _, rfl⟩
  calc D.card ≤ (Finset.univ : Finset (Fin m × Fin m × Bool)).card := Finset.card_le_univ _
    _ = m * (m * 2) := by simp [Fintype.card_prod]
    _ = 2 * m * m := by ring

private lemma A264041_ge_of_admissible {m : ℕ} (D : Finset (Fin m × Fin m × Bool))
    (hD : IsAdmissible D) : D.card ≤ A264041 m :=
  le_csSup (A264041_bddAbove m) ⟨D, hD, rfl⟩

/-- Border extension (Novozhilov Lemma 2 / Boyland et al.):
`A264041 m + 2 * m + 3 ≤ A264041 (m + 2)`. -/
private lemma A264041_step2 (m : ℕ) : A264041 m + 2 * m + 3 ≤ A264041 (m + 2) := by
  have hne : {k : ℕ | ∃ D : Finset (Fin m × Fin m × Bool), IsAdmissible D ∧ D.card = k}.Nonempty :=
    ⟨0, ∅, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
  obtain ⟨D, hD, hDcard⟩ := Nat.sSup_mem hne (A264041_bddAbove m)
  change D.card = A264041 m at hDcard
  rw [← hDcard]
  let lift : Fin m × Fin m × Bool → Fin (m + 2) × Fin (m + 2) × Bool :=
    fun d => (⟨d.1.1, by omega⟩, ⟨d.2.1.1 + 2, by omega⟩, d.2.2)
  let Dshift : Finset (Fin (m + 2) × Fin (m + 2) × Bool) := D.image lift
  let leftCol : Finset (Fin (m + 2) × Fin (m + 2) × Bool) :=
    (Finset.univ : Finset (Fin (m + 2))).image (fun r => (r, ⟨0, by omega⟩, true))
  let botRow : Finset (Fin (m + 2) × Fin (m + 2) × Bool) :=
    (Finset.univ : Finset (Fin (m + 1))).image (fun c => (⟨m + 1, by omega⟩, ⟨c.1 + 1, by omega⟩, true))
  let D' := Dshift ∪ (leftCol ∪ botRow)
  have hlift_inj : Function.Injective lift := by
    intro d₁ d₂ h; simp only [lift, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext (by omega)) h.2.2)
  have hcard1 : Dshift.card = D.card := Finset.card_image_of_injective _ hlift_inj
  have hcard2 : leftCol.card = m + 2 := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by simpa using congrArg Prod.fst h)]
    simp
  have hcard3 : botRow.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => by
      have := congrArg (fun x => x.2.1.1) h; dsimp only at this; exact Fin.ext (by omega))]
    simp
  have hdisj23 : Disjoint leftCol botRow := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [leftCol, botRow, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨c, hc⟩
    have := congrArg (fun x => x.2.1.1) hc; simp at this
  have hdisj1 : Disjoint Dshift (leftCol ∪ botRow) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Dshift, leftCol, botRow, lift, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨d0, _, rfl⟩
    rcases h2 with ⟨r, hr⟩ | ⟨c, hc⟩
    · have := congrArg (fun x => x.2.1.1) hr; simp at this
    · have := congrArg (fun x => x.1.1) hc; simp at this; omega
  have hD'_card : D'.card = D.card + 2 * m + 3 := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23,
      hcard1, hcard2, hcard3]
    omega
  rw [← hD'_card]
  apply A264041_ge_of_admissible
  have hlift_ep : ∀ (a : Fin m × Fin m × Bool) (p : ℕ × ℕ),
      p ∈ diagEndpoints (lift a) → p.1 ≤ m ∧ 2 ≤ p.2 ∧ (p.1, p.2 - 2) ∈ diagEndpoints a := by
    intro a p hp
    rcases a with ⟨⟨r, hr⟩, ⟨c, hc⟩, b⟩
    cases b <;>
      simp only [lift, diagEndpoints, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hp ⊢ <;>
      rcases hp with rfl | rfl <;>
      refine ⟨by omega, by omega, ?_⟩
    · left; exact Prod.ext rfl (by omega)
    · right; exact Prod.ext rfl (by omega)
    · left; exact Prod.ext rfl (by omega)
    · right; exact Prod.ext rfl (by omega)
  have hleft_ep : ∀ (r : Fin (m + 2)) (p : ℕ × ℕ),
      p ∈ diagEndpoints (r, (⟨0, by omega⟩ : Fin (m + 2)), true) → p.2 ≤ 1 := by
    intro r p hp
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  have hbot_ep : ∀ (c : Fin (m + 1)) (p : ℕ × ℕ),
      p ∈ diagEndpoints ((⟨m + 1, by omega⟩ : Fin (m + 2)), (⟨c.1 + 1, by omega⟩ : Fin (m + 2)), true) →
      m + 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    intro c p hp
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [D', Dshift, leftCol, botRow, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hd₁ hd₂
  rcases hd₁ with ⟨a₁, ha₁, rfl⟩ | ⟨r₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
  rcases hd₂ with ⟨a₂, ha₂, rfl⟩ | ⟨r₂, rfl⟩ | ⟨c₂, rfl⟩
  · have hne' : a₁ ≠ a₂ := fun h => hne (by rw [h])
    have hadm := hD a₁ ha₁ a₂ ha₂ hne'
    refine ⟨?_, ?_⟩
    · intro heq; apply hadm.1
      simp only [lift, Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext (by dsimp only; omega))
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact Finset.disjoint_left.mp hadm.2 (hlift_ep a₁ p hp1).2.2 (hlift_ep a₂ p hp2).2.2
  · refine ⟨fun h => by have := congrArg (fun x => x.2.1) h; simp [lift] at this, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (hlift_ep a₁ p hp1).2.1; have := hleft_ep r₂ p hp2; omega
  · refine ⟨fun h => by have := congrArg (fun x => x.1.1) h; simp [lift] at this; omega, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (hlift_ep a₁ p hp1).1; have := (hbot_ep c₂ p hp2).1; omega
  · refine ⟨fun h => by have := congrArg (fun x => x.2.1) h; simp [lift] at this, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := hleft_ep r₁ p hp1; have := (hlift_ep a₂ p hp2).2.1; omega
  · refine ⟨fun h => hne (by simp at h; rw [h]), ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with hp2 | hp2 <;> simp only [Prod.mk.injEq] at hp2
    · exact hne (by have h : r₁ = r₂ := Fin.ext hp2.1; subst h; rfl)
    · omega
    · omega
    · exact hne (by have h : r₁ = r₂ := Fin.ext (by omega); subst h; rfl)
  · refine ⟨fun h => by have := congrArg (fun x => x.2.1) h; simp at this, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with hp2 | hp2 <;> simp only [Prod.mk.injEq] at hp2 <;> omega
  · refine ⟨fun h => by have := congrArg (fun x => x.1.1) h; simp [lift] at this; omega, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (hbot_ep c₁ p hp1).1; have := (hlift_ep a₂ p hp2).1; omega
  · refine ⟨fun h => by have := congrArg (fun x => x.2.1) h; simp at this, ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with hp2 | hp2 <;> simp only [Prod.mk.injEq] at hp2 <;> omega
  · refine ⟨fun h => hne (by simp only [Prod.mk.injEq, Fin.mk.injEq] at h; have hc : c₁ = c₂ := Fin.ext (by omega); subst hc; rfl), ?_⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [diagEndpoints, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with hp2 | hp2 <;> simp only [Prod.mk.injEq] at hp2
    · exact hne (by have hc : c₁ = c₂ := Fin.ext (by omega); subst hc; rfl)
    · omega
    · omega
    · exact hne (by have hc : c₁ = c₂ := Fin.ext (by omega); subst hc; rfl)

/-- Boyland-Pinter-Lauko-Roth-Schoenfield-Wasielewski construction for `(6*k - 1) × (6*k - 1)`. -/
private def inCenter (k r c : ℕ) (b : Bool) : Prop :=
  2 * k - 1 ≤ r ∧ r ≤ 4 * k - 1 ∧ 2 * k - 1 ≤ c ∧ c ≤ 4 * k - 1 ∧
  if b then (r - (2 * k - 1)) % 2 = 0 ∧ (c - (2 * k - 1)) % 2 = 1
  else (r - (2 * k - 1)) % 2 = 1 ∧ (c - (2 * k - 1)) % 2 = 0

private def inTop (k r c : ℕ) : Prop :=
  r < 2 * k - 1 ∧
  ((r % 2 = 0 ∧ c < 4 * k - 2 - r) ∨
   (c % 2 = 0 ∧ 2 * k ≤ c ∧ c ≤ 4 * k - 2 ∧ 4 * k - 2 - c ≤ r))

private def inBP (k r c : ℕ) (b : Bool) : Prop :=
  inCenter k r c b ∨
  if b then inTop k r c ∨ inTop k (6 * k - 2 - r) (6 * k - 2 - c)
  else inTop k (6 * k - 2 - c) r ∨ inTop k c (6 * k - 2 - r)

private instance (k r c : ℕ) (b : Bool) : Decidable (inCenter k r c b) := by
  unfold inCenter; infer_instance
private instance (k r c : ℕ) : Decidable (inTop k r c) := by
  unfold inTop; infer_instance
private instance (k r c : ℕ) (b : Bool) : Decidable (inBP k r c b) := by
  unfold inBP; infer_instance

private lemma inBP_admissible {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissible ((Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => inBP k d.1.1 d.2.1.1 d.2.2)) := by
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
  rcases d₁ with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩, b₁⟩
  rcases d₂ with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩, b₂⟩
  dsimp only at hd₁ hd₂
  have hcell : (⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩) ≠ ((⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩) : Fin (6 * k - 1) × Fin (6 * k - 1)) := by
    intro heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [inBP, inCenter, inTop, Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂; omega
    · simp only [inBP, inCenter, inTop, Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂; omega
    · exact hne rfl
  refine ⟨hcell, ?_⟩
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  cases b₁ <;> cases b₂ <;>
    simp only [diagEndpoints, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hp1 hp2 <;>
    rcases hp1 with rfl | rfl <;> rcases hp2 with hp2 | hp2 <;>
    simp only [Prod.mk.injEq] at hp2
  all_goals
    first
    | (exact hcell (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))
    | (simp only [inBP, Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
       rcases hd₁ with h1 | h1 | h1 <;> rcases hd₂ with h2 | h2 | h2 <;>
         simp only [inCenter, inTop, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega)

private lemma card_inTop {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1))).filter
      (fun p => inTop k p.1.1 p.2.1)).card = 4 * k ^ 2 - k := by
  let S := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1))).filter
    (fun p => inTop k p.1.1 p.2.1)
  let A := S.filter (fun p => p.1.1 % 2 = 0)
  let B := S.filter (fun p => p.1.1 % 2 = 1)
  have hAB : S.card = A.card + B.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1.1 % 2 = 0)
    have hB : S.filter (fun p => ¬p.1.1 % 2 = 0) = B := by
      ext p; simp only [B, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
    rw [hB] at h; exact h.symm
  have hA : 2 * A.card = 7 * k ^ 2 - k := by
    have hpart : A.card = ∑ i ∈ Finset.range k,
        (A.filter (fun p => p.1.1 = 2 * i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hp
          have hpA := Finset.mem_filter.mp hp
          have htop : inTop k p.1.1 p.2.1 := (Finset.mem_filter.mp hpA.1).2
          have hmod : p.1.1 % 2 = 0 := hpA.2
          exact ⟨p.1.1 / 2, by unfold inTop at htop; omega, hp, by omega⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega
    have hrow : ∀ i ∈ Finset.range k,
        (A.filter (fun p => p.1.1 = 2 * i)).card = 4 * k - 1 - i := by
      intro i hi; rw [Finset.mem_range] at hi
      let L : Finset (Fin (6 * k - 1) × Fin (6 * k - 1)) := (Finset.range (4 * k - 2 - 2 * i)).image
        (fun c => (⟨2 * i, by omega⟩, ⟨c % (6 * k - 1), Nat.mod_lt _ (by omega)⟩))
      let R : Finset (Fin (6 * k - 1) × Fin (6 * k - 1)) := (Finset.range (i + 1)).image
        (fun t => (⟨2 * i, by omega⟩, ⟨(4 * k - 2 - 2 * i + 2 * t) % (6 * k - 1), Nat.mod_lt _ (by omega)⟩))
      have heq : A.filter (fun p => p.1.1 = 2 * i) = L ∪ R := by
        ext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
        simp only [A, S, L, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, Fin.mk.injEq]
        simp only [inTop]
        constructor
        · rintro ⟨⟨⟨_, h1 | h2⟩, _⟩, rfl⟩
          · left; exact ⟨c, by omega, rfl, Nat.mod_eq_of_lt (by omega)⟩
          · by_cases hlt : c < 4 * k - 2 - 2 * i
            · left; exact ⟨c, hlt, rfl, Nat.mod_eq_of_lt (by omega)⟩
            · right; refine ⟨(c - (4 * k - 2 - 2 * i)) / 2, by omega, rfl, ?_⟩
              rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rintro (⟨c', hc', rfl, hce⟩ | ⟨t, ht, rfl, hce⟩)
          · rw [Nat.mod_eq_of_lt (by omega)] at hce; subst hce
            exact ⟨⟨⟨by omega, Or.inl ⟨by omega, hc'⟩⟩, by omega⟩, rfl⟩
          · rw [Nat.mod_eq_of_lt (by omega)] at hce; subst hce
            exact ⟨⟨⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩, by omega⟩, rfl⟩
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [L, R, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨c', hc', rfl⟩; rcases h2 with ⟨t, ht, heq⟩
        have := congrArg (fun x => x.2.1) heq
        simp only [Nat.mod_eq_of_lt (show c' < 6 * k - 1 by omega),
          Nat.mod_eq_of_lt (show 4 * k - 2 - 2 * i + 2 * t < 6 * k - 1 by omega)] at this
        omega
      have hcL : L.card = 4 * k - 2 - 2 * i := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h => by
          rw [Finset.mem_coe, Finset.mem_range] at ha hb
          have := congrArg (fun x => x.2.1) h
          simp only [Nat.mod_eq_of_lt (show a < 6 * k - 1 by omega),
            Nat.mod_eq_of_lt (show b < 6 * k - 1 by omega)] at this
          exact this), Finset.card_range]
      have hcR : R.card = i + 1 := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h => by
          rw [Finset.mem_coe, Finset.mem_range] at ha hb
          have := congrArg (fun x => x.2.1) h
          simp only [Nat.mod_eq_of_lt (show 4 * k - 2 - 2 * i + 2 * a < 6 * k - 1 by omega),
            Nat.mod_eq_of_lt (show 4 * k - 2 - 2 * i + 2 * b < 6 * k - 1 by omega)] at this
          omega), Finset.card_range]
      rw [heq, Finset.card_union_of_disjoint hdisj, hcL, hcR]; omega
    rw [hpart, Finset.sum_congr rfl hrow]
    have hsum : ∀ n : ℕ, n ≤ k → 2 * ∑ i ∈ Finset.range n, (4 * k - 1 - i) + n + n ^ 2 = 8 * k * n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hih := ih (by omega)
        zify [show 1 ≤ 4 * k by omega, show n ≤ 4 * k - 1 by omega] at hih ⊢; linarith
    have hsk := hsum k le_rfl
    zify [show k ≤ 7 * k ^ 2 by nlinarith] at hsk ⊢; linarith
  have hB : 2 * B.card = k ^ 2 - k := by
    have hpart : B.card = ∑ i ∈ Finset.range (k - 1),
        (B.filter (fun p => p.1.1 = 2 * i + 1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hp
          have hpB := Finset.mem_filter.mp hp
          have htop : inTop k p.1.1 p.2.1 := (Finset.mem_filter.mp hpB.1).2
          have hmod : p.1.1 % 2 = 1 := hpB.2
          exact ⟨p.1.1 / 2, by unfold inTop at htop; omega, hp, by omega⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega
    have hrow : ∀ i ∈ Finset.range (k - 1),
        (B.filter (fun p => p.1.1 = 2 * i + 1)).card = i + 1 := by
      intro i hi; rw [Finset.mem_range] at hi
      let R : Finset (Fin (6 * k - 1) × Fin (6 * k - 1)) := (Finset.range (i + 1)).image
        (fun t => (⟨2 * i + 1, by omega⟩, ⟨(4 * k - 2 - 2 * i + 2 * t) % (6 * k - 1), Nat.mod_lt _ (by omega)⟩))
      have heq : B.filter (fun p => p.1.1 = 2 * i + 1) = R := by
        ext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
        simp only [B, S, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range, Prod.mk.injEq, Fin.mk.injEq]
        simp only [inTop]
        constructor
        · rintro ⟨⟨⟨_, h1 | h2⟩, _⟩, rfl⟩
          · omega
          · refine ⟨(c - (4 * k - 2 - 2 * i)) / 2, by omega, rfl, ?_⟩
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rintro ⟨t, ht, rfl, hce⟩
          rw [Nat.mod_eq_of_lt (by omega)] at hce; subst hce
          exact ⟨⟨⟨by omega, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩, by omega⟩, rfl⟩
      rw [heq, Finset.card_image_of_injOn (fun a ha b hb h => by
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        have := congrArg (fun x => x.2.1) h
        simp only [Nat.mod_eq_of_lt (show 4 * k - 2 - 2 * i + 2 * a < 6 * k - 1 by omega),
          Nat.mod_eq_of_lt (show 4 * k - 2 - 2 * i + 2 * b < 6 * k - 1 by omega)] at this
        omega), Finset.card_range]
    rw [hpart, Finset.sum_congr rfl hrow]
    have htri : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [htri (k - 1)]
    zify [show 1 ≤ k by omega, show k ≤ k ^ 2 by nlinarith]; ring
  zify [show k ≤ 4 * k ^ 2 by nlinarith, show k ≤ 7 * k ^ 2 by nlinarith,
        show k ≤ k ^ 2 by nlinarith] at hAB hA hB ⊢
  linarith

private lemma A264041_6k_sub_1_ge {k : ℕ} (hk : 1 ≤ k) :
    18 * k ^ 2 - 2 * k ≤ A264041 (6 * k - 1) := by
  let D := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
    (fun d => inBP k d.1.1 d.2.1.1 d.2.2)
  have hcard : D.card = 18 * k ^ 2 - 2 * k := by
    let D0 := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => inCenter k d.1.1 d.2.1.1 d.2.2)
    let D1 := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => d.2.2 = true ∧ inTop k d.1.1 d.2.1.1)
    let D2 := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => d.2.2 = true ∧ inTop k (6 * k - 2 - d.1.1) (6 * k - 2 - d.2.1.1))
    let D3 := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => d.2.2 = false ∧ inTop k (6 * k - 2 - d.2.1.1) d.1.1)
    let D4 := (Finset.univ : Finset (Fin (6 * k - 1) × Fin (6 * k - 1) × Bool)).filter
      (fun d => d.2.2 = false ∧ inTop k d.2.1.1 (6 * k - 2 - d.1.1))
    have hD_eq : D = D0 ∪ D1 ∪ D2 ∪ D3 ∪ D4 := by
      ext ⟨⟨r, hr⟩, ⟨c, hc⟩, b⟩
      simp only [D, D0, D1, D2, D3, D4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b <;> simp only [inBP, Bool.false_eq_true, ↓reduceIte, false_and, true_and, or_false] <;> tauto
    have hd01 : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [D0, D1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp only [inCenter, inTop] at h1 h2
      omega
    have hd01_2 : Disjoint (D0 ∪ D1) D2 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp only [inCenter, inTop] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hd012_3 : Disjoint (D0 ∪ D1 ∪ D2) D3 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [D0, D1, D2, D3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · simp only [inCenter, inTop] at h1 h2; omega
      · rw [h2.1] at h1; simp at h1
      · rw [h2.1] at h1; simp at h1
    have hd0123_4 : Disjoint (D0 ∪ D1 ∪ D2 ∪ D3) D4 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [D0, D1, D2, D3, D4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ((h1 | h1) | h1) | h1
      · simp only [inCenter, inTop] at h1 h2; omega
      · rw [h2.1] at h1; simp at h1
      · rw [h2.1] at h1; simp at h1
      · simp only [inTop] at h1 h2; omega
    have hc1 : D1.card = 4 * k ^ 2 - k := by
      rw [← card_inTop hk]
      refine Finset.card_bij (fun d _ => (d.1, d.2.1)) ?_ ?_ ?_
      · intro d hd; simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd.2
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [D1, Finset.mem_filter] at hd₁ hd₂
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext h2 (hd₁.2.1.trans hd₂.2.1.symm))
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.1, p.2, true), by simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp, rfl⟩
    have hc2 : D2.card = 4 * k ^ 2 - k := by
      rw [← card_inTop hk]
      refine Finset.card_bij (fun d _ => (⟨6 * k - 2 - d.1.1, by omega⟩, ⟨6 * k - 2 - d.2.1.1, by omega⟩)) ?_ ?_ ?_
      · intro d hd; simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd.2
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [D2, Finset.mem_filter] at hd₁ hd₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (hd₁.2.1.trans hd₂.2.1.symm))
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(⟨6 * k - 2 - p.1.1, by omega⟩, ⟨6 * k - 2 - p.2.1, by omega⟩, true), ?_, ?_⟩
        · simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa only [show 6 * k - 2 - (6 * k - 2 - p.1.1) = p.1.1 by omega,
            show 6 * k - 2 - (6 * k - 2 - p.2.1) = p.2.1 by omega] using hp
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    have hc3 : D3.card = 4 * k ^ 2 - k := by
      rw [← card_inTop hk]
      refine Finset.card_bij (fun d _ => (⟨6 * k - 2 - d.2.1.1, by omega⟩, d.1)) ?_ ?_ ?_
      · intro d hd; simp only [D3, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd.2
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [D3, Finset.mem_filter] at hd₁ hd₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext heq.2 (Prod.ext (Fin.ext (by omega)) (hd₁.2.1.trans hd₂.2.1.symm))
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.2, ⟨6 * k - 2 - p.1.1, by omega⟩, false), ?_, ?_⟩
        · simp only [D3, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa only [show 6 * k - 2 - (6 * k - 2 - p.1.1) = p.1.1 by omega] using hp
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    have hc4 : D4.card = 4 * k ^ 2 - k := by
      rw [← card_inTop hk]
      refine Finset.card_bij (fun d _ => (d.2.1, ⟨6 * k - 2 - d.1.1, by omega⟩)) ?_ ?_ ?_
      · intro d hd; simp only [D4, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd.2
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [D4, Finset.mem_filter] at hd₁ hd₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext heq.1 (hd₁.2.1.trans hd₂.2.1.symm))
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(⟨6 * k - 2 - p.2.1, by omega⟩, p.1, false), ?_, ?_⟩
        · simp only [D4, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa only [show 6 * k - 2 - (6 * k - 2 - p.2.1) = p.2.1 by omega] using hp
        · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    have hc0 : D0.card = 2 * k * (k + 1) := by
      let f : Fin (k + 1) × Fin k × Bool → Fin (6 * k - 1) × Fin (6 * k - 1) × Bool :=
        fun ⟨i, j, b⟩ =>
          if b then (⟨2 * k - 1 + 2 * i.1, by omega⟩, ⟨2 * k - 1 + (2 * j.1 + 1), by omega⟩, true)
          else (⟨2 * k - 1 + (2 * j.1 + 1), by omega⟩, ⟨2 * k - 1 + 2 * i.1, by omega⟩, false)
      have heq : D0 = (Finset.univ : Finset (Fin (k + 1) × Fin k × Bool)).image f := by
        ext ⟨⟨r, hr⟩, ⟨c, hc⟩, b⟩
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        simp only [inCenter]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, h6⟩
            refine ⟨(⟨(c - (2 * k - 1)) / 2, by omega⟩, ⟨(r - (2 * k - 1)) / 2, by omega⟩, false), ?_⟩
            simp only [f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq]
            exact ⟨by omega, by omega, trivial⟩
          · rintro ⟨⟨i, j, b'⟩, heq⟩
            cases b' <;> simp only [f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
            · rcases heq with ⟨rfl, rfl, _⟩; omega
            · exact (Bool.noConfusion heq.2.2)
        · simp only [↓reduceIte]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, h6⟩
            refine ⟨(⟨(r - (2 * k - 1)) / 2, by omega⟩, ⟨(c - (2 * k - 1)) / 2, by omega⟩, true), ?_⟩
            simp only [f, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq]
            exact ⟨by omega, by omega, trivial⟩
          · rintro ⟨⟨i, j, b'⟩, heq⟩
            cases b' <;> simp only [f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
            · exact heq.2.2.elim
            · rcases heq with ⟨rfl, rfl, _⟩; omega
      have hinj : Function.Injective f := by
        rintro ⟨i₁, j₁, b₁⟩ ⟨i₂, j₂, b₂⟩ heq
        cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq] at heq
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
        · exact heq.2.2.elim
        · exact (Bool.noConfusion heq.2.2)
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      ring
    rw [hD_eq, Finset.card_union_of_disjoint hd0123_4, Finset.card_union_of_disjoint hd012_3,
      Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
      hc0, hc1, hc2, hc3, hc4]
    zify [show k ≤ 4 * k ^ 2 by nlinarith, show 2 * k ≤ 18 * k ^ 2 by nlinarith]; ring
  rw [← hcard]
  exact A264041_ge_of_admissible D (inBP_admissible hk)

private lemma A264041_1_ge : 1 ≤ A264041 1 := by
  let D : Finset (Fin 1 × Fin 1 × Bool) := {(⟨0, by omega⟩, ⟨0, by omega⟩, false)}
  have : D.card = 1 := Finset.card_singleton _
  rw [← this]
  exact A264041_ge_of_admissible D (fun d₁ h₁ d₂ h₂ hne => by
    simp only [D, Finset.mem_singleton] at h₁ h₂; exact (hne (h₁.trans h₂.symm)).elim)

private lemma A264041_odd_ge {n : ℕ} (hn : 1 ≤ n) :
    n * (2 * n - 1) + n / 3 ≤ A264041 (2 * n - 1) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simpa using A264041_1_ge
  rcases eq_or_ne n 2 with rfl | hn2
  · have h1 := A264041_1_ge
    have h3 := A264041_step2 1
    rw [show 2 * 2 - 1 = 1 + 2 by rfl]
    omega
  -- Now n ≥ 3, write n = 3 * k + r with k ≥ 1 and r ∈ {0, 1, 2}
  set k := n / 3
  have hk : 1 ≤ k := by omega
  have hr : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by omega
  have hbase := A264041_6k_sub_1_ge hk
  rcases hr with hn_eq | hn_eq | hn_eq
  · rw [hn_eq, show 2 * (3 * k) - 1 = 6 * k - 1 by omega]
    have h1 : 3 * k * (6 * k - 1) + 3 * k / 3 = 18 * k ^ 2 - 2 * k := by
      rw [show 3 * k / 3 = k by omega]
      zify [show 1 ≤ 6 * k by omega, show 2 * k ≤ 18 * k ^ 2 by nlinarith]; ring
    omega
  · rw [hn_eq]
    have hstep := A264041_step2 (6 * k - 1)
    rw [show 6 * k - 1 + 2 = 2 * (3 * k + 1) - 1 by omega] at hstep
    have h1 : (3 * k + 1) * (2 * (3 * k + 1) - 1) + (3 * k + 1) / 3 =
        (18 * k ^ 2 - 2 * k) + 2 * (6 * k - 1) + 3 := by
      rw [show (3 * k + 1) / 3 = k by omega]
      zify [show 1 ≤ 6 * k by omega, show 2 * k ≤ 18 * k ^ 2 by nlinarith,
            show 1 ≤ 2 * (3 * k + 1) by omega]; ring
    omega
  · rw [hn_eq]
    have hstep1 := A264041_step2 (6 * k - 1)
    have hstep2 := A264041_step2 (6 * k + 1)
    rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega] at hstep1
    rw [show 6 * k + 1 + 2 = 2 * (3 * k + 2) - 1 by omega] at hstep2
    have h1 : (3 * k + 2) * (2 * (3 * k + 2) - 1) + (3 * k + 2) / 3 =
        (18 * k ^ 2 - 2 * k) + 2 * (6 * k - 1) + 3 + 2 * (6 * k + 1) + 3 := by
      rw [show (3 * k + 2) / 3 = k by omega]
      zify [show 1 ≤ 6 * k by omega, show 2 * k ≤ 18 * k ^ 2 by nlinarith,
            show 1 ≤ 2 * (3 * k + 2) by omega]; ring
    omega

private lemma conj1 : ∀ n : ℕ, 1 ≤ n → (A264041 (2 * n - 1) : ℤ) = a n := by
  intro n hn
  have hle := A264041_odd_le hn
  have hge := A264041_odd_ge hn
  have heq : A264041 (2 * n - 1) = n * (2 * n - 1) + n / 3 := le_antisymm hle hge
  rw [heq]
  unfold a
  have hdiv : ((n / 3 : ℕ) : ℤ) = (n : ℤ) / 3 := by omega
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, hdiv]

end OMA.P_oeis_a264938_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a264938_c2.main :=
  ⟨OMA.P_oeis_a264938_c2.conj2, OMA.P_oeis_a264938_c2.conj1⟩
