import OMAStatements.S_mo_319132
import Mathlib

namespace OMA.W294b

open OMA.S_mo_319132 Filter Topology

theorem X_zero {T : ℕ} (w : Fin T → Bool) : X w 0 = 0 := by simp [X]

theorem X_succ {T : ℕ} (w : Fin (T + 1) → Bool) (m : ℕ) :
    X w (m + 1) = stp (w 0) + X (Fin.tail w) m := by
  simp [X, Fin.sum_univ_succ, Fin.tail]

def E (t u s : ℤ) {T : ℕ} (w : Fin T → Bool) : Prop :=
  ∃ a ≤ T, s + X w a = t ∧ ∀ m ≤ a, s + X w m ≠ u

theorem E_zero (t u s : ℤ) (w : Fin 0 → Bool) : E t u s w ↔ s = t ∧ s ≠ u := by
  constructor
  · rintro ⟨a, ha, hat, hau⟩
    obtain rfl : a = 0 := by omega
    have := hau 0 le_rfl
    simp [X_zero] at hat this
    exact ⟨hat, this⟩
  · rintro ⟨h1, h2⟩
    refine ⟨0, le_rfl, by simp [X_zero, h1], fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    simpa [X_zero] using h2

theorem E_succ (t u s : ℤ) {T : ℕ} (w : Fin (T + 1) → Bool) :
    E t u s w ↔ s ≠ u ∧ (s = t ∨ E t u (s + stp (w 0)) (Fin.tail w)) := by
  constructor
  · rintro ⟨a, ha, hat, hau⟩
    have h0 := hau 0 (Nat.zero_le _)
    rw [X_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    rcases a with _ | a
    · left; simpa [X_zero] using hat
    · right
      refine ⟨a, by omega, ?_, ?_⟩
      · rw [X_succ] at hat; linarith
      · intro m hm
        have := hau (m + 1) (by omega)
        rw [X_succ] at this
        intro h; apply this; linarith
  · rintro ⟨hu, h | ⟨a, ha, hat, hau⟩⟩
    · refine ⟨0, Nat.zero_le _, by simp [X_zero, h], fun m hm => ?_⟩
      obtain rfl : m = 0 := by omega
      simpa [X_zero] using hu
    · refine ⟨a + 1, by omega, by rw [X_succ]; linarith, ?_⟩
      intro m hm
      rcases m with _ | m
      · simpa [X_zero] using hu
      · rw [X_succ]
        have := hau m (by omega)
        intro h; apply this; linarith

def G (N : ℤ) (d1 d2 : Bool) (s : ℤ) {T : ℕ} (w : Fin T → Bool) : Prop :=
  (d1 = true ∨ E N (-N) s w) ∧ (d2 = true ∨ E (-(N - 1)) (N + 1) s w)

noncomputable def P (N : ℤ) : ℕ → Bool → Bool → ℤ → ℝ
  | 0, d1, d2, s =>
    if (d1 = true ∨ (s = N ∧ s ≠ -N)) ∧ (d2 = true ∨ (s = -(N - 1) ∧ s ≠ N + 1)) then 1 else 0
  | T + 1, d1, d2, s =>
    if (d1 = false ∧ s = -N) ∨ (d2 = false ∧ s = N + 1) then 0 else
      (P N T (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1) +
        P N T (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1)) / 2

theorem G_zero (N : ℤ) (d1 d2 : Bool) (s : ℤ) (w : Fin 0 → Bool) :
    G N d1 d2 s w ↔
      (d1 = true ∨ (s = N ∧ s ≠ -N)) ∧ (d2 = true ∨ (s = -(N - 1) ∧ s ≠ N + 1)) := by
  simp only [G, E_zero]

theorem G_succ (N : ℤ) (d1 d2 : Bool) (s : ℤ) {T : ℕ} (w : Fin (T + 1) → Bool) :
    G N d1 d2 s w ↔ ¬ ((d1 = false ∧ s = -N) ∨ (d2 = false ∧ s = N + 1)) ∧
      G N (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + stp (w 0)) (Fin.tail w) := by
  simp only [G, E_succ]
  cases d1 <;> cases d2 <;> simp <;> tauto

open Classical in
theorem count (N : ℤ) : ∀ (T : ℕ) (d1 d2 : Bool) (s : ℤ),
    ((Finset.univ.filter (fun w : Fin T → Bool => G N d1 d2 s w)).card : ℝ) / 2 ^ T =
      P N T d1 d2 s := by
  intro T
  induction T with
  | zero =>
    intro d1 d2 s
    simp only [pow_zero, div_one, P]
    have : ∀ w : Fin 0 → Bool, G N d1 d2 s w ↔
        (d1 = true ∨ (s = N ∧ s ≠ -N)) ∧ (d2 = true ∨ (s = -(N - 1) ∧ s ≠ N + 1)) :=
      fun w => G_zero N d1 d2 s w
    split_ifs with h
    · rw [Finset.filter_true_of_mem (fun w _ => (this w).2 h)]
      simp
    · rw [Finset.filter_false_of_mem (fun w _ => fun hw => h ((this w).1 hw))]
      simp
  | succ T ih =>
    intro d1 d2 s
    rw [Finset.card_filter]
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have hc : ∀ (b : Bool) (w' : Fin T → Bool),
        (Fin.consEquiv (fun _ => Bool) (b, w') : Fin (T + 1) → Bool) = Fin.cons b w' := by
      intro b w'; rfl
    simp only [hc]
    simp only [G_succ, Fin.cons_zero, Fin.tail_cons]
    rw [P]
    split_ifs with hd
    · simp [hd]
    · simp only [hd, not_false_eq_true, true_and]
      rw [← Finset.card_filter, ← Finset.card_filter, ← ih, ← ih]
      simp only [stp]
      simp only [if_true, Bool.false_eq_true, if_false]
      push_cast
      rw [pow_succ]
      field_simp

theorem P_nonneg (N : ℤ) : ∀ T d1 d2 s, 0 ≤ P N T d1 d2 s ∧ P N T d1 d2 s ≤ 1 := by
  intro T
  induction T with
  | zero => intro d1 d2 s; simp only [P]; split_ifs <;> norm_num
  | succ T ih =>
    intro d1 d2 s
    simp only [P]
    split_ifs
    · norm_num
    · have h1 := ih (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1)
      have h2 := ih (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem P_mono (N : ℤ) : ∀ T d1 d2 s, P N T d1 d2 s ≤ P N (T + 1) d1 d2 s := by
  intro T
  induction T with
  | zero =>
    intro d1 d2 s
    rcases (P_nonneg N 1 d1 d2 s) with ⟨h0, _⟩
    by_cases hc : (d1 = true ∨ (s = N ∧ s ≠ -N)) ∧ (d2 = true ∨ (s = -(N - 1) ∧ s ≠ N + 1))
    · have hnd : ¬ ((d1 = false ∧ s = -N) ∨ (d2 = false ∧ s = N + 1)) := by
        rcases hc with ⟨h1, h2⟩
        cases d1 <;> cases d2 <;> simp at h1 h2 ⊢ <;> omega
      have hf1 : (d1 || decide (s = N)) = true := by
        cases d1 <;> simp_all
      have hf2 : (d2 || decide (s = -(N - 1))) = true := by
        cases d2 <;> simp_all
      have e : P N 1 d1 d2 s = 1 := by
        simp only [P, hf1, hf2, if_neg hnd]
        simp
      rw [e]; simp only [P, if_pos hc]; norm_num
    · simp only [P, if_neg hc] at h0 ⊢
      exact h0
  | succ T ih =>
    intro d1 d2 s
    rw [P, P]
    split_ifs
    · exact le_rfl
    · have := ih (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1)
      have := ih (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1)
      linarith

noncomputable def Lm (N : ℤ) (d1 d2 : Bool) (s : ℤ) : ℝ := ⨆ T, P N T d1 d2 s

theorem tends (N : ℤ) (d1 d2 : Bool) (s : ℤ) :
    Tendsto (fun T => P N T d1 d2 s) atTop (𝓝 (Lm N d1 d2 s)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun T => P_mono N T d1 d2 s)
  · exact ⟨1, by rintro _ ⟨T, rfl⟩; exact (P_nonneg N T d1 d2 s).2⟩

theorem Lm_step (N : ℤ) (d1 d2 : Bool) (s : ℤ)
    (hnd : ¬ ((d1 = false ∧ s = -N) ∨ (d2 = false ∧ s = N + 1))) :
    Lm N d1 d2 s = (Lm N (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1) +
      Lm N (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1)) / 2 := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr (tends N d1 d2 s)
  have h2 := ((tends N (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1)).add
    (tends N (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1))).div_const 2
  have e : (fun T => P N (T + 1) d1 d2 s) = fun T =>
      (P N T (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + 1) +
        P N T (d1 || decide (s = N)) (d2 || decide (s = -(N - 1))) (s + -1)) / 2 := by
    funext T; rw [P, if_neg hnd]
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

theorem Lm_const (N : ℤ) (d1 d2 : Bool) (s : ℤ) (c : ℝ) (h : ∀ T, P N T d1 d2 s = c) :
    Lm N d1 d2 s = c := by
  unfold Lm; simp only [h]; exact ciSup_const

theorem linear (f : ℤ → ℝ) (a b : ℤ) (hab : a < b)
    (h : ∀ s, a < s → s < b → f s = (f (s + 1) + f (s + -1)) / 2) :
    ∀ s, a ≤ s → s ≤ b → f s = f a + ((s - a : ℤ) : ℝ) * (f b - f a) / ((b - a : ℤ) : ℝ) := by
  set δ := f (a + 1) - f a with hδ
  have key : ∀ k : ℕ, a + k + 1 ≤ b →
      f (a + k) = f a + k * δ ∧ f (a + k + 1) = f a + (k + 1) * δ := by
    intro k
    induction k with
    | zero => intro _; simp [hδ]
    | succ k ih =>
      intro hk
      have ih' := ih (by push_cast at hk; linarith)
      have hs := h (a + k + 1) (by linarith) (by push_cast at hk; linarith)
      have e1 : a + k + 1 + 1 = a + ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have e2 : a + k + 1 + -1 = a + k := by ring
      have e3 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
      rw [e1, e2] at hs
      refine ⟨by rw [e3]; push_cast; linarith [ih'.2], ?_⟩
      push_cast at hs ⊢
      linarith [ih'.1, ih'.2]
  have gen : ∀ k : ℕ, a + k ≤ b → f (a + k) = f a + k * δ := by
    intro k hk
    rcases k with _ | k
    · simp
    · have := (key k (by push_cast at hk; linarith)).2
      push_cast
      have e : a + (k : ℤ) + 1 = a + ((k : ℤ) + 1) := by ring
      rw [e] at this
      rw [this]
  have hb := gen (b - a).toNat (by omega)
  have eb : a + ((b - a).toNat : ℤ) = b := by omega
  rw [eb] at hb
  have hcast : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
    have : (((b - a).toNat : ℤ)) = b - a := by omega
    exact_mod_cast this
  rw [hcast] at hb
  have hpos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b - a)
  have hδ' : δ = (f b - f a) / ((b - a : ℤ) : ℝ) := by
    field_simp; linarith
  intro s hs1 hs2
  have hs := gen (s - a).toNat (by omega)
  have es : a + ((s - a).toNat : ℤ) = s := by omega
  rw [es] at hs
  have hcs : (((s - a).toNat : ℕ) : ℝ) = ((s - a : ℤ) : ℝ) := by
    have : (((s - a).toNat : ℤ)) = s - a := by omega
    exact_mod_cast this
  rw [hcs, hδ'] at hs
  rw [hs]; ring

end OMA.W294b

open OMA.W294b OMA.S_mo_319132 in
theorem OMA.solution : type_of% @OMA.S_mo_319132.main := by
  intro N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- layer 1
  have LTT : ∀ s, Lm N true true s = 1 := by
    intro s
    apply Lm_const
    intro T
    induction T generalizing s with
    | zero => simp [P]
    | succ T ih => simp only [P]; simp [ih]
  -- layer 2a: d1 = true, d2 = false on [1-N, N+1]
  have fR : Lm N true false (N + 1) = 0 := by
    apply Lm_const
    intro T
    rcases T with _ | T
    · simp only [P]; rw [if_neg]; intro h; simp at h <;> omega
    · simp [P]
  have fL : Lm N true false (-(N - 1)) = 1 := by
    apply Lm_const
    intro T
    rcases T with _ | T
    · simp only [P]; rw [if_pos]; simp; omega
    · simp only [P]
      rw [if_neg (by simp; omega)]
      have := LTT
      simp only [Bool.true_or, decide_true, Bool.or_true]
      have h1 : ∀ s, P N T true true s = 1 := by
        intro s
        induction T generalizing s with
        | zero => simp [P]
        | succ T ih => simp only [P]; simp [ih]
      rw [h1, h1]; norm_num
  have fH := linear (fun s => Lm N true false s) (-(N - 1)) (N + 1) (by omega) (by
    intro s h1 h2
    have := Lm_step N true false s (by simp; omega)
    have hd : decide (s = -(N - 1)) = false := by simp; omega
    simp only [Bool.true_or, hd, Bool.false_or] at this
    exact this)
  simp only [fR, fL] at fH
  -- layer 2b: d1 = false, d2 = true on [-N, N]
  have gL : Lm N false true (-N) = 0 := by
    apply Lm_const
    intro T
    rcases T with _ | T
    · simp only [P]; rw [if_neg]; intro h; simp at h <;> omega
    · simp [P]
  have gR : Lm N false true N = 1 := by
    apply Lm_const
    intro T
    rcases T with _ | T
    · simp only [P]; rw [if_pos]; simp; omega
    · simp only [P]
      rw [if_neg (by simp; omega)]
      simp only [decide_true, Bool.false_or, Bool.true_or]
      have h1 : ∀ s, P N T true true s = 1 := by
        intro s
        induction T generalizing s with
        | zero => simp [P]
        | succ T ih => simp only [P]; simp [ih]
      rw [h1, h1]; norm_num
  have gH := linear (fun s => Lm N false true s) (-N) N (by omega) (by
    intro s h1 h2
    have := Lm_step N false true s (by simp; omega)
    have hd : decide (s = N) = false := by simp; omega
    simp only [Bool.true_or, hd, Bool.false_or] at this
    exact this)
  simp only [gL, gR] at gH
  -- layer 3
  have hR : Lm N false false N = 1 / (2 * N) := by
    rw [Lm_step N false false N (by simp; omega)]
    have e1 : decide (N = -(N - 1)) = false := by simp; omega
    simp only [e1, decide_true, Bool.false_or]
    rw [fH (N + 1) (by omega) le_rfl, fH (N + -1) (by omega) (by omega)]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    push_cast
    have c1 : (N : ℝ) + 1 - -((N : ℝ) - 1) = 2 * N := by ring
    have c2 : (N : ℝ) - -(N : ℝ) = 2 * N := by ring
    simp only [c1, c2]
    field_simp
    ring
  have hL : Lm N false false (-(N - 1)) = 1 / (2 * N) := by
    rw [Lm_step N false false (-(N - 1)) (by simp; omega)]
    have e1 : decide (-(N - 1) = N) = false := by simp; omega
    simp only [e1, decide_true, Bool.false_or]
    rw [gH (-(N - 1) + 1) (by omega) (by omega), gH (-(N - 1) + -1) (by omega) (by omega)]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    push_cast
    have c1 : (N : ℝ) + 1 - -((N : ℝ) - 1) = 2 * N := by ring
    have c2 : (N : ℝ) - -(N : ℝ) = 2 * N := by ring
    simp only [c1, c2]
    field_simp
    ring
  have hH := linear (fun s => Lm N false false s) (-(N - 1)) N (by omega) (by
    intro s h1 h2
    have := Lm_step N false false s (by simp; omega)
    have e1 : decide (s = N) = false := by simp; omega
    have e2 : decide (s = -(N - 1)) = false := by simp; omega
    simp only [e1, e2, Bool.false_or] at this
    exact this)
  simp only [hR, hL] at hH
  have h0 : Lm N false false 0 = 1 / (2 * N) := by
    rw [hH 0 (by omega) (by omega)]; ring
  have hp : (fun T => prob N T) = fun T => P N T false false 0 := by
    funext T
    rw [← count]
    unfold prob
    congr 2
    congr 1
    ext w
    classical
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Q, G, E, Bool.false_eq_true, false_or, zero_add]
  rw [hp, ← h0]
  exact tends N false false 0
