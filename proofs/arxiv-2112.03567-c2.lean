import OMAStatements.S_arxiv_2112_03567_c2
import Mathlib

open Filter Asymptotics Topology

namespace DiagWalk

open OMA.S_arxiv_2112_03567_c2

/-! ### counting -/

def ht {N : ℕ} (w : Fin N → Bool) (m : ℕ) : ℤ := ∑ t : Fin N, if t.val < m then (if w t then 1 else -1) else 0

def Good {N : ℕ} (w : Fin N → Bool) : Prop := (∀ m ≤ N, 0 ≤ ht w m) ∧ ht w N = 0

instance {N : ℕ} (w : Fin N → Bool) : Decidable (Good w) := by unfold Good; infer_instance

def st (b : Bool) : DyckStep := if b then .U else .D

lemma st_inj : Function.Injective st := by intro a b; cases a <;> cases b <;> simp [st]

lemma ht_count : ∀ (N : ℕ) (w : Fin N → Bool) (m : ℕ),
    ht w m = (((List.ofFn fun t => st (w t)).take m).count .U : ℤ) - ((List.ofFn fun t => st (w t)).take m).count .D := by
  intro N
  induction N with
  | zero => intro w m; simp [ht]
  | succ N ih =>
    intro w m
    cases m with
    | zero => simp [ht]
    | succ m =>
      have h := ih (fun t => w t.succ) m
      have h1 : ht w (m + 1) = (if w 0 then 1 else -1) + ht (fun t => w t.succ) m := by
        unfold ht
        rw [Fin.sum_univ_succ]
        simp
      rw [h1, h, List.ofFn_succ, List.take_succ_cons]
      cases hw : w 0 <;> simp [st] <;> ring

lemma card_good (N n : ℕ) (hN : N = 2 * n) : Fintype.card {w : Fin N → Bool // Good w} = catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan]
  have hfull : ∀ (w : Fin N → Bool), (List.ofFn fun t => st (w t)).take N = List.ofFn fun t => st (w t) := by
    intro w; rw [List.take_of_length_le]; simp
  let q : {w : Fin N → Bool // Good w} → DyckWord := fun w =>
    ⟨List.ofFn fun t => st (w.1 t), by
        have := w.2.2
        rw [ht_count, hfull] at this
        omega, by
        intro i
        rcases le_total i N with hi | hi
        · have := w.2.1 i hi
          rw [ht_count] at this
          omega
        · have := w.2.1 N le_rfl
          rw [ht_count, hfull] at this
          rw [List.take_of_length_le (by simpa using hi)]
          omega⟩
  let F : {w : Fin N → Bool // Good w} → {p : DyckWord // p.semilength = n} := fun w =>
    ⟨q w, by
      have h1 := (q w).two_mul_semilength_eq_length
      have h2 : (q w).toList.length = N := by simp [q]
      omega⟩
  refine Fintype.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro w w' h
    have h1 : (List.ofFn fun t => st (w.1 t)) = List.ofFn fun t => st (w'.1 t) :=
      congrArg (fun p => p.1.toList) h
    have h2 := List.ofFn_injective h1
    exact Subtype.ext (funext fun t => st_inj (congrFun h2 t))
  · rintro ⟨p, hp⟩
    have hlen : p.toList.length = N := by
      rw [← DyckWord.two_mul_semilength_eq_length, hp, hN]
    subst hlen
    let w : Fin p.toList.length → Bool := fun t => decide (p.toList.get t = .U)
    have hst : (List.ofFn fun t => st (w t)) = p.toList := by
      have : (fun t => st (w t)) = p.toList.get := by
        funext t
        simp only [w, st, decide_eq_true_eq]
        split_ifs with h
        · exact h.symm
        · rcases DyckStep.dichotomy (p.toList.get t) with h' | h'
          · exact absurd h' h
          · exact h'.symm
      rw [this, List.ofFn_get]
    have hg : Good w := by
      constructor
      · intro m _
        rw [ht_count, hst]
        have := p.count_D_le_count_U m
        omega
      · rw [ht_count, hst, List.take_of_length_le le_rfl]
        have := p.count_U_eq_count_D
        omega
    exact ⟨⟨w, hg⟩, Subtype.ext (DyckWord.ext hst)⟩

lemma odd_empty (n : ℕ) (w : Fin (2 * n + 1) → Bool) : ¬ Good w := by
  rintro ⟨_, h⟩
  rw [ht_count, List.take_of_length_le (by simp)] at h
  have h2 : (List.ofFn fun t => st (w t)).count .U + (List.ofFn fun t => st (w t)).count .D = 2 * n + 1 := by
    have : ∀ l : List DyckStep, l.count .U + l.count .D = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => cases a <;> simp <;> omega
    rw [this]; simp
  omega

lemma exc_eq (d N : ℕ) : excursions d N = Fintype.card {w : Fin N → Bool // Good w} ^ d := by
  have h1 : excursions d N = Fintype.card {s : Fin d → Fin N → Bool // ∀ i, Good (s i)} := by
    unfold excursions
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.piComm fun _ _ => Bool).subtypeEquiv fun s => ?_)
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [h1, Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ w => Good w))]
  simp

/-! ### second order asymptotics of the Catalan numbers -/

/-- h n = (centralBinom n)² / 16ⁿ -/
noncomputable def h (n : ℕ) : ℝ := (n.centralBinom : ℝ) ^ 2 / 16 ^ n

lemma h_pos (n : ℕ) : 0 < h n := by
  have : (0 : ℝ) < n.centralBinom := by exact_mod_cast n.centralBinom_pos
  unfold h; positivity

lemma h_succ (n : ℕ) : h (n + 1) * (2 * n + 2) ^ 2 = h n * (2 * n + 1) ^ 2 := by
  have e : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold h
  field_simp
  have : (((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ)) ^ 2 = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [e]
  linear_combination (4 * 16 ^ n) * this

lemma h_W (n : ℕ) : h n * (Real.Wallis.W n * (2 * n + 1)) = 1 := by
  have e : (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [Nat.centralBinom, ← this]; push_cast; ring
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hf2 : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
  have h16 : (2 : ℝ) ^ (4 * n) = 16 ^ n := by rw [pow_mul]; norm_num
  have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.Wallis.W_eq_factorial_ratio, h16]
  unfold h
  field_simp
  rw [← e]; ring

lemma h_lim : Tendsto (fun n : ℕ => h n * n) atTop (𝓝 Real.pi⁻¹) := by
  have h1 := Real.Wallis.tendsto_W_nhds_pi_div_two
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) / (Real.Wallis.W n * (2 - 1 / (n + 1)))) atTop
      (𝓝 (1 / (Real.pi / 2 * (2 - 0)))) :=
    h2.div (h1.mul (tendsto_const_nhds.sub h3)) (by have := Real.pi_pos; norm_num [Real.pi_ne_zero])
  have h5 : (1 / (Real.pi / 2 * (2 - 0))) = Real.pi⁻¹ := by
    have := Real.pi_ne_zero
    field_simp; norm_num
  rw [h5] at h4
  refine h4.congr fun n => ?_
  have hW := Real.Wallis.W_pos n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hq : h n = 1 / (Real.Wallis.W n * (2 * n + 1)) := eq_one_div_of_mul_eq_one_left (h_W n)
  rw [hq]
  have h7 : (2 - 1 / ((n : ℝ) + 1)) = (2 * n + 1) / (n + 1) := by field_simp; ring
  rw [h7]
  field_simp

lemma h_zero : Tendsto h atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => h n * n * (1 / (n : ℝ))) atTop (𝓝 (Real.pi⁻¹ * 0)) :=
    h_lim.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma h_upper (n : ℕ) : h n * (n + 1 / 4) ≤ Real.pi⁻¹ := by
  have hm : Monotone fun n : ℕ => h n * (n + 1 / 4) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have e := h_succ n
    have hp := h_pos n
    have hq : h (n + 1) = h n * (2 * n + 1) ^ 2 / (2 * n + 2) ^ 2 := by
      rw [eq_div_iff (by positivity)]; exact e
    rw [hq]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    nlinarith
  have hl : Tendsto (fun n : ℕ => h n * (n + 1 / 4)) atTop (𝓝 Real.pi⁻¹) := by
    have := h_lim.add (h_zero.mul_const (1 / 4))
    rw [zero_mul, add_zero] at this
    exact this.congr fun n => by ring
  exact hm.ge_of_tendsto hl n

lemma h_lower (n : ℕ) (hn : 1 ≤ n) : Real.pi⁻¹ ≤ h n * (n + 1 / 4 + 1 / (32 * n)) := by
  have hm : Antitone fun n : ℕ => h (n + 1) * ((n + 1 : ℕ) + 1 / 4 + 1 / (32 * ((n + 1 : ℕ) : ℝ))) := by
    refine antitone_nat_of_succ_le fun m => ?_
    have e := h_succ (m + 1)
    have hp := h_pos (m + 1)
    generalize hx : ((m + 1 : ℕ) : ℝ) = x at *
    have hx0 : 0 < x := by rw [← hx]; positivity
    have hx1 : ((m + 1 + 1 : ℕ) : ℝ) = x + 1 := by rw [← hx]; push_cast; ring
    have hq : h (m + 1 + 1) = h (m + 1) * (2 * x + 1) ^ 2 / (2 * x + 2) ^ 2 := by
      rw [eq_div_iff (by positivity)]; exact e
    rw [hq, hx1]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have h1 : (x + 1 / 4 + 1 / (32 * x)) * (2 * x + 2) ^ 2 - (2 * x + 1) ^ 2 * (x + 1 + 1 / 4 + 1 / (32 * (x + 1)))
        = (3 * x + 4) / (32 * x * (x + 1)) := by
      field_simp; ring
    have h2 : 0 ≤ (3 * x + 4) / (32 * x * (x + 1)) := by positivity
    linarith
  have hl : Tendsto (fun n : ℕ => h n * (n + 1 / 4 + 1 / (32 * n))) atTop (𝓝 Real.pi⁻¹) := by
    have h3 : Tendsto (fun n : ℕ => (1 / 32) * (1 / (n : ℝ))) atTop (𝓝 ((1 / 32) * 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_mul _
    have := (h_lim.add (h_zero.mul_const (1 / 4))).add (h_zero.mul h3)
    simp only [zero_mul, add_zero, mul_zero] at this
    exact this.congr fun n => by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hm.le_of_tendsto (hl.comp (tendsto_add_atTop_nat 1)) m

/-- w n = √π · centralBinom n · √n / 4ⁿ squared -/
lemma w_second : Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi * h n * n - 1)) atTop (𝓝 (-(1 / 4))) := by
  have hpi := Real.pi_pos
  have hi : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have up : Tendsto (fun n : ℕ => -(1 / 4) / (1 + 1 / 4 * (1 / (n : ℝ)))) atTop (𝓝 (-(1 / 4) / (1 + 1 / 4 * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (h0.const_mul _)) (by norm_num)
  have lo : Tendsto (fun n : ℕ => -(1 / 4 + 1 / 32 * (1 / (n : ℝ))) / (1 + 1 / 4 * (1 / (n : ℝ)) + 1 / 32 * ((1 / (n : ℝ)) * (1 / (n : ℝ)))))
      atTop (𝓝 (-(1 / 4 + 1 / 32 * 0) / (1 + 1 / 4 * 0 + 1 / 32 * (0 * 0)))) :=
    (tendsto_const_nhds.add (h0.const_mul _)).neg.div
      ((tendsto_const_nhds.add (h0.const_mul _)).add ((h0.mul h0).const_mul _)) (by norm_num)
  norm_num at up lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by convert lo using 2) (by convert up using 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := h_lower n hn
    generalize (n : ℝ) = x at *
    have h1 : 1 ≤ Real.pi * h n * (x + 1 / 4 + 1 / (32 * x)) := by
      calc 1 = Real.pi * Real.pi⁻¹ := by field_simp
        _ ≤ Real.pi * (h n * (x + 1 / 4 + 1 / (32 * x))) := by gcongr
        _ = _ := by ring
    have hz : 0 < x + 1 / 4 + 1 / (32 * x) := by positivity
    have h2 : 1 / (x + 1 / 4 + 1 / (32 * x)) ≤ Real.pi * h n := by rw [div_le_iff₀ hz]; exact h1
    have h3 : x * (1 / (x + 1 / 4 + 1 / (32 * x)) * x - 1) ≤ x * (Real.pi * h n * x - 1) := by gcongr
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := h_upper n
    generalize (n : ℝ) = x at *
    have h1 : Real.pi * h n * (x + 1 / 4) ≤ 1 := by
      calc _ = Real.pi * (h n * (x + 1 / 4)) := by ring
        _ ≤ Real.pi * Real.pi⁻¹ := by gcongr
        _ = 1 := by field_simp
    have hz : 0 < x + 1 / 4 := by positivity
    have h2 : Real.pi * h n ≤ 1 / (x + 1 / 4) := by rw [le_div_iff₀ hz]; exact h1
    have h3 : x * (Real.pi * h n * x - 1) ≤ x * (1 / (x + 1 / 4) * x - 1) := by gcongr
    refine le_trans h3 (le_of_eq ?_)
    field_simp
    ring

lemma one_of_second {y : ℕ → ℝ} {c : ℝ} (hy : Tendsto (fun n : ℕ => (n : ℝ) * (y n - 1)) atTop (𝓝 c)) :
    Tendsto y atTop (𝓝 1) := by
  have := (hy.mul tendsto_one_div_atTop_nhds_zero_nat).add_const 1
  rw [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

lemma second_mul {y z : ℕ → ℝ} {a b : ℝ} (hy : Tendsto (fun n : ℕ => (n : ℝ) * (y n - 1)) atTop (𝓝 a))
    (hz : Tendsto (fun n : ℕ => (n : ℝ) * (z n - 1)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (y n * z n - 1)) atTop (𝓝 (a + b)) := by
  have := (hy.mul (one_of_second hz)).add hz
  rw [mul_one] at this
  exact this.congr fun n => by ring

lemma second_pow {y : ℕ → ℝ} {a : ℝ} (hy : Tendsto (fun n : ℕ => (n : ℝ) * (y n - 1)) atTop (𝓝 a)) (d : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (y n ^ d - 1)) atTop (𝓝 (d * a)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := second_mul ih hy
    push_cast
    rw [add_mul, one_mul]
    exact this.congr fun n => by rw [pow_succ]

/-- normalized Catalan number -/
noncomputable def y (n : ℕ) : ℝ := √Real.pi * (catalan n : ℝ) / 4 ^ n * (n : ℝ) ^ (3 / 2 : ℝ)

lemma y_second : Tendsto (fun n : ℕ => (n : ℝ) * (y n - 1)) atTop (𝓝 (-(9 / 8))) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (√(Real.pi * h n * n) - 1)) atTop (𝓝 (-(1 / 8))) := by
    have hs : Tendsto (fun n : ℕ => √(Real.pi * h n * n) + 1) atTop (𝓝 (1 + 1)) := by
      have := (Real.continuous_sqrt.tendsto 1).comp (one_of_second w_second)
      rw [Real.sqrt_one] at this
      exact this.add_const 1
    have := w_second.div hs (by norm_num)
    rw [show -(1 / 4 : ℝ) / (1 + 1) = -(1 / 8) by norm_num] at this
    refine this.congr fun n => ?_
    have h0 : 0 ≤ Real.pi * h n * n := by have := h_pos n; positivity
    have h2 : √(Real.pi * h n * n) + 1 ≠ 0 := by positivity
    have h3 := Real.sq_sqrt h0
    simp only [Pi.div_apply]
    rw [div_eq_iff h2]
    linear_combination (-(n : ℝ)) * h3
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) / (n + 1) - 1)) atTop (𝓝 (-1)) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).neg
    refine this.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h3 := second_mul h1 h2
  rw [show -(1 / 8 : ℝ) + -1 = -(9 / 8) by norm_num] at h3
  refine h3.congr fun n => ?_
  congr 2
  have hc : ((n : ℝ) + 1) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h4 : √(h n) = n.centralBinom / 4 ^ n := by
    have : h n = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
      unfold h; rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [this, Real.sqrt_sq (by positivity)]
  have h5 : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.sqrt_mul (by have := h_pos n; positivity), Real.sqrt_mul hpi.le, h4, ← hc, y, h5]
  field_simp

/-! ### expansions -/

lemma expansion (d : ℕ) (hd : 1 ≤ d) : TwoTermExpansion (fun n => ((catalan n ^ d : ℕ) : ℝ)) (4 ^ d)
    ((√Real.pi)⁻¹ ^ d) (-(9 * d / 8) * (√Real.pi)⁻¹ ^ d) (-(3 * d / 2)) (-(3 * d / 2) - 1) := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨by positivity, by positivity, ?_, by linarith, ?_⟩
  · have : 0 < (9 * (d : ℝ) / 8) * (√Real.pi)⁻¹ ^ d := by positivity
    rw [neg_mul]; exact (neg_neg_of_pos this).ne
  rw [isLittleO_iff_tendsto']
  · have h1 := ((second_pow y_second d).sub_const ((d : ℝ) * (-(9 / 8)))).const_mul ((√Real.pi)⁻¹ ^ d)
    rw [sub_self, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) ^ (-(3 * (d : ℝ) / 2)) := Real.rpow_pos_of_pos hx _
    have e1 : (n : ℝ) ^ (-(3 * (d : ℝ) / 2) - 1) = (n : ℝ) ^ (-(3 * (d : ℝ) / 2)) / n := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    have e2 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ d * (n : ℝ) ^ (-(3 * (d : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      rw [show (3 / 2 : ℝ) * d + -(3 * d / 2) = 0 by ring, Real.rpow_zero]
    have e3 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ d = ((n : ℝ) ^ (-(3 * (d : ℝ) / 2)))⁻¹ := eq_inv_of_mul_eq_one_left e2
    have e4 : y n ^ d = √Real.pi ^ d * ((catalan n : ℝ) ^ d / (4 ^ d) ^ n) * ((n : ℝ) ^ (-(3 * (d : ℝ) / 2)))⁻¹ := by
      rw [← e3, y, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]; ring
    rw [e1, e4]
    push_cast
    generalize (n : ℝ) ^ (-(3 * (d : ℝ) / 2)) = z at *
    have hq : √Real.pi ^ d ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn h0
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h0 (Real.rpow_pos_of_pos hx _).ne'

/-- leading term -/
lemma leading {u : ℕ → ℝ} {ρ K₁ K₂ α₁ α₂ : ℝ} (h : TwoTermExpansion u ρ K₁ K₂ α₁ α₂) :
    Tendsto (fun n : ℕ => u n / ρ ^ n / (n : ℝ) ^ α₁) atTop (𝓝 K₁) := by
  obtain ⟨_, _, _, hlt, ho⟩ := h
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (α₂ - α₁)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < α₁ - α₂ by linarith)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp
  have h1 := ho.tendsto_div_nhds_zero
  have h2 := ((h1.mul hz).add (hz.const_mul K₂)).add_const K₁
  simp only [mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have p1 := Real.rpow_pos_of_pos hx α₁
  have p2 := Real.rpow_pos_of_pos hx α₂
  rw [Real.rpow_sub hx]
  field_simp
  ring

lemma theta_one {θ δ C : ℝ} (hθ : 0 < θ) (hC : C ≠ 0)
    (h : Tendsto (fun n : ℕ => θ ^ n * (n : ℝ) ^ δ) atTop (𝓝 C)) : θ = 1 ∧ δ = 0 := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).div h hC
  rw [div_self hC] at h1
  have h2 : Tendsto (fun n : ℕ => θ * (1 + 1 / (n : ℝ)) ^ δ) atTop (𝓝 (θ * 1)) := by
    have h3 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h3
    have := h3.rpow_const (p := δ) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at this
    exact this.const_mul θ
  have hθ1 : θ = 1 := by
    have h4 : Tendsto (fun n : ℕ => θ * (1 + 1 / (n : ℝ)) ^ δ) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hx : (0 : ℝ) < n := by exact_mod_cast hn
      have e : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / n := by push_cast; field_simp
      rw [e, Real.div_rpow (by positivity) hx.le]
      have p2 := Real.rpow_pos_of_pos hx δ
      simp only [Function.comp, Pi.div_apply, pow_succ]
      field_simp
    have := tendsto_nhds_unique h2 h4
    simpa using this
  refine ⟨hθ1, ?_⟩
  subst hθ1
  simp only [one_pow, one_mul] at h
  rcases lt_trichotomy δ 0 with hd | hd | hd
  · exfalso
    have := (tendsto_rpow_neg_atTop (show 0 < -δ by linarith)).comp tendsto_natCast_atTop_atTop
    simp only [neg_neg] at this
    exact hC (tendsto_nhds_unique h this)
  · exact hd
  · exfalso
    exact not_tendsto_nhds_of_tendsto_atTop ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop) _ h

lemma second_le {u : ℕ → ℝ} {ρ K K₂ K₂' α α₂ α₂' : ℝ} (h : TwoTermExpansion u ρ K K₂ α α₂)
    (h' : TwoTermExpansion u ρ K K₂' α α₂') : α₂' ≤ α₂ := by
  by_contra hc
  have hlt : α₂ < α₂' := not_le.mp hc
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (α₂ - α₂')) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < α₂' - α₂ by linarith)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp
  have h1 := h.2.2.2.2.tendsto_div_nhds_zero
  have h2 := h'.2.2.2.2.tendsto_div_nhds_zero
  have h3 := ((h1.mul hz).add (hz.const_mul K₂)).sub h2
  simp only [mul_zero, zero_add, sub_zero] at h3
  have h4 : Tendsto (fun _ : ℕ => K₂') atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have p1 := Real.rpow_pos_of_pos hx α₂
    have p2 := Real.rpow_pos_of_pos hx α₂'
    rw [Real.rpow_sub hx]
    field_simp
    ring
  exact h'.2.2.1 (tendsto_nhds_unique tendsto_const_nhds h4)

lemma unique {u : ℕ → ℝ} {ρ K₁ K₂ α₁ α₂ ρ' K₁' K₂' α₁' α₂' : ℝ} (h : TwoTermExpansion u ρ K₁ K₂ α₁ α₂)
    (h' : TwoTermExpansion u ρ' K₁' K₂' α₁' α₂') : α₁' = α₁ ∧ α₂' = α₂ := by
  have l := leading h
  have l' := leading h'
  have hρ := h.1
  have hρ' := h'.1
  have hq := l.div l' h'.2.1
  have hu : ∀ᶠ n : ℕ in atTop, u n ≠ 0 := by
    filter_upwards [l.eventually_ne h.2.1] with n hn h0
    exact hn (by rw [h0]; simp)
  have hq2 : Tendsto (fun n : ℕ => (ρ' / ρ) ^ n * (n : ℝ) ^ (α₁' - α₁)) atTop (𝓝 (K₁ / K₁')) := by
    refine hq.congr' ?_
    filter_upwards [hu, eventually_gt_atTop 0] with n h0 hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have p1 := Real.rpow_pos_of_pos hx α₁
    have p2 := Real.rpow_pos_of_pos hx α₁'
    rw [Real.rpow_sub hx, div_pow]
    simp only [Pi.div_apply]
    field_simp
  obtain ⟨h1, h2⟩ := theta_one (div_pos hρ' hρ) (div_ne_zero h.2.1 h'.2.1) hq2
  have e1 : ρ' = ρ := by rwa [div_eq_one_iff_eq hρ.ne'] at h1
  have e2 : α₁' = α₁ := by linarith
  subst e1 e2
  have e3 : K₁' = K₁ := tendsto_nhds_unique l' l
  subst e3
  exact ⟨rfl, le_antisymm (second_le h h') (second_le h' h)⟩

end DiagWalk

open DiagWalk in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567_c2.main := by
  intro d hd
  have he : ∀ n, OMA.S_arxiv_2112_03567_c2.excursions d (2 * n) = catalan n ^ d := fun n => by
    rw [exc_eq, card_good _ n rfl]
  refine ⟨fun n => ⟨?_, he n⟩, ?_, ?_⟩
  · rw [exc_eq]
    have : IsEmpty {w : Fin (2 * n + 1) → Bool // Good w} := ⟨fun w => odd_empty n w.1 w.2⟩
    rw [Fintype.card_eq_zero]
    exact zero_pow (by omega)
  · simp only [he]; exact expansion d hd
  · intro ρ K₁ K₂ α₁ α₂ h
    simp only [he] at h
    exact unique (expansion d hd) h
