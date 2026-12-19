import OMAStatements.S_mo_70757
import Mathlib
-- Credit: @pankajarm
open Filter Topology

namespace P70757
open OMA.S_mo_70757

def PP (A : Data) (k : ℕ) : ℝ := (pair A (before k) (layer k)).1
def QQ (A : Data) (k : ℕ) : ℝ := (pair A (before k) (layer k)).2

lemma pair_mem (A : Data) (hA : Valid A) (b : Option Bool) (a : Bool) :
    (0 ≤ (pair A b a).1 ∧ (pair A b a).1 ≤ 1) ∧ (0 ≤ (pair A b a).2 ∧ (pair A b a).2 ≤ 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA
  simp only [Set.mem_Icc] at *
  rcases b with _ | _ | _ <;> cases a <;> simp [pair, *]

lemma PP_mem (A : Data) (hA : Valid A) (k : ℕ) : 0 ≤ PP A k ∧ PP A k ≤ 1 := (pair_mem A hA _ _).1
lemma QQ_mem (A : Data) (hA : Valid A) (k : ℕ) : 0 ≤ QQ A k ∧ QQ A k ≤ 1 := (pair_mem A hA _ _).2

lemma phase_norm (u : ℝ) (a : Bool) : ‖phase u a‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_ofReal_nn {x : ℝ} (h : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

lemma norm_one_sub {x : ℝ} (h : x ≤ 1) : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
  exact norm_ofReal_nn (by linarith)

lemma next_f (A : Data) (u : ℝ) (v : Bool → ℕ → ℂ) (j : ℕ) : next A u v false j =
    (PP A j : ℂ) * v true j + (1 - (PP A j : ℂ)) * phase u (layer j) * v false (j+1) := rfl
lemma next_t0 (A : Data) (u : ℝ) (v : Bool → ℕ → ℂ) : next A u v true 0 = 1 := rfl
lemma next_ts (A : Data) (u : ℝ) (v : Bool → ℕ → ℂ) (j : ℕ) : next A u v true (j+1) =
    phase u (layer j) * ((1 - (QQ A j : ℂ)) * v true j +
      (QQ A j : ℂ) * phase u (layer j) * v false (j+1)) := rfl

noncomputable def nextR (A : Data) (v : Bool → ℕ → ℝ) : Bool → ℕ → ℝ
  | false, j => PP A j * v true j + (1 - PP A j) * v false (j+1)
  | true, 0 => 1
  | true, j+1 => (1 - QQ A j) * v true j + QQ A j * v false (j+1)

def zf : Bool → ℕ → ℂ := fun _ _ => 0

noncomputable def aC (A : Data) (u : ℝ) (N : ℕ) : Bool → ℕ → ℂ := (next A u)^[N] zf
noncomputable def aR (A : Data) (N : ℕ) : Bool → ℕ → ℝ := (nextR A)^[N] (fun _ _ => 0)

lemma aC_succ (A : Data) (u : ℝ) (N : ℕ) : aC A u (N+1) = next A u (aC A u N) := by
  unfold aC; rw [Function.iterate_succ_apply']
lemma aR_succ (A : Data) (N : ℕ) : aR A (N+1) = nextR A (aR A N) := by
  unfold aR; rw [Function.iterate_succ_apply']

lemma paths_eq (A : Data) (u : ℝ) (N : ℕ) : paths A u N = aC A u (N+1) := by
  unfold paths aC
  rw [Function.iterate_succ_apply]
  congr 1
  funext d j
  cases d <;> cases j <;> simp [next, zf]

lemma aR_bd (A : Data) (hA : Valid A) : ∀ N d j, 0 ≤ aR A N d j ∧ aR A N d j ≤ 1
  | 0, d, j => by simp [aR]
  | N+1, d, j => by
    rw [aR_succ]
    have ih := aR_bd A hA N
    cases d
    · obtain ⟨h1, h2⟩ := PP_mem A hA j
      obtain ⟨a1, a2⟩ := ih true j
      obtain ⟨b1, b2⟩ := ih false (j+1)
      simp only [nextR]
      constructor <;> nlinarith
    · cases j
      · simp [nextR]
      · rename_i j
        obtain ⟨h1, h2⟩ := QQ_mem A hA j
        obtain ⟨a1, a2⟩ := ih true j
        obtain ⟨b1, b2⟩ := ih false (j+1)
        simp only [nextR]
        constructor <;> nlinarith

lemma aC_bd (A : Data) (hA : Valid A) (u : ℝ) : ∀ N d j, ‖aC A u N d j‖ ≤ 1
  | 0, d, j => by simp [aC, zf]
  | N+1, d, j => by
    rw [aC_succ]
    have ih := aC_bd A hA u N
    cases d
    · obtain ⟨h1, h2⟩ := PP_mem A hA j
      rw [next_f]
      calc _ ≤ ‖(PP A j : ℂ) * aC A u N true j‖ +
            ‖(1 - (PP A j : ℂ)) * phase u (layer j) * aC A u N false (j+1)‖ := norm_add_le _ _
        _ = PP A j * ‖aC A u N true j‖ + (1 - PP A j) * ‖aC A u N false (j+1)‖ := by
          rw [norm_mul, norm_mul, norm_mul, phase_norm, norm_ofReal_nn h1, norm_one_sub h2, mul_one]
        _ ≤ PP A j * 1 + (1 - PP A j) * 1 := by
          gcongr <;> (try linarith) <;> exact ih _ _
        _ = 1 := by ring
    · cases j
      · simp [next_t0]
      · rename_i j
        obtain ⟨h1, h2⟩ := QQ_mem A hA j
        rw [next_ts]
        rw [norm_mul, phase_norm, one_mul]
        calc _ ≤ ‖(1 - (QQ A j : ℂ)) * aC A u N true j‖ +
            ‖(QQ A j : ℂ) * phase u (layer j) * aC A u N false (j+1)‖ := norm_add_le _ _
          _ = (1 - QQ A j) * ‖aC A u N true j‖ + QQ A j * ‖aC A u N false (j+1)‖ := by
            rw [norm_mul, norm_mul, norm_mul, phase_norm, norm_ofReal_nn h1, norm_one_sub h2, mul_one]
          _ ≤ (1 - QQ A j) * 1 + QQ A j * 1 := by
            gcongr <;> (try linarith) <;> exact ih _ _
          _ = 1 := by ring

lemma dom_step (A : Data) (hA : Valid A) (u : ℝ) (a b : Bool → ℕ → ℂ) (X Y : Bool → ℕ → ℝ)
    (h : ∀ d j, ‖a d j - b d j‖ ≤ X d j - Y d j) :
    ∀ d j, ‖next A u a d j - next A u b d j‖ ≤ nextR A X d j - nextR A Y d j := by
  intro d j
  cases d
  · obtain ⟨h1, h2⟩ := PP_mem A hA j
    rw [next_f, next_f]
    calc _ = ‖(PP A j : ℂ) * (a true j - b true j) +
          (1 - (PP A j : ℂ)) * phase u (layer j) * (a false (j+1) - b false (j+1))‖ := by
          congr 1; ring
      _ ≤ ‖(PP A j : ℂ) * (a true j - b true j)‖ +
          ‖(1 - (PP A j : ℂ)) * phase u (layer j) * (a false (j+1) - b false (j+1))‖ :=
          norm_add_le _ _
      _ = PP A j * ‖a true j - b true j‖ + (1 - PP A j) * ‖a false (j+1) - b false (j+1)‖ := by
          rw [norm_mul, norm_mul, norm_mul, phase_norm, norm_ofReal_nn h1, norm_one_sub h2, mul_one]
      _ ≤ PP A j * (X true j - Y true j) + (1 - PP A j) * (X false (j+1) - Y false (j+1)) := by
          gcongr <;> (try linarith) <;> exact h _ _
      _ = _ := by simp only [nextR]; ring
  · cases j
    · simp [next_t0, nextR]
    · rename_i j
      obtain ⟨h1, h2⟩ := QQ_mem A hA j
      rw [next_ts, next_ts, ← mul_sub, norm_mul, phase_norm, one_mul]
      calc _ = ‖(1 - (QQ A j : ℂ)) * (a true j - b true j) +
            (QQ A j : ℂ) * phase u (layer j) * (a false (j+1) - b false (j+1))‖ := by
            congr 1; ring
        _ ≤ ‖(1 - (QQ A j : ℂ)) * (a true j - b true j)‖ +
            ‖(QQ A j : ℂ) * phase u (layer j) * (a false (j+1) - b false (j+1))‖ :=
            norm_add_le _ _
        _ = (1 - QQ A j) * ‖a true j - b true j‖ + QQ A j * ‖a false (j+1) - b false (j+1)‖ := by
            rw [norm_mul, norm_mul, norm_mul, phase_norm, norm_ofReal_nn h1, norm_one_sub h2, mul_one]
        _ ≤ (1 - QQ A j) * (X true j - Y true j) + QQ A j * (X false (j+1) - Y false (j+1)) := by
            gcongr <;> (try linarith) <;> exact h _ _
        _ = _ := by simp only [nextR]; ring

lemma dom_iter (A : Data) (hA : Valid A) (u : ℝ) : ∀ N d j,
    ‖aC A u (N+1) d j - aC A u N d j‖ ≤ aR A (N+1) d j - aR A N d j
  | 0, d, j => by
    rw [aC_succ, aR_succ]
    cases d <;> cases j <;> simp [next_f, next_t0, next_ts, nextR, aC, aR, zf]
  | N+1, d, j => by
    have := dom_step A hA u _ _ _ _ (dom_iter A hA u N) d j
    rwa [← aC_succ, ← aC_succ, ← aR_succ, ← aR_succ] at this

lemma conv (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    ∃ L, Tendsto (fun N => aC A u N d j) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_dist_le_of_summable (fun N => aR A (N+1) d j - aR A N d j)
  · intro N
    rw [dist_comm, dist_eq_norm]
    exact dom_iter A hA u N d j
  · apply summable_of_sum_range_le (c := 1)
    · intro N
      have := dom_iter A hA u N d j
      linarith [norm_nonneg (aC A u (N+1) d j - aC A u N d j)]
    · intro N
      rw [Finset.sum_range_sub (fun N => aR A N d j)]
      have h1 := (aR_bd A hA N d j).2
      have h2 : aR A 0 d j = 0 := rfl
      linarith

noncomputable def lim (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) : ℂ :=
  Classical.choose (conv A hA u d j)

lemma lim_spec (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    Tendsto (fun N => aC A u N d j) atTop (𝓝 (lim A hA u d j)) :=
  Classical.choose_spec (conv A hA u d j)

lemma lim_spec' (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    Tendsto (fun N => aC A u (N+1) d j) atTop (𝓝 (lim A hA u d j)) :=
  (tendsto_add_atTop_iff_nat 1).mpr (lim_spec A hA u d j)

lemma lim_f (A : Data) (hA : Valid A) (u : ℝ) (j : ℕ) : lim A hA u false j =
    (PP A j : ℂ) * lim A hA u true j + (1 - (PP A j : ℂ)) * phase u (layer j) * lim A hA u false (j+1) := by
  apply tendsto_nhds_unique (lim_spec' A hA u false j)
  simp only [aC_succ, next_f]
  exact ((lim_spec A hA u true j).const_mul _).add ((lim_spec A hA u false (j+1)).const_mul _)

lemma lim_ts (A : Data) (hA : Valid A) (u : ℝ) (j : ℕ) : lim A hA u true (j+1) =
    phase u (layer j) * ((1 - (QQ A j : ℂ)) * lim A hA u true j +
      (QQ A j : ℂ) * phase u (layer j) * lim A hA u false (j+1)) := by
  apply tendsto_nhds_unique (lim_spec' A hA u true (j+1))
  simp only [aC_succ, next_ts]
  exact (((lim_spec A hA u true j).const_mul _).add
    ((lim_spec A hA u false (j+1)).const_mul _)).const_mul _

lemma lim_t0 (A : Data) (hA : Valid A) (u : ℝ) : lim A hA u true 0 = 1 := by
  apply tendsto_nhds_unique (lim_spec' A hA u true 0)
  simp only [aC_succ, next_t0]
  exact tendsto_const_nhds

lemma lim_bd (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) : ‖lim A hA u d j‖ ≤ 1 :=
  le_of_tendsto' ((lim_spec A hA u d j).norm) (fun N => aC_bd A hA u N d j)

lemma trap (A : Data) (u : ℝ) (k : ℕ) (hk : QQ A k = 1) :
    ∀ N d m, k + 1 ≤ m → aC A u N d m = 0
  | 0, d, m, _ => rfl
  | N+1, d, m, hm => by
    rw [aC_succ]
    have ih := trap A u k hk N
    cases d
    · rw [next_f, ih true m hm, ih false (m+1) (by omega)]; ring
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [next_ts, ih false (m'+1) hm]
      rcases Nat.eq_or_lt_of_le (show k ≤ m' by omega) with h | h
      · subst h; rw [hk]; push_cast; ring
      · rw [ih true m' (by omega)]; ring

lemma lim_trap (A : Data) (hA : Valid A) (u : ℝ) (k : ℕ) (hk : QQ A k = 1) :
    lim A hA u false (k+1) = 0 :=
  tendsto_nhds_unique (lim_spec A hA u false (k+1))
    (by simp only [trap A u k hk _ false (k+1) le_rfl]; exact tendsto_const_nhds)

noncomputable def TT (A : Data) (u : ℝ) (k : ℕ) : Mat := transfer A u (before k) (layer k)

noncomputable def tailM (A : Data) (u : ℝ) : ℕ → ℕ → Mat
  | _, 0 => 1
  | k, m+1 => TT A u k * tailM A u (k+1) m

noncomputable def gfun (P Q r : ℝ) : ℝ := P + (1-P)*(1-Q)*r/(1-Q*r)

noncomputable def rr (A : Data) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, m+1 => gfun (PP A k) (QQ A k) (rr A (k+1) m)

noncomputable def BB (A : Data) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, m+1 => if QQ A k = 1 then 0 else (1 - PP A k) * BB A (k+1) m

lemma TT_trap (A : Data) (u : ℝ) (k : ℕ) (h : QQ A k = 1) :
    TT A u k = !![0, (PP A k : ℂ); 0, 1] := by
  unfold TT transfer
  simp only [QQ] at h
  dsimp only
  rw [if_pos h]; rfl

lemma TT_reg (A : Data) (u : ℝ) (k : ℕ) (h : QQ A k ≠ 1) :
    TT A u k = !![(1 - (PP A k : ℂ) - (QQ A k : ℂ)) * phase u (layer k) ^ 2, (PP A k : ℂ);
      -(QQ A k : ℂ) * phase u (layer k) ^ 2, 1] := by
  unfold TT transfer
  simp only [QQ] at h
  dsimp only
  rw [if_neg h]; rfl

lemma tail01_trap (A : Data) (u : ℝ) (k m : ℕ) (h : QQ A k = 1) :
    tailM A u k (m+1) 0 1 = (PP A k : ℂ) * tailM A u (k+1) m 1 1 := by
  simp [tailM, TT_trap A u k h, Matrix.mul_apply, Fin.sum_univ_two]
lemma tail11_trap (A : Data) (u : ℝ) (k m : ℕ) (h : QQ A k = 1) :
    tailM A u k (m+1) 1 1 = tailM A u (k+1) m 1 1 := by
  simp [tailM, TT_trap A u k h, Matrix.mul_apply, Fin.sum_univ_two]
lemma tail01_reg (A : Data) (u : ℝ) (k m : ℕ) (h : QQ A k ≠ 1) :
    tailM A u k (m+1) 0 1 = (1 - (PP A k : ℂ) - (QQ A k : ℂ)) * phase u (layer k) ^ 2 *
      tailM A u (k+1) m 0 1 + (PP A k : ℂ) * tailM A u (k+1) m 1 1 := by
  simp [tailM, TT_reg A u k h, Matrix.mul_apply, Fin.sum_univ_two]
lemma tail11_reg (A : Data) (u : ℝ) (k m : ℕ) (h : QQ A k ≠ 1) :
    tailM A u k (m+1) 1 1 = -(QQ A k : ℂ) * phase u (layer k) ^ 2 *
      tailM A u (k+1) m 0 1 + tailM A u (k+1) m 1 1 := by
  simp [tailM, TT_reg A u k h, Matrix.mul_apply, Fin.sum_univ_two]

lemma gfun_trap (P r : ℝ) : gfun P 1 r = P := by simp [gfun]

lemma inv_step (P Q r a b : ℝ) (hP : 0 ≤ P) (hP1 : P ≤ 1) (hQ : 0 ≤ Q) (hQ1 : Q < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hb : 0 < b) (a' b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ r * b)
    (hb' : (1 - Q * r) * b ≤ b') (ha' : a' ≤ P * b' + (1-P)*(1-Q)*a) :
    0 ≤ gfun P Q r ∧ gfun P Q r ≤ 1 ∧ 0 < b' ∧ a' ≤ gfun P Q r * b' ∧
      (1 - P) * (1 - r) * b ≤ (1 - gfun P Q r) * b' := by
  have hD : 0 < 1 - Q * r := by nlinarith
  have hg : gfun P Q r = P + (1-P)*(1-Q)*r/(1-Q*r) := rfl
  have hfrac : 0 ≤ (1-P)*(1-Q)*r/(1-Q*r) := by
    apply div_nonneg _ hD.le
    apply mul_nonneg (mul_nonneg _ _) hr <;> linarith
  have h1g : 1 - gfun P Q r = (1-P)*(1-r)/(1-Q*r) := by
    rw [hg]; field_simp; ring
  have hb'0 : 0 < b' := lt_of_lt_of_le (mul_pos hD hb) hb'
  refine ⟨by rw [hg]; linarith, ?_, hb'0, ?_, ?_⟩
  · have : 0 ≤ (1-P)*(1-r)/(1-Q*r) := div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
    linarith
  · rw [hg, add_mul]
    have : (1-P)*(1-Q)*a ≤ (1-P)*(1-Q)*r/(1-Q*r) * b' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      have h3 : 0 ≤ (1-P)*(1-Q) := mul_nonneg (by linarith) (by linarith)
      calc (1-P)*(1-Q)*a*(1-Q*r) ≤ (1-P)*(1-Q)*(r*b)*(1-Q*r) := by gcongr
        _ = (1-P)*(1-Q)*r*((1-Q*r)*b) := by ring
        _ ≤ (1-P)*(1-Q)*r*b' := by gcongr
    linarith
  · rw [h1g, div_mul_eq_mul_div, le_div_iff₀ hD]
    have h3 : 0 ≤ (1-P)*(1-r) := mul_nonneg (by linarith) (by linarith)
    calc (1 - P) * (1 - r) * b * (1 - Q * r) = (1-P)*(1-r)*((1-Q*r)*b) := by ring
      _ ≤ (1-P)*(1-r)*b' := by gcongr

lemma invariant (A : Data) (hA : Valid A) (u : ℝ) : ∀ m k,
    0 ≤ rr A k m ∧ rr A k m ≤ 1 ∧ tailM A u k m 1 1 ≠ 0 ∧
      ‖tailM A u k m 0 1‖ ≤ rr A k m * ‖tailM A u k m 1 1‖ ∧
      BB A k m ≤ (1 - rr A k m) * ‖tailM A u k m 1 1‖
  | 0, k => by simp [rr, tailM, BB]
  | m+1, k => by
    obtain ⟨r0, r1, hb, hab, hB⟩ := invariant A hA u m (k+1)
    obtain ⟨hP, hP1⟩ := PP_mem A hA k
    obtain ⟨hQ, hQ1⟩ := QQ_mem A hA k
    have hbn : 0 < ‖tailM A u (k+1) m 1 1‖ := norm_pos_iff.mpr hb
    by_cases hq : QQ A k = 1
    · simp only [rr, BB, if_pos hq, hq, gfun_trap]
      rw [tail01_trap A u k m hq, tail11_trap A u k m hq, norm_mul, norm_ofReal_nn hP]
      refine ⟨hP, hP1, hb, le_rfl, ?_⟩
      exact mul_nonneg (by linarith) (norm_nonneg _)
    · have hQ' : QQ A k < 1 := lt_of_le_of_ne hQ1 hq
      simp only [rr, BB, if_neg hq]
      set a := tailM A u (k+1) m 0 1
      set b := tailM A u (k+1) m 1 1
      have hw : ‖phase u (layer k) ^ 2‖ = 1 := by rw [norm_pow, phase_norm, one_pow]
      have hb' : (1 - QQ A k * rr A (k+1) m) * ‖b‖ ≤ ‖tailM A u k (m+1) 1 1‖ := by
        rw [tail11_reg A u k m hq]
        have := norm_sub_norm_le b (-(-(QQ A k : ℂ) * phase u (layer k) ^ 2 * a))
        rw [sub_neg_eq_add, add_comm] at this
        have e : ‖-(-(QQ A k : ℂ) * phase u (layer k) ^ 2 * a)‖ = QQ A k * ‖a‖ := by
          rw [norm_neg, norm_mul, norm_mul, norm_neg, hw, norm_ofReal_nn hQ, mul_one]
        rw [e] at this
        nlinarith
      have ha' : ‖tailM A u k (m+1) 0 1‖ ≤ PP A k * ‖tailM A u k (m+1) 1 1‖ +
          (1 - PP A k) * (1 - QQ A k) * ‖a‖ := by
        have e : tailM A u k (m+1) 0 1 = (PP A k : ℂ) * tailM A u k (m+1) 1 1 +
            ((1 - PP A k) * (1 - QQ A k) : ℝ) * phase u (layer k) ^ 2 * a := by
          rw [tail01_reg A u k m hq, tail11_reg A u k m hq]; push_cast; ring
        rw [e]
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, norm_mul, hw, norm_ofReal_nn hP,
          norm_ofReal_nn (mul_nonneg (by linarith) (by linarith)), mul_one]
      obtain ⟨g0, g1, hb'0, hab', hB'⟩ := inv_step (PP A k) (QQ A k) (rr A (k+1) m) ‖a‖ ‖b‖
        hP hP1 hQ hQ' r0 r1 hbn _ _ (norm_nonneg _) hab hb' ha'
      refine ⟨g0, g1, norm_pos_iff.mp hb'0, hab', ?_⟩
      calc (1 - PP A k) * BB A (k+1) m ≤ (1 - PP A k) * ((1 - rr A (k+1) m) * ‖b‖) := by
            gcongr
        _ = (1 - PP A k) * (1 - rr A (k+1) m) * ‖b‖ := by ring
        _ ≤ _ := hB'

lemma dd_bound (A : Data) (hA : Valid A) (u : ℝ) : ∀ m k,
    ‖lim A hA u false k * tailM A u k m 1 1 - lim A hA u true k * tailM A u k m 0 1‖ ≤ BB A k m
  | 0, k => by simpa [tailM, BB] using lim_bd A hA u false k
  | m+1, k => by
    have ih := dd_bound A hA u m (k+1)
    obtain ⟨hP, hP1⟩ := PP_mem A hA k
    by_cases hq : QQ A k = 1
    · simp only [BB, if_pos hq]
      rw [tail01_trap A u k m hq, tail11_trap A u k m hq, lim_f, lim_trap A hA u k hq]
      simp only [mul_zero, add_zero]
      rw [show (PP A k : ℂ) * lim A hA u true k * tailM A u (k+1) m 1 1 -
        lim A hA u true k * ((PP A k : ℂ) * tailM A u (k+1) m 1 1) = 0 by ring]
      simp
    · simp only [BB, if_neg hq]
      have e : lim A hA u false k * tailM A u k (m+1) 1 1 - lim A hA u true k * tailM A u k (m+1) 0 1
          = (1 - (PP A k : ℂ)) * phase u (layer k) * (lim A hA u false (k+1) * tailM A u (k+1) m 1 1 -
            lim A hA u true (k+1) * tailM A u (k+1) m 0 1) := by
        rw [tail01_reg A u k m hq, tail11_reg A u k m hq, lim_ts A hA u k, lim_f A hA u k]
        ring
      rw [e, norm_mul, norm_mul, phase_norm, mul_one, norm_one_sub hP1]
      exact mul_le_mul_of_nonneg_left ih (by linarith)

noncomputable def prodW (A : Data) (u : ℝ) : Option Bool → List Bool → Mat
  | _, [] => 1
  | b, a::w => transfer A u b a * prodW A u (some a) w

lemma prodW_append (A : Data) (u : ℝ) : ∀ (w1 : List Bool) (b : Option Bool) (w2 : List Bool),
    w1 ≠ [] → prodW A u b (w1 ++ w2) = prodW A u b w1 * prodW A u (some (w1.getLast?.getD false)) w2
  | [], _, _, h => absurd rfl h
  | [a], b, w2, _ => by simp [prodW]
  | a::c::w, b, w2, _ => by
    have ih := prodW_append A u (c::w) (some a) w2 (by simp)
    simp only [List.cons_append, prodW] at ih ⊢
    rw [ih, List.getLast?_cons_cons]; simp only [Matrix.mul_assoc]

lemma ite_bool (x : Bool) (f : Bool → Mat) : (if x = true then f true else f false) = f x := by
  cases x <;> rfl

noncomputable def pk (A : Data) (u : ℝ) (w : List Bool) : Packet :=
  ⟨prodW A u none w, prodW A u (some false) w, prodW A u (some true) w, w.getLast?.getD false⟩

lemma concat_pk (A : Data) (u : ℝ) (w1 w2 : List Bool) (h1 : w1 ≠ []) (h2 : w2 ≠ []) :
    concat (pk A u w1) (pk A u w2) = pk A u (w1 ++ w2) := by
  have hR : (if (pk A u w1).last then (pk A u w2).one else (pk A u w2).zero) =
      prodW A u (some (w1.getLast?.getD false)) w2 := by
    exact ite_bool (w1.getLast?.getD false) (fun b => prodW A u (some b) w2)
  unfold concat
  simp only [hR]
  simp only [pk, prodW_append A u w1 _ w2 h1, Packet.mk.injEq, true_and]
  rw [List.getLast?_append]
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h2
  cases h : (x :: xs).getLast? with
  | none => simp at h
  | some v => rfl

lemma single_pk (A : Data) (u : ℝ) (a : Bool) : single A u a = pk A u [a] := by
  simp [single, pk, prodW]

lemma fibWord_ne : ∀ n, fibWord n ≠ []
  | 0 => by simp [fibWord]
  | 1 => by simp [fibWord]
  | n+2 => by simp [fibWord, fibWord_ne (n+1)]

lemma packets_pk (A : Data) (u : ℝ) : ∀ n,
    packets A u n = (pk A u (fibWord n), pk A u (fibWord (n+1)))
  | 0 => by
    simp only [packets, single_pk]
    rw [concat_pk A u _ _ (by simp) (by simp)]
    rfl
  | n+1 => by
    simp only [packets, packets_pk A u n]
    rw [concat_pk A u _ _ (fibWord_ne _) (fibWord_ne _)]
    rfl

lemma fibWord_prefix_succ : ∀ n, fibWord n <+: fibWord (n+1)
  | 0 => ⟨[true], rfl⟩
  | n+1 => ⟨fibWord n, rfl⟩

lemma fibWord_prefix {n m : ℕ} (h : n ≤ m) : fibWord n <+: fibWord m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (fibWord_prefix_succ _)

lemma fibWord_len : ∀ n, n + 1 ≤ (fibWord n).length
  | 0 => by simp [fibWord]
  | 1 => by simp [fibWord]
  | n+2 => by
    have h1 := fibWord_len (n+1)
    have h2 := fibWord_len n
    simp only [fibWord, List.length_append]
    omega

lemma prefix_get {l1 l2 : List Bool} (h : l1 <+: l2) {i : ℕ} (hi : i < l1.length) :
    l2[i]? = l1[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

lemma layer_eq (N k : ℕ) (hk : k < (fibWord N).length) :
    (fibWord N)[k]?.getD false = layer k := by
  unfold layer
  rcases le_total k N with h | h
  · rw [prefix_get (fibWord_prefix h) (by have := fibWord_len k; omega)]
  · rw [prefix_get (fibWord_prefix h) hk]

lemma prodW_tail (A : Data) (u : ℝ) (W : List Bool)
    (hW : ∀ k, k < W.length → W[k]?.getD false = layer k) :
    ∀ m k, k + m = W.length → prodW A u (before k) (W.drop k) = tailM A u k m
  | 0, k, h => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | m+1, k, h => by
    have hk : k < W.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    have e : W[k] = layer k := by
      rw [← hW k hk, List.getElem?_eq_getElem hk]; rfl
    rw [e]
    simp only [prodW, tailM, TT]
    rw [← prodW_tail A u W hW m (k+1) (by omega)]
    rfl

lemma air_eq (A : Data) (u : ℝ) (j : ℕ) :
    (packets A u (j+3)).1.air = tailM A u 0 (fibWord (j+3)).length := by
  rw [packets_pk]
  show prodW A u none (fibWord (j+3)) = _
  rw [← prodW_tail A u (fibWord (j+3)) (fun k hk => layer_eq _ k hk) _ 0 (by omega)]
  rfl

lemma layer0 : layer 0 = false := rfl
lemma layer1 : layer 1 = true := rfl
lemma layer2 : layer 2 = false := rfl
lemma layer3 : layer 3 = false := rfl

noncomputable def Ek (A : Data) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, m+1 => PP A k / (1 - PP A k) + (1 - QQ A k) / (1 - PP A k) * Ek A (k+1) m

lemma reg_pair (A : Data) (hA : Valid A) (hr : regular A) (b : Option Bool) (a : Bool) :
    (pair A b a).1 < 1 ∧ (pair A b a).2 < 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  rcases b with _ | _ | _ <;> cases a <;> simp [pair, *]

lemma rr_Ek (A : Data) (hA : Valid A) (hr : regular A) : ∀ m k,
    0 ≤ Ek A k m ∧ (1 - rr A k m) * (1 + Ek A k m) = 1
  | 0, k => by simp [Ek, rr]
  | m+1, k => by
    obtain ⟨e0, he⟩ := rr_Ek A hA hr m (k+1)
    obtain ⟨hP, -⟩ := PP_mem A hA k
    obtain ⟨hQ, -⟩ := QQ_mem A hA k
    obtain ⟨hP1, hQ1⟩ := reg_pair A hA hr (before k) (layer k)
    change PP A k < 1 at hP1
    change QQ A k < 1 at hQ1
    simp only [Ek, rr]
    set e := Ek A (k+1) m
    set P := PP A k
    set Q := QQ A k
    have hr' : rr A (k+1) m = e / (1 + e) := by
      field_simp; linarith
    rw [hr']
    have h1 : 0 < 1 - P := by linarith
    have h2 : 0 < 1 + e := by linarith
    have h3 : 0 < 1 + e - Q * e := by nlinarith
    refine ⟨by positivity, ?_⟩
    unfold gfun
    have h4 : 1 - Q * (e / (1 + e)) = (1 + e - Q * e) / (1 + e) := by field_simp
    rw [h4]
    field_simp
    ring

noncomputable def mu (A : Data) (a : Bool) : ℝ := if a then (1 - A.r) / (1 - A.q) else 1

noncomputable def gam (A : Data) (a b : Bool) : ℝ :=
  mu A a * ((pair A (some a) b).1 / (1 - (pair A (some a) b).1))

noncomputable def Sg (A : Data) : List Bool → ℝ
  | a::b::w => gam A a b + Sg A (b::w)
  | _ => 0

lemma mu_lam (A : Data) (hr : regular A) (a b : Bool) :
    mu A a * ((1 - (pair A (some a) b).2) / (1 - (pair A (some a) b).1)) = mu A b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have : 1 - A.q ≠ 0 := by linarith
  have : 1 - A.r ≠ 0 := by linarith
  have : 1 - A.s ≠ 0 := by linarith
  cases a <;> cases b <;> simp [mu, pair] <;> field_simp <;> assumption

lemma mu_nonneg (A : Data) (hA : Valid A) (hr : regular A) (a : Bool) : 0 ≤ mu A a := by
  obtain ⟨-, ⟨-, h2⟩, ⟨-, h3⟩, -, -⟩ := hA
  obtain ⟨-, k2, k3, -, -⟩ := hr
  cases a <;> simp [mu]
  apply div_nonneg <;> linarith

lemma gam_nonneg (A : Data) (hA : Valid A) (hr : regular A) (a b : Bool) : 0 ≤ gam A a b := by
  unfold gam
  apply mul_nonneg (mu_nonneg A hA hr a)
  obtain ⟨⟨h1, -⟩, -⟩ := pair_mem A hA (some a) b
  obtain ⟨h2, -⟩ := reg_pair A hA hr (some a) b
  apply div_nonneg h1; linarith

lemma Ek_Sg (A : Data) (hr : regular A) : ∀ m k,
    mu A (layer k) * Ek A (k+1) m = Sg A (List.map layer (List.range' k (m+1)))
  | 0, k => by simp [Ek, Sg]
  | m+1, k => by
    have ih := Ek_Sg A hr m (k+1)
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, Sg, ← List.map_cons,
      ← List.range'_succ, ← ih]
    simp only [Ek]
    have e1 : PP A (k+1) = (pair A (some (layer k)) (layer (k+1))).1 := rfl
    have e2 : QQ A (k+1) = (pair A (some (layer k)) (layer (k+1))).2 := rfl
    rw [e1, e2, mul_add, ← mul_assoc, mu_lam A hr]
    rfl

lemma Sg_nonneg (A : Data) (hA : Valid A) (hr : regular A) : ∀ w, 0 ≤ Sg A w
  | a::b::w => by
    simp only [Sg]
    exact add_nonneg (gam_nonneg A hA hr a b) (Sg_nonneg A hA hr (b::w))
  | [] => le_rfl
  | [_] => le_rfl

lemma Sg_cons (A : Data) (hA : Valid A) (hr : regular A) (a : Bool) : ∀ w, Sg A w ≤ Sg A (a::w)
  | [] => le_rfl
  | b::w => by
    show Sg A (b::w) ≤ gam A a b + Sg A (b::w)
    linarith [gam_nonneg A hA hr a b]

lemma Sg_append (A : Data) (hA : Valid A) (hr : regular A) :
    ∀ w1 w2, Sg A w1 + Sg A w2 ≤ Sg A (w1 ++ w2)
  | [], w2 => by simp [Sg]
  | [a], w2 => by simpa [Sg] using Sg_cons A hA hr a w2
  | a::b::w, w2 => by
    have ih := Sg_append A hA hr (b::w) w2
    simp only [List.cons_append, Sg] at ih ⊢
    linarith

noncomputable def dd (A : Data) : ℝ := (A.q + A.r) / (1 - A.q) + A.s / (1 - A.s)

lemma Sg_w3 (A : Data) (hA : Valid A) (hr : regular A) : dd A ≤ Sg A (fibWord 3) := by
  obtain ⟨-, ⟨k1, -⟩, ⟨k2, -⟩, ⟨k3, -⟩, -⟩ := hA
  obtain ⟨-, h2, h3, h4, -⟩ := hr
  have a1 : 1 - A.q ≠ 0 := by linarith
  have a2 : 1 - A.r ≠ 0 := by linarith
  have e : (1 - A.r) / (1 - A.q) * (A.r / (1 - A.r)) = A.r / (1 - A.q) := by field_simp
  simp only [fibWord, List.cons_append, List.nil_append, Sg, gam, mu, pair, if_true,
    Bool.false_eq_true, if_false, one_mul, e]
  have : 0 ≤ A.q / (1 - A.q) := div_nonneg k1 (by linarith)
  unfold dd
  rw [add_div]
  linarith

lemma Sg_fib (A : Data) (hA : Valid A) (hr : regular A) : ∀ j,
    (Nat.fib (j+1) : ℝ) * dd A ≤ Sg A (fibWord (j+3)) ∧
      (Nat.fib (j+2) : ℝ) * dd A ≤ Sg A (fibWord (j+4))
  | 0 => by
    have h3 := Sg_w3 A hA hr
    have h4 := Sg_append A hA hr (fibWord 3) (fibWord 2)
    have h2 := Sg_nonneg A hA hr (fibWord 2)
    have e : fibWord 4 = fibWord 3 ++ fibWord 2 := rfl
    simp only [Nat.fib_one, Nat.fib_two, Nat.cast_one, one_mul, zero_add]
    rw [e]
    constructor <;> linarith
  | j+1 => by
    obtain ⟨h1, h2⟩ := Sg_fib A hA hr j
    refine ⟨h2, ?_⟩
    have e : fibWord (j+1+4) = fibWord (j+4) ++ fibWord (j+3) := rfl
    rw [e]
    refine le_trans ?_ (Sg_append A hA hr _ _)
    rw [show j+1+2 = (j+1) + 2 from rfl, Nat.fib_add_two]
    push_cast
    rw [show j + 1 + 1 = j + 2 by ring]
    linarith

lemma map_layer (N : ℕ) : List.map layer (List.range' 0 (fibWord N).length) = fibWord N := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', zero_add, one_mul]
  rw [← layer_eq N i h2, List.getElem?_eq_getElem h2]
  simp

lemma key_bound (A : Data) (hA : Valid A) (hr : regular A) (j : ℕ) :
    1 - rr A 0 (fibWord (j+3)).length ≤
      ((1-A.p)/(1-A.t)) / ((1-A.p)/(1-A.t) + Nat.fib (j+1) * dd A) := by
  obtain ⟨n, hn⟩ : ∃ n, (fibWord (j+3)).length = n + 1 :=
    ⟨(fibWord (j+3)).length - 1, by have := fibWord_len (j+3); omega⟩
  obtain ⟨e0, he⟩ := rr_Ek A hA hr (n+1) 0
  have hS := Ek_Sg A hr n 0
  rw [show layer 0 = false from rfl, show mu A false = 1 from rfl, one_mul, ← hn, map_layer] at hS
  have hF := (Sg_fib A hA hr j).1
  have hd0 : 0 ≤ dd A := by
    unfold dd
    have := hA.2.1.1; have := hA.2.2.1.1; have := hA.2.2.2.1.1; have := hr.2.1; have := hr.2.2.2.1
    apply add_nonneg <;> apply div_nonneg <;> linarith
  rw [hn]
  obtain ⟨⟨p0, -⟩, -, -, -, ⟨t0, -⟩⟩ := hA
  obtain ⟨p1, -, -, -, t1⟩ := hr
  have hE : Ek A 0 (n+1) = A.p / (1 - A.p) + (1 - A.t) / (1 - A.p) * Ek A 1 n := rfl
  have hc : 0 < (1 - A.p) / (1 - A.t) := div_pos (by linarith) (by linarith)
  have hE1 : 0 < 1 + Ek A 0 (n+1) := by linarith
  have hr1 : 1 - rr A 0 (n+1) = 1 / (1 + Ek A 0 (n+1)) := by
    field_simp; linarith
  rw [hr1, div_le_div_iff₀ hE1 (by positivity), one_mul]
  have key : (1 - A.p) / (1 - A.t) * (1 + Ek A 0 (n+1)) =
      (1 - A.p) / (1 - A.t) + A.p / (1 - A.t) + Ek A 1 n := by
    rw [hE]
    have : 1 - A.p ≠ 0 := by linarith
    have : 1 - A.t ≠ 0 := by linarith
    field_simp
    ring
  rw [key]
  have : 0 ≤ A.p / (1 - A.t) := div_nonneg p0 (by linarith)
  linarith

lemma re_sq (w : ℂ) : w.re ^ 2 = (‖w‖ ^ 2 + (w ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two w, Complex.mul_re]; ring

lemma wave_sq (z : ℂ) (ω τ : ℝ) : (wave z ω τ) ^ 2 =
    ‖z‖ ^ 2 / 2 + (z ^ 2 * Complex.exp (((2 * ω : ℝ) : ℂ) * Complex.I * τ)).re / 2 := by
  unfold wave
  rw [re_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma wave_int (z : ℂ) (ω T : ℝ) (hω : 0 < ω) :
    |(∫ τ in -T..T, (wave z ω τ) ^ 2) - ‖z‖ ^ 2 * T| ≤ ‖z‖ ^ 2 / (2 * ω) := by
  simp only [wave_sq]
  set c : ℂ := ((2 * ω : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))) Complex.I_ne_zero
  have hcont : Continuous (fun τ : ℝ => z ^ 2 * Complex.exp (c * τ)) := by fun_prop
  have hi : IntervalIntegrable (fun τ : ℝ => (z ^ 2 * Complex.exp (c * τ)).re / 2)
      MeasureTheory.volume (-T) T :=
    ((Complex.continuous_re.comp hcont).div_const 2).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_div]
  have hre := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (hcont.intervalIntegrable (-T) T)
  simp only [RCLike.re_to_complex] at hre
  try simp only [Function.comp_apply]
  rw [hre, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  have e1 : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := by
    intro x
    rw [show c * (x : ℂ) = ((2 * ω * x : ℝ) : ℂ) * Complex.I by simp only [c]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcn : ‖c‖ = 2 * ω := by
    simp [c, abs_of_pos hω]
  have hb : ‖z ^ 2 * ((Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))) / c)‖ ≤ ‖z‖ ^ 2 * 2 / (2 * ω) := by
    rw [norm_mul, norm_div, hcn, norm_pow]
    have : ‖Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [e1, e1]; norm_num
    rw [mul_div_assoc]
    gcongr
  have hre2 := Complex.abs_re_le_norm (z ^ 2 * ((Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))) / c))
  rw [smul_eq_mul]
  have : (T - -T) * (‖z‖ ^ 2 / 2) + (z ^ 2 * ((Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))) / c)).re / 2
      - ‖z‖ ^ 2 * T = (z ^ 2 * ((Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))) / c)).re / 2 := by ring
  rw [this, abs_div, abs_two]
  have h2 : ‖z‖ ^ 2 * 2 / (2 * ω) / 2 = ‖z‖ ^ 2 / (2 * ω) := by ring
  rw [← h2]
  gcongr
  exact le_trans hre2 hb

lemma rms_lim (z : ℂ) (ω : ℝ) (hω : 0 < ω) :
    Tendsto (rms z ω) atTop (𝓝 (‖z‖ / Real.sqrt 2)) := by
  have hq : Tendsto (fun T => (∫ τ in -T..T, (wave z ω τ) ^ 2) / (2 * T)) atTop (𝓝 (‖z‖ ^ 2 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hK : Tendsto (fun T : ℝ => (‖z‖ ^ 2 / (2 * ω)) / (2 * T)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact tendsto_id.const_mul_atTop (by norm_num)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hK
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h := wave_int z ω T hω
    rw [Real.norm_eq_abs, show (∫ τ in -T..T, (wave z ω τ) ^ 2) / (2 * T) - ‖z‖ ^ 2 / 2 =
      ((∫ τ in -T..T, (wave z ω τ) ^ 2) - ‖z‖ ^ 2 * T) / (2 * T) by field_simp,
      abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * T)]
    gcongr
  have := (Real.continuous_sqrt.tendsto _).comp hq
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)] at this
  exact this

lemma PP0 (A : Data) : PP A 0 = A.p := rfl
lemma QQ0 (A : Data) : QQ A 0 = A.t := rfl
lemma QQ1 (A : Data) : QQ A 1 = A.r := rfl
lemma QQ2 (A : Data) : QQ A 2 = A.q := rfl
lemma QQ3 (A : Data) : QQ A 3 = A.s := rfl

lemma not_reg (A : Data) (hA : Valid A) (h : ¬ regular A) :
    A.p = 1 ∨ A.q = 1 ∨ A.r = 1 ∨ A.s = 1 ∨ A.t = 1 := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩⟩ := hA
  unfold regular at h
  by_contra hc
  push_neg at hc
  exact h ⟨lt_of_le_of_ne h1 hc.1, lt_of_le_of_ne h2 hc.2.1, lt_of_le_of_ne h3 hc.2.2.1,
    lt_of_le_of_ne h4 hc.2.2.2.1, lt_of_le_of_ne h5 hc.2.2.2.2⟩

lemma BB_q (A : Data) (k m : ℕ) (h : QQ A k = 1) : BB A k (m+1) = 0 := by
  simp only [BB, if_pos h]
lemma BB_p (A : Data) (k m : ℕ) (h : PP A k = 1) : BB A k (m+1) = 0 := by
  simp only [BB, h]; split_ifs <;> ring
lemma BB_prop (A : Data) (k m : ℕ) (h : BB A (k+1) m = 0) : BB A k (m+1) = 0 := by
  simp only [BB, h]; split_ifs <;> ring

lemma BB_zero (A : Data) (hA : Valid A) (h : ¬ regular A) (m : ℕ) : BB A 0 (m+4) = 0 := by
  rcases not_reg A hA h with h | h | h | h | h
  · exact BB_p A 0 (m+3) h
  · exact BB_prop A 0 (m+3) (BB_prop A 1 (m+2) (BB_q A 2 (m+1) h))
  · exact BB_prop A 0 (m+3) (BB_q A 1 (m+2) h)
  · exact BB_prop A 0 (m+3) (BB_prop A 1 (m+2) (BB_prop A 2 (m+1) (BB_q A 3 m h)))
  · exact BB_q A 0 (m+3) h

lemma z_transp (A : Data) (hA : Valid A) (ht : transparent A) (u : ℝ) :
    lim A hA u false 0 = A.p := by
  obtain ⟨hq, hr, hs⟩ := ht
  have hP : ∀ m, PP A (m+1) = 0 := by
    intro m
    show (pair A (some (layer m)) (layer (m+1))).1 = 0
    cases layer m <;> cases layer (m+1) <;> simp [pair, hq, hr, hs]
  have hz : ∀ N m, aC A u N false (m+1) = 0 := by
    intro N
    induction N with
    | zero => intro m; rfl
    | succ N ih =>
      intro m
      rw [aC_succ, next_f, hP, ih (m+1)]
      simp
  have h1 : lim A hA u false 1 = 0 :=
    tendsto_nhds_unique (lim_spec A hA u false 1) (by
      rw [show (fun N => aC A u N false 1) = fun _ => 0 from funext (fun N => hz N 0)]
      exact tendsto_const_nhds)
  rw [lim_f, h1, lim_t0, PP0]
  simp

lemma error_nonneg (A : Data) (hA : Valid A) (j : ℕ) : 0 ≤ error A j := by
  unfold error
  split_ifs with h
  · obtain ⟨⟨p1, q1, r1, s1, t1⟩, -⟩ := h
    have := hA.1.1; have := hA.2.1.1; have := hA.2.2.1.1; have := hA.2.2.2.1.1
    dsimp only
    apply div_nonneg (div_nonneg (by linarith) (by linarith))
    apply add_nonneg (div_nonneg (by linarith) (by linarith))
    apply mul_nonneg (Nat.cast_nonneg _)
    apply add_nonneg <;> apply div_nonneg <;> linarith
  · exact le_rfl

lemma error_tendsto (A : Data) (hA : Valid A) : Tendsto (error A) atTop (𝓝 0) := by
  by_cases h : regular A ∧ ¬ transparent A
  · obtain ⟨⟨p1, q1, r1, s1, t1⟩, hnt⟩ := h
    have q0 := hA.2.1.1; have r0 := hA.2.2.1.1; have s0 := hA.2.2.2.1.1
    have hc : 0 < (1 - A.p) / (1 - A.t) := div_pos (by linarith) (by linarith)
    have hd : 0 < dd A := by
      unfold dd
      unfold transparent at hnt
      have a1 : 0 ≤ (A.q + A.r) / (1 - A.q) := div_nonneg (by linarith) (by linarith)
      have a2 : 0 ≤ A.s / (1 - A.s) := div_nonneg s0 (by linarith)
      by_cases hs : A.s = 0
      · have : 0 < A.q + A.r := by
          by_contra hh
          exact hnt ⟨by linarith, by linarith, hs⟩
        have : 0 < (A.q + A.r) / (1 - A.q) := div_pos this (by linarith)
        linarith
      · have : 0 < A.s / (1 - A.s) := div_pos (lt_of_le_of_ne s0 (Ne.symm hs)) (by linarith)
        linarith
    have he : ∀ j, error A j = ((1 - A.p) / (1 - A.t)) /
        ((1 - A.p) / (1 - A.t) + Nat.fib (j+1) * dd A) := by
      intro j
      unfold error
      rw [if_pos ⟨⟨p1, q1, r1, s1, t1⟩, hnt⟩]
      rfl
    rw [show error A = _ from funext he]
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop_add_const_left
    apply Tendsto.atTop_mul_const hd
    have : Tendsto (fun j : ℕ => ((j : ℝ) - 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono _ this
    intro j
    have := Nat.le_fib_add_one (j+1)
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ (Nat.fib (j+1) : ℝ) + 1 := by exact_mod_cast this
    push_cast at h2
    linarith
  · have : ∀ j, error A j = 0 := by
      intro j; unfold error; rw [if_neg h]
    rw [show error A = _ from funext this]
    exact tendsto_const_nhds

lemma est_bound (A : Data) (hA : Valid A) (u : ℝ) (j : ℕ) :
    (packets A u (j+3)).1.air 1 1 ≠ 0 ∧
      ‖lim A hA u false 0 - estimate A u j‖ ≤ error A j := by
  have hn4 : 4 ≤ (fibWord (j+3)).length := by have := fibWord_len (j+3); omega
  obtain ⟨r0, r1, hb, hab, hB⟩ := invariant A hA u (fibWord (j+3)).length 0
  rw [← air_eq] at hb hab hB
  refine ⟨hb, ?_⟩
  by_cases ht : transparent A
  · have : estimate A u j = A.p := by
      unfold estimate; rw [if_pos ht]
    rw [this, z_transp A hA ht u, sub_self, norm_zero]
    exact error_nonneg A hA j
  · have hest : estimate A u j = (packets A u (j+3)).1.air 0 1 / (packets A u (j+3)).1.air 1 1 := by
      unfold estimate; rw [if_neg ht]
    rw [hest]
    have hdd := dd_bound A hA u (fibWord (j+3)).length 0
    rw [← air_eq, lim_t0, one_mul] at hdd
    set M := (packets A u (j+3)).1.air
    have hMn : 0 < ‖M 1 1‖ := norm_pos_iff.mpr hb
    have e : lim A hA u false 0 - M 0 1 / M 1 1 = (lim A hA u false 0 * M 1 1 - M 0 1) / M 1 1 := by
      field_simp
    rw [e, norm_div, div_le_iff₀ hMn]
    by_cases hreg : regular A
    · have hmb := key_bound A hA hreg j
      have he : error A j = ((1 - A.p) / (1 - A.t)) /
          ((1 - A.p) / (1 - A.t) + Nat.fib (j+1) * dd A) := by
        unfold error
        rw [if_pos ⟨hreg, ht⟩]
        rfl
      rw [he]
      calc _ ≤ BB A 0 (fibWord (j+3)).length := hdd
        _ ≤ _ := hB
        _ ≤ _ := by gcongr
    · obtain ⟨m, hm⟩ : ∃ m, (fibWord (j+3)).length = m + 4 := ⟨_, (Nat.sub_add_cancel hn4).symm⟩
      rw [hm, BB_zero A hA hreg m] at hdd
      exact le_trans hdd (mul_nonneg (error_nonneg A hA j) (norm_nonneg _))

end P70757

theorem OMA.solution : type_of% @OMA.S_mo_70757.main := by
  intro A hA
  refine ⟨P70757.error_tendsto A hA, fun u => ⟨P70757.lim A hA u false 0, ?_, ?_, ?_, ?_⟩⟩
  · simp only [P70757.paths_eq]
    exact P70757.lim_spec' A hA u false 0
  · intro ω hω
    exact P70757.rms_lim _ ω hω
  · intro j
    obtain ⟨h1, h2⟩ := P70757.est_bound A hA u j
    refine ⟨h1, h2, ?_⟩
    rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
    gcongr
    exact le_trans (abs_norm_sub_norm_le _ _) h2
  · have hz := P70757.error_tendsto A hA
    have hs : Tendsto (fun j => ‖OMA.S_mo_70757.estimate A u j‖) atTop
        (𝓝 ‖P70757.lim A hA u false 0‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) _ hz
      intro j
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_trans (abs_norm_sub_norm_le _ _) (P70757.est_bound A hA u j).2
    exact hs.div_const _
