import OMAStatements.S_itp_deletion_channel_c2
import Mathlib

namespace PfDel
open OMA.S_itp_deletion_channel_c2 Finset Filter Topology

/-- outputs of a pair of bits -/
abbrev K := Unit ⊕ (Bool ⊕ (Bool × Bool))

def ls : K → List Bool
  | .inl _ => []
  | .inr (.inl c) => [c]
  | .inr (.inr (c, e)) => [c, e]

def P2 (d : ℝ) (a b : Bool) : K → ℝ
  | .inl _ => d * d
  | .inr (.inl c) => d * (1 - d) * ((if c = a then 1 else 0) + (if c = b then 1 else 0))
  | .inr (.inr (c, e)) => if c = a ∧ e = b then (1 - d) * (1 - d) else 0

noncomputable def rr (d : ℝ) : ℝ := 2 ^ (-(2 * d / (1 - d)))

lemma rr_pos (d : ℝ) : 0 < rr d := Real.rpow_pos_of_pos two_pos _

noncomputable def qq (d : ℝ) : K → ℝ
  | .inl _ => d * d
  | .inr (.inl _) => d * (1 - d)
  | .inr (.inr (c, e)) => (1 - d) * (1 - d) * ((if c = e then 1 else rr d) / (2 * (1 + rr d)))

lemma qq_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (k : K) : 0 < qq d k := by
  have := rr_pos d
  have h2 : 0 < 1 - d := by linarith
  rcases k with _ | _ | ⟨c, e⟩
  · simp only [qq]; positivity
  · simp only [qq]; positivity
  · simp only [qq]; split_ifs <;> positivity

lemma qq_sum (d : ℝ) : ∑ k, qq d k = 1 := by
  have := rr_pos d
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, qq]
  field_simp; ring

lemma P2_nonneg {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (a b : Bool) (k : K) : 0 ≤ P2 d a b k := by
  have h2 : 0 < 1 - d := by linarith
  rcases k with _ | _ | ⟨c, e⟩
  · simp only [P2]; positivity
  · simp only [P2]; positivity
  · simp only [P2]; split_ifs <;> positivity

lemma P2_sum (d : ℝ) (a b : Bool) : ∑ k, P2 d a b k = 1 := by
  cases a <;> cases b <;> simp [Fintype.sum_sum_type, Fintype.sum_prod_type, P2] <;> ring

lemma P2_div {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (a b : Bool) :
    ∑ k, P2 d a b k * Real.log (P2 d a b k / qq d k) = 2 * U d * Real.log 2 := by
  have hr := rr_pos d
  have h2 : 0 < 1 - d := by linarith
  have hd : d * (1 - d) ≠ 0 := by positivity
  have hdd : (1 - d) * (1 - d) ≠ 0 := by positivity
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlr : Real.log (rr d) = -(2 * d / (1 - d)) * Real.log 2 := by rw [rr, Real.log_rpow two_pos]
  have hU : 2 * U d * Real.log 2 = (1 - d) ^ 2 * (Real.log 2 + Real.log (1 + rr d)) + 2 * d * (1 - d) * Real.log 2 := by
    rw [U, Real.logb, ← rr]; field_simp
  have e1 : Real.log ((1 - d) * (1 - d) / ((1 - d) * (1 - d) * (1 / (2 * (1 + rr d))))) = Real.log 2 + Real.log (1 + rr d) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have e2 : Real.log ((1 - d) * (1 - d) / ((1 - d) * (1 - d) * (rr d / (2 * (1 + rr d))))) =
      Real.log 2 + Real.log (1 + rr d) - Real.log (rr d) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
  have e3 : Real.log (d * (1 - d) * 2 / (d * (1 - d))) = Real.log 2 := by congr 1; field_simp
  rw [hU]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  cases a <;> cases b <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, P2, qq, Fintype.sum_bool, univ_unique, sum_singleton,
      if_true, if_false, and_self, and_true, and_false, false_and, true_and, reduceCtorEq, zero_mul, add_zero, zero_add, mul_zero, mul_one,
      div_self hd, div_self (mul_ne_zero h0.ne' h0.ne'), Real.log_one, e1, e2, h11, e3, hlr] <;>
    field_simp <;> ring

/-! ### splitting into pairs -/

def E {n : ℕ} (d : ℝ) (x : Fin n → Bool) (g : List Bool → ℝ) : ℝ :=
  ∑ e : Fin n → Bool, patternProb d e * g (survivors x e)

lemma sum_cons {α : Type} [Fintype α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ e, F e = ∑ a : α, ∑ e : Fin n → α, F (Fin.cons a e) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => α).sum_comp, Fintype.sum_prod_type]; rfl

lemma surv_cons {n : ℕ} (a b : Bool) (x e : Fin n → Bool) :
    survivors (Fin.cons a x : Fin (n+1) → Bool) (Fin.cons b e) = if b then a :: survivors x e else survivors x e := by
  have : ((List.finRange n).map Fin.succ).filter (fun i => (Fin.cons b e : Fin (n+1) → Bool) i) =
      ((List.finRange n).filter fun i => e i).map Fin.succ := by
    rw [List.filter_map]; congr 1
  rw [survivors, List.finRange_succ]
  cases b
  · simp only [List.filter_cons, Fin.cons_zero, this]
    simp [survivors]
  · simp only [List.filter_cons, Fin.cons_zero, this]
    simp [survivors]

lemma E_cons {n : ℕ} (d : ℝ) (a : Bool) (x : Fin n → Bool) (g : List Bool → ℝ) :
    E d (Fin.cons a x : Fin (n+1) → Bool) g = (1 - d) * E d x (fun l => g (a :: l)) + d * E d x g := by
  rw [E, sum_cons]
  simp [surv_cons, patternProb, Fin.prod_univ_succ, E, mul_sum, mul_assoc]

def cat {N : ℕ} (z : Fin N → K) : List Bool := (List.ofFn fun i => ls (z i)).flatten

def PZ {N : ℕ} (d : ℝ) (X : Fin N → Bool × Bool) (z : Fin N → K) : ℝ := ∏ i, P2 d (X i).1 (X i).2 (z i)

noncomputable def QZ {N : ℕ} (d : ℝ) (z : Fin N → K) : ℝ := ∏ i, qq d (z i)

lemma split (d : ℝ) : ∀ (N : ℕ) (x : Fin (2 * N) → Bool), ∃ X : Fin N → Bool × Bool, ∀ g,
    E d x g = ∑ z, PZ d X z * g (cat z)
  | 0, x => ⟨fun i => i.elim0, fun g => by
      have : ∀ e : Fin (2 * 0) → Bool, survivors x e = [] := fun e => by simp [survivors]
      simp [E, PZ, cat, patternProb, this]⟩
  | N + 1, x => by
      obtain ⟨a, x1, rfl⟩ : ∃ a x1, x = (Fin.cons a x1 : Fin (2 * N + 1 + 1) → Bool) :=
        ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
      obtain ⟨b, x2, rfl⟩ : ∃ a x2, x1 = (Fin.cons a x2 : Fin (2 * N + 1) → Bool) :=
        ⟨x1 0, Fin.tail x1, (Fin.cons_self_tail x1).symm⟩
      obtain ⟨X, hX⟩ := split d N x2
      refine ⟨Fin.cons (a, b) X, fun g => ?_⟩
      have e1 := E_cons d a (Fin.cons b x2 : Fin (2 * N + 1) → Bool) g
      refine e1.trans ?_
      rw [E_cons, E_cons, hX, hX, hX, hX, sum_cons]
      have hc : ∀ (k : K) (z : Fin N → K), cat (Fin.cons k z : Fin (N+1) → K) = ls k ++ cat z := by
        intro k z; simp [cat, List.ofFn_succ]
      have hp : ∀ (k : K) (z : Fin N → K), PZ d (Fin.cons (a, b) X : Fin (N+1) → Bool × Bool) (Fin.cons k z) =
          P2 d a b k * PZ d X z := by
        intro k z; simp [PZ, Fin.prod_univ_succ]
      simp only [hc, hp, mul_assoc, ← mul_sum]
      cases a <;> cases b <;>
        simp [Fintype.sum_sum_type, Fintype.sum_prod_type, P2, ls] <;> ring

lemma PZ_sum {N : ℕ} (d : ℝ) (X : Fin N → Bool × Bool) : ∑ z, PZ d X z = 1 := by
  simp only [PZ]
  rw [← Fintype.prod_sum (fun i k => P2 d (X i).1 (X i).2 k)]
  simp only [P2_sum, prod_const_one]

lemma QZ_sum {N : ℕ} (d : ℝ) : ∑ z : Fin N → K, QZ d z = 1 := by
  simp only [QZ]
  rw [← Fintype.prod_sum (fun (_ : Fin N) k => qq d k)]
  simp only [qq_sum, prod_const_one]

lemma PZ_div {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : ∀ (N : ℕ) (X : Fin N → Bool × Bool),
    ∑ z, PZ d X z * Real.log (PZ d X z / QZ d z) = N * (2 * U d * Real.log 2)
  | 0, X => by simp [PZ, QZ]
  | N + 1, X => by
      have ih := PZ_div h0 h1 N (Fin.tail X)
      rw [sum_cons]
      have hp : ∀ (k : K) (z : Fin N → K), PZ d X (Fin.cons k z) =
          P2 d (X 0).1 (X 0).2 k * PZ d (Fin.tail X) z := by
        intro k z; simp [PZ, Fin.prod_univ_succ, Fin.tail]
      have hq : ∀ (k : K) (z : Fin N → K), QZ d (Fin.cons k z : Fin (N+1) → K) = qq d k * QZ d z := by
        intro k z; simp [QZ, Fin.prod_univ_succ]
      have key : ∀ (k : K) (z : Fin N → K),
          P2 d (X 0).1 (X 0).2 k * PZ d (Fin.tail X) z * Real.log (P2 d (X 0).1 (X 0).2 k * PZ d (Fin.tail X) z / (qq d k * QZ d z))
          = (P2 d (X 0).1 (X 0).2 k * Real.log (P2 d (X 0).1 (X 0).2 k / qq d k)) * PZ d (Fin.tail X) z
            + P2 d (X 0).1 (X 0).2 k * (PZ d (Fin.tail X) z * Real.log (PZ d (Fin.tail X) z / QZ d z)) := by
        intro k z
        have h3 := (qq_pos h0 h1 k).ne'
        have h4 : QZ d z ≠ 0 := (prod_pos fun i _ => qq_pos h0 h1 (z i)).ne'
        by_cases h5 : P2 d (X 0).1 (X 0).2 k = 0
        · simp [h5]
        by_cases h6 : PZ d (Fin.tail X) z = 0
        · simp [h6]
        rw [mul_div_mul_comm, Real.log_mul (div_ne_zero h5 h3) (div_ne_zero h6 h4)]
        ring
      simp only [hp, hq, key, sum_add_distrib, ← mul_sum, ih, PZ_sum, mul_one, P2_div h0 h1, ← sum_mul, P2_sum]
      push_cast; ring

/-! ### the bound on the mutual information -/

lemma outProb_eq {n : ℕ} (d : ℝ) (x : Fin n → Bool) (y : List Bool) :
    outProb d x y = E d x (fun l => if l = y then 1 else 0) := by
  simp [outProb, E]

lemma sum_out {n : ℕ} (d : ℝ) (x : Fin n → Bool) (h : List Bool → ℝ) :
    ∑ y ∈ outputs n, outProb d x y * h y = E d x h := by
  simp only [outProb, E, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have : survivors x e ∈ outputs n := mem_image.2 ⟨(x, e), mem_univ _, rfl⟩
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos this]

lemma mi_le {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (N : ℕ) (p : (Fin (2 * N) → Bool) → ℝ) (hp : IsPMF p) :
    mutualInfo d p ≤ N * (2 * U d) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose X hX using split d N
  have hPn : ∀ x z, 0 ≤ PZ d (X x) z := fun x z => prod_nonneg fun i _ => P2_nonneg h0 h1 _ _ _
  have hQn : ∀ z : Fin N → K, 0 < QZ d z := fun z => prod_pos fun i _ => qq_pos h0 h1 (z i)
  have hO : ∀ x y, outProb d x y = ∑ z, PZ d (X x) z * (if cat z = y then 1 else 0) := fun x y => by
    rw [outProb_eq, hX]
  have hOn : ∀ x y, 0 ≤ outProb d x y := fun x y => by
    rw [hO]; exact sum_nonneg fun z _ => mul_nonneg (hPn x z) (by split_ifs <;> norm_num)
  have hLn : ∀ y, 0 ≤ outLaw d p y := fun y => sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hOn x y)
  have hge : ∀ x z, PZ d (X x) z ≤ outProb d x (cat z) := fun x z => by
    rw [hO]
    have := single_le_sum (f := fun w => PZ d (X x) w * (if cat w = cat z then (1:ℝ) else 0))
      (fun w _ => mul_nonneg (hPn x w) (by split_ifs <;> norm_num)) (mem_univ z)
    simpa using this
  have hmi : mutualInfo d p * Real.log 2 =
      ∑ x, p x * ∑ z, PZ d (X x) z * Real.log (outProb d x (cat z) / outLaw d p (cat z)) := by
    rw [mutualInfo, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← hX x (fun y => Real.log (outProb d x y / outLaw d p y)), ← sum_out, mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Real.logb]; field_simp
  have hx : ∀ x, p x * ∑ z, PZ d (X x) z * Real.log (outProb d x (cat z) / outLaw d p (cat z)) ≤
      p x * (N * (2 * U d * Real.log 2)) - p x + ∑ z : Fin N → K, QZ d z * (p x * outProb d x (cat z) / outLaw d p (cat z)) := by
    intro x
    rcases (hp.1 x).eq_or_lt with h | hpx
    · simp [← h]
    have hz : ∀ z, PZ d (X x) z * Real.log (outProb d x (cat z) / outLaw d p (cat z)) ≤
        PZ d (X x) z * Real.log (PZ d (X x) z / QZ d z) - PZ d (X x) z +
          QZ d z * (outProb d x (cat z) / outLaw d p (cat z)) := by
      intro z
      rcases (hPn x z).eq_or_lt with h | hP
      · rw [← h]
        have := mul_nonneg (hQn z).le (div_nonneg (hOn x (cat z)) (hLn (cat z)))
        simpa using this
      have a1 : 0 < outProb d x (cat z) := hP.trans_le (hge x z)
      have a2 : 0 < outLaw d p (cat z) :=
        (mul_pos hpx a1).trans_le (single_le_sum (f := fun x => p x * outProb d x (cat z))
          (fun w _ => mul_nonneg (hp.1 w) (hOn w _)) (mem_univ x))
      have a3 := hQn z
      have a4 := Real.log_le_sub_one_of_pos (x := (outProb d x (cat z) / outLaw d p (cat z)) / (PZ d (X x) z / QZ d z)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at a4
      have a5 := mul_le_mul_of_nonneg_left a4 hP.le
      have a6 : PZ d (X x) z * ((outProb d x (cat z) / outLaw d p (cat z)) / (PZ d (X x) z / QZ d z) - 1)
          = QZ d z * (outProb d x (cat z) / outLaw d p (cat z)) - PZ d (X x) z := by field_simp
      rw [a6] at a5
      linarith
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun z (_ : z ∈ univ) => hz z) hpx.le
    refine this.trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, PZ_div h0 h1, PZ_sum, mul_add, mul_sub, mul_one, mul_sum]
    congr 1
    exact sum_congr rfl fun z _ => by ring
  have hs := sum_le_sum fun x (_ : x ∈ univ) => hx x
  rw [← hmi, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp.2, sum_comm] at hs
  have hlast : ∑ z : Fin N → K, ∑ x, QZ d z * (p x * outProb d x (cat z) / outLaw d p (cat z)) ≤ 1 := by
    rw [← QZ_sum (N := N) d]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_sum, ← sum_div]
    exact mul_le_of_le_one_right (hQn z).le (div_self_le_one _)
  have : mutualInfo d p * Real.log 2 ≤ (N * (2 * U d)) * Real.log 2 := by linarith
  exact le_of_mul_le_mul_right this hl

lemma U_lt {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : U d < 1 - d := by
  have h2 : 0 < 1 - d := by linarith
  have h3 : rr d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_lt_zero]; positivity)
  have h4 : Real.logb 2 (1 + rr d) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith [rr_pos d])]; norm_num; linarith
  have h5 := mul_lt_mul_of_pos_left h4 (pow_pos h2 2)
  rw [U, ← rr]; nlinarith

lemma U_nonneg {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : 0 ≤ U d := by
  have h2 : 0 < 1 - d := by linarith
  have h4 : 0 ≤ Real.logb 2 (1 + rr d) := Real.logb_nonneg (by norm_num) (by linarith [rr_pos d])
  rw [U, ← rr]; positivity

lemma cap_le {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (N : ℕ) : capacitySeq d (2 * N) ≤ U d := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [capacitySeq] using U_nonneg h0 h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.sSup_le (s := {r | ∃ p : (Fin (2 * N) → Bool) → ℝ, IsPMF p ∧ r = mutualInfo d p}) (a := (N : ℝ) * (2 * U d))
    (by rintro _ ⟨p, hp, rfl⟩; exact mi_le h0 h1 N p hp) (by have := U_nonneg h0 h1; positivity)
  rw [capacitySeq, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  refine this.trans (le_of_eq ?_)
  push_cast; ring

end PfDel

theorem OMA.solution : type_of% @OMA.S_itp_deletion_channel_c2.main := by
  intro d h0 h1
  refine ⟨PfDel.cap_le h0 h1, fun C hC => ?_, PfDel.U_lt h0 h1⟩
  have h2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop' (by norm_num)
  exact le_of_tendsto' (hC.comp h2) (PfDel.cap_le h0 h1)
