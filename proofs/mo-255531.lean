import OMAStatements.S_mo_255531
import Mathlib

namespace OMA_H_S
open Real Finset OMA.S_mo_255531

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma part1 (m : ℕ) (hm : 2 ≤ m) (Ω : Type) [Fintype Ω] (L : Law m Ω) (t : ℝ) :
    risk L t ≤ 2 * (exp (1/2)+1) * exp (-t/m) := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set K := exp (1/2)+1
  have key : ∀ j, ∑ i, L.w i * (if Bad t (L.X i) (L.X j) then (1:ℝ) else 0) ≤ 2 * K * exp (-t/m) := by
    intro j
    have hpt : ∀ i, (if Bad t (L.X i) (L.X j) then (1:ℝ) else 0) ≤
        (exp (dot (fun k => L.X j k / m) (L.X i)) + exp (dot (fun k => -(L.X j k / m)) (L.X i))) * exp (-t/m) := by
      intro i
      split_ifs with h
      swap
      · positivity
      obtain ⟨a, b, hab, hle⟩ := h
      have hx := L.fixed i
      have hy := L.fixed j
      unfold dot at hx hy
      have e : ∑ k, (a*L.X i k + b*L.X j k)^2 = a^2 * (∑ k, L.X i k * L.X i k) + b^2 * (∑ k, L.X j k * L.X j k) + 2*a*b*(∑ k, L.X j k * L.X i k) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [e, hx, hy] at hle
      set D := ∑ k, L.X j k * L.X i k with hD
      have habs : t ≤ |D| := by
        have h1 : t * (a^2+b^2) ≤ -(2*a*b*D) := by nlinarith
        have h2 : -(2*a*b*D) ≤ |D| * (a^2+b^2) := by
          have : |2*a*b| ≤ a^2+b^2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b)]
          calc -(2*a*b*D) ≤ |2*a*b*D| := neg_le_abs _
            _ = |2*a*b| * |D| := abs_mul _ _
            _ ≤ (a^2+b^2) * |D| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
            _ = _ := by ring
        exact le_of_mul_le_mul_right (h1.trans h2) hab
      have d1 : dot (fun k => L.X j k / m) (L.X i) = D / m := by
        unfold dot; rw [hD, Finset.sum_div]; exact Finset.sum_congr rfl (fun k _ => by ring)
      have d2 : dot (fun k => -(L.X j k / m)) (L.X i) = -(D / m) := by
        rw [← d1]; unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [d1, d2, add_mul, ← exp_add, ← exp_add]
      have hcase : 1 ≤ exp (D/m + -t/m) ∨ 1 ≤ exp (-(D/m) + -t/m) := by
        rcases le_abs.mp habs with h | h
        · left; apply one_le_exp
          have : D/m + -t/m = (D - t)/m := by ring
          rw [this]; exact div_nonneg (by linarith) hm0.le
        · right; apply one_le_exp
          have : -(D/m) + -t/m = (-D - t)/m := by ring
          rw [this]; exact div_nonneg (by linarith) hm0.le
      rcases hcase with h | h
      · linarith [exp_pos (-(D/m) + -t/m)]
      · linarith [exp_pos (D/m + -t/m)]
    have unit : dot (fun k => L.X j k / m) (fun k => L.X j k / m) = 1 := by
      have hy := L.fixed j
      unfold dot at hy ⊢
      have : ∑ k, L.X j k / m * (L.X j k / m) = (∑ k, L.X j k * L.X j k) / (m:ℝ)^2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this, hy, div_self (by positivity)]
    have unit' : dot (fun k => -(L.X j k / m)) (fun k => -(L.X j k / m)) = 1 := by
      rw [← unit]; unfold dot; exact Finset.sum_congr rfl (fun k _ => by ring)
    calc _ ≤ ∑ i, L.w i * ((exp (dot (fun k => L.X j k / m) (L.X i)) + exp (dot (fun k => -(L.X j k / m)) (L.X i))) * exp (-t/m)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (L.nonneg i))
      _ = ((∑ i, L.w i * exp (dot (fun k => L.X j k / m) (L.X i))) + ∑ i, L.w i * exp (dot (fun k => -(L.X j k / m)) (L.X i))) * exp (-t/m) := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ (K + K) * exp (-t/m) :=
          mul_le_mul_of_nonneg_right (add_le_add (L.mgf _ unit) (L.mgf _ unit')) (exp_pos _).le
      _ = _ := by ring
  unfold risk
  have : ∑ i, L.w i * ∑ j, L.w j * (if Bad t (L.X i) (L.X j) then (1:ℝ) else 0)
      = ∑ j, L.w j * ∑ i, L.w i * (if Bad t (L.X i) (L.X j) then (1:ℝ) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  rw [this]
  calc _ ≤ ∑ j, L.w j * (2 * K * exp (-t/m)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (key j) (L.nonneg j))
    _ = _ := by rw [← Finset.sum_mul, L.total, one_mul]

lemma sum_signs (n : ℕ) (f : Fin n → Bool → ℝ) :
    ∑ e : Fin n → Bool, ∏ k, f k (e k) = ∏ k, (f k true + f k false) := by
  rw [← Fintype.prod_sum]
  simp

lemma part2 (m : ℕ) (hm : 2 ≤ m) : ∃ (Ω : Type) (_ : Fintype Ω) (L : Law m Ω),
    exp (-8*(m : ℝ)) ≤ risk L ((m : ℝ)^2) := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set n := m*m with hn
  have hn0 : 0 < n := by rw [hn]; exact Nat.mul_pos (by omega) (by omega)
  have hnR : (n:ℝ) = (m:ℝ)^2 := by rw [hn]; push_cast; ring
  have hnR0 : (0:ℝ) < n := by exact_mod_cast hn0
  set p := exp (-(m:ℝ)) with hp
  have hp0 : 0 < p := exp_pos _
  have hp1 : p ≤ 1 := by rw [hp]; exact exp_le_one_iff.mpr (by linarith)
  set N : ℝ := (2:ℝ)^n with hN
  have hN0 : 0 < N := by positivity
  let w : (Fin n → Bool) ⊕ (Fin n × Bool) → ℝ :=
    Sum.elim (fun _ => (1-p)/N) (fun _ => p/(2*n))
  let X : (Fin n → Bool) ⊕ (Fin n × Bool) → Vec m :=
    Sum.elim (fun e k => sg (e k)) (fun q k => if q.1 = k then sg q.2 * m else 0)
  have card : ∑ _e : Fin n → Bool, (1:ℝ) = N := by
    simp [hN]
  have hw0 : ∀ a, 0 ≤ w a := by
    rintro (e | q)
    · exact div_nonneg (by linarith) hN0.le
    · exact div_nonneg hp0.le (by positivity)
  have htot : ∑ a, w a = 1 := by
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    rw [← hN]
    field_simp
    ring
  have hfix : ∀ a, dot (X a) (X a) = (m:ℝ)^2 := by
    rintro (e | q)
    · have : ∀ k : Fin n, sg (e k) * sg (e k) = 1 := fun k => by cases e k <;> simp [sg]
      show ∑ k : Fin n, sg (e k) * sg (e k) = (m:ℝ)^2
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hnR
    · show ∑ k : Fin n, (if q.1 = k then sg q.2 * m else 0) * (if q.1 = k then sg q.2 * m else 0) = (m:ℝ)^2
      rw [Finset.sum_eq_single q.1]
      · cases q.2 <;> simp [sg] <;> ring
      · intro b _ hb; simp [Ne.symm hb]
      · simp
  have flip : ∀ (i : Fin n) (g : (Fin n → Bool) → ℝ),
      (∀ e, g (Function.update e i (!e i)) = - g e) → ∑ e, g e = 0 := by
    intro i g hg
    have inv : Function.Involutive (fun e : Fin n → Bool => Function.update e i (!e i)) := by
      intro e
      funext k
      by_cases h : k = i
      · subst h; simp
      · simp [h]
    have := Equiv.sum_comp (inv.toPerm _) g
    simp only [Function.Involutive.coe_toPerm, hg, Finset.sum_neg_distrib] at this
    linarith
  have sgn : ∀ b, sg (!b) = - sg b := fun b => by cases b <;> simp [sg]
  have hcen : ∀ i, ∑ a, w a * X a i = 0 := by
    intro i
    have h1 : ∑ e : Fin n → Bool, sg (e i) = 0 :=
      flip i _ (fun e => by simp [sgn])
    have h2 : ∑ q : Fin n × Bool, (if q.1 = i then sg q.2 * (m:ℝ) else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro a _
      simp [sg]
      split_ifs <;> ring
    show ∑ a : (Fin n → Bool) ⊕ (Fin n × Bool), w a * X a i = 0
    rw [Fintype.sum_sum_type]
    simp only [w, X, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    ring
  have hiso : ∀ i j : Fin n, ∑ a, w a * (X a i * X a j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : ∑ e : Fin n → Bool, sg (e i) * sg (e j) = if i = j then N else 0 := by
      split_ifs with h
      · subst h
        rw [← card]
        exact Finset.sum_congr rfl (fun e _ => by cases e i <;> simp [sg])
      · refine flip i _ (fun e => ?_)
        simp [Ne.symm h, sgn]
    have h2 : ∑ q : Fin n × Bool, (if q.1 = i then sg q.2 * (m:ℝ) else 0) * (if q.1 = j then sg q.2 * (m:ℝ) else 0)
        = if i = j then 2 * (n:ℝ) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · split_ifs with h
        · subst h; simp [sg, hnR]; ring
        · simp [h]
      · intro b _ hb; simp [hb]
      · simp
    show ∑ a : (Fin n → Bool) ⊕ (Fin n × Bool), w a * (X a i * X a j) = _
    rw [Fintype.sum_sum_type]
    simp only [w, X, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    split_ifs
    · field_simp; ring
    · ring
  have hmgf : ∀ u : Vec m, dot u u = 1 → ∑ a, w a * exp (dot u (X a)) ≤ exp (1/2) + 1 := by
    intro u hu
    have hu' : ∑ k : Fin n, u k * u k = 1 := hu
    have hui : ∀ k : Fin n, |u k| ≤ 1 := by
      intro k
      have h := Finset.single_le_sum (f := fun k : Fin n => u k * u k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
      rw [hu'] at h
      rw [abs_le]; constructor <;> nlinarith
    have h1 : ∑ e : Fin n → Bool, exp (dot u (X (Sum.inl e))) ≤ N * exp (1/2) := by
      have e1 : ∀ e : Fin n → Bool, exp (dot u (X (Sum.inl e))) = ∏ k : Fin n, exp (u k * sg (e k)) := by
        intro e
        rw [← exp_sum]; rfl
      simp only [e1]
      rw [sum_signs n (fun k b => exp (u k * sg b))]
      have : ∀ k : Fin n, exp (u k * sg true) + exp (u k * sg false) ≤ 2 * exp (u k * u k / 2) := by
        intro k
        have h := Real.cosh_le_exp_half_sq (u k)
        rw [Real.cosh_eq, sq] at h
        simp only [sg, if_true, mul_one, mul_neg, Bool.false_eq_true, if_false]
        linarith
      refine (Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => this k)).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_div, hu']
      simp [hN]
    have h2 : ∑ q : Fin n × Bool, exp (dot u (X (Sum.inr q))) ≤ (2*n) * exp m := by
      have : ∀ q : Fin n × Bool, exp (dot u (X (Sum.inr q))) ≤ exp m := by
        intro q
        apply exp_le_exp.mpr
        have : dot u (X (Sum.inr q)) = u q.1 * (sg q.2 * m) := by
          show ∑ k : Fin n, u k * (if q.1 = k then sg q.2 * (m:ℝ) else 0) = _
          simp
        rw [this]
        have := abs_le.mp (hui q.1)
        cases q.2 <;> simp [sg] <;> nlinarith
      refine (Finset.sum_le_sum (fun q _ => this q)).trans (le_of_eq ?_)
      simp; ring
    rw [Fintype.sum_sum_type]
    have a1 : ∑ e : Fin n → Bool, w (Sum.inl e) * exp (dot u (X (Sum.inl e))) ≤ exp (1/2) := by
      simp only [w, Sum.elim_inl]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hN0.le)).trans ?_
      have : (1-p)/N * (N * exp (1/2)) = (1-p) * exp (1/2) := by field_simp
      rw [this]
      nlinarith [exp_pos (1/2 : ℝ)]
    have a2 : ∑ q : Fin n × Bool, w (Sum.inr q) * exp (dot u (X (Sum.inr q))) ≤ 1 := by
      simp only [w, Sum.elim_inr]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h2 (div_nonneg hp0.le (by positivity))).trans (le_of_eq ?_)
      have : p * exp m = 1 := by rw [hp, ← exp_add]; simp
      have e : p/(2*n) * (2*n * exp m) = p * exp m := by field_simp
      rw [e, this]
    linarith
  refine ⟨(Fin n → Bool) ⊕ (Fin n × Bool), inferInstance, ⟨w, X, hw0, htot, hfix, hcen, hiso, hmgf⟩, ?_⟩
  set i0 : Fin n := ⟨0, hn0⟩
  set a0 : (Fin n → Bool) ⊕ (Fin n × Bool) := Sum.inr (i0, true)
  have hbad : Bad ((m:ℝ)^2) (X a0) (X a0) := by
    refine ⟨1, -1, by norm_num, ?_⟩
    have : ∑ k : Fin (m*m), (1 * X a0 k + -1 * X a0 k)^2 = 0 :=
      Finset.sum_eq_zero (fun k _ => by ring)
    rw [this]; simp
  have low : w a0 * (w a0 * 1) ≤ ∑ i, w i * ∑ j, w j * (if Bad ((m:ℝ)^2) (X i) (X j) then (1:ℝ) else 0) := by
    have nn : ∀ i j, 0 ≤ w j * (if Bad ((m:ℝ)^2) (X i) (X j) then (1:ℝ) else 0) :=
      fun i j => mul_nonneg (hw0 j) (by split_ifs <;> norm_num)
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) (Finset.sum_nonneg (fun j _ => nn i j))) (Finset.mem_univ a0))
    refine mul_le_mul_of_nonneg_left ?_ (hw0 a0)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nn a0 j) (Finset.mem_univ a0))
    rw [if_pos hbad]
  refine le_trans ?_ low
  have hw : w a0 = p/(2*n) := rfl
  rw [hw, mul_one]
  have h2n : 2*(n:ℝ) ≤ exp (3*m) := by
    have h1 : (m:ℝ) ≤ exp m := by linarith [add_one_le_exp (m:ℝ)]
    have h2 : (2:ℝ) ≤ exp m := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have : exp (3*(m:ℝ)) = exp m * (exp m * exp m) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this, hnR, sq]
    exact mul_le_mul h2 (mul_le_mul h1 h1 hm0.le (exp_pos _).le) (by positivity) (exp_pos _).le
  have q : exp (-4*(m:ℝ)) ≤ p/(2*n) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2n (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add, hp]; congr 1; ring
  have : exp (-8*(m:ℝ)) = exp (-4*(m:ℝ)) * exp (-4*(m:ℝ)) := by
    rw [← exp_add]; congr 1; ring
  rw [this]
  exact mul_le_mul q q (exp_pos _).le (div_nonneg hp0.le (by positivity))

end OMA_H_S

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_255531.main := by
  refine ⟨fun m hm Ω _ L t => OMA_H_S.part1 m hm Ω L t, OMA_H_S.part2, ?_⟩
  intro C c hC hc N
  obtain ⟨k, hk⟩ := exists_nat_gt ((9 + |log C|)/c)
  refine ⟨max k (max N 2), le_trans (le_max_right _ _) (le_max_right _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  set m := max k (max N 2) with hm
  have h2 : 2 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Ω, i, L, hL⟩ := OMA_H_S.part2 m h2
  refine ⟨Ω, i, L, lt_of_lt_of_le ?_ hL⟩
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast le_max_left k (max N 2)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast h2
  have h3 : 9 + |log C| < c * m := by
    have := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hk hkm)
    linarith
  have hC' : C = exp (log C) := (exp_log hC).symm
  conv_lhs => rw [hC']
  rw [← exp_add]
  apply exp_lt_exp.mpr
  have := le_abs_self (log C)
  have h4 := mul_lt_mul_of_pos_right h3 (by linarith : (0:ℝ) < m)
  nlinarith [abs_nonneg (log C)]
