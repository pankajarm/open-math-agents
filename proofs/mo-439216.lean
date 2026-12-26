import OMAStatements.S_mo_439216
import Mathlib

namespace OMA_H_O
noncomputable section
open Filter OMA.S_mo_439216

lemma conv_abs {k x y B : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |k * x + (1-k) * y| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 hx.1), mul_nonneg h0 (sub_nonneg.2 hx.2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.2)]

lemma sgn_min (w : Bool) (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    |(if w then (1:ℝ) else -1) * min x (m:ℝ)| ≤ m := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 0 ≤ min x (m:ℝ) := le_min hx hm
  have h2 := min_le_right x (m:ℝ)
  cases w <;> simp [abs_of_nonneg h1, h2]

lemma asum {c h} (A : Act c h) (g : ℕ → ℝ) (B : ℝ) (hg : ∀ a, |g a| ≤ B) :
    Summable (fun a => A.p a * g a) := by
  refine Summable.of_norm_bounded (A.prob.summable.mul_right B) (fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (A.nn a)]
  exact mul_le_mul_of_nonneg_left (hg a) (A.nn a)

lemma two_sum (b : ℕ) (k : ℝ) (g : ℕ → ℝ) :
    HasSum (fun a => ((if a = b then k else 0) + (if a = 0 then 1-k else 0)) * g a)
      (k * g b + (1-k) * g 0) := by
  have := (hasSum_ite_eq b (k * g b)).add (hasSum_ite_eq 0 ((1-k) * g 0))
  convert this using 2 with a
  rw [add_mul]
  congr 1 <;> split_ifs with h <;> simp [h]

def act2 {c : Option ℕ} {h : List ℕ} (b : ℕ) (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1)
    (hl : Legal c h b) : Act c h where
  p a := (if a = b then k else 0) + (if a = 0 then 1-k else 0)
  nn a := by split_ifs <;> linarith
  prob := by simpa using two_sum b k (fun _ => 1)
  legal a ha := by
    by_cases hb : a = b
    · rw [hb]; exact hl
    · by_cases h0 : a = 0
      · intro h2; omega
      · simp [hb, h0] at ha

lemma act2_tsum {c : Option ℕ} {h : List ℕ} (b : ℕ) (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1)
    (hl : Legal c h b) (g : ℕ → ℝ) :
    ∑' a, (act2 b k h0 h1 hl).p a * g a = k * g b + (1-k) * g 0 := (two_sum b k g).tsum_eq

lemma leg1 (c h) : Legal c h 1 := by intro h2; omega

def Qk {J : Type} (c : Option ℕ) (κ : J → ℕ → ℝ) (hκ : ∀ j n, 0 ≤ κ j n ∧ κ j n ≤ 1) : Policy c J :=
  fun j h => act2 1 (κ j (h.headD 2 - 3)) (hκ _ _).1 (hκ _ _).2 (leg1 _ _)

def G (κ : ℕ → ℝ) (w : Bool) (m a : ℕ) : ℝ :=
  if a = 0 then -1 * min (1:ℝ) m else if a = 1 then (if w then 1 else -1) * min (2:ℝ) m
  else κ (a-2) * ((if w then 1 else -1) * min ((a:ℝ)+1) m) + (1 - κ (a-2)) * min (2:ℝ) m

lemma run_succ {c : Option ℕ} (p q : (h : List ℕ) → Act c h) (w surv : Bool)
    (m d : ℕ) (t : Bool) (h : List ℕ) : run p q w surv m (d+1) t h =
    ∑' a : ℕ, (if t then p h else q h).p a *
      (if a = 0 then
        (if surv then 0 else
          (if t then -1 else 1) * min (h.tail.headD (if t then 1 else 2) : ℝ) m)
       else if a = 1 then
        (if surv then 0 else (if w then 1 else -1) * min (h.headD 2 : ℝ) m)
       else run p q w surv m d (!t) ((a+1)::h)) := rfl

lemma runQ {J : Type} {c : Option ℕ} (p : (h : List ℕ) → Act c h) (κ : J → ℕ → ℝ) (hκ) (j : J)
    (w : Bool) (m d : ℕ) : run p (Qk c κ hκ j) w false m (d+2) true [] =
      ∑' a, (p []).p a * G (κ j) w m a := by
  rw [run_succ]
  refine tsum_congr (fun a => ?_)
  simp only [if_true]
  congr 1
  rcases a with _ | _ | b
  · simp [G]
  · simp [G]
  · rw [if_neg (by omega), if_neg (by omega), run_succ]
    simp only [Qk, Bool.not_true, Bool.false_eq_true, if_false]
    rw [act2_tsum]
    simp [G]

lemma runQs {J : Type} {c : Option ℕ} (p : (h : List ℕ) → Act c h) (κ : J → ℕ → ℝ) (hκ) (j : J)
    (w : Bool) (m d : ℕ) : run p (Qk c κ hκ j) w true m (d+2) true [] = 0 := by
  rw [run_succ]
  have : ∀ a : ℕ, run p (Qk c κ hκ j) w true m (d+1) false [a+1] = 0 := by
    intro a
    rw [run_succ]
    simp only [Qk, Bool.false_eq_true, if_false]
    rw [act2_tsum]; simp
  simp [this]

lemma ratio_bd (s : ℕ) : 0 ≤ ratio s ∧ ratio s ≤ 1 := by
  unfold ratio
  have : (0:ℝ) ≤ s := Nat.cast_nonneg s
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

lemma ratio_eq (s : ℕ) : ratio s = 1 - 4/((s:ℝ)+5) := by
  unfold ratio
  have : (0:ℝ) ≤ s := Nat.cast_nonneg s
  field_simp; ring

lemma ratio_mono {a b : ℕ} (h : a ≤ b) : ratio a ≤ ratio b := by
  rw [ratio_eq, ratio_eq]
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  have : (0:ℝ) ≤ a := Nat.cast_nonneg a
  gcongr

lemma ratio_lt {a b : ℕ} (h : a < b) : ratio a < ratio b := by
  rw [ratio_eq, ratio_eq]
  have h1 : (a:ℝ) < b := by exact_mod_cast h
  have : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have : 4/((b:ℝ)+5) < 4/((a:ℝ)+5) := by gcongr
  linarith

variable {Ω I J : Type} [Fintype Ω] (D : River Ω I J) {c : Option ℕ}

lemma kbd (i : I) (s : ℕ) : 0 ≤ (if D.win i then 1 else ratio s * D.frac i) ∧
    (if D.win i then 1 else ratio s * D.frac i) ≤ 1 := by
  have := ratio_bd s
  have := D.bounds i
  split_ifs
  · norm_num
  · constructor <;> nlinarith

def Ps (s : ℕ) (hc : Legal c [] (s+2)) : Policy c I := fun i h =>
  match h with
  | [] => act2 (s+2) (if D.win i then 1 else ratio s * D.frac i) (kbd D i s).1 (kbd D i s).2 hc
  | (x::l) => act2 1 (if D.win i then 1 else 0) (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num) (leg1 _ _)

lemma legs (s : ℕ) (hc : c = none ∨ c = some s) : Legal c [] (s+2) := by
  intro _
  rcases hc with rfl | rfl <;> simp

lemma runP (s : ℕ) (hc : Legal c [] (s+2)) (i : I) (q : (h : List ℕ) → Act c h) (m d : ℕ)
    (hm : s+3 ≤ m) :
    (if D.win i then 1 else ratio s * D.frac i) *
      ((q [s+3]).p 0 * (2 - (if D.win i then 1 else -1) * ((s:ℝ)+3)) +
        (if D.win i then 1 else -1) * ((s:ℝ)+3)) -
      (1 - (if D.win i then 1 else ratio s * D.frac i))
    ≤ run (Ps D s hc i) q (D.win i) false m (d+3) true [] := by
  have hm' : (s:ℝ)+3 ≤ m := by exact_mod_cast hm
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  rw [run_succ]
  simp only [if_true, Ps]
  rw [act2_tsum]
  have e1 : min (1:ℝ) m = 1 := min_eq_left (by linarith)
  have key : (q [s+3]).p 0 * (2 - (if D.win i then 1 else -1) * ((s:ℝ)+3)) +
        (if D.win i then 1 else -1) * ((s:ℝ)+3) ≤
        run (Ps D s hc i) q (D.win i) false m (d+2) false [s+3] := by
    set σ : ℝ := (if D.win i then 1 else -1) * ((s:ℝ)+3) with hσ
    have h1 : HasSum (fun b => (q [s+3]).p b * (if b = 0 then 2 else σ))
        ((q [s+3]).p 0 * (2 - σ) + 1 * σ) := by
      have := (hasSum_ite_eq 0 ((q [s+3]).p 0 * (2 - σ))).add ((q [s+3]).prob.mul_right σ)
      convert this using 2 with b
      split_ifs with h
      · rw [h]; ring
      · ring
    rw [one_mul] at h1
    rw [run_succ, ← h1.tsum_eq]
    have hr : ∀ b : ℕ, run (Ps D s hc i) q (D.win i) false m (d+1) true [b+1, s+3] =
        (if D.win i then 1 else 0) * ((if D.win i then 1 else -1) * min ((b:ℝ)+1) m) +
        (1 - (if D.win i then 1 else 0)) * (-1 * min ((s:ℝ)+3) m) := by
      intro b
      rw [run_succ]
      simp only [if_true, Ps]
      rw [act2_tsum]
      simp
    refine Summable.tsum_le_tsum (fun b => ?_) h1.summable ?_
    · simp only [Bool.false_eq_true, if_false, Bool.not_false]
      rcases eq_or_lt_of_le ((q [s+3]).nn b) with h | h
      · rw [← h]; simp
      · refine mul_le_mul_of_nonneg_left ?_ h.le
        rcases b with _ | _ | b
        · simp; linarith
        · have : min (((List.headD [s+3] 2 : ℕ):ℝ)) (m:ℝ) = (s:ℝ)+3 := by
            simp; linarith
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), this]
        · have hl := ((q [s+3]).legal (b+2) h (by omega)).1
          simp only [List.headD_cons] at hl
          have hl' : (s:ℝ)+3 ≤ ((b+2:ℕ):ℝ)+1 := by exact_mod_cast hl.le
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hrr := hr (b+2)
          have e2 : min ((s:ℝ)+3) (m:ℝ) = (s:ℝ)+3 := min_eq_left hm'
          have e3 : (s:ℝ)+3 ≤ min (((b+2:ℕ):ℝ)+1) (m:ℝ) := le_min hl' hm'
          refine le_of_le_of_eq ?_ hrr.symm
          rw [e2, hσ]
          generalize min (((b+2:ℕ):ℝ)+1) (m:ℝ) = z at e3
          cases D.win i <;> simp <;> linarith
    · refine asum _ _ (m:ℝ) (fun b => ?_)
      simp only [Bool.false_eq_true, if_false, Bool.not_false]
      rcases b with _ | _ | b
      · simpa using sgn_min true 2 (by norm_num) m
      · exact sgn_min _ _ (Nat.cast_nonneg _) m
      · rw [if_neg (by omega), if_neg (by omega), hr (b+2)]
        refine conv_abs (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          (sgn_min _ _ (by positivity) m) ?_
        simpa using sgn_min false ((s:ℝ)+3) (by positivity) m
  have := mul_le_mul_of_nonneg_left key (kbd D i s).1
  simp only [List.tail_nil, List.headD_nil, Nat.cast_one, e1] at *
  simp at *
  linarith

lemma runPs (s : ℕ) (hc : Legal c [] (s+2)) (i : I) (q : (h : List ℕ) → Act c h) (w : Bool) (m d : ℕ) :
    run (Ps D s hc i) q w true m (d+3) true [] = 0 := by
  have h2 : ∀ (b : ℕ) (l : List ℕ), run (Ps D s hc i) q w true m (d+1) true (b::l) = 0 := by
    intro b l
    rw [run_succ]; simp only [if_true, Ps]; rw [act2_tsum]; simp
  have h1 : ∀ (l : List ℕ), run (Ps D s hc i) q w true m (d+2) false l = 0 := by
    intro l; rw [run_succ]; simp [h2]
  rw [run_succ]; simp [h1]

lemma scoreP (s : ℕ) (hc : Legal c [] (s+2)) (Q : Policy c J) (m : ℕ) (hm : s+3 ≤ m) :
    value D (ratio s) ≤ score D (Ps D s hc) Q false m := by
  have hb := D.balance (fun j => ((s:ℝ)+5) * (Q j [s+3]).p 0 - (s+2))
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨d, rfl⟩ : ∃ d, m = d+3 := ⟨m-3, by omega⟩
  have : value D (ratio s) = ∑ o, (D.mass o * ((if D.win (D.x o) then 1 else ratio s * D.frac (D.x o)) *
      ((Q (D.y o) [s+3]).p 0 * (2 - (if D.win (D.x o) then 1 else -1) * ((s:ℝ)+3)) +
        (if D.win (D.x o) then 1 else -1) * ((s:ℝ)+3)) -
      (1 - (if D.win (D.x o) then 1 else ratio s * D.frac (D.x o)))) ) := by
    rw [← sub_eq_zero, value, ← Finset.sum_sub_distrib, ← mul_zero (ratio s), ← hb, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    cases D.win (D.x o)
    · simp; ring
    · simp; unfold ratio; field_simp; ring
  rw [this]
  exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (runP D s hc _ _ _ _ hm) (D.pos o).le)

lemma adP (A : Bool) (s : ℕ) (hc : Legal c [] (s+2)) (Q : Policy c J) :
    admissible D A (Ps D s hc) Q := by
  intro _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d+3 := ⟨m-3, by omega⟩
  simp [score, runPs]

lemma adQ (A : Bool) (κ : J → ℕ → ℝ) (hκ) (P : Policy c I) :
    admissible D A P (Qk c κ hκ) := by
  intro _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d+2 := ⟨m-2, by omega⟩
  simp [score, runQs]

def k0 : J → ℕ → ℝ := fun _ n => 3/((n:ℝ)+5)
lemma hk0 : ∀ (j : J) n, 0 ≤ k0 j n ∧ k0 j n ≤ 1 := by
  intro j n
  unfold k0
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

lemma G_bd (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n ∧ κ n ≤ 1) (w : Bool) (m a : ℕ) : |G κ w m a| ≤ m := by
  unfold G
  split_ifs with h0 h1
  · simpa using sgn_min false 1 (by norm_num) m
  · simpa using sgn_min true 2 (by norm_num) m
  · simpa using sgn_min false 2 (by norm_num) m
  · exact conv_abs (hκ _).1 (hκ _).2 (by simpa using sgn_min true ((a:ℝ)+1) (by positivity) m)
      (by simpa using sgn_min true 2 (by norm_num) m)
  · exact conv_abs (hκ _).1 (hκ _).2 (by simpa using sgn_min false ((a:ℝ)+1) (by positivity) m)
      (by simpa using sgn_min true 2 (by norm_num) m)

lemma G_strong (j : J) (m n : ℕ) (a : ℕ) :
    G (k0 j) true m a ≤ 5 - (if a < n+3 then 3 * (1 - ratio n) else 0) := by
  have hn := ratio_bd n
  have h2 := min_le_left (2:ℝ) (m:ℝ)
  have h1 : 0 ≤ min (1:ℝ) (m:ℝ) := le_min (by norm_num) (Nat.cast_nonneg m)
  have hX : G (k0 j) true m a ≤ 2 ∨ (2 ≤ a ∧ G (k0 j) true m a ≤ 2 + 3 * ratio (a-2)) := by
    rcases a with _ | _ | b
    · left; simp [G]; linarith
    · left; simp [G]
    · right
      refine ⟨by omega, ?_⟩
      unfold G
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      simp only [Nat.add_sub_cancel, one_mul]
      have hk := hk0 j b
      have h3 := min_le_left (((b+1+1:ℕ):ℝ)+1) (m:ℝ)
      have h7 : k0 j b * (((b+1+1:ℕ):ℝ)+1) + (1 - k0 j b) * 2 = 2 + 3 * ratio b := by
        unfold k0 ratio; push_cast; field_simp; ring
      have h8 := mul_le_mul_of_nonneg_left h3 hk.1
      have h9 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hk.2)
      have e : b + 1 + 1 - 2 = b := by omega
      rw [e]
      linarith
  rcases hX with h | ⟨ha, h⟩
  · split_ifs <;> linarith
  · split_ifs with hh
    · have := ratio_mono (show a-2 ≤ n by omega)
      linarith
    · linarith [(ratio_bd (a-2)).2]

lemma G_weak (j : J) (m a : ℕ) (hm : 2 ≤ m) :
    G (k0 j) false m a ≤ 2 - (if a < m then 3 else 0) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have e2 : min (2:ℝ) (m:ℝ) = 2 := min_eq_left hm'
  have e1 : min (1:ℝ) (m:ℝ) = 1 := min_eq_left (by linarith)
  unfold G
  rw [e1, e2]
  split_ifs with h0 h1 h2 h3 h4 h5
  all_goals try norm_num
  all_goals try simp_all
  all_goals
    obtain ⟨b, rfl⟩ : ∃ b, a = b+2 := ⟨a-2, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hk := hk0 j b
  · rw [min_eq_left (by exact_mod_cast (by omega : b+2+1 ≤ m))]
    apply le_of_eq
    unfold k0; push_cast; field_simp; ring
  · have : 0 ≤ min (((b:ℝ)+2)+1) (m:ℝ) := le_min (by positivity) (by positivity)
    push_cast
    nlinarith [mul_nonneg hk.1 this]

lemma tsum_bd {c h} (A : Act c h) (g : ℕ → ℝ) (B : ℝ) (hB : ∀ a, |g a| ≤ B) (n : ℕ) (X Y : ℝ)
    (hg : ∀ a, g a ≤ X - (if a < n then Y else 0)) :
    ∑' a, A.p a * g a ≤ X - Y * ∑ b ∈ Finset.range n, A.p b := by
  have h1 : HasSum (fun a => A.p a * (if a < n then Y else 0)) (∑ b ∈ Finset.range n, A.p b * (if b < n then Y else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun b hb => by simp at hb; simp [not_lt.2 hb])
  have h2 := (A.prob.mul_right X).sub h1
  have h3 : ∑ b ∈ Finset.range n, A.p b * (if b < n then Y else 0) = Y * ∑ b ∈ Finset.range n, A.p b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b hb => by rw [if_pos (Finset.mem_range.1 hb)]; ring)
  rw [h3, one_mul] at h2
  rw [← h2.tsum_eq]
  refine Summable.tsum_le_tsum (fun a => ?_) (asum A g B hB) h2.summable
  have := mul_le_mul_of_nonneg_left (hg a) (A.nn a)
  linarith

def LL (P : Policy c I) (n : ℕ) : ℝ := ∑ o, D.mass o * (if D.win (D.x o) then
    5 - 3 * (1 - ratio n) * ∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b else -1)

lemma scoreQ (P : Policy c I) (n : ℕ) : ∃ F : ℕ → ℝ, Tendsto F atTop (nhds (LL D P n)) ∧
    ∀ᶠ m in atTop, score D P (Qk c k0 hk0) false m ≤ F m := by
  refine ⟨fun m => ∑ o, D.mass o * (if D.win (D.x o) then
    5 - 3 * (1 - ratio n) * ∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b else
      2 - 3 * ∑ b ∈ Finset.range m, (P (D.x o) []).p b), ?_, ?_⟩
  · refine tendsto_finset_sum _ (fun o _ => Tendsto.const_mul _ ?_)
    split_ifs
    · exact tendsto_const_nhds
    · have := ((P (D.x o) []).prob.tendsto_sum_nat.const_mul 3).const_sub 2
      convert this using 2; norm_num
  · filter_upwards [eventually_ge_atTop 2] with m hm
    refine Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left ?_ (D.pos o).le)
    obtain ⟨d, hd⟩ : ∃ d, m = d+2 := ⟨m-2, by omega⟩
    have := runQ (P (D.x o)) k0 hk0 (D.y o) (D.win (D.x o)) m d
    rw [← hd] at this
    rw [this]
    cases D.win (D.x o)
    · exact tsum_bd _ _ m (G_bd _ (hk0 _) _ _) m 2 3 (fun a => G_weak _ m a hm)
    · exact tsum_bd _ _ m (G_bd _ (hk0 _) _ _) (n+3) 5 _ (fun a => G_strong _ m n a)

lemma LL_le (P : Policy c I) (n : ℕ) : LL D P n ≤ value D 1 := by
  refine Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left ?_ (D.pos o).le)
  split_ifs
  · have := ratio_bd n
    have : 0 ≤ ∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b := Finset.sum_nonneg (fun b _ => (P (D.x o) []).nn b)
    nlinarith [mul_nonneg (sub_nonneg.2 (ratio_bd n).2) this]
  · exact le_rfl

lemma supp (A : Act c []) (n : ℕ) (h : ∀ a, n ≤ a → A.p a = 0) : ∑ b ∈ Finset.range n, A.p b = 1 :=
  (hasSum_sum_of_ne_finset_zero (fun b hb => h b (by simpa using hb))).unique A.prob

lemma LL_eq (P : Policy c I) (n : ℕ) (h : ∀ i a, n+3 ≤ a → (P i []).p a = 0) :
    LL D P n = value D (ratio n) := by
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [supp _ _ (h _)]
  split_ifs <;> ring

lemma capsupp {s : ℕ} (A : Act (some s) []) (a : ℕ) (h : s+3 ≤ a) : A.p a = 0 := by
  rcases eq_or_lt_of_le (A.nn a) with h1 | h1
  · exact h1.symm
  · have := (A.legal a h1 (by omega)).2.1 s rfl
    omega

lemma Pssupp (s : ℕ) (hc : Legal c [] (s+2)) (i : I) (a : ℕ) (h : s+3 ≤ a) : (Ps D s hc i []).p a = 0 := by
  simp only [Ps, act2]
  rw [if_neg (by omega), if_neg (by omega)]; ring

lemma op_bd (P : Policy c I) (n : ℕ) (r : ℝ)
    (h : ∀ᶠ m in atTop, r ≤ score D P (Qk c k0 hk0) false m) : r ≤ LL D P n := by
  obtain ⟨F, h1, h2⟩ := scoreQ D P n
  exact ge_of_tendsto h1 (by filter_upwards [h, h2] with m a b; exact a.trans b)

lemma nashU {A ε u} {P : Policy c I} {Q : Policy c J} (h : Nash D A ε P Q u) (n : ℕ) :
    u ≤ LL D P n + ε := by
  obtain ⟨F, h1, h2⟩ := scoreQ D P n
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  have := h.defender (Qk c k0 hk0) (adQ D A _ _ P) (LL D P n + δ) (by
    filter_upwards [h2, h1.eventually (gt_mem_nhds (show LL D P n < LL D P n + δ by linarith))] with m a b
    linarith)
  linarith

lemma nashL {A ε u} {P : Policy c I} {Q : Policy c J} (h : Nash D A ε P Q u) (s : ℕ)
    (hc : Legal c [] (s+2)) : value D (ratio s) ≤ u + ε :=
  h.opener (Ps D s hc) (adP D A s hc Q) _ (by
    filter_upwards [eventually_ge_atTop (s+3)] with m hm
    exact scoreP D s hc Q m hm)

lemma mkNash (A : Bool) (ε : ℝ) (hε : 0 ≤ ε) (s : ℕ) (hc : Legal c [] (s+2))
    (hh : ∀ P : Policy c I, ∃ n, LL D P n ≤ value D (ratio s) + ε) :
    Nash D A ε (Ps D s hc) (Qk c k0 (hk0 (J := J))) (value D (ratio s)) where
  ends := adP D A s hc _
  result := by
    obtain ⟨F, h1, h2⟩ := scoreQ D (Ps D s hc) s
    rw [LL_eq D _ s (fun i a h => Pssupp D s hc i a h)] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ h2
    filter_upwards [eventually_ge_atTop (s+3)] with m hm
    exact scoreP D s hc _ m hm
  opener P' _ r hr := by
    obtain ⟨n, hn⟩ := hh P'
    exact (op_bd D P' n r hr).trans hn
  defender Q' _ r hr := by
    obtain ⟨m, h1, h2⟩ := (hr.and (eventually_ge_atTop (s+3))).exists
    linarith [scoreP D s hc Q' m h2]

lemma ratio_t : Tendsto ratio atTop (nhds 1) := by
  have h : Tendsto (fun s : ℕ => 1 - 4/((s:ℝ)+5)) atTop (nhds (1 - 0)) := by
    refine Tendsto.const_sub 1 (Tendsto.div_atTop tendsto_const_nhds ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [sub_zero] at h
  exact h.congr (fun s => (ratio_eq s).symm)

lemma value_t : Tendsto (fun s => value D (ratio s)) atTop (nhds (value D 1)) := by
  refine tendsto_finset_sum _ (fun o _ => Tendsto.const_mul _ ?_)
  split_ifs
  · exact (ratio_t.const_mul 3).const_add 2
  · exact tendsto_const_nhds

lemma part5 {A ε u} (P : Policy none I) (Q : Policy none J) (h : Nash D A ε P Q u) (o : Ω)
    (ho : D.win (D.x o) = true) (n : ℕ) :
    D.mass o * ((∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) * (3 * (1 - ratio n))) ≤ 2 * ε := by
  have h1 : value D 1 ≤ u + ε := le_of_tendsto' (value_t D) (fun s => nashL D h s (legs s (Or.inl rfl)))
  have h2 := nashU D h n
  have h3 : value D 1 - LL D P n = ∑ o, D.mass o * (if D.win (D.x o) then
      (∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) * (3 * (1 - ratio n)) else 0) := by
    rw [value, LL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    split_ifs <;> ring
  have h4 := Finset.single_le_sum (f := fun o => D.mass o * (if D.win (D.x o) then
      (∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) * (3 * (1 - ratio n)) else 0)) (s := Finset.univ)
      (fun o _ => by
        refine mul_nonneg (D.pos o).le ?_
        split_ifs
        · exact mul_nonneg (Finset.sum_nonneg (fun b _ => (P (D.x o) []).nn b)) (by linarith [(ratio_bd n).2])
        · exact le_rfl) (Finset.mem_univ o)
  simp only [ho, if_true] at h4
  linarith

/- finite cap -/
def GG (κ : ℕ → ℝ) (w : Bool) (a : ℕ) : ℝ :=
  if a = 0 then -1 else if a = 1 then (if w then 2 else -2)
  else κ (a-2) * (if w then (a:ℝ)+1 else -((a:ℝ)+1)) + (1 - κ (a-2)) * 2

lemma capineq {s : ℕ} {A u} {P : Policy (some s) I} {Q : Policy (some s) J} (h : Nash D A 0 P Q u)
    (κ : J → ℕ → ℝ) (hκ : ∀ j n, 0 ≤ κ j n ∧ κ j n ≤ 1) :
    u ≤ ∑ o, D.mass o * ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * GG (κ (D.y o)) (D.win (D.x o)) a := by
  have := h.defender (Qk _ κ hκ) (adQ D A _ _ P) (∑ o, D.mass o * ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * GG (κ (D.y o)) (D.win (D.x o)) a) (by
    filter_upwards [eventually_ge_atTop (s+3)] with m hm
    apply le_of_eq
    refine Finset.sum_congr rfl (fun o _ => ?_)
    congr 1
    obtain ⟨d, hd⟩ : ∃ d, m = d+2 := ⟨m-2, by omega⟩
    have := runQ (P (D.x o)) κ hκ (D.y o) (D.win (D.x o)) m d
    rw [← hd] at this
    rw [this, tsum_eq_sum (s := Finset.range (s+3))]
    · refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have e1 : min (1:ℝ) (m:ℝ) = 1 := min_eq_left (by exact_mod_cast (by omega : 1 ≤ m))
      have e2 : min (2:ℝ) (m:ℝ) = 2 := min_eq_left (by exact_mod_cast (by omega : 2 ≤ m))
      have e3 : min ((a:ℝ)+1) (m:ℝ) = (a:ℝ)+1 := min_eq_left (by exact_mod_cast (by omega : a+1 ≤ m))
      unfold G GG
      rw [e1, e2, e3]
      cases D.win (D.x o) <;> simp
    · intro b hb
      rw [capsupp _ b (by simpa using hb), zero_mul])
  linarith

lemma GG0 (j : J) (b : ℕ) (w : Bool) : GG (k0 j) w (b+2) = if w then 2 + 3 * ratio b else -1 := by
  unfold GG k0 ratio
  cases w <;> simp <;> field_simp <;> ring

/-- if the sum is large and termwise bounded, terms vanish -/
lemma tight (s : ℕ) (P : Policy (some s) I) (g : Ω → ℕ → ℝ) (v : Ω → ℝ)
    (h : ∑ o, D.mass o * v o ≤ ∑ o, D.mass o * ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * g o a)
    (hb : ∀ o, ∀ a ∈ Finset.range (s+3), (P (D.x o) []).p a * g o a ≤ (P (D.x o) []).p a * v o) :
    ∀ o, ∀ a ∈ Finset.range (s+3), (P (D.x o) []).p a * g o a = (P (D.x o) []).p a * v o := by
  have hv : ∀ o, v o = ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * v o := fun o => by
    rw [← Finset.sum_mul, supp _ _ (capsupp _), one_mul]
  have h1 : ∀ o ∈ Finset.univ, D.mass o * ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * g o a ≤ D.mass o * v o := by
    intro o _
    refine mul_le_mul_of_nonneg_left ?_ (D.pos o).le
    conv_rhs => rw [hv o]
    exact Finset.sum_le_sum (hb o)
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 (le_antisymm (Finset.sum_le_sum h1) h)
  intro o
  have h3 := mul_left_cancel₀ (D.pos o).ne' (h2 o (Finset.mem_univ o))
  rw [hv o] at h3
  exact (Finset.sum_eq_sum_iff_of_le (hb o)).1 h3

lemma part1 (s : ℕ) {A u} (P : Policy (some s) I) (Q : Policy (some s) J) (h : Nash D A 0 P Q u) :
    u = value D (ratio s) ∧
          (∀ o, D.win (D.x o) = true → (P (D.x o) []).p (s+2) = 1) ∧
          (∀ o a, 0 < (P (D.x o) []).p a → a = 0 ∨ a = s+2) ∧
          (∀ f : J → ℝ, raiseMass D P s f = (1 + ratio s) * winMass D f) := by
  have hu : u = value D (ratio s) := by
    have h1 := nashU D h s
    rw [LL_eq D P s (fun i a h => capsupp _ a h)] at h1
    have h2 := nashL D h s (legs s (Or.inr rfl))
    linarith
  have hr := ratio_bd s
  have T1 := tight D s P (fun o => GG (k0 (D.y o)) (D.win (D.x o))) (fun o => if D.win (D.x o) then 2 + 3 * ratio s else -1)
    (by have := capineq D h k0 hk0; rw [hu] at this; exact this)
    (fun o a ha => by
      refine mul_le_mul_of_nonneg_left ?_ ((P (D.x o) []).nn a)
      have ha := Finset.mem_range.1 ha
      rcases a with _ | _ | b
      · simp only [GG]; split_ifs <;> simp_all <;> linarith
      · simp only [GG]; split_ifs <;> simp_all
      · rw [GG0]
        have := ratio_mono (show b ≤ s by omega)
        split_ifs <;> linarith)
  have S1 : ∀ o, D.win (D.x o) = true → ∀ a, a ≠ s+2 → (P (D.x o) []).p a = 0 := by
    intro o ho a ha
    by_cases hh : s+3 ≤ a
    · exact capsupp _ a hh
    have := T1 o a (Finset.mem_range.2 (by omega))
    simp only [ho, if_true] at this
    by_contra hne
    have := mul_left_cancel₀ hne this
    rcases a with _ | _ | b
    · simp [GG] at this; linarith
    · simp [GG] at this
      have h9 : 0 < ratio s := by unfold ratio; positivity
      linarith
    · rw [GG0] at this
      have := ratio_lt (show b < s by omega)
      simp at *; linarith
  have S2 : ∀ o, D.win (D.x o) = true → (P (D.x o) []).p (s+2) = 1 := by
    intro o ho
    exact (hasSum_single (s+2) (fun a ha => S1 o ho a ha)).unique (P (D.x o) []).prob
  have hk1 : ∀ (j : J) n, 0 ≤ (if n < s then 1 else k0 j n) ∧ (if n < s then 1 else k0 j n) ≤ 1 := by
    intro j n; split_ifs
    · norm_num
    · exact hk0 j n
  have T2 := tight D s P (fun o => GG (fun n => if n < s then 1 else k0 (D.y o) n) (D.win (D.x o))) (fun o => if D.win (D.x o) then 2 + 3 * ratio s else -1)
    (by have := capineq D h _ hk1; rw [hu] at this; exact this)
    (fun o a ha => by
      have ha := Finset.mem_range.1 ha
      by_cases hs : a = s+2
      · subst hs
        have := GG0 (D.y o) s (D.win (D.x o))
        apply le_of_eq
        congr 1
        rw [← this]; simp [GG]
      by_cases hw : D.win (D.x o) = true
      · rw [S1 o hw a hs]; simp
      refine mul_le_mul_of_nonneg_left ?_ ((P (D.x o) []).nn a)
      simp only [Bool.not_eq_true] at hw
      rcases a with _ | _ | b
      · simp [GG, hw]
      · simp [GG, hw]
      · have hb : b < s := by omega
        simp [GG, hw, hb]
        have : (0:ℝ) ≤ b := Nat.cast_nonneg b
        linarith)
  have S3 : ∀ o a, a ≠ 0 → a ≠ s+2 → (P (D.x o) []).p a = 0 := by
    intro o a h0 ha
    by_cases hw : D.win (D.x o) = true
    · exact S1 o hw a ha
    by_cases hh : s+3 ≤ a
    · exact capsupp _ a hh
    have := T2 o a (Finset.mem_range.2 (by omega))
    simp only [Bool.not_eq_true] at hw
    by_contra hne
    have := mul_left_cancel₀ hne this
    rcases a with _ | _ | b
    · exact h0 rfl
    · simp [GG, hw] at this
    · have hb : b < s := by omega
      simp [GG, hw, hb] at this
      have : (0:ℝ) ≤ b := Nat.cast_nonneg b
      linarith
  refine ⟨hu, S2, ?_, ?_⟩
  · intro o a ha
    by_contra hcon
    push_neg at hcon
    rw [S3 o a hcon.1 hcon.2] at ha
    exact lt_irrefl _ ha
  -- perturbation
  have hsum : ∀ o (g : ℕ → ℝ), ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * g a =
      (P (D.x o) []).p 0 * g 0 + (P (D.x o) []).p (s+2) * g (s+2) := by
    intro o g
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · intro b hb hb0
      rw [S3 o b hb0 (by have := Finset.mem_range.1 hb; omega), zero_mul]
    · simp
  have hval : ∑ o, D.mass o * ∑ a ∈ Finset.range (s+3), (P (D.x o) []).p a * GG (k0 (D.y o)) (D.win (D.x o)) a = u := by
    rw [hu]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.sum_congr rfl (T1 o), ← Finset.sum_mul, supp _ _ (capsupp _), one_mul]
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have main : ∀ f : J → ℝ, 0 ≤ ∑ o, D.mass o * ((P (D.x o) []).p (s+2) * ((if D.win (D.x o) then (s:ℝ)+1 else -((s:ℝ)+5)) * f (D.y o))) := by
    intro f
    set B : ℝ := 1 + ∑ o, |f (D.y o)| with hB
    have hB0 : 0 ≤ ∑ o, |f (D.y o)| := Finset.sum_nonneg (fun o _ => abs_nonneg _)
    have hBp : 0 < B := by linarith
    have hfB : ∀ o, |f (D.y o)| ≤ B := fun o => by
      have := Finset.single_le_sum (f := fun o => |f (D.y o)|) (fun o _ => abs_nonneg _) (Finset.mem_univ o)
      linarith
    set δ : ℝ := 1/((s:ℝ)+5)/B with hδ
    have hδp : 0 < δ := by positivity
    have hin : ∀ o, max 0 (min 1 (k0 (D.y o) s + δ * f (D.y o))) = k0 (D.y o) s + δ * f (D.y o) := by
      intro o
      have h1 : |δ * f (D.y o)| ≤ 1/((s:ℝ)+5) := by
        rw [abs_mul, abs_of_pos hδp]
        calc δ * |f (D.y o)| ≤ δ * B := mul_le_mul_of_nonneg_left (hfB o) hδp.le
          _ = _ := by rw [hδ]; field_simp
      have h2 := abs_le.1 h1
      have h3 : k0 (D.y o) s = 3 * (1/((s:ℝ)+5)) := by unfold k0; ring
      have h4 : 1/((s:ℝ)+5) ≤ 1/5 := by gcongr; linarith
      have h5 : 0 < 1/((s:ℝ)+5) := by positivity
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have h1 := capineq D h (fun j _ => max 0 (min 1 (k0 j s + δ * f j)))
      (fun j n => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    rw [← hval, ← sub_nonneg, ← Finset.sum_sub_distrib] at h1
    have h2 : 0 ≤ δ * ∑ o, D.mass o * ((P (D.x o) []).p (s+2) * ((if D.win (D.x o) then (s:ℝ)+1 else -((s:ℝ)+5)) * f (D.y o))) := by
      refine h1.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [hsum, hsum]
      simp only [GG, hin]
      cases D.win (D.x o) <;> simp <;> ring
    exact nonneg_of_mul_nonneg_right h2 hδp
  intro f
  have m1 := main f
  have m2 := main (fun j => - f j)
  have m3 : ∑ o, D.mass o * ((P (D.x o) []).p (s+2) * ((if D.win (D.x o) then (s:ℝ)+1 else -((s:ℝ)+5)) * f (D.y o))) = 0 := by
    refine le_antisymm ?_ m1
    rw [← neg_nonneg, ← Finset.sum_neg_distrib]
    refine m2.trans (le_of_eq (Finset.sum_congr rfl (fun o _ => by ring)))
  have m4 : ((s:ℝ)+5) * (raiseMass D P s f - (1 + ratio s) * winMass D f) = 0 := by
    rw [← neg_eq_zero, ← m3, raiseMass, winMass, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    by_cases hw : D.win (D.x o) = true
    · rw [S2 o hw]; simp only [hw, if_true]; unfold ratio; field_simp; ring
    · simp [hw]; ring
  have := (mul_eq_zero.1 m4).resolve_left (by positivity)
  linarith

end
end OMA_H_O

open OMA_H_O OMA.S_mo_439216 in
theorem OMA.solution : type_of% @OMA.S_mo_439216.main := by
  intro Ω I J _ D A
  refine ⟨fun s => ⟨⟨_, _, mkNash D A 0 le_rfl s (legs s (Or.inr rfl)) (fun P => ⟨s, ?_⟩)⟩, fun P Q u h => part1 D s P Q h⟩,
    value_t D, ?_, ?_, fun P Q u ε h o ho n => part5 D P Q h o ho n⟩
  · rw [LL_eq D P s (fun i a h => capsupp _ a h)]; simp
  · intro P Q u h
    obtain ⟨o, ho⟩ := D.strong
    have hz : ∀ n, (P (D.x o) []).p n = 0 := by
      intro n
      have h1 := part5 D P Q h o ho n
      have h2 : 0 < 1 - ratio n := by
        rw [ratio_eq]
        have : (0:ℝ) < 4/((n:ℝ)+5) := by positivity
        linarith
      have h3 := D.pos o
      have h4 := Finset.single_le_sum (f := (P (D.x o) []).p) (fun b _ => (P (D.x o) []).nn b)
        (Finset.mem_range.2 (show n < n+3 by omega))
      have h5 := (P (D.x o) []).nn n
      by_contra hne
      have h6 : 0 < (P (D.x o) []).p n := lt_of_le_of_ne h5 (Ne.symm hne)
      have h7 : 0 < ∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b := by linarith
      have : 0 < D.mass o * ((∑ b ∈ Finset.range (n+3), (P (D.x o) []).p b) * (3 * (1 - ratio n))) := by positivity
      linarith
    have h1 := (P (D.x o) []).prob
    have h2 : (P (D.x o) []).p = fun _ => 0 := funext hz
    rw [h2] at h1
    exact zero_ne_one (hasSum_zero.unique h1)
  · intro ε hε
    obtain ⟨s, hs⟩ := ((value_t D).eventually (lt_mem_nhds (show value D 1 - ε < value D 1 by linarith))).exists
    exact ⟨_, _, _, mkNash D A ε hε.le s (legs s (Or.inl rfl)) (fun P => ⟨0, by linarith [LL_le D P 0]⟩)⟩
