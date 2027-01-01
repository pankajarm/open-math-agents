import OMAStatements.S_mo_110240_c2
import Mathlib

namespace W110240

open Set MeasureTheory Filter Topology
open OMA.S_mo_110240_c2

def pre (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, p k

theorem pre_succ (p : ℕ → ℝ) (n : ℕ) : pre p (n + 1) = pre p n + p n := by
  simp [pre, Finset.sum_range_succ]

theorem pre_mono {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) : Monotone (pre p) :=
  monotone_nat_of_le_succ fun n => by rw [pre_succ]; linarith [hp n]

theorem state_eq (F : ℝ → ℝ → ℝ) (a b u : ℝ) (m : ℕ) :
    state F a b u m = (u - pre (rec2 F a b) m, rec2 F a b m, rec2 F a b (m + 1)) := by
  induction m with
  | zero => simp [state, pre, rec2]
  | succ m ih =>
    have h : state F a b u (m + 1) = step F (state F a b u m) := by
      unfold state; rw [Function.iterate_succ_apply']
    rw [h, ih]
    simp only [step, pre_succ, rec2]
    refine Prod.ext ?_ rfl
    simp only; ring

theorem accepts_iff (F : ℝ → ℝ → ℝ) (a b u : ℝ) (m : ℕ) :
    Accepts (state F a b u m) ↔ u < pre (rec2 F a b) (m + 1) := by
  rw [state_eq, pre_succ]
  simp only [Accepts]
  constructor <;> intro h <;> linarith

theorem outputs_iff (F : ℝ → ℝ → ℝ) (a b u : ℝ) (hp : ∀ n, 0 ≤ rec2 F a b n) (hu : 0 ≤ u) (n : ℕ) :
    Outputs F a b u n ↔ u ∈ Ico (pre (rec2 F a b) n) (pre (rec2 F a b) (n + 1)) := by
  unfold Outputs
  simp only [accepts_iff, not_lt, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    cases n with
    | zero => simpa [pre] using hu
    | succ k => exact h2 k (Nat.lt_succ_self k)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun m hm => ?_⟩
    exact (pre_mono hp (Nat.succ_le_of_lt hm)).trans h1

theorem partA (F : ℝ → ℝ → ℝ) (a b : ℝ) (hp : ∀ n, 0 ≤ rec2 F a b n) (hs : HasSum (rec2 F a b) 1) :
    (∀ u ∈ Ico (0 : ℝ) 1, ∃! n, Outputs F a b u n) ∧
    (∀ n, volume {u ∈ Ico (0 : ℝ) 1 | Outputs F a b u n} = ENNReal.ofReal (rec2 F a b n)) := by
  have hle : ∀ n, pre (rec2 F a b) n ≤ 1 := fun n => sum_le_hasSum _ (fun i _ => hp i) hs
  constructor
  · rintro u ⟨hu0, hu1⟩
    have ht : Tendsto (pre (rec2 F a b)) atTop (𝓝 1) := hs.tendsto_sum_nat
    have hex : ∃ n, u < pre (rec2 F a b) (n + 1) := by
      obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hu1)).exists
      exact ⟨N, hN.trans_le (pre_mono hp (Nat.le_succ N))⟩
    classical
    refine ⟨Nat.find hex, ?_, ?_⟩
    · refine ⟨(accepts_iff _ _ _ _ _).mpr (Nat.find_spec hex), fun m hm => ?_⟩
      rw [accepts_iff]
      exact Nat.find_min hex hm
    · intro n hn
      have h1 : u < pre (rec2 F a b) (n + 1) := (accepts_iff _ _ _ _ _).mp hn.1
      refine le_antisymm ?_ (Nat.find_min' hex h1)
      by_contra hlt
      exact hn.2 _ (not_le.mp hlt) ((accepts_iff _ _ _ _ _).mpr (Nat.find_spec hex))
  · intro n
    have hset : {u ∈ Ico (0 : ℝ) 1 | Outputs F a b u n}
        = Ico (pre (rec2 F a b) n) (pre (rec2 F a b) (n + 1)) := by
      ext u
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu, ho⟩
        exact (outputs_iff F a b u hp hu.1 n).mp ho
      · intro hu
        have h0 : 0 ≤ u := le_trans (by
          have := pre_mono hp (Nat.zero_le n); simpa [pre] using this) hu.1
        exact ⟨⟨h0, hu.2.trans_le (hle _)⟩, (outputs_iff F a b u hp h0 n).mpr hu⟩
    rw [hset, Real.volume_Ico, pre_succ]
    congr 1; ring

/-- The recursion of the example. -/
def G : ℝ → ℝ → ℝ := fun y x => y ^ 2 + x ^ 3

theorem G_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) : 0 ≤ rec2 G a b t := by
  induction t using Nat.twoStepInduction with
  | zero => simpa [rec2] using ha
  | one => simpa [rec2] using hb
  | more t h1 h2 => simp only [rec2, G]; positivity

theorem G_mono (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haa : a ≤ a') (hbb : b ≤ b') (t : ℕ) :
    rec2 G a b t ≤ rec2 G a' b' t := by
  induction t using Nat.twoStepInduction with
  | zero => simpa [rec2] using haa
  | one => simpa [rec2] using hbb
  | more t h1 h2 =>
    simp only [rec2, G]
    have := G_nonneg a b ha hb t
    have := G_nonneg a b ha hb (t + 1)
    gcongr

theorem G_cont (t : ℕ) : Continuous (fun a : ℝ => rec2 G a 0 t) := by
  induction t using Nat.twoStepInduction with
  | zero => simp only [rec2]; fun_prop
  | one => simp only [rec2]; fun_prop
  | more t h1 h2 => simp only [rec2, G]; fun_prop

theorem G_zero (t : ℕ) : rec2 G 0 0 t = 0 := by
  induction t using Nat.twoStepInduction with
  | zero => simp [rec2]
  | one => simp [rec2]
  | more t h1 h2 => simp [rec2, G, h1, h2]

/-- The sequence of the example started at `(7/10, 0)`. -/
noncomputable def w (t : ℕ) : ℝ := rec2 G (7 / 10) 0 t

theorem w_nonneg (t : ℕ) : 0 ≤ w t := G_nonneg _ _ (by norm_num) le_rfl t

theorem w_succ (t : ℕ) : w (t + 2) = w (t + 1) ^ 2 + w t ^ 3 := rfl

theorem w_tail (s : ℕ) : w (s + 4) ≤ (1 / 2) ^ (s + 2) ∧ w (s + 5) ≤ (1 / 2) ^ (s + 3) := by
  have e0 : w 0 = 7 / 10 := rfl
  have e1 : w 1 = 0 := rfl
  have e2 : w 2 = 343 / 1000 := by rw [w_succ, e0, e1]; norm_num
  have e3 : w 3 = (343 / 1000) ^ 2 := by rw [w_succ, e2, e1]; norm_num
  have e4 : w 4 ≤ 1 / 4 := by rw [w_succ, e3, e2]; norm_num
  have e5 : w 5 ≤ 1 / 8 := by
    rw [w_succ, e3]
    have := w_nonneg 4
    nlinarith
  induction s with
  | zero => exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  | succ s ih =>
    refine ⟨ih.2, ?_⟩
    have hx0 : (0 : ℝ) < (1 / 2) ^ s := by positivity
    have hx1 : ((1 : ℝ) / 2) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : w (s + 4) ≤ (1 / 2) ^ s / 4 := by
      have := ih.1; rw [pow_add] at this; linarith
    have h5 : w (s + 5) ≤ (1 / 2) ^ s / 8 := by
      have := ih.2; rw [pow_add] at this; linarith
    have n4 := w_nonneg (s + 4)
    have n5 := w_nonneg (s + 5)
    have e : w (s + 1 + 5) = w (s + 5) ^ 2 + w (s + 4) ^ 3 := w_succ (s + 4)
    have g : ((1 : ℝ) / 2) ^ (s + 1 + 3) = (1 / 2) ^ s / 16 := by ring
    rw [e, g]
    set x : ℝ := (1 / 2) ^ s
    have a1 : w (s + 5) ^ 2 ≤ (x / 8) ^ 2 := by gcongr
    have a2 : w (s + 4) ^ 3 ≤ (x / 4) ^ 3 := by gcongr
    have b2 : x ^ 2 ≤ x := by nlinarith
    have b3 : x ^ 3 ≤ x := by nlinarith [mul_nonneg hx0.le hx0.le]
    nlinarith

theorem w_summable : Summable w := by
  rw [← summable_nat_add_iff 4]
  refine Summable.of_nonneg_of_le (fun s => w_nonneg _) (fun s => (w_tail s).1) ?_
  have : Summable (fun s : ℕ => ((1 : ℝ) / 2) ^ s * (1 / 2) ^ 2) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  simpa [pow_add] using this

theorem partB : ∃ a b : ℝ, (∀ n, 0 ≤ rec2 (fun y x => y ^ 2 + x ^ 3) a b n) ∧
    HasSum (rec2 (fun y x => y ^ 2 + x ^ 3) a b) 1 := by
  change ∃ a b : ℝ, (∀ n, 0 ≤ rec2 G a b n) ∧ HasSum (rec2 G a b) 1
  have hbound : ∀ (n : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) (7 / 10) → ‖rec2 G x 0 n‖ ≤ w n := by
    intro n x hx
    rw [Real.norm_of_nonneg (G_nonneg _ _ hx.1 le_rfl n)]
    exact G_mono _ _ _ _ hx.1 le_rfl hx.2 le_rfl n
  have hc : ContinuousOn (fun x : ℝ => ∑' n, rec2 G x 0 n) (Icc 0 (7 / 10)) :=
    continuousOn_tsum (fun n => (G_cont n).continuousOn) w_summable hbound
  have h0 : (∑' n, rec2 G 0 0 n) = 0 := by simp [G_zero]
  have h1 : (1 : ℝ) ≤ ∑' n, rec2 G (7 / 10) 0 n := by
    have h := w_summable.sum_le_tsum (Finset.range 3) (fun i _ => w_nonneg i)
    have e : ∑ i ∈ Finset.range 3, w i = w 0 + w 1 + w 2 := by
      simp [Finset.sum_range_succ]
    have e0 : w 0 = 7 / 10 := rfl
    have e1 : w 1 = 0 := rfl
    have e2 : w 2 = w 1 ^ 2 + w 0 ^ 3 := rfl
    rw [e, e2, e0, e1] at h
    have : (1 : ℝ) ≤ 7 / 10 + 0 + (0 ^ 2 + (7 / 10) ^ 3) := by norm_num
    exact this.trans h
  obtain ⟨a, ha, hsum⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 7 / 10) hc
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by rw [h0]; norm_num, h1⟩)
  refine ⟨a, 0, G_nonneg _ _ ha.1 le_rfl, ?_⟩
  have hsm : Summable (rec2 G a 0) :=
    Summable.of_norm_bounded w_summable (fun n => hbound n a ha)
  simp only at hsum
  rw [← hsum]
  exact hsm.hasSum

end W110240

theorem OMA.solution : type_of% @OMA.S_mo_110240_c2.main :=
  ⟨W110240.partA, W110240.partB⟩
