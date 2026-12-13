import OMAStatements.S_mo_480752
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_480752

namespace OMA.X224w6D

theorem finSumAux_eq {r : ℕ} (f : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r), finSumAux f k hk = ∑ i : Fin k, f (Fin.castLE hk i) := by
  intro k
  induction k with
  | zero => intro hk; simp [finSumAux]
  | succ k ih =>
    intro hk
    rw [finSumAux, ih, Fin.sum_univ_castSucc]
    rfl

theorem finSum_eq {r : ℕ} (f : Fin r → ℕ) : finSum f = ∑ i : Fin r, f i := by
  unfold finSum
  rw [finSumAux_eq]
  rfl

theorem adj_not_inv (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    ¬ Invertible F A := by
  intro hi
  obtain ⟨h1, h2, h3⟩ := h
  have := hi A
  rw [h2, if_neg h1] at this
  omega

theorem adj_unit (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    F.N A A F.unit = 1 := by
  obtain ⟨_, h2, _⟩ := h
  rw [F.frobenius_left, h2, F.unit_mul_right]
  simp

theorem adj_sum (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    finSum (fun k => F.N A A k) ≥ 2 := by
  rw [finSum_eq]
  have hu := adj_unit F A h
  obtain ⟨h1, _, h3⟩ := h
  have hsub : ({F.unit, A} : Finset (Fin F.rank)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset (f := fun k => F.N A A k) hsub
  rw [Finset.sum_pair (Ne.symm h1)] at this
  omega

theorem adj_grading (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A)
    (G : GradingGroup) (g : FusionGrading F G) : g.deg A = G.one := by
  have hu := adj_unit F A h
  obtain ⟨_, _, h3⟩ := h
  have e1 := g.deg_mul A A F.unit (by omega)
  have e2 := g.deg_mul A A A (by omega)
  have e3 := g.deg_mul F.unit F.unit F.unit (by rw [F.unit_mul_left]; simp)
  have hu1 : g.deg F.unit = G.one := by
    have := congrArg (G.mul (G.inv (g.deg F.unit))) e3
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at this
    exact this
  rw [← e2, e1, hu1]

theorem part1a :
    ∀ (F : FusionRing) (A : Fin F.rank),
      AdjointProp F A →
        ¬ Invertible F A ∧
        finSum (fun k => F.N A A k) ≥ 2 ∧
        ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one :=
  fun F A h => ⟨adj_not_inv F A h, adj_sum F A h, fun G g => adj_grading F A h G g⟩

theorem part1b : ∀ (F : FusionRing), Pointed F → ∀ A, ¬ AdjointProp F A :=
  fun F hp A h => adj_not_inv F A h (hp A)

/-! cyclic -/

section Cyc

variable (n : ℕ)

theorem cycN_eq (i j k : Fin (n + 1)) : cyclicN (n + 1) i j k = if i + j = k then 1 else 0 := by
  unfold cyclicN
  simp only [Fin.ext_iff, Fin.val_add]

theorem cycD_eq (i : Fin (n + 1)) : cyclicDual (n + 1) i = -i := rfl

def cycF : FusionRing where
  rank := n + 1
  unit := ⟨0, by omega⟩
  dual := cyclicDual (n + 1)
  N := cyclicN (n + 1)
  dual_dual := by intro i; simp [cycD_eq]
  dual_unit := by rw [cycD_eq]; exact neg_zero
  unit_mul_left := by
    intro j k; rw [cycN_eq]; exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  unit_mul_right := by
    intro i k; rw [cycN_eq]; exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  assoc := by
    intro i j k l
    rw [finSum_eq, finSum_eq]
    simp only [cycN_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single (i + j) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [add_assoc]
  frobenius_left := by
    intro i j k
    rw [cycN_eq, cycN_eq, cycD_eq]
    refine if_congr ⟨fun h => by rw [← h]; abel, fun h => by rw [← h]; abel⟩ rfl rfl
  frobenius_right := by
    intro i j k
    rw [cycN_eq, cycN_eq, cycD_eq]
    refine if_congr ⟨fun h => by rw [← h]; abel, fun h => by rw [← h]; abel⟩ rfl rfl

theorem cycF_pointed : Pointed (cycF n) := by
  intro (i : Fin (n + 1)) (k : Fin (n + 1))
  show cyclicN (n + 1) i (cyclicDual (n + 1) i) k = if k = ⟨0, _⟩ then 1 else 0
  rw [cycN_eq, cycD_eq, add_neg_cancel]
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

end Cyc

theorem part1c : ∀ (n : Nat) (hn : n ≥ 1),
    ∃ F : FusionRing, IsCyclicRing n hn F ∧ Pointed F ∧ ∀ A, ¬ AdjointProp F A := by
  intro n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨cycF n', ⟨rfl, rfl, fun i => rfl, fun i j k => rfl⟩, cycF_pointed n', ?_⟩
  exact part1b _ (cycF_pointed n')

end OMA.X224w6D

namespace OMA.X224w6D

section TY

variable (n : ℕ) [NeZero n]

theorem tN_gg_g (a b c : Fin n) :
    tyN n a.castSucc b.castSucc c.castSucc = if a + b = c then 1 else 0 := by
  unfold tyN
  simp only [Fin.coe_castSucc, a.isLt, b.isLt, c.isLt, if_true, true_and]
  exact if_congr (by simp [Fin.ext_iff, Fin.val_add]) rfl rfl

theorem tN_gg_s (a b : Fin n) : tyN n a.castSucc b.castSucc (Fin.last n) = 0 := by
  unfold tyN; simp

theorem tN_gs_g (a c : Fin n) : tyN n a.castSucc (Fin.last n) c.castSucc = 0 := by
  unfold tyN; simp [Fin.ext_iff]; omega

theorem tN_gs_s (a : Fin n) : tyN n a.castSucc (Fin.last n) (Fin.last n) = 1 := by
  unfold tyN; simp

theorem tN_sg_g (b c : Fin n) : tyN n (Fin.last n) b.castSucc c.castSucc = 0 := by
  unfold tyN; simp; omega

theorem tN_sg_s (b : Fin n) : tyN n (Fin.last n) b.castSucc (Fin.last n) = 1 := by
  unfold tyN; simp

theorem tN_ss_g (c : Fin n) : tyN n (Fin.last n) (Fin.last n) c.castSucc = 1 := by
  unfold tyN; simp

theorem tN_ss_s : tyN n (Fin.last n) (Fin.last n) (Fin.last n) = 0 := by
  unfold tyN; simp

theorem tD_g (a : Fin n) : tyDual n a.castSucc = (-a).castSucc := by
  unfold tyDual
  rw [dif_pos (by simp)]
  ext; simp [Fin.coe_neg]

theorem tD_s : tyDual n (Fin.last n) = Fin.last n := by
  unfold tyDual
  rw [dif_neg (by simp)]
  rfl

theorem cnt_l (a l : Fin n) : (∑ m : Fin n, if a + m = l then 1 else 0 : ℕ) = 1 := by
  rw [Finset.sum_eq_single (l - a)]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [← h]; abel
  · simp

theorem cnt_r (c l : Fin n) : (∑ m : Fin n, if m + c = l then 1 else 0 : ℕ) = 1 := by
  rw [Finset.sum_eq_single (l - c)]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [← h]; abel
  · simp

theorem pick (a b c l : Fin n) :
    (∑ x : Fin n, if x + c = l then (if a + b = x then 1 else 0) else 0 : ℕ) =
      if a + b + c = l then 1 else 0 := by
  rw [Finset.sum_eq_single (a + b) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

theorem frobG (a b c : Fin n) :
    (if a + b = c then 1 else 0 : ℕ) = if -a + c = b then 1 else 0 :=
  if_congr ⟨fun h => by rw [← h]; abel, fun h => by rw [← h]; abel⟩ rfl rfl

theorem frobG' (a b c : Fin n) :
    (if a + b = c then 1 else 0 : ℕ) = if c + -b = a then 1 else 0 :=
  if_congr ⟨fun h => by rw [← h]; abel, fun h => by rw [← h]; abel⟩ rfl rfl

theorem unit_eq : (⟨0, by omega⟩ : Fin (n + 1)) = (0 : Fin n).castSucc := by
  ext; simp

def tyF : FusionRing where
  rank := n + 1
  unit := ⟨0, by omega⟩
  dual := tyDual n
  N := tyN n
  dual_dual := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [tD_s, tD_s]
    | cast a => rw [tD_g, tD_g, neg_neg]
  dual_unit := by rw [unit_eq, tD_g, neg_zero]
  unit_mul_left := by
    intro j k
    rw [unit_eq]
    induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
      simp only [tN_gg_g, tN_gg_s, tN_gs_g, tN_gs_s, tN_sg_g, tN_sg_s, tN_ss_g, tN_ss_s] <;>
      simp [Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  unit_mul_right := by
    intro i k
    rw [unit_eq]
    induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
      simp only [tN_gg_g, tN_gg_s, tN_gs_g, tN_gs_s, tN_sg_g, tN_sg_s, tN_ss_g, tN_ss_s] <;>
      simp [Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  assoc := by
    intro i j k l
    rw [finSum_eq, finSum_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      induction k using Fin.lastCases <;> induction l using Fin.lastCases <;>
      simp only [tN_gg_g, tN_gg_s, tN_gs_g, tN_gs_s, tN_sg_g, tN_sg_s, tN_ss_g, tN_ss_s, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        ite_mul, mul_ite, cnt_l, cnt_r, Finset.sum_const_zero] <;>
      simp [ite_self, Finset.sum_ite_eq, pick, add_assoc]
  frobenius_left := by
    intro i j k
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      induction k using Fin.lastCases <;>
      simp [tN_gg_g, tN_gg_s, tN_gs_g, tN_gs_s, tN_sg_g, tN_sg_s, tN_ss_g, tN_ss_s, tD_g, tD_s] <;>
      exact frobG n _ _ _
  frobenius_right := by
    intro i j k
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      induction k using Fin.lastCases <;>
      simp [tN_gg_g, tN_gg_s, tN_gs_g, tN_gs_s, tN_sg_g, tN_sg_s, tN_ss_g, tN_ss_s, tD_g, tD_s] <;>
      exact frobG' n _ _ _

theorem tyF_noadj (A : Fin (tyF n).rank) : ¬ AdjointProp (tyF n) A := by
  rintro ⟨h1, h2, h3⟩
  change Fin (n + 1) at A
  change A ≠ ⟨0, _⟩ at h1
  change tyN n A A A ≥ 1 at h3
  rw [unit_eq] at h1
  induction A using Fin.lastCases with
  | last => rw [tN_ss_s] at h3; omega
  | cast a =>
    rw [tN_gg_g] at h3
    split_ifs at h3 with h
    · apply h1; congr 1; simpa using h
    · omega

end TY

theorem part1d : ∀ (n : Nat), n ≥ 1 →
    ∃ F : FusionRing, IsTYRing n F ∧ ∀ A, ¬ AdjointProp F A := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  exact ⟨tyF n, ⟨rfl, rfl, fun i => rfl, fun i j k => rfl⟩, tyF_noadj n⟩

end OMA.X224w6D

namespace OMA.X224w6D

theorem cntR (lo hi q : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, P m ↔ (lo ≤ m ∧ m ≤ hi ∧ (m + q) % 2 = 0)) (hq : (lo + q) % 2 = 0) :
    ∀ t, (∑ m ∈ Finset.range t, if P m then 1 else 0) =
      if lo + 1 ≤ t ∧ lo ≤ hi then (min (t - 1) hi - lo) / 2 + 1 else 0 := by
  have step : ∀ t, (if lo + 1 ≤ t + 1 ∧ lo ≤ hi then (min (t + 1 - 1) hi - lo) / 2 + 1 else 0) =
      (if lo + 1 ≤ t ∧ lo ≤ hi then (min (t - 1) hi - lo) / 2 + 1 else 0) +
      (if lo ≤ t ∧ t ≤ hi ∧ (t + q) % 2 = 0 then 1 else 0) := by
    intro t; split_ifs <;> omega
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, step t]
    congr 1
    exact if_congr (hP t) rfl rfl

theorem mul_ind (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then 1 else 0 : ℕ) * (if B then 1 else 0)) = if A ∧ B then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]

theorem key_ineq (I J C L K H1 L1 H2 L2 : ℤ)
    (a1 : H1 ≤ I + J) (a2 : H1 ≤ 2 * K - (I + J)) (a3 : H1 ≤ C + L) (a4 : H1 ≤ 2 * K - (C + L))
    (b1 : I - J ≤ L1) (b2 : J - I ≤ L1) (b3 : C - L ≤ L1) (b4 : L - C ≤ L1)
    (m1 : H2 = I + L ∨ H2 = 2 * K - (I + L) ∨ H2 = J + C ∨ H2 = 2 * K - (J + C))
    (m2 : L2 = I - L ∨ L2 = L - I ∨ L2 = J - C ∨ L2 = C - J) :
    H1 - L1 ≤ H2 - L2 := by
  omega

theorem key_ineq' (I J C L K H1 L1 H2 L2 : ℤ)
    (a1 : H1 ≤ I + L) (a2 : H1 ≤ 2 * K - (I + L)) (a3 : H1 ≤ J + C) (a4 : H1 ≤ 2 * K - (J + C))
    (b1 : I - L ≤ L1) (b2 : L - I ≤ L1) (b3 : J - C ≤ L1) (b4 : C - J ≤ L1)
    (m1 : H2 = I + J ∨ H2 = 2 * K - (I + J) ∨ H2 = C + L ∨ H2 = 2 * K - (C + L))
    (m2 : L2 = I - J ∨ L2 = J - I ∨ L2 = C - L ∨ L2 = L - C) :
    H1 - L1 ≤ H2 - L2 := by
  omega

theorem hfacts (k a b c d H : ℕ) (hH : H = min (min (a + b) (2 * k - (a + b))) (min (c + d) (2 * k - (c + d))))
    (hab : a + b ≤ 2 * k) (hcd : c + d ≤ 2 * k) :
    (H : ℤ) ≤ a + b ∧ (H : ℤ) ≤ 2 * k - (a + b) ∧ (H : ℤ) ≤ c + d ∧ (H : ℤ) ≤ 2 * k - (c + d) ∧
      ((H : ℤ) = a + b ∨ (H : ℤ) = 2 * k - (a + b) ∨ (H : ℤ) = c + d ∨ (H : ℤ) = 2 * k - (c + d)) := by
  omega

theorem lfacts (a b c d L : ℕ) (hL : L = max (max (a - b) (b - a)) (max (c - d) (d - c))) :
    (a : ℤ) - b ≤ L ∧ (b : ℤ) - a ≤ L ∧ (c : ℤ) - d ≤ L ∧ (d : ℤ) - c ≤ L ∧
      ((L : ℤ) = a - b ∨ (L : ℤ) = b - a ∨ (L : ℤ) = c - d ∨ (L : ℤ) = d - c) := by
  omega

theorem su2_count (k I J C L : ℕ) (hi : I < k + 1) (hj : J < k + 1) (hc : C < k + 1)
    (hl : L < k + 1) :
    (∑ m ∈ Finset.range (k + 1), if (I + J ≥ m ∧ J + m ≥ I ∧ m + I ≥ J ∧ I + J + m ≤ 2 * k ∧ (I + J + m) % 2 = 0) ∧ (m + C ≥ L ∧ C + L ≥ m ∧ L + m ≥ C ∧ m + C + L ≤ 2 * k ∧ (m + C + L) % 2 = 0) then 1 else 0) =
      (∑ m ∈ Finset.range (k + 1), if (I + m ≥ L ∧ m + L ≥ I ∧ L + I ≥ m ∧ I + m + L ≤ 2 * k ∧ (I + m + L) % 2 = 0) ∧ (J + C ≥ m ∧ C + m ≥ J ∧ m + J ≥ C ∧ J + C + m ≤ 2 * k ∧ (J + C + m) % 2 = 0) then 1 else 0) := by
  by_cases hpar : (I + J + C + L) % 2 = 0
  · have s1 : I + J ≤ 2 * k := by omega
    have s2 : C + L ≤ 2 * k := by omega
    have s3 : I + L ≤ 2 * k := by omega
    have s4 : J + C ≤ 2 * k := by omega
    obtain ⟨H1, hH1⟩ : ∃ H1, H1 = min (min (I + J) (2 * k - (I + J))) (min (C + L) (2 * k - (C + L))) :=
      ⟨_, rfl⟩
    obtain ⟨a1, a2, a3, a4, am⟩ := hfacts k I J C L H1 hH1 s1 s2
    clear hH1
    obtain ⟨H2, hH2⟩ : ∃ H2, H2 = min (min (I + L) (2 * k - (I + L))) (min (J + C) (2 * k - (J + C))) :=
      ⟨_, rfl⟩
    obtain ⟨c1, c2, c3, c4, cm⟩ := hfacts k I L J C H2 hH2 s3 s4
    clear hH2
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = max (max (I - J) (J - I)) (max (C - L) (L - C)) := ⟨_, rfl⟩
    obtain ⟨b1, b2, b3, b4, bm⟩ := lfacts I J C L L1 hL1
    clear hL1
    obtain ⟨L2, hL2⟩ : ∃ L2, L2 = max (max (I - L) (L - I)) (max (J - C) (C - J)) := ⟨_, rfl⟩
    obtain ⟨d1, d2, d3, d4, dm⟩ := lfacts I L J C L2 hL2
    clear hL2
    have hP1 : ∀ m, ((I + J ≥ m ∧ J + m ≥ I ∧ m + I ≥ J ∧ I + J + m ≤ 2 * k ∧ (I + J + m) % 2 = 0) ∧ (m + C ≥ L ∧ C + L ≥ m ∧ L + m ≥ C ∧ m + C + L ≤ 2 * k ∧ (m + C + L) % 2 = 0)) ↔ (L1 ≤ m ∧ m ≤ H1 ∧ (m + (I + J)) % 2 = 0) := by
      intro m; constructor
      · intro h; clear c1 c2 c3 c4 cm d1 d2 d3 d4 dm; omega
      · intro h; clear c1 c2 c3 c4 cm d1 d2 d3 d4 dm; clear am bm; omega
    have hP2 : ∀ m, ((I + m ≥ L ∧ m + L ≥ I ∧ L + I ≥ m ∧ I + m + L ≤ 2 * k ∧ (I + m + L) % 2 = 0) ∧ (J + C ≥ m ∧ C + m ≥ J ∧ m + J ≥ C ∧ J + C + m ≤ 2 * k ∧ (J + C + m) % 2 = 0)) ↔ (L2 ≤ m ∧ m ≤ H2 ∧ (m + (I + L)) % 2 = 0) := by
      intro m; constructor
      · intro h; clear a1 a2 a3 a4 am b1 b2 b3 b4 bm; omega
      · intro h; clear a1 a2 a3 a4 am b1 b2 b3 b4 bm; clear cm dm; omega
    rw [cntR _ _ (I + J) _ hP1 (by clear hP1 hP2; clear c1 c2 c3 c4 cm d1 d2 d3 d4 dm; omega), cntR _ _ (I + L) _ hP2 (by clear hP1 hP2; clear a1 a2 a3 a4 am b1 b2 b3 b4 bm; omega)]
    have D1 := key_ineq I J C L k H1 L1 H2 L2 a1 a2 a3 a4 b1 b2 b3 b4 cm dm
    have D2 := key_ineq' I J C L k H2 L2 H1 L1 c1 c2 c3 c4 d1 d2 d3 d4 am bm
    have f1 : H1 ≤ k := by clear hP1 hP2 D1 D2 am bm cm dm; omega
    have f2 : H2 ≤ k := by clear hP1 hP2 D1 D2 am bm cm dm; omega
    have f3 : L1 ≤ k := by clear hP1 hP2 D1 D2 am cm dm; omega
    have f4 : L2 ≤ k := by clear hP1 hP2 D1 D2 am bm cm; omega
    clear a1 a2 a3 a4 am c1 c2 c3 c4 cm b1 b2 b3 b4 bm d1 d2 d3 d4 dm hP1 hP2
    split_ifs <;> omega
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro m _; rw [if_neg]; omega
    · intro m _; rw [if_neg]; omega

theorem su2_assoc (k : ℕ) (i j c l : Fin (k + 1)) :
    finSum (fun m => su2N k i j m * su2N k m c l) = finSum (fun m => su2N k i m l * su2N k j c m) := by
  rw [finSum_eq, finSum_eq]
  have e1 : ∀ m : Fin (k + 1), su2N k i j m * su2N k m c l =
      (fun m : ℕ => if (i.val + j.val ≥ m ∧ j.val + m ≥ i.val ∧ m + i.val ≥ j.val ∧
        i.val + j.val + m ≤ 2 * k ∧ (i.val + j.val + m) % 2 = 0) ∧ (m + c.val ≥ l.val ∧
        c.val + l.val ≥ m ∧ l.val + m ≥ c.val ∧ m + c.val + l.val ≤ 2 * k ∧
        (m + c.val + l.val) % 2 = 0) then 1 else 0) m.val := by
    intro m; unfold su2N; rw [mul_ind]
  have e2 : ∀ m : Fin (k + 1), su2N k i m l * su2N k j c m =
      (fun m : ℕ => if (i.val + m ≥ l.val ∧ m + l.val ≥ i.val ∧ l.val + i.val ≥ m ∧
        i.val + m + l.val ≤ 2 * k ∧ (i.val + m + l.val) % 2 = 0) ∧ (j.val + c.val ≥ m ∧
        c.val + m ≥ j.val ∧ m + j.val ≥ c.val ∧ j.val + c.val + m ≤ 2 * k ∧
        (j.val + c.val + m) % 2 = 0) then 1 else 0) m.val := by
    intro m; unfold su2N; rw [mul_ind]
  rw [Finset.sum_congr rfl (fun m _ => e1 m), Finset.sum_congr rfl (fun m _ => e2 m)]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => if (i.val + j.val ≥ m ∧ j.val + m ≥ i.val ∧
        m + i.val ≥ j.val ∧ i.val + j.val + m ≤ 2 * k ∧ (i.val + j.val + m) % 2 = 0) ∧
        (m + c.val ≥ l.val ∧ c.val + l.val ≥ m ∧ l.val + m ≥ c.val ∧ m + c.val + l.val ≤ 2 * k ∧
        (m + c.val + l.val) % 2 = 0) then 1 else 0) (k + 1)]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => if (i.val + m ≥ l.val ∧ m + l.val ≥ i.val ∧
        l.val + i.val ≥ m ∧ i.val + m + l.val ≤ 2 * k ∧ (i.val + m + l.val) % 2 = 0) ∧
        (j.val + c.val ≥ m ∧ c.val + m ≥ j.val ∧ m + j.val ≥ c.val ∧ j.val + c.val + m ≤ 2 * k ∧
        (j.val + c.val + m) % 2 = 0) then 1 else 0) (k + 1)]
  exact su2_count k i.val j.val c.val l.val i.isLt j.isLt c.isLt l.isLt

end OMA.X224w6D

namespace OMA.X224w6D

def su2F (k : ℕ) : FusionRing where
  rank := k + 1
  unit := ⟨0, by omega⟩
  dual := id
  N := su2N k
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by
    intro j m
    have := j.isLt
    unfold su2N
    exact if_congr (by rw [Fin.ext_iff]; simp only; constructor <;> intro h <;> omega) rfl rfl
  unit_mul_right := by
    intro i m
    have := i.isLt
    unfold su2N
    exact if_congr (by rw [Fin.ext_iff]; simp only; constructor <;> intro h <;> omega) rfl rfl
  assoc := su2_assoc k
  frobenius_left := by
    intro i j m
    unfold su2N
    exact if_congr (by simp only [id]; constructor <;> intro h <;> omega) rfl rfl
  frobenius_right := by
    intro i j m
    unfold su2N
    exact if_congr (by simp only [id]; constructor <;> intro h <;> omega) rfl rfl

theorem su2_adj (k : ℕ) (j : Fin (k + 1)) :
    AdjointProp (su2F k) j ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k := by
  unfold AdjointProp
  change j ≠ ⟨0, _⟩ ∧ j = j ∧ su2N k j j j ≥ 1 ↔ _
  have hj := j.isLt
  unfold su2N
  rw [Fin.ne_iff_vne]
  simp only [Fin.val_mk, true_and]
  split_ifs with h <;> constructor <;> intro h' <;> omega

theorem su2_inv0 (k : ℕ) (X : Fin (k + 1)) (hX : X.val = 0 ∨ X.val = k) :
    Invertible (su2F k) X := by
  intro m
  change su2N k X X m = if m = ⟨0, _⟩ then 1 else 0
  have := m.isLt
  unfold su2N
  exact if_congr (by rw [Fin.ext_iff]; simp only; constructor <;> intro h <;> omega) rfl rfl

theorem su2_ninv (k : ℕ) (X : Fin (k + 1)) (h1 : 1 ≤ X.val) (h2 : X.val + 1 ≤ k) :
    ¬ Invertible (su2F k) X := by
  intro h
  have := h ⟨2, by show 2 < k + 1; omega⟩
  change su2N k X X ⟨2, _⟩ = if (⟨2, _⟩ : Fin (k + 1)) = ⟨0, _⟩ then 1 else 0 at this
  have hX := X.isLt
  unfold su2N at this
  simp only [Fin.mk.injEq, Fin.val_mk] at this
  split_ifs at this with h' <;> first | omega | (exfalso; apply h'; omega) | simp_all [Fin.ext_iff]

theorem su2_strong2 (k : ℕ) (hk : k ≥ 3) :
    StrongAdjointProp (su2F k) (⟨2, by omega⟩ : Fin (k + 1)) := by
  refine ⟨(su2_adj k _).mpr (by simp; omega), ?_⟩
  intro X hX
  change su2N k ⟨2, _⟩ X X ≥ 1
  have : X.val < k + 1 := X.isLt
  have hX' : ¬ (X.val = 0 ∨ X.val = k) := fun h => hX (su2_inv0 k X h)
  unfold su2N
  rw [if_pos (by simp only [Fin.val_mk]; omega)]

theorem su2_unique (k : ℕ) (hk : k ≥ 3) (A : Fin (k + 1)) (hA : StrongAdjointProp (su2F k) A) :
    A = ⟨2, by omega⟩ := by
  obtain ⟨h1, h2⟩ := hA
  have e1 := (su2_adj k A).mp h1
  have e2 := h2 ⟨1, by show 1 < k + 1; omega⟩ (su2_ninv k _ (by simp) (by simp; omega))
  change su2N k A ⟨1, _⟩ ⟨1, _⟩ ≥ 1 at e2
  unfold su2N at e2
  have hA := A.isLt
  simp only [Fin.val_mk] at e2
  split_ifs at e2 with h
  · ext; simp only [Fin.val_mk]; omega
  · omega

theorem part2 : ∀ (k : Nat), k ≥ 1 →
      ∃ F : FusionRing,
        IsSU2Verlinde k F ∧
        (∀ (h : F.rank = k + 1) (j : Fin (k + 1)),
          AdjointProp F (h ▸ j) ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k) ∧
        (k ≤ 2 → ∀ A, ¬ AdjointProp F A) ∧
        (∀ (hk3 : k ≥ 3) (h : F.rank = k + 1),
          StrongAdjointProp F (h ▸ ⟨2, by omega⟩) ∧
          ∀ A, StrongAdjointProp F A → A = h ▸ ⟨2, by omega⟩) := by
  intro k hk
  refine ⟨su2F k, ⟨rfl, rfl, fun i => rfl, fun i j m => rfl⟩, ?_, ?_, ?_⟩
  · intro h j
    exact su2_adj k j
  · intro hk2 A hA
    have := (su2_adj k A).mp hA
    have hA : A.val < k + 1 := A.isLt
    omega
  · intro hk3 h
    exact ⟨su2_strong2 k hk3, fun A hA => su2_unique k hk3 A hA⟩

theorem part3a : ∀ (k : Nat) (hk6 : k ≥ 6),
      ∃ (F : FusionRing) (h : F.rank = k + 1),
        IsSU2Verlinde k F ∧
        AdjointProp F (h ▸ ⟨2, by omega⟩) ∧
        AdjointProp F (h ▸ ⟨4, by omega⟩) ∧
        (h ▸ (⟨4, by omega⟩ : Fin (k + 1))) ≠ (h ▸ (⟨2, by omega⟩ : Fin (k + 1))) := by
  intro k hk6
  refine ⟨su2F k, rfl, ⟨rfl, rfl, fun i => rfl, fun i j m => rfl⟩, ?_, ?_, ?_⟩
  · exact (su2_adj k _).mpr (by simp; omega)
  · exact (su2_adj k _).mpr (by simp; omega)
  · intro h
    have := congrArg Fin.val h
    simp at this

end OMA.X224w6D

namespace OMA.X224w6D

def s3F : FusionRing where
  rank := 3
  unit := ⟨0, by omega⟩
  dual := id
  N := repS3N
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by decide
  unit_mul_right := by decide
  assoc := by decide
  frobenius_left := by decide
  frobenius_right := by decide

theorem s3_strong : StrongAdjointProp s3F ⟨2, by decide⟩ := by
  unfold StrongAdjointProp AdjointProp OMA.S_mo_480752.Invertible
  decide

def r2F (m : ℕ) : FusionRing where
  rank := 2
  unit := ⟨0, by omega⟩
  dual := id
  N := rank2N m
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by
    intro j k; fin_cases j <;> fin_cases k <;> simp [rank2N]
  unit_mul_right := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [rank2N]
  assoc := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [finSum, finSumAux, rank2N] <;> ring
  frobenius_left := by
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rank2N]
  frobenius_right := by
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rank2N]

theorem r2_strong (m : ℕ) (hm : m ≥ 1) : StrongAdjointProp (r2F m) ⟨1, by show 1 < 2; omega⟩ := by
  refine ⟨⟨fun h => absurd (congrArg Fin.val h) (by show (1:ℕ) ≠ 0; omega), rfl, ?_⟩, ?_⟩
  · show rank2N m 1 1 1 ≥ 1
    simp [rank2N]; omega
  · intro X hX
    change Fin 2 at X
    fin_cases X
    · exfalso; apply hX
      intro k
      change rank2N m 0 0 k = if k = ⟨0, _⟩ then 1 else 0
      fin_cases k <;> simp [rank2N] <;>
        first | rfl | (intro h; have := congrArg Fin.val h; simp at this)
    · show rank2N m 1 1 1 ≥ 1
      simp [rank2N]; omega

theorem noniso (F V : FusionRing) (k : ℕ) (hV : IsSU2Verlinde k V) (φ : FusionRingIso F V)
    (x : Fin F.rank) (hxu : x ≠ F.unit) (hx : F.N x x x ≥ 1)
    (hall : F.rank = k + 1 → ∀ j : Fin (k + 1), j.val ≠ 0 → su2N k j j j = 0) : False := by
  cases V with
  | mk rank unit dual N dd du uml umr assoc fl fr =>
    obtain ⟨hr, hu, hd, hN⟩ := hV
    simp only at hr
    subst hr
    have hcard : F.rank = k + 1 := by
      have e : Fin F.rank ≃ Fin (k + 1) := ⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv⟩
      simpa using Fintype.card_congr e
    have e1 : N (φ.toFun x) (φ.toFun x) (φ.toFun x) = F.N x x x := φ.map_N x x x
    have e2 : N (φ.toFun x) (φ.toFun x) (φ.toFun x) =
        su2N k (φ.toFun x) (φ.toFun x) (φ.toFun x) := hN _ _ _
    have hu' : unit = ⟨0, by omega⟩ := hu
    have hmu : φ.toFun F.unit = unit := φ.map_unit
    have hy : (φ.toFun x).val ≠ 0 := by
      intro h0
      apply hxu
      have h3 : φ.toFun x = φ.toFun F.unit :=
        ((Fin.ext h0 : φ.toFun x = ⟨0, by omega⟩).trans hu'.symm).trans hmu.symm
      have h4 := congrArg φ.invFun h3
      rwa [φ.left_inv, φ.left_inv] at h4
    have := hall hcard (φ.toFun x) hy
    omega

end OMA.X224w6D

open OMA.X224w6D in
theorem OMA.solution : type_of% @OMA.S_mo_480752.main := by
  refine ⟨part1a, part1b, part1c, part1d, part2, part3a, ?_, ?_⟩
  · refine ⟨s3F, ⟨rfl, rfl, fun i => rfl, fun i j k => rfl⟩, ⟨_, s3_strong⟩, ?_⟩
    intro k V hV φ
    refine noniso s3F V k hV φ ⟨2, by decide⟩ (by decide) (by decide) ?_
    intro hk j hj
    have hk2 : k = 2 := by change 3 = k + 1 at hk; omega
    subst hk2
    revert j; decide
  · intro m hm
    refine ⟨r2F m, ⟨rfl, rfl, fun i => rfl, fun i j k => rfl⟩, ⟨_, r2_strong m hm⟩, ?_⟩
    intro k V hV φ
    refine noniso (r2F m) V k hV φ ⟨1, by show 1 < 2; omega⟩
      (fun h => absurd (congrArg Fin.val h) (by show (1:ℕ) ≠ 0; omega)) ?_ ?_
    · show rank2N m 1 1 1 ≥ 1
      simp [rank2N]; omega
    · intro hk j hj
      have hk2 : k = 1 := by change 2 = k + 1 at hk; omega
      subst hk2
      revert j; decide
