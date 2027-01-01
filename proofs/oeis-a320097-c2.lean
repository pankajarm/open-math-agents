import OMAStatements.S_oeis_a320097_c2
import Mathlib

/-
Route. A configuration is a list of boundary masks b 0, ..., b n of horizontal edges (b k holds the
edges between columns k - 1 and k) and a list of masks c 0, ..., c (n-1) of vertical edges, one per
column. Splitting off the first column (Fin.cons) shows that the earlier edition's `state n m`
is the number of configurations with b 0 = m, b n = 0 and the degree check of `transfer` at every
column (`state_eq`). The graph `graphOf x` of a configuration has the edges the masks select; it is
a subgraph of the grid, the map is injective on configurations with empty outer boundaries, every
subgraph of the grid is such a graph (`graphOf_enc`), and the degree check at a column holds exactly
when no point of that column has one neighbour (`eu4`, `noLeaf_iff`). Hence the count of the no-leaf
subgraphs is `state n 0 = a n` (`count_eq`). Part (ii) is the earlier edition's proof
(proofs/oeis-a320097.lean upstream: @cgaray's shortening, PR 344481, of @colorcatalyst's proof,
PR 52169, after @eliayousf's first proof, PR 25056),
copied with credit and the namespace renamed.
-/

open Finset Matrix PowerSeries

namespace OMA.P_oeis_a320097_c2

open OMA.S_oeis_a320097_c2

def okM (o i : Fin 16) (c : Fin 8) : Prop :=
  ∀ r : Fin 4, bit o.val r.val + bit i.val r.val + bit c.val r.val +
      (if 0 < r.val then bit c.val (r.val-1) else 0) ≠ 1

instance (o i : Fin 16) (c : Fin 8) : Decidable (okM o i c) := by unfold okM; infer_instance

theorem transfer_eq (o i : Fin 16) :
    transfer o i = ∑ c : Fin 8, if okM o i c then (1 : ℤ) else 0 := by
  unfold transfer
  rw [Finset.card_filter]
  push_cast
  rfl

def G (n : ℕ) (m : Fin 16) : ℤ :=
  ∑ b : Fin (n + 1) → Fin 16, ∑ c : Fin n → Fin 8,
    if b 0 = m ∧ b (Fin.last n) = 0 ∧ ∀ k : Fin n, okM (b k.castSucc) (b k.succ) (c k) then 1 else 0

theorem cond_cons {n : ℕ} (b0 : Fin 16) (b : Fin (n + 1) → Fin 16) (c0 : Fin 8) (c : Fin n → Fin 8) :
    (∀ k : Fin (n + 1), okM ((Fin.cons b0 b : Fin (n + 2) → Fin 16) k.castSucc)
        ((Fin.cons b0 b : Fin (n + 2) → Fin 16) k.succ) ((Fin.cons c0 c : Fin (n + 1) → Fin 8) k)) ↔
      okM b0 (b 0) c0 ∧ ∀ k : Fin n, okM (b k.castSucc) (b k.succ) (c k) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_succ,
    Fin.cons_one]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨?_, fun k => ?_⟩
    · simpa using h0
    · have := h k
      rwa [← Fin.succ_castSucc, Fin.cons_succ] at this
  · rintro ⟨h0, h⟩
    refine ⟨?_, fun k => ?_⟩
    · simpa using h0
    · rw [← Fin.succ_castSucc, Fin.cons_succ]
      exact h k

theorem state_eq : ∀ n m, state n m = G n m
  | 0, m => by
    unfold G
    simp only [state]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 16)) _
      (fun x => if x = m ∧ x = 0 then (1 : ℤ) else 0)]
    · by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, if_false]
        rw [Finset.sum_eq_zero]
        intro x _
        by_cases hx : x = m
        · subst hx; simp [hm]
        · simp [hx]
    · intro b
      simp [Equiv.funUnique, Fin.last]
  | n + 1, m => by
    have ih := state_eq n
    simp only [state]
    simp only [Matrix.mulVec, dotProduct, ih, transfer_eq]
    unfold G
    set P : (Fin (n + 1) → Fin 16) → (Fin n → Fin 8) → Prop :=
      fun b c => b (Fin.last n) = 0 ∧ ∀ k : Fin n, okM (b k.castSucc) (b k.succ) (c k) with hP
    have key : ∀ b : Fin (n + 1) → Fin 16,
        (∑ c0 : Fin 8, ∑ c : Fin n → Fin 8, if okM m (b 0) c0 ∧ P b c then (1:ℤ) else 0) =
          (∑ c0 : Fin 8, if okM m (b 0) c0 then (1:ℤ) else 0) *
            ∑ c : Fin n → Fin 8, if P b c then (1:ℤ) else 0 := by
      intro b
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c _ => ?_
      rw [ite_and]; split_ifs <;> simp
    have lhs : (∑ i : Fin 16, (∑ c0 : Fin 8, if okM m i c0 then (1:ℤ) else 0) *
        ∑ b : Fin (n + 1) → Fin 16, ∑ c : Fin n → Fin 8,
          if b 0 = i ∧ b (Fin.last n) = 0 ∧ ∀ k : Fin n, okM (b k.castSucc) (b k.succ) (c k)
          then 1 else 0) =
        ∑ b : Fin (n + 1) → Fin 16, ∑ c0 : Fin 8, ∑ c : Fin n → Fin 8,
          if okM m (b 0) c0 ∧ P b c then (1:ℤ) else 0 := by
      simp only [key]
      have : ∀ i : Fin 16, (∑ c0 : Fin 8, if okM m i c0 then (1:ℤ) else 0) *
          (∑ b : Fin (n + 1) → Fin 16, ∑ c : Fin n → Fin 8,
            if b 0 = i ∧ b (Fin.last n) = 0 ∧ ∀ k : Fin n, okM (b k.castSucc) (b k.succ) (c k)
            then (1:ℤ) else 0) =
          ∑ b : Fin (n + 1) → Fin 16, if b 0 = i then
            (∑ c0 : Fin 8, if okM m (b 0) c0 then (1:ℤ) else 0) *
              ∑ c : Fin n → Fin 8, if P b c then (1:ℤ) else 0 else 0 := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b 0 = i
        · subst hb; simp [hP]
        · simp [hb]
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [lhs]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 16) (fun p => ∑ c : Fin (n + 1) → Fin 8,
      if (Fin.cons p.1 p.2 : Fin (n+2) → Fin 16) 0 = m ∧
        (Fin.cons p.1 p.2 : Fin (n+2) → Fin 16) (Fin.last (n+1)) = 0 ∧
        ∀ k : Fin (n+1), okM ((Fin.cons p.1 p.2 : Fin (n+2) → Fin 16) k.castSucc)
          ((Fin.cons p.1 p.2 : Fin (n+2) → Fin 16) k.succ) (c k) then (1:ℤ) else 0) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 8) (fun p =>
        if (Fin.cons m b : Fin (n+2) → Fin 16) 0 = m ∧
          (Fin.cons m b : Fin (n+2) → Fin 16) (Fin.last (n+1)) = 0 ∧
          ∀ k : Fin (n+1), okM ((Fin.cons m b : Fin (n+2) → Fin 16) k.castSucc)
            ((Fin.cons m b : Fin (n+2) → Fin 16) k.succ) ((Fin.cons p.1 p.2 : Fin (n+1) → Fin 8) k)
          then (1:ℤ) else 0) _ (fun p => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c _ => ?_
      dsimp only
      simp only [cond_cons m b c0 c]
      simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, hP, true_and]
      by_cases h1 : okM m (b 0) c0 <;> by_cases h2 : b (Fin.last n) = 0 <;> simp [h1, h2]
    · intro b0 _ hb0
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      simp [hb0]
    · simp


theorem eu4 {α : Type*} (P : α → Prop) (w1 w2 w3 w4 : α) (L R D U : Prop)
    [Decidable L] [Decidable R] [Decidable D] [Decidable U]
    (h : ∀ w, P w ↔ (w = w1 ∧ L) ∨ (w = w2 ∧ R) ∨ (w = w3 ∧ D) ∨ (w = w4 ∧ U))
    (h12 : L → R → w1 ≠ w2) (h13 : L → D → w1 ≠ w3) (h14 : L → U → w1 ≠ w4)
    (h23 : R → D → w2 ≠ w3) (h24 : R → U → w2 ≠ w4) (h34 : D → U → w3 ≠ w4) :
    (∃! w, P w) ↔
      (if L then 1 else 0) + (if R then 1 else 0) + (if D then 1 else 0) + (if U then 1 else 0) = 1 := by
  simp only [ExistsUnique, h]
  by_cases hL : L <;> by_cases hR : R <;> by_cases hD : D <;> by_cases hU : U <;>
    simp [hL, hR, hD, hU] at h12 h13 h14 h23 h24 h34 ⊢
  all_goals grind

/-- configurations: boundary masks and column masks -/
abbrev Cfg (n : ℕ) := (Fin (n + 1) → Fin 16) × (Fin n → Fin 8)

def Valid {n : ℕ} (x : Cfg n) : Prop :=
  x.1 0 = 0 ∧ x.1 (Fin.last n) = 0 ∧ ∀ k : Fin n, okM (x.1 k.castSucc) (x.1 k.succ) (x.2 k)

instance {n : ℕ} (x : Cfg n) : Decidable (Valid x) := by unfold Valid; infer_instance

def rel {n : ℕ} (x : Cfg n) (p q : Fin 4 × Fin n) : Prop :=
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ bit (x.1 q.2.castSucc).val p.1.val = 1) ∨
  (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ bit (x.2 p.2).val p.1.val = 1)

def graphOf {n : ℕ} (x : Cfg n) : SimpleGraph (Fin 4 × Fin n) := SimpleGraph.fromRel (rel x)

theorem graphOf_adj {n : ℕ} (x : Cfg n) (p q : Fin 4 × Fin n) :
    (graphOf x).Adj p q ↔ p ≠ q ∧ (rel x p q ∨ rel x q p) := SimpleGraph.fromRel_adj _ _ _

def toM (f : Fin 4 → Bool) : Fin 16 :=
  ⟨(f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat, by
    have := Bool.toNat_le (f 0); have := Bool.toNat_le (f 1)
    have := Bool.toNat_le (f 2); have := Bool.toNat_le (f 3); omega⟩

def toM8 (f : Fin 4 → Bool) : Fin 8 :=
  ⟨(f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat, by
    have := Bool.toNat_le (f 0); have := Bool.toNat_le (f 1)
    have := Bool.toNat_le (f 2); omega⟩

theorem bit_toM : ∀ f : Fin 4 → Bool, ∀ r : Fin 4, bit (toM f).val r.val = (f r).toNat := by
  decide

theorem bit_toM8 : ∀ f : Fin 4 → Bool, ∀ r : Fin 4,
    bit (toM8 f).val r.val = if r.val < 3 then (f r).toNat else 0 := by
  decide

theorem toM_bit : ∀ m : Fin 16, toM (fun r => decide (bit m.val r.val = 1)) = m := by decide

theorem toM8_bit : ∀ m : Fin 8, toM8 (fun r => decide (bit m.val r.val = 1)) = m := by decide

theorem bit8_three : ∀ m : Fin 8, bit m.val 3 = 0 := by decide

theorem bit_le (m r : ℕ) : bit m r ≤ 1 := by
  unfold bit; have := Nat.mod_lt (m / 2 ^ r) (show 2 > 0 by norm_num); omega

theorem bit_zero (r : ℕ) : bit 0 r = 0 := by simp [bit]

open Classical in
/-- the configuration of a graph -/
noncomputable def enc {n : ℕ} (H : SimpleGraph (Fin 4 × Fin n)) : Cfg n :=
  (fun k => toM (fun r => decide (∃ j j' : Fin n, j.val + 1 = j'.val ∧ j'.val = k.val ∧
      H.Adj (r, j) (r, j'))),
   fun k => toM8 (fun r => decide (∃ r' : Fin 4, r.val + 1 = r'.val ∧ H.Adj (r, k) (r', k))))

theorem graphOf_le {n : ℕ} (x : Cfg n) : graphOf x ≤ grid n := by
  intro p q h
  rw [graphOf_adj] at h
  obtain ⟨_, h⟩ := h
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  unfold rel at h
  rcases h with (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
  · exact Or.inr ⟨Or.inl h2, h1⟩
  · exact Or.inl ⟨Or.inl h2, h1⟩
  · exact Or.inr ⟨Or.inr h2, h1.symm⟩
  · exact Or.inl ⟨Or.inr h2, h1.symm⟩

theorem enc_graphOf {n : ℕ} (x : Cfg n) (h0 : x.1 0 = 0) (hl : x.1 (Fin.last n) = 0) :
    enc (graphOf x) = x := by
  obtain ⟨b, c⟩ := x
  simp only at h0 hl
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [show (b, c).1 k = toM (fun r => decide (bit (b k).val r.val = 1)) from (toM_bit (b k)).symm]
    simp only [enc]
    congr 1
    funext r
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨j, j', h1, h2, h3⟩
      rw [graphOf_adj] at h3
      obtain ⟨_, h3⟩ := h3
      unfold rel at h3
      simp only at h3
      rcases h3 with (⟨_, _, h4⟩ | ⟨_, h4, _⟩) | (⟨_, h4, _⟩ | ⟨_, h4, _⟩)
      · have : j'.castSucc = k := Fin.ext (by simp [h2])
        rwa [this] at h4
      · omega
      · omega
      · omega
    · intro hb
      have hk0 : k.val ≠ 0 := by
        intro hk
        have : k = 0 := Fin.ext hk
        rw [this, h0, show ((0 : Fin 16).val) = 0 from rfl, bit_zero] at hb
        exact absurd hb (by norm_num)
      have hkl : k.val ≠ n := by
        intro hk
        have : k = Fin.last n := Fin.ext hk
        rw [this, hl, show ((0 : Fin 16).val) = 0 from rfl, bit_zero] at hb
        exact absurd hb (by norm_num)
      have hk := k.isLt
      refine ⟨⟨k.val - 1, by omega⟩, ⟨k.val, by omega⟩, by simp; omega, rfl, ?_⟩
      rw [graphOf_adj]
      refine ⟨by simp [Prod.ext_iff, Fin.ext_iff]; omega, Or.inl (Or.inl ⟨rfl, by simp; omega, ?_⟩)⟩
      have : (⟨k.val, by omega⟩ : Fin n).castSucc = k := Fin.ext rfl
      simpa [this] using hb
  · rw [show (b, c).2 k = toM8 (fun r => decide (bit (c k).val r.val = 1)) from (toM8_bit (c k)).symm]
    simp only [enc]
    congr 1
    funext r
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨r', h1, h3⟩
      rw [graphOf_adj] at h3
      obtain ⟨_, h3⟩ := h3
      unfold rel at h3
      simp only at h3
      rcases h3 with (⟨_, h4, _⟩ | ⟨_, _, h4⟩) | (⟨_, h4, _⟩ | ⟨_, h4, _⟩)
      · omega
      · exact h4
      · omega
      · omega
    · intro hc
      have hr : r.val < 3 := by
        by_contra hr
        have : r.val = 3 := by omega
        rw [this, bit8_three] at hc
        exact absurd hc (by norm_num)
      refine ⟨⟨r.val + 1, by omega⟩, rfl, ?_⟩
      rw [graphOf_adj]
      exact ⟨by simp [Prod.ext_iff, Fin.ext_iff], Or.inl (Or.inr ⟨rfl, rfl, hc⟩)⟩

theorem toNat_dec (P : Prop) [Decidable P] : (decide P).toNat = 1 ↔ P := by
  by_cases h : P <;> simp [h]

theorem graphOf_enc {n : ℕ} (H : SimpleGraph (Fin 4 × Fin n)) (hH : H ≤ grid n) :
    graphOf (enc H) = H := by
  have hA : ∀ u v : Fin 4 × Fin n, (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧
      bit ((enc H).1 v.2.castSucc).val u.1.val = 1) ↔
      (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧ H.Adj u v) := by
    rintro ⟨ur, uk⟩ ⟨vr, vk⟩
    simp only [enc, bit_toM, toNat_dec, Fin.val_castSucc]
    constructor
    · rintro ⟨h1, h2, j, j', h3, h4, h5⟩
      have e1 : j' = vk := Fin.ext h4
      have e2 : j = uk := Fin.ext (by omega)
      subst e1 e2 h1
      exact ⟨rfl, h2, h5⟩
    · rintro ⟨h1, h2, h5⟩
      subst h1
      exact ⟨rfl, h2, uk, vk, h2, rfl, h5⟩
  have hB : ∀ u v : Fin 4 × Fin n, (u.2 = v.2 ∧ u.1.val + 1 = v.1.val ∧
      bit ((enc H).2 u.2).val u.1.val = 1) ↔
      (u.2 = v.2 ∧ u.1.val + 1 = v.1.val ∧ H.Adj u v) := by
    rintro ⟨ur, uk⟩ ⟨vr, vk⟩
    simp only [enc, bit_toM8]
    constructor
    · rintro ⟨h1, h2, h5⟩
      have hv := vr.isLt
      rw [if_pos (by omega), toNat_dec] at h5
      obtain ⟨r', h6, h7⟩ := h5
      have e1 : r' = vr := Fin.ext (by omega)
      subst e1 h1
      exact ⟨rfl, h2, h7⟩
    · rintro ⟨h1, h2, h5⟩
      subst h1
      have hv := vr.isLt
      refine ⟨rfl, h2, ?_⟩
      rw [if_pos (by omega), toNat_dec]
      exact ⟨vr, h2, h5⟩
  ext p q
  rw [graphOf_adj]
  unfold rel
  rw [hA p q, hB p q, hA q p, hB q p]
  constructor
  · rintro ⟨_, (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩)⟩
    · exact h
    · exact h
    · exact h.symm
    · exact h.symm
  · intro h
    refine ⟨H.ne_of_adj h, ?_⟩
    have hg := hH h
    simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hg
    rcases hg with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
    · exact Or.inl (Or.inr ⟨h2, h1, h⟩)
    · exact Or.inr (Or.inr ⟨h2.symm, h1, h.symm⟩)
    · exact Or.inl (Or.inl ⟨h2, h1, h⟩)
    · exact Or.inr (Or.inl ⟨h2.symm, h1, h.symm⟩)

theorem eu_iff {n : ℕ} (x : Cfg n) (h0 : x.1 0 = 0) (hl : x.1 (Fin.last n) = 0)
    (r : Fin 4) (k : Fin n) :
    (∃! w, (graphOf x).Adj (r, k) w) ↔
      bit (x.1 k.castSucc).val r.val + bit (x.1 k.succ).val r.val + bit (x.2 k).val r.val +
        (if 0 < r.val then bit (x.2 k).val (r.val - 1) else 0) = 1 := by
  obtain ⟨b, c⟩ := x
  simp only at h0 hl ⊢
  have hk := k.isLt
  have hr := r.isLt
  have hL1 : bit (b k.castSucc).val r.val = 1 → 1 ≤ k.val := by
    intro h; by_contra h'
    have : k.castSucc = 0 := Fin.ext (by simp; omega)
    rw [this, h0, show ((0 : Fin 16).val) = 0 from rfl, bit_zero] at h; omega
  have hR1 : bit (b k.succ).val r.val = 1 → k.val + 1 < n := by
    intro h; by_contra h'
    have : k.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [this, hl, show ((0 : Fin 16).val) = 0 from rfl, bit_zero] at h; omega
  have hD1 : bit (c k).val r.val = 1 → r.val < 3 := by
    intro h; by_contra h'
    have : r.val = 3 := by omega
    rw [this, bit8_three] at h; omega
  refine (eu4 _ (r, ⟨k.val - 1, by omega⟩)
      (r, ⟨if k.val + 1 < n then k.val + 1 else k.val, by split_ifs <;> omega⟩)
      (⟨if r.val + 1 < 4 then r.val + 1 else r.val, by split_ifs <;> omega⟩, k)
      (⟨r.val - 1, by omega⟩, k)
      (bit (b k.castSucc).val r.val = 1) (bit (b k.succ).val r.val = 1) (bit (c k).val r.val = 1)
      (0 < r.val ∧ bit (c k).val (r.val - 1) = 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · rintro ⟨wr, wk⟩
    rw [graphOf_adj]
    unfold rel
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk, ne_eq]
    constructor
    · rintro ⟨hne, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
      · have e : wk.castSucc = k.succ := Fin.ext (by simp; omega)
        rw [e] at h3
        have := wk.isLt
        exact Or.inr (Or.inl ⟨⟨h1.symm, by split_ifs <;> omega⟩, h3⟩)
      · have := wr.isLt
        exact Or.inr (Or.inr (Or.inl ⟨⟨by split_ifs <;> omega, h1.symm⟩, h3⟩))
      · rw [h1] at h3
        exact Or.inl ⟨⟨h1, by omega⟩, h3⟩
      · have e : wk = k := Fin.ext h1
        rw [e, show wr.val = r.val - 1 by omega] at h3
        exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, h1⟩, by omega, h3⟩))
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · have := hL1 h3
        exact ⟨by omega, Or.inr (Or.inl ⟨h1, by omega, by rwa [h1]⟩)⟩
      · have := hR1 h3
        rw [if_pos this] at h2
        have e : wk.castSucc = k.succ := Fin.ext (by simp; omega)
        exact ⟨by omega, Or.inl (Or.inl ⟨h1.symm, by omega, by rw [e]; exact h3⟩)⟩
      · have := hD1 h3
        rw [if_pos (by omega)] at h1
        exact ⟨by omega, Or.inl (Or.inr ⟨h2.symm, by omega, h3⟩)⟩
      · obtain ⟨hr0, h3⟩ := h3
        have e : wk = k := Fin.ext h2
        exact ⟨by omega, Or.inr (Or.inr ⟨h2, by omega, by rw [e, h1]; exact h3⟩)⟩
  · intro h1 _ h; have := hL1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · intro h1 _ h; have := hL1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · intro h1 h2 h; have := hL1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · intro h1 _ h; have := hR1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · intro h1 _ h; have := hR1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · intro h1 h2 h; have := hD1 h1
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    first | omega | (split_ifs at h <;> omega)
  · have := bit_le (b k.castSucc).val r.val
    have := bit_le (b k.succ).val r.val
    have := bit_le (c k).val r.val
    have := bit_le (c k).val (r.val - 1)
    split_ifs <;> omega

theorem noLeaf_iff {n : ℕ} (x : Cfg n) (h0 : x.1 0 = 0) (hl : x.1 (Fin.last n) = 0) :
    (∀ v, ¬ ∃! w, (graphOf x).Adj v w) ↔
      ∀ k : Fin n, okM (x.1 k.castSucc) (x.1 k.succ) (x.2 k) := by
  constructor
  · intro h k
    unfold okM
    intro r h'
    exact h (r, k) ((eu_iff x h0 hl r k).2 h')
  · rintro h ⟨r, k⟩ h'
    have hk := h k
    unfold okM at hk
    exact hk r ((eu_iff x h0 hl r k).1 h')

theorem valid_card (n : ℕ) : (({x : Cfg n | Valid x}.ncard : ℕ) : ℤ) = G n 0 := by
  have : {x : Cfg n | Valid x} = ↑(univ.filter (fun x : Cfg n => Valid x)) := by ext; simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  unfold G
  push_cast
  rw [Fintype.sum_prod_type]
  rfl

open Classical in
theorem count_eq (n : ℕ) : (count n : ℤ) = a n := by
  have hS : {H : SimpleGraph (Fin 4 × Fin n) | IsNoLeafSubgraph n H} =
      graphOf '' {x : Cfg n | Valid x} := by
    ext H
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hle, hnl⟩
      have he := graphOf_enc H hle
      have h0 : (enc H).1 0 = 0 := by
        have : (fun r : Fin 4 => decide (∃ j j' : Fin n, j.val + 1 = j'.val ∧
            j'.val = (0 : Fin (n + 1)).val ∧ H.Adj (r, j) (r, j'))) = fun _ => false := by
          funext r
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j j' h1 h2
          simp at h2
          omega
        simp only [enc]
        rw [this]
        decide
      have hl : (enc H).1 (Fin.last n) = 0 := by
        have : (fun r : Fin 4 => decide (∃ j j' : Fin n, j.val + 1 = j'.val ∧
            j'.val = (Fin.last n).val ∧ H.Adj (r, j) (r, j'))) = fun _ => false := by
          funext r
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j j' h1 h2
          have := j'.isLt
          simp at h2
          omega
        simp only [enc]
        rw [this]
        decide
      refine ⟨enc H, ⟨h0, hl, (noLeaf_iff (enc H) h0 hl).1 (by rw [he]; exact hnl)⟩, he⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, hl, hok⟩ := hx
      exact ⟨graphOf_le x, (noLeaf_iff x h0 hl).2 hok⟩
  have hinj : Set.InjOn graphOf {x : Cfg n | Valid x} := by
    intro x hx y hy hxy
    obtain ⟨h0, hl, _⟩ := hx
    obtain ⟨h0', hl', _⟩ := hy
    rw [← enc_graphOf x h0 hl, ← enc_graphOf y h0' hl', hxy]
  unfold count
  rw [hS, hinj.ncard_image, valid_card, ← state_eq]
  rfl

/-! Part (ii): the earlier edition's proof (proofs/oeis-a320097.lean upstream; credited
there to @colorcatalyst, PR 52169, shortened by @cgaray, PR 344481), copied with credit and the namespace
renamed. -/

theorem state_recurrence (k : ℕ) :
    state (k + 7) = (36 : ℤ) • state (k + 6) - (7 : ℤ) • state (k + 5) - (201 : ℤ) • state (k + 4)
      + (49 : ℤ) • state (k + 3) + (20 : ℤ) • state (k + 2) - (5 : ℤ) • state (k + 1) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h := congrArg (transfer *ᵥ ·) ih
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    exact h

theorem recurrence (n : ℕ) (hn : 7 ≤ n) :
    a n = 36 * a (n - 1) - 7 * a (n - 2) - 201 * a (n - 3)
      + 49 * a (n - 4) + 20 * a (n - 5) - 5 * a (n - 6) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 7 := ⟨n - 7, by omega⟩
  simpa [a, zsmul_eq_mul] using congrFun (state_recurrence k) (0 : Fin 16)

theorem gf :
    ((1 - C 36 * X ^ 1 + C 7 * X ^ 2 + C 201 * X ^ 3 -
      C 49 * X ^ 4 - C 20 * X ^ 5 + C 5 * X ^ 6 : ℤ⟦X⟧) * mk series =
      X ^ 1 - C 21 * X ^ 2 - C 70 * X ^ 3 + C 10 * X ^ 4 + C 14 * X ^ 5 - C 3 * X ^ 6) := by
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 7
  · rcases n with _|_|_|_|_|_|_|m <;> first | omega | decide +kernel
  · simp (disch := omega) only [if_pos, if_neg, series]
    have h := recurrence n (by omega)
    omega

end OMA.P_oeis_a320097_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a320097_c2.main :=
  ⟨OMA.P_oeis_a320097_c2.count_eq, OMA.P_oeis_a320097_c2.recurrence, OMA.P_oeis_a320097_c2.gf⟩
