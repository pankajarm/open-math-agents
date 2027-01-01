import OMAStatements.S_oeis_a163733_c2
import Mathlib

/-
Route. Part 1 (Barry's g.f.) and the values a(1), ..., a(4) and the recurrence a(m+5) = a(m+4) +
a(m+3): the merged proof of oeis-a163733 by @ceejcake (pull request 40073), copied below with
credit (namespace renamed). Part 2: a(n) = 2 F(n-2) for n >= 3; by Binet, phi^m/sqrt 5 is F(m) up to
less than 1/2, and phi^m is F(m-1) + F(m+1) up to |psi|^m <= psi^2 < 1/2 for m >= 2. Part 3: the
tails Q(k) = D(k-1)/D(k) with D(t) = 1 + (2t-1)x - x^2 satisfy the recurrence of the continued
fraction and 1 + 2x - x Q(0) is the g.f.; the convergent with j levels differs from Q(k) by a
multiple of x^(j+1), since each level multiplies the error by x times a unit.
-/

namespace OMA.P_oeis_a163733_c2

open OMA.S_oeis_a163733_c2 PowerSeries


abbrev Row := Fin 2 → Fin 2

def compat (u v : Row) : Prop := (u 0 = 1 ∧ v 0 = 1) ∨ (u 1 = 1 ∧ v 1 = 1)

instance (u v : Row) : Decidable (compat u v) := by unfold compat; infer_instance

theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

theorem conn_iff {n : ℕ} (A : Fin n → Row) (hc : CornersOne A) :
    OnesConnected A ↔
      (∀ i, A i 0 = 1 ∨ A i 1 = 1) ∧ (∀ i k : Fin n, k.val = i.val + 1 → compat (A i) (A k)) := by
  constructor
  · intro H
    refine ⟨fun i => ?_, fun i k hk => ?_⟩
    · by_contra hz
      push Not at hz
      have hi0 : i.val ≠ 0 := fun h => hz.1 (hc i 0 (Or.inl h))
      have hi1 : i.val + 1 ≠ n := fun h => hz.1 (hc i 0 (Or.inr h))
      obtain ⟨p, hp, q, hq1, hqS, hadj⟩ := H (Finset.univ.filter fun p => p.1 < i ∧ A p.1 p.2 = 1)
        (fun p hp => (Finset.mem_filter.1 hp).2.2)
        ⟨(⟨0, by omega⟩, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by rw [Fin.lt_def]; simp; omega, hc _ _ (Or.inl rfl)⟩⟩
        ⟨(⟨n - 1, by omega⟩, 0), hc _ _ (Or.inr (by simp; omega)), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, Fin.lt_def]
          intro h; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, Fin.lt_def] at hp hqS
      have hq : ¬ q.1.val < i.val := fun h => hqS h hq1
      rcases hadj with ⟨h1, _⟩ | ⟨h2, h3 | h3⟩
      · rw [← h1] at hq; exact hq hp.1
      · have : q.1 = i := Fin.ext (by omega)
        have hq1' : A i q.2 = 1 := by rw [← this]; exact hq1
        rcases fin2_cases q.2 with h | h <;> rw [h] at hq1'
        · exact hz.1 hq1'
        · exact hz.2 hq1'
      · omega
    · by_contra hz
      have hk1 : k.val < n := k.isLt
      obtain ⟨p, hp, q, hq1, hqS, hadj⟩ := H (Finset.univ.filter fun p => p.1 ≤ i ∧ A p.1 p.2 = 1)
        (fun p hp => (Finset.mem_filter.1 hp).2.2)
        ⟨(⟨0, by omega⟩, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by rw [Fin.le_def]; simp, hc _ _ (Or.inl rfl)⟩⟩
        ⟨(⟨n - 1, by omega⟩, 0), hc _ _ (Or.inr (by simp; omega)), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, Fin.le_def]
          intro h; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, Fin.le_def] at hp hqS
      have hq : ¬ q.1.val ≤ i.val := fun h => hqS h hq1
      rcases hadj with ⟨h1, _⟩ | ⟨h2, h3 | h3⟩
      · rw [← h1] at hq; exact hq hp.1
      · have e1 : p.1 = i := Fin.ext (by omega)
        have e2 : q.1 = k := Fin.ext (by omega)
        apply hz
        have hp' : A i p.2 = 1 := by rw [← e1]; exact hp.2
        have hq' : A k p.2 = 1 := by rw [← e2, h2]; exact hq1
        rcases fin2_cases p.2 with h | h <;> rw [h] at hp' hq'
        · exact Or.inl ⟨hp', hq'⟩
        · exact Or.inr ⟨hp', hq'⟩
      · omega
  · rintro ⟨hnz, hcp⟩ S hS ⟨p0, hp0⟩ ⟨q0, hq0, hq0S⟩
    by_contra H
    have cl : ∀ p ∈ S, ∀ q : Fin n × Fin 2, A q.1 q.2 = 1 → Adj p q → q ∈ S := by
      intro p hp q hq ha
      by_contra hqS
      exact H ⟨p, hp, q, hq, hqS, ha⟩
    have rowcl : ∀ (i : Fin n) (j j' : Fin 2), (i, j) ∈ S → A i j' = 1 → (i, j') ∈ S := by
      intro i j j' hj hj'
      by_cases e : j = j'
      · rw [← e]; exact hj
      · refine cl _ hj (i, j') hj' (Or.inl ⟨rfl, ?_⟩)
        rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases j' with rfl | rfl <;> simp_all
    have step : ∀ i k : Fin n, (k.val = i.val + 1 ∨ i.val = k.val + 1) →
        (∃ j, (i, j) ∈ S) → ∃ j, (k, j) ∈ S := by
      intro i k hik ⟨j, hj⟩
      have hc' : compat (A i) (A k) ∨ compat (A k) (A i) := by
        rcases hik with h | h
        · exact Or.inl (hcp i k h)
        · exact Or.inr (hcp k i h)
      have : ∃ c, A i c = 1 ∧ A k c = 1 := by
        simp only [compat] at hc'
        rcases hc' with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨0, h1, h2⟩
        · exact ⟨1, h1, h2⟩
        · exact ⟨0, h2, h1⟩
        · exact ⟨1, h2, h1⟩
      obtain ⟨c, hic, hkc⟩ := this
      have h1 := rowcl i j c hj hic
      exact ⟨c, cl _ h1 (k, c) hkc (Or.inr ⟨rfl, by show i.val + 1 = k.val ∨ k.val + 1 = i.val; omega⟩)⟩
    have up : ∀ d : ℕ, ∀ i : Fin n, i.val = p0.1.val + d → ∃ j, (i, j) ∈ S := by
      intro d
      induction d with
      | zero => intro i hi; exact ⟨p0.2, by rw [show i = p0.1 from Fin.ext hi]; exact hp0⟩
      | succ d ih =>
        intro i hi
        exact step ⟨i.val - 1, by omega⟩ i (Or.inl (by simp; omega))
          (ih _ (by simp; omega))
    have down : ∀ d : ℕ, ∀ i : Fin n, i.val + d = p0.1.val → ∃ j, (i, j) ∈ S := by
      intro d
      induction d with
      | zero => intro i hi; exact ⟨p0.2, by rw [show i = p0.1 from Fin.ext hi]; exact hp0⟩
      | succ d ih =>
        intro i hi
        have hlt := p0.1.isLt
        exact step ⟨i.val + 1, by omega⟩ i (Or.inr (by simp))
          (ih _ (by simp; omega))
    have hall : ∀ i : Fin n, ∃ j, (i, j) ∈ S := by
      intro i
      by_cases h : p0.1.val ≤ i.val
      · exact up (i.val - p0.1.val) i (by omega)
      · exact down (p0.1.val - i.val) i (by omega)
    obtain ⟨j, hj⟩ := hall q0.1
    exact hq0S (rowcl q0.1 j q0.2 hj hq0)

theorem ite3 (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) ≤ 2) ↔
      ¬ (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

theorem lr {n : ℕ} (A : Fin n → Row) (i : Fin n) (j : Fin 2) :
    (if LeftOne A i j then 1 else 0) + (if RightOne A i j then 1 else 0) =
      if (∃ j', j' ≠ j ∧ A i j' = 1) then 1 else 0 := by
  rcases fin2_cases j with rfl | rfl <;> simp [LeftOne, RightOne, Fin.exists_fin_two]

theorem deg_iff {n : ℕ} (A : Fin n → Row) (i : Fin n) (j : Fin 2) :
    numAdjOnes A i j ≤ 2 ↔ ¬ ((∃ j', j' ≠ j ∧ A i j' = 1) ∧ UpOne A i j ∧ DownOne A i j) := by
  unfold numAdjOnes
  rw [lr, ite3]

def upHas (up : Option Row) (j : Fin 2) : Prop := ∃ u, up = some u ∧ u j = 1

instance (up : Option Row) (j : Fin 2) : Decidable (upHas up j) := by
  unfold upHas; infer_instance

def upCompat (up : Option Row) (v : Row) : Prop := ∀ u, up = some u → compat u v

instance (up : Option Row) (v : Row) : Decidable (upCompat up v) := by
  unfold upCompat; infer_instance

-- The row scan: up is the row above, fb marks columns where the first row must hold 0.
def Ext (up : Option Row) (fb : Row) {m : ℕ} (y : Fin m → Row) : Prop :=
  (∀ k : Fin m, k.val = 0 → ∀ j, ¬ (fb j = 1 ∧ y k j = 1)) ∧
  (∀ i, y i 0 = 1 ∨ y i 1 = 1) ∧
  (∀ k : Fin m, k.val = 0 → upCompat up (y k)) ∧
  (∀ i k : Fin m, k.val = i.val + 1 → compat (y i) (y k)) ∧
  (∀ i j, y i j = 1 → ¬ ((∃ j', j' ≠ j ∧ y i j' = 1) ∧
      ((i.val = 0 ∧ upHas up j) ∨ ∃ i' : Fin m, i'.val + 1 = i.val ∧ y i' j = 1) ∧
      ∃ k : Fin m, k.val = i.val + 1 ∧ y k j = 1)) ∧
  (∀ i : Fin m, i.val + 1 = m → y i = ![1, 1]) ∧ (m = 0 → up = some ![1, 1])

instance (up : Option Row) (fb : Row) {m : ℕ} (y : Fin m → Row) : Decidable (Ext up fb y) := by
  unfold Ext; infer_instance

theorem row11 (r : Row) : r = ![1, 1] ↔ ∀ j, r j = 1 := by
  rw [funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]; simp

theorem valid_iff {m : ℕ} (A : Fin (m + 1) → Row) :
    Valid A ↔ A 0 = ![1, 1] ∧ Ext none 0 A := by
  have hcor : CornersOne A ↔ A 0 = ![1, 1] ∧ ∀ i : Fin (m + 1), i.val + 1 = m + 1 →
      A i = ![1, 1] := by
    simp only [CornersOne, row11]
    constructor
    · intro h; exact ⟨fun j => h 0 j (Or.inl rfl), fun i hi j => h i j (Or.inr hi)⟩
    · rintro ⟨h0, h1⟩ i j (hi | hi)
      · rw [show i = 0 from Fin.ext hi]; exact h0 j
      · exact h1 i hi j
  have hdeg : (∀ i j, A i j = 1 → numAdjOnes A i j ≤ 2) ↔
      ∀ i j, A i j = 1 → ¬ ((∃ j', j' ≠ j ∧ A i j' = 1) ∧
        ((i.val = 0 ∧ upHas none j) ∨
          ∃ i' : Fin (m + 1), i'.val + 1 = i.val ∧ A i' j = 1) ∧
        ∃ k : Fin (m + 1), k.val = i.val + 1 ∧ A k j = 1) := by
    simp only [deg_iff, UpOne, DownOne, upHas]
    simp
  constructor
  · rintro ⟨hc, hk, hd⟩
    obtain ⟨h0, hl⟩ := hcor.1 hk
    obtain ⟨l1, l2⟩ := (conn_iff A hk).1 hc
    exact ⟨h0, fun _ _ _ h => by simp at h, l1, fun _ _ _ h => by simp at h, l2, hdeg.1 hd, hl,
      fun h => by omega⟩
  · rintro ⟨h0, -, l1, -, l2, hd, hl, -⟩
    have hk := hcor.2 ⟨h0, hl⟩
    exact ⟨(conn_iff A hk).2 ⟨l1, l2⟩, hk, hdeg.2 hd⟩

def okr (up : Option Row) (fb r : Row) : Prop :=
  (∀ j, ¬ (fb j = 1 ∧ r j = 1)) ∧ (r 0 = 1 ∨ r 1 = 1) ∧ upCompat up r

instance (up : Option Row) (fb r : Row) : Decidable (okr up fb r) := by
  unfold okr; infer_instance

def nfb (up : Option Row) (r : Row) : Row := fun j =>
  if (∃ j', j' ≠ j ∧ r j' = 1) ∧ r j = 1 ∧ upHas up j then 1 else 0

theorem nfb_one (up : Option Row) (r : Row) (j : Fin 2) :
    nfb up r j = 1 ↔ (∃ j', j' ≠ j ∧ r j' = 1) ∧ r j = 1 ∧ upHas up j := by
  unfold nfb
  by_cases h : (∃ j', j' ≠ j ∧ r j' = 1) ∧ r j = 1 ∧ upHas up j
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h⟩

@[simp] theorem upHas_some (r : Row) (j : Fin 2) : upHas (some r) j ↔ r j = 1 := by
  simp [upHas]

@[simp] theorem upCompat_some (r v : Row) : upCompat (some r) v ↔ compat r v := by
  simp [upCompat]

theorem ext_cons (up : Option Row) (fb : Row) {m : ℕ} (r : Row) (y : Fin m → Row) :
    Ext up fb (Fin.cons r y : Fin (m + 1) → Row) ↔ okr up fb r ∧ Ext (some r) (nfb up r) y := by
  unfold Ext okr
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, nfb_one]
  simp
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, ⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩
    refine ⟨⟨h1, h2, h4⟩, ?_, h3, h5, h6, h8, h10, h9⟩
    intro k hk
    exact ⟨fun a b c => h7.1 b a c k hk, fun a b c => h7.2 b a c k hk⟩
  · rintro ⟨⟨h1, h2, h4⟩, g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨h1, ⟨h2, g2⟩, h4, ⟨g3, g4⟩, ⟨⟨?_, ?_⟩, g5⟩, g7, g6⟩
    · intro a b c k hk; exact (g1 k hk).1 b a c
    · intro a b c k hk; exact (g1 k hk).2 b a c

def G (up : Option Row) (fb : Row) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun y : Fin n → Row => Ext up fb y).card

theorem G_succ (up : Option Row) (fb : Row) (n : ℕ) :
    G up fb (n + 1) = ∑ r : Row, if okr up fb r then G (some r) (nfb up r) n else 0 := by
  rw [G, Finset.card_filter, ← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, ext_cons]
  by_cases h : okr up fb r
  · rw [if_pos h, G, Finset.card_filter]
    exact Finset.sum_congr rfl fun B _ => by simp [h]
  · simp [h]

def cnt : ℕ → Option Row → Row → ℕ
  | 0, up, _ => if up = some ![1, 1] then 1 else 0
  | n + 1, up, fb => ∑ r : Row, if okr up fb r then cnt n (some r) (nfb up r) else 0

theorem cnt_succ (n : ℕ) (up : Option Row) (fb : Row) :
    cnt (n + 1) up fb = ∑ r : Row, if okr up fb r then cnt n (some r) (nfb up r) else 0 := by
  rw [cnt]

theorem G_eq (n : ℕ) : ∀ up fb, G up fb n = cnt n up fb := by
  induction n with
  | zero =>
    intro up fb
    rw [G, cnt]
    by_cases h : up = some ![1, 1]
    · rw [if_pos h, Finset.filter_true_of_mem]
      · simp
      · intro y _
        refine ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
          fun k => k.elim0, fun k => k.elim0, fun _ => h⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact h (((((((hy.2).2).2).2).2).2) rfl)
  | succ n ih =>
    intro up fb
    rw [G_succ, cnt_succ]
    simp only [ih]

theorem a_eq (m : ℕ) : a (m + 1) = cnt m (some ![1, 1]) ![0, 0] := by
  rw [← G_eq, a, G, Finset.card_filter, Finset.card_filter,
    ← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (![1, 1] : Row)]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hn : nfb none ![1, 1] = ![0, 0] := by decide +kernel
    have ho : okr none 0 ![1, 1] := by
      refine ⟨by decide, by decide, fun u h => by simp at h⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, valid_iff, Fin.cons_zero, ext_cons, hn, ho,
      true_and]
  · intro r _ hr
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, valid_iff, Fin.cons_zero, hr, false_and,
      if_false]
  · intro h; exact absurd (Finset.mem_univ _) h

def W (n : ℕ) (up : Option Row) (fb : Row) : ℤ :=
  (cnt (n + 2) up fb : ℤ) - cnt (n + 1) up fb - cnt n up fb

theorem W_succ (n : ℕ) (up : Option Row) (fb : Row) :
    W (n + 1) up fb = ∑ r : Row, if okr up fb r then W n (some r) (nfb up r) else 0 := by
  simp only [W, show n + 1 + 2 = n + 2 + 1 by ring]
  rw [cnt_succ (n + 2) up fb, cnt_succ (n + 1) up fb, cnt_succ n up fb]
  push_cast [Nat.cast_sum, Nat.cast_ite]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

def inS (up : Option Row) (fb : Row) : Prop :=
  (up = some ![1, 1] ∧ fb = ![0, 1]) ∨ (up = some ![1, 1] ∧ fb = ![1, 0]) ∨
    (up = some ![0, 1] ∧ fb = ![0, 0]) ∨ (up = some ![1, 0] ∧ fb = ![0, 0])

instance (up : Option Row) (fb : Row) : Decidable (inS up fb) := by unfold inS; infer_instance

theorem W_base : ∀ up fb, inS up fb → W 0 up fb = 0 := by decide +kernel

theorem inS_step : ∀ up fb, inS up fb → ∀ r, okr up fb r → inS (some r) (nfb up r) := by
  decide +kernel

theorem inS_init : ∀ r, okr (some ![1, 1]) ![0, 0] r → ∀ r', okr (some r) (nfb (some ![1, 1]) r) r' →
    inS (some r') (nfb (some r) r') := by
  decide +kernel

theorem W_zero (n : ℕ) : ∀ up fb, inS up fb → W n up fb = 0 := by
  induction n with
  | zero => exact W_base
  | succ n ih =>
    intro up fb h
    rw [W_succ]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · exact ih _ _ (inS_step up fb h r hr)
    · rfl

theorem a_rec (m : ℕ) : (a (m + 5) : ℤ) = a (m + 4) + a (m + 3) := by
  have h : W (m + 2) (some ![1, 1]) ![0, 0] = 0 := by
    rw [W_succ]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · rw [W_succ]
      refine Finset.sum_eq_zero fun r' _ => ?_
      split_ifs with hr'
      · exact W_zero m _ _ (inS_init r hr r' hr')
      · rfl
    · rfl
  simp only [W] at h
  rw [a_eq, a_eq, a_eq]
  simp only [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at h
  linarith

theorem a1 : a 1 = 1 := by rw [a_eq]; decide +kernel
theorem a2 : a 2 = 1 := by rw [a_eq]; decide +kernel
theorem a3 : a 3 = 2 := by rw [a_eq]; decide +kernel
theorem a4 : a 4 = 2 := by rw [a_eq]; decide +kernel

theorem gf : (1 - X - X ^ 2) * mk (fun n => (a (n + 1) : ℤ)) = (1 - X ^ 3 : PowerSeries ℤ) := by
  set s : PowerSeries ℤ := mk (fun n => (a (n + 1) : ℤ)) with hs
  have hd : (1 - X - X ^ 2) * s = s - s * X ^ 1 - s * X ^ 2 := by
    simp only [pow_one]
    ring
  have hn : (1 - X ^ 3 : PowerSeries ℤ) = C (1 : ℤ) - C (1 : ℤ) * X ^ 3 := by
    simp only [map_one]
    ring
  rw [hd, hn]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_C, hs, coeff_mk]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with h | h | h | h | h
  · subst h; simp [a1]
  · subst h; simp [a1, a2]
  · subst h; simp [a1, a2, a3]
  · subst h; simp [a2, a3, a4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := a_rec m
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    simp only [show m + 4 + 1 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega,
      show m + 2 + 1 = m + 3 by omega]
    simp
    omega


end OMA.P_oeis_a163733_c2

namespace OMA.P_oeis_a163733_c2.New

open OMA.S_oeis_a163733_c2 PowerSeries Real goldenRatio

/-- `D t = 1 + (2t - 1) x - x^2`. -/
noncomputable def D (t : ℚ) : PowerSeries ℚ := 1 + (2 * C t - 1) * X - X ^ 2

theorem D_cc (t : ℚ) : constantCoeff (D t) = 1 := by simp [D]

/-- The closed form of the tails: `Q(k) = D(k - 1) / D(k)`. -/
noncomputable def Qt (k : ℕ) : PowerSeries ℚ := D ((k : ℚ) - 1) * (D k)⁻¹

theorem Qt_cc (k : ℕ) : constantCoeff (Qt k) = 1 := by
  simp [Qt, D_cc]

theorem D_inv (t : ℚ) : D t * (D t)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [D_cc]; norm_num)

theorem Qt_inv (k : ℕ) : (Qt (k + 1))⁻¹ = D ((k : ℚ) + 1) * (D k)⁻¹ := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [Qt_cc]; norm_num)]
  have h1 := D_inv ((k : ℚ) + 1)
  have h2 := D_inv (k : ℚ)
  simp only [Qt, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linear_combination (D ((k : ℚ) + 1))⁻¹ * D ((k : ℚ) + 1) * h2 + h1

theorem Qt_rec (k : ℕ) : Qt k = (1 + X ^ 2 - C (2 * (k : ℚ) + 1) * X) +
    X * (C (2 * (k : ℚ) - 1) - X) * (Qt (k + 1))⁻¹ := by
  rw [Qt_inv]
  have hu := D_inv (k : ℚ)
  have hP : D ((k : ℚ) - 1) = (1 + X ^ 2 - C (2 * (k : ℚ) + 1) * X) * D k +
      X * (C (2 * (k : ℚ) - 1) - X) * D ((k : ℚ) + 1) := by
    simp only [D, map_sub, map_add, map_mul, map_one, map_ofNat]
    ring
  unfold Qt
  rw [hP]
  linear_combination (1 + X ^ 2 - C (2 * (k : ℚ) + 1) * X) * hu

theorem cfTail_cc (j k : ℕ) : constantCoeff (cfTail j k) = 1 := by
  induction j generalizing k with
  | zero => simp [cfTail]
  | succ j ih => simp [cfTail]

theorem err (j k : ℕ) : X ^ (j + 1) ∣ cfTail j k - Qt k := by
  induction j generalizing k with
  | zero =>
    rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, cfTail_cc, Qt_cc, sub_self]
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih (k + 1)
    set T := cfTail j (k + 1)
    set Q := Qt (k + 1)
    have hT : T * T⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cfTail_cc]; norm_num)
    have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [Qt_cc]; norm_num)
    refine ⟨-(C (2 * (k : ℚ) - 1) - X) * r * T⁻¹ * Q⁻¹, ?_⟩
    have e : cfTail (j + 1) k = (1 + X ^ 2 - C (2 * (k : ℚ) + 1) * X) +
        X * (C (2 * (k : ℚ) - 1) - X) * T⁻¹ := rfl
    rw [e, Qt_rec k]
    linear_combination (-(X * (C (2 * (k : ℚ) - 1) - X) * T⁻¹ * Q⁻¹)) * hr +
      (X * (C (2 * (k : ℚ) - 1) - X) * Q⁻¹) * hT - (X * (C (2 * (k : ℚ) - 1) - X) * T⁻¹) * hQ

/-- The continued fraction with the closed-form tails is the g.f. -/
theorem cf_gf (A : PowerSeries ℚ) (hA : (1 - X - X ^ 2) * A = 1 - X ^ 3) :
    1 + 2 * X - X * Qt 0 = A := by
  have hu := D_inv 0
  have hD0 : D 0 = 1 - X - X ^ 2 := by simp [D]; ring
  have hDm : D ((0 : ℕ) - 1 : ℚ) = 1 - 3 * X - X ^ 2 := by
    simp only [D, Nat.cast_zero, zero_sub, map_neg, map_one]; ring
  unfold Qt
  rw [hDm]
  simp only [Nat.cast_zero] at hu ⊢
  rw [hD0] at hu ⊢
  linear_combination (A - (1 + 2 * X)) * hu - (1 - X - X ^ 2)⁻¹ * hA

theorem cf_conv (A : PowerSeries ℚ) (hA : (1 - X - X ^ 2) * A = 1 - X ^ 3) (m : ℕ) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → coeff m (1 + 2 * X - X * cfTail K 0) = coeff m A := by
  refine ⟨m, fun K hK => ?_⟩
  rw [← cf_gf A hA]
  have h := err K 0
  have h2 : X ^ (K + 2) ∣ (1 + 2 * X - X * cfTail K 0) - (1 + 2 * X - X * Qt 0) := by
    obtain ⟨r, hr⟩ := h
    exact ⟨-r, by rw [pow_succ', mul_assoc]; linear_combination (-X) * hr⟩
  rw [PowerSeries.X_pow_dvd_iff] at h2
  have := h2 m (by omega)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

-- Rounding.

theorem sqrt5_gt : (2 : ℝ) < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt : √5 < 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem round_of (x : ℝ) (z : ℤ) (h : |x - z| < 1 / 2) : round x = z := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

theorem absψ : |ψ| < 1 := by
  rw [abs_lt]; constructor
  · exact neg_one_lt_goldenConj
  · linarith [goldenConj_neg]

theorem round_fib (m : ℕ) : round (φ ^ m / √5) = (Nat.fib m : ℤ) := by
  apply round_of
  have hs : (0 : ℝ) < √5 := by linarith [sqrt5_gt]
  have e : φ ^ m / √5 - ((Nat.fib m : ℤ) : ℝ) = ψ ^ m / √5 := by
    rw [Int.cast_natCast, Real.coe_fib_eq]; field_simp; ring
  rw [e, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  have : |ψ ^ m| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) absψ.le
  linarith [sqrt5_gt]

theorem lucas (j : ℕ) : ((Nat.fib j + Nat.fib (j + 2) : ℕ) : ℝ) = φ ^ (j + 1) + ψ ^ (j + 1) := by
  have hs : √5 ≠ 0 := by linarith [sqrt5_gt]
  push_cast
  rw [Real.coe_fib_eq, Real.coe_fib_eq]
  have hprod := goldenRatio_mul_goldenConj
  have hsub := goldenRatio_sub_goldenConj
  rw [← add_div, div_eq_iff hs, ← hsub]
  linear_combination (φ ^ j - ψ ^ j) * hprod

theorem round_pow (j : ℕ) : round (φ ^ (j + 2)) = ((Nat.fib (j + 1) + Nat.fib (j + 3) : ℕ) : ℤ) := by
  apply round_of
  rw [Int.cast_natCast, lucas (j + 1)]
  have h1 : |ψ ^ (j + 2)| ≤ ψ ^ 2 := by
    rw [abs_pow, show ψ ^ 2 = |ψ| ^ 2 by rw [sq_abs]]
    exact pow_le_pow_of_le_one (abs_nonneg _) absψ.le (by omega)
  have h2 : ψ ^ 2 = ψ + 1 := goldenConj_sq
  have h3 : ψ = (1 - √5) / 2 := rfl
  have h4 : ψ < 0 := goldenConj_neg
  have : φ ^ (j + 2) - (φ ^ (j + 1 + 1) + ψ ^ (j + 1 + 1)) = -ψ ^ (j + 2) := by ring
  rw [this, abs_neg]
  linarith [sqrt5_gt]


theorem fib_form (j : ℕ) : a (j + 3) = 2 * Nat.fib (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simpa using OMA.P_oeis_a163733_c2.a3
    | 1 => simpa using OMA.P_oeis_a163733_c2.a4
    | (i + 2) =>
      have h := OMA.P_oeis_a163733_c2.a_rec i
      have h1 := ih (i + 1) (by omega)
      have h0 := ih i (by omega)
      rw [show i + 2 + 3 = i + 5 by omega]
      rw [show i + 1 + 3 = i + 4 by omega] at h1
      rw [show i + 2 + 1 = i + 3 by omega, Nat.fib_add_two]
      omega

theorem round_part (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = round (((1 + Real.sqrt 5) / 2) ^ (n - 1)) -
      round (((1 + Real.sqrt 5) / 2) ^ (n - 1) / Real.sqrt 5) := by
  rw [show (1 + Real.sqrt 5) / 2 = φ from rfl]
  match n, hn with
  | 1, _ =>
    have h := round_fib 0
    simp only [pow_zero, Nat.fib_zero, Nat.cast_zero, one_div] at h
    simp [OMA.P_oeis_a163733_c2.a1, h]
  | 2, _ =>
    have h := round_fib 1
    simp only [pow_one, Nat.fib_one, Nat.cast_one] at h
    have hr : round φ = 2 := by
      apply round_of
      have : φ = (1 + √5) / 2 := rfl
      rw [abs_lt]; constructor <;> push_cast <;> linarith [sqrt5_gt, sqrt5_lt]
    simp [OMA.P_oeis_a163733_c2.a2, h, hr]
  | (j + 3), _ =>
    rw [show j + 3 - 1 = j + 2 by omega, round_pow j, round_fib (j + 2), fib_form j,
      show j + 3 = j + 1 + 2 by omega, Nat.fib_add_two, Nat.fib_add_two (n := j)]
    push_cast
    ring

theorem gfq : (1 - X - X ^ 2) * mk (fun n => (a (n + 1) : ℚ)) = (1 - X ^ 3 : PowerSeries ℚ) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) OMA.P_oeis_a163733_c2.gf
  have hm : PowerSeries.map (Int.castRingHom ℚ) (mk fun n => (a (n + 1) : ℤ)) =
      mk fun n => (a (n + 1) : ℚ) := by
    ext n; simp [coeff_map]
  simpa [hm] using h

end OMA.P_oeis_a163733_c2.New

open OMA.P_oeis_a163733_c2.New in
theorem OMA.solution : type_of% @OMA.S_oeis_a163733_c2.main :=
  ⟨OMA.P_oeis_a163733_c2.gf, round_part, fun m => by
    obtain ⟨K₀, hK⟩ := cf_conv _ gfq m
    exact ⟨K₀, fun K h => by rw [hK K h, PowerSeries.coeff_mk]⟩⟩
