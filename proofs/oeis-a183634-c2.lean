import OMAStatements.S_oeis_a183634_c2
import Mathlib

/-! Proof of oeis-a183634-c2. Part (i) is the proof on upstream main by @1-13rm0d (PR #223214),
copied with renamed namespaces (namespace A183634Old). Parts (ii) and (iii) are new here
(namespace A183634Gen): flip the cells of odd parity, write the flipped array as u(i) + v(j),
count the normalised pairs (u, v) by the maximum of u, and take the difference with the
shifted pairs. -/

namespace A183634Gen

open Finset

/-- values 0..q-1 -/
def Bx (m q : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset (fun _ => range q)

lemma card_Bxn (m q : ℕ) : (Bx m q).card = q ^ m := by
  simp [Bx, Fintype.card_piFinset]

lemma card_Bx (m q : ℕ) : ((Bx m q).card : ℤ) = (q : ℤ) ^ m := by
  rw [card_Bxn]; push_cast; rfl

lemma mem_Bx {m q : ℕ} {f : Fin m → ℕ} : f ∈ Bx m q ↔ ∀ i, f i < q := by
  simp [Bx, Fintype.mem_piFinset]

/-- pairs with all sums at most p -/
def Mset (n k p : ℕ) : Finset ((Fin (n + 1) → ℕ) × (Fin (k + 1) → ℕ)) :=
  (Bx (n + 1) (p + 1) ×ˢ Bx (k + 1) (p + 1)).filter (fun fg => ∀ i j, fg.1 i + fg.2 j ≤ p)

/-- the normalised pairs: some entry of the first vector vanishes -/
def Zset (n k p : ℕ) : Finset ((Fin (n + 1) → ℕ) × (Fin (k + 1) → ℕ)) :=
  (Mset n k p).filter (fun fg => ∃ i, fg.1 i = 0)

/-- T(q) = Sum_{a<q} (a+1)^(n+1) (q-a)^(k+1) -/
def T (n k q : ℕ) : ℤ := ∑ a ∈ range q, ((a : ℤ) + 1) ^ (n + 1) * ((q : ℤ) - a) ^ (k + 1)

lemma sup_lt_iff' {m : ℕ} (f : Fin (m + 1) → ℕ) (a : ℕ) :
    univ.sup f < a ↔ ∀ i, f i < a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.not_lt_zero, false_iff, not_forall]; exact ⟨0, fun h => h⟩
  · exact Finset.sup_lt_iff ha |>.trans (by simp)

lemma card_sup_eq (n p a : ℕ) (ha : a ≤ p) :
    (((Bx (n + 1) (p + 1)).filter (fun f => univ.sup f = a)).card : ℤ) =
      ((a : ℤ) + 1) ^ (n + 1) - (a : ℤ) ^ (n + 1) := by
  have h1 : (Bx (n + 1) (p + 1)).filter (fun f => univ.sup f ≤ a) = Bx (n + 1) (a + 1) := by
    ext f; simp only [mem_filter, mem_Bx, Finset.sup_le_iff, mem_univ, true_implies]
    constructor
    · rintro ⟨_, h⟩ i; have := h i; omega
    · intro h; exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩
  have h2 : ((Bx (n + 1) (p + 1)).filter (fun f => univ.sup f ≤ a)).filter
      (fun f => ¬ univ.sup f = a) = Bx (n + 1) a := by
    ext f; simp only [mem_filter, mem_Bx]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩ i; have := Finset.le_sup (f := f) (mem_univ i); omega
    · intro h; have hs := (sup_lt_iff' f a).2 h
      exact ⟨⟨fun i => by have := h i; omega, by omega⟩, by omega⟩
  have h3 : ((Bx (n + 1) (p + 1)).filter (fun f => univ.sup f ≤ a)).filter
      (fun f => univ.sup f = a) = (Bx (n + 1) (p + 1)).filter (fun f => univ.sup f = a) := by
    rw [filter_filter]; congr 1; ext f; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h.le, h⟩
  have := card_filter_add_card_filter_not (s := (Bx (n + 1) (p + 1)).filter
    (fun f => univ.sup f ≤ a)) (fun f => univ.sup f = a)
  rw [h2, h3, h1] at this
  have e := congrArg (fun z : ℕ => (z : ℤ)) this
  simp only [Nat.cast_add] at e
  rw [card_Bx, card_Bx] at e
  push_cast at e
  linarith

lemma card_Mset_sum (n k p : ℕ) : (Mset n k p).card =
      ∑ f ∈ Bx (n + 1) (p + 1), (p + 1 - univ.sup f) ^ (k + 1) := by
  rw [Mset, card_filter, sum_product]
  refine sum_congr rfl fun f hf => ?_
  rw [mem_Bx] at hf
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup univ univ_nonempty f
  have : (Bx (k + 1) (p + 1)).filter (fun g => ∀ i j, f i + g j ≤ p) =
      Bx (k + 1) (p + 1 - univ.sup f) := by
    ext g; simp only [mem_filter, mem_Bx]
    constructor
    · rintro ⟨_, h⟩ j; have := h i0 j; omega
    · intro h; refine ⟨fun j => by have := h j; omega, fun i j => ?_⟩
      have := h j; have : f i ≤ univ.sup f := Finset.le_sup (mem_univ i); omega
  rw [← card_filter, this, card_Bxn]

lemma card_Mset (n k p : ℕ) : ((Mset n k p).card : ℤ) = T n k (p + 1) - T n k p := by
  rw [card_Mset_sum]
  push_cast
  have hm : ∀ f ∈ Bx (n + 1) (p + 1), univ.sup f ∈ range (p + 1) := by
    intro f hf; rw [mem_Bx] at hf; rw [mem_range]
    obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup univ univ_nonempty f
    rw [hi0]; exact hf i0
  rw [← sum_fiberwise_of_maps_to hm]
  have key : ∀ y ∈ range (p + 1),
      ∑ f ∈ (Bx (n + 1) (p + 1)).filter (fun f => univ.sup f = y),
        (((p + 1 - univ.sup f : ℕ) : ℤ)) ^ (k + 1) =
      (((y : ℤ) + 1) ^ (n + 1) - (y : ℤ) ^ (n + 1)) * ((p : ℤ) + 1 - y) ^ (k + 1) := by
    intro y hy; rw [mem_range] at hy
    rw [sum_congr rfl (g := fun _ => ((p : ℤ) + 1 - y) ^ (k + 1)), sum_const, nsmul_eq_mul,
      card_sup_eq n p y (by omega)]
    intro f hf; rw [mem_filter] at hf; rw [hf.2]; congr 1; push_cast [show y ≤ p + 1 by omega]; ring
  rw [sum_congr rfl key]
  unfold T
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_range_succ' (fun a => (a : ℤ) ^ (n + 1) * ((p : ℤ) + 1 - a) ^ (k + 1))]
  push_cast
  simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, add_zero]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  ring

lemma card_Zset_zero (n k : ℕ) : (Zset n k 0).card = (Mset n k 0).card := by
  unfold Zset; congr 1; ext fg; simp only [mem_filter, Mset]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; refine ⟨h, 0, ?_⟩; have := h.2 0 0; omega

lemma card_Zset_succ (n k p : ℕ) :
    (Zset n k (p + 1)).card + (Mset n k p).card = (Mset n k (p + 1)).card := by
  rw [← card_filter_add_card_filter_not (s := Mset n k (p + 1)) (fun fg => ∃ i, fg.1 i = 0)]
  congr 1
  symm
  apply card_nbij' (fun fg : (Fin (n + 1) → ℕ) × (Fin (k + 1) → ℕ) => (fun i => fg.1 i - 1, fg.2))
    (fun fg : (Fin (n + 1) → ℕ) × (Fin (k + 1) → ℕ) => (fun i => fg.1 i + 1, fg.2))
  · intro fg hfg
    simp only [Mset, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Bx,
      not_exists] at hfg ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfg
    refine ⟨⟨fun i => by have := h1 i; omega, fun j => ?_⟩, fun i j => ?_⟩
    · have := h3 0 j; have := h4 0; omega
    · have := h3 i j; have := h4 i; omega
  · intro fg hfg
    simp only [Mset, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Bx,
      not_exists] at hfg ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hfg
    refine ⟨⟨⟨fun i => by have := h3 i 0; omega, fun j => by have := h3 0 j; omega⟩,
      fun i j => by have := h3 i j; omega⟩, fun i => by omega⟩
  · intro fg hfg
    simp only [Mset, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Bx,
      not_exists] at hfg
    obtain ⟨-, h4⟩ := hfg
    ext i
    · simp only; have := h4 i; omega
    · rfl
  · intro fg _
    ext i
    · simp
    · rfl

/-- Additivity from the block relation. -/
lemma additive {n k : ℕ} (y : Fin (n + 1) → Fin (k + 1) → ℕ)
    (hb : ∀ a b (ha : a < n) (hb : b < k),
      y ⟨a, by omega⟩ ⟨b, by omega⟩ + y ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩ =
        y ⟨a + 1, by omega⟩ ⟨b, by omega⟩ + y ⟨a, by omega⟩ ⟨b + 1, by omega⟩) :
    ∀ i j, y i j + y 0 0 = y i 0 + y 0 j := by
  have step : ∀ a (ha : a < n) b (hb' : b < k + 1),
      y ⟨a + 1, by omega⟩ ⟨b, hb'⟩ + y ⟨a, by omega⟩ 0 =
        y ⟨a + 1, by omega⟩ 0 + y ⟨a, by omega⟩ ⟨b, hb'⟩ := by
    intro a ha b
    induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro hb'
      have h1 := ih (by omega)
      have h2 := hb a b ha (by omega)
      omega
  have main : ∀ a (ha : a < n + 1) b (hb' : b < k + 1),
      y ⟨a, ha⟩ ⟨b, hb'⟩ + y 0 0 = y ⟨a, ha⟩ 0 + y 0 ⟨b, hb'⟩ := by
    intro a
    induction a with
    | zero => intro _ b _; simp only [Fin.zero_eta]; omega
    | succ a ih =>
      intro ha b hb'
      have h1 := ih (by omega) b hb'
      have h2 := step a (by omega) b hb'
      omega
  intro i j
  exact main i.1 i.2 j.1 j.2

/-- the array with every cell of odd parity flipped -/
def yv {n k p : ℕ} (x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) (i : Fin (n + 1))
    (j : Fin (k + 1)) : ℕ :=
  if (i.1 + j.1) % 2 = 0 then (x i j : ℕ) else p - x i j

/-- the normalising constant -/
def cv {n k p : ℕ} (x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) : ℕ :=
  univ.inf' univ_nonempty (fun i => yv x i 0)

def psi {n k p : ℕ} (x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) :
    (Fin (n + 1) → ℕ) × (Fin (k + 1) → ℕ) :=
  (fun i => yv x i 0 - cv x, fun j => yv x 0 j + cv x - yv x 0 0)

lemma yv_le {n k p : ℕ} (x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) i j : yv x i j ≤ p := by
  unfold yv; have := (x i j).2; split_ifs <;> omega

lemma yv_add {n k p : ℕ} (x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1))
    (hx : OMA.S_oeis_a183634_c2.GoodArray n k p x) :
    ∀ i j, yv x i j + yv x 0 0 = yv x i 0 + yv x 0 j := by
  apply additive
  intro a b ha hb
  have h := hx ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk] at h
  have b1 := (x ⟨a, by omega⟩ ⟨b, by omega⟩).2
  have b2 := (x ⟨a + 1, by omega⟩ ⟨b, by omega⟩).2
  have b3 := (x ⟨a, by omega⟩ ⟨b + 1, by omega⟩).2
  have b4 := (x ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩).2
  unfold yv; simp only
  split_ifs <;> omega

lemma card_good (n k p : ℕ) :
    Nat.card {x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1) //
      OMA.S_oeis_a183634_c2.GoodArray n k p x} = (Zset n k p).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_bij (fun x _ => psi x)
  · intro x hx
    rw [mem_filter] at hx
    have hA := yv_add x hx.2
    obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => yv x i 0)
    have hc : ∀ i, cv x ≤ yv x i 0 := fun i => Finset.inf'_le _ (mem_univ i)
    have hc0 : cv x = yv x i0 0 := hi0
    have hsum : ∀ i j, (psi x).1 i + (psi x).2 j = yv x i j := by
      intro i j
      show yv x i 0 - cv x + (yv x 0 j + cv x - yv x 0 0) = yv x i j
      have := hA i j; have := hc i; have := hc 0; have := hA i0 j; have := yv_le x i0 j
      omega
    simp only [Zset, Mset, mem_filter, mem_product, mem_Bx]
    refine ⟨⟨⟨fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩, i0, ?_⟩
    · have := hsum i 0; have := yv_le x i 0; omega
    · have := hsum 0 j; have := yv_le x 0 j; omega
    · rw [hsum]; exact yv_le x i j
    · show yv x i0 0 - cv x = 0
      omega
  · intro x hx x' hx' he
    rw [mem_filter] at hx hx'
    have hA := yv_add x hx.2
    have hA' := yv_add x' hx'.2
    have hc : ∀ i, cv x ≤ yv x i 0 := fun i => Finset.inf'_le _ (mem_univ i)
    have hc' : ∀ i, cv x' ≤ yv x' i 0 := fun i => Finset.inf'_le _ (mem_univ i)
    obtain ⟨i1, -, hi1⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => yv x i 0)
    obtain ⟨i2, -, hi2⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => yv x' i 0)
    have hc1 : cv x = yv x i1 0 := hi1
    have hc2 : cv x' = yv x' i2 0 := hi2
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    have hy : ∀ i j, yv x i j = yv x' i j := by
      intro i j
      have f1 : yv x i 0 - cv x = yv x' i 0 - cv x' := congrFun e1 i
      have f2 : yv x 0 j + cv x - yv x 0 0 = yv x' 0 j + cv x' - yv x' 0 0 := congrFun e2 j
      have := hA i j; have := hA' i j; have := hc i; have := hc 0; have := hc' i; have := hc' 0
      have := hA i1 j; have := hA' i2 j
      omega
    funext i j
    apply Fin.ext
    have := hy i j
    unfold yv at this
    have := (x i j).2; have := (x' i j).2
    split_ifs at * <;> omega
  · rintro ⟨f, g⟩ hfg
    simp only [Zset, Mset, mem_filter, mem_product, mem_Bx] at hfg
    obtain ⟨⟨⟨hf, hg⟩, hfg⟩, i0, hi0⟩ := hfg
    let x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1) := fun i j =>
      ⟨if (i.1 + j.1) % 2 = 0 then f i + g j else p - (f i + g j), by
        have := hfg i j; split_ifs <;> omega⟩
    have hy : ∀ i j, yv x i j = f i + g j := by
      intro i j; unfold yv; simp only [x]; have := hfg i j; split_ifs <;> omega
    have hcv : cv x = g 0 := by
      apply le_antisymm
      · have := Finset.inf'_le (fun i => yv x i 0) (mem_univ i0)
        rw [hy, hi0, zero_add] at this; exact this
      · apply Finset.le_inf'; intro i _; rw [hy]; omega
    refine ⟨x, ?_, ?_⟩
    · rw [mem_filter]; refine ⟨mem_univ _, fun i j => ?_⟩
      simp only [x, Fin.val_castSucc, Fin.val_succ]
      have := hfg i.castSucc j.castSucc; have := hfg i.castSucc j.succ
      have := hfg i.succ j.castSucc; have := hfg i.succ j.succ
      split_ifs <;> omega
    · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show yv x i 0 - cv x = f i
        rw [hy, hcv]; omega
      · show yv x 0 j + cv x - yv x 0 0 = g j
        rw [hy, hy, hcv]; omega

lemma reidx (F : ℕ → ℤ) (N : ℕ) : ∑ i ∈ Icc 1 N, F i = ∑ a ∈ range N, F (a + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem gen (n k p : ℕ) :
    (Nat.card {x : Fin (n + 1) → Fin (k + 1) → Fin (p + 1) //
      OMA.S_oeis_a183634_c2.GoodArray n k p x} : ℤ) = OMA.S_oeis_a183634_c2.heSum n k p := by
  rw [card_good, OMA.S_oeis_a183634_c2.heSum, reidx, reidx, reidx]
  rcases p with _ | q
  · rw [card_Zset_zero, card_Mset]
    simp [T]
  · have h1 := card_Zset_succ n k q
    have h2 := card_Mset n k (q + 1)
    have h3 := card_Mset n k q
    have e : ((Zset n k (q + 1)).card : ℤ) = T n k (q + 2) - 2 * T n k (q + 1) + T n k q := by
      have := congrArg (fun z : ℕ => (z : ℤ)) h1
      push_cast at this
      linarith
    rw [e]
    simp only [T, show q + 1 - 1 = q by omega]
    push_cast
    congr 1; congr 1
    · refine sum_congr rfl fun a _ => ?_; ring
    · congr 1; refine sum_congr rfl fun a _ => ?_; ring
    · refine sum_congr rfl fun a _ => ?_; ring

end A183634Gen

namespace A183634Old
open OMA.S_oeis_a183634_c2
open Classical PowerSeries

def R (r : Fin 2 → Fin 4) : ℕ := r 0 + (r 1 : ℕ)
def V n (x : Fin (n + 1) → Fin 2 → Fin 4) := ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)
def T (s j : ℕ) := if j % 2 = 0 then s else 6 - s
def c t := Fintype.card {r : Fin 2 → Fin 4 // R r = t}

lemma L (r) : R r ≤ 6 := by unfold R; omega

lemma VI n x : V n x ↔ ∀ j : Fin (n + 1), R (x j) = T (R (x 0)) j := by
  refine ⟨fun h j => ?_, fun h i => ?_⟩
  · have : ∀ j (hj : j < n + 1), R (x ⟨j, hj⟩) = T (R (x 0)) j := by
      intro j; induction j with
      | zero => simp [T]
      | succ k ih =>
        intro hj; have := ih (by omega); have hb := h ⟨k, by omega⟩
        unfold BlockOK at hb; have := L (x 0); unfold T R at *; simp at hb ⊢
        split_ifs at * <;> omega
    exact this j j.2
  · have h1 := h i.castSucc; have h2 := h i.succ; have := L (x 0)
    unfold T at h1 h2; unfold BlockOK; unfold R at *
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; split_ifs at h1 h2 <;> omega

lemma F n s : Fintype.card {x : {x // V n x} // R (x.1 0) = s} = ∏ j : Fin (n + 1), c (T s j) := by
  exact (Fintype.card_congr (β := ∀ j : Fin (n + 1), {r // R r = T s j})
    { toFun := fun x j => ⟨x.1.1 j, by rw [(VI n _).1 x.1.2 j, x.2]⟩
      invFun := fun f => ⟨⟨fun j => (f j).1, (VI n _).2 fun j => by
        rw [(f j).2, (f 0).2]; simp [T]⟩, by simpa [T] using (f 0).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans Fintype.card_pi

lemma A n : a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n) := by
  have : a n = ∑ s ∈ Finset.range 7, c s ^ (n + 1) := by
    rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun x => R (x 0)) (t := Finset.range 7)]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have : ∀ j : Fin (n + 1), c (T s j) = c s := by
        intro j; unfold T; split_ifs; rfl
        exact (show ∀ s : Fin 7, c (6 - s.1) = c s by unfold c R; decide) ⟨s, hs⟩
      rw [show c s ^ (n + 1) = ∏ j : Fin (n + 1), c (T s j) by simp [this], ← F, Fintype.card_subtype, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1; ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h, e⟩ => ⟨⟨x, h⟩, e, rfl⟩, fun ⟨⟨y, h⟩, e, r⟩ => by subst r; exact ⟨h, e⟩⟩
    · intro x _; have := L (x 0); simp; omega
  rw [this]; simp [Finset.sum_range_succ, show c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3 ∧
    c 5 = 2 ∧ c 6 = 1 by unfold c R; decide]; ring

theorem sol :
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n)) := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => A n⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, A]; push_cast; ring
  · have Q n : (a n : ℚ) = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n) := by rw [A]; push_cast; ring
    set b : ℕ → ℚ := fun n => if n = 0 then 0 else (a n : ℚ) with hb
    unfold G; rw [eq_mul_inv_iff_mul_eq (by simp)]
    have hX (k n) : coeff n ((X : ℚ⟦X⟧) ^ k * mk b) = if k ≤ n then b (n - k) else 0 := by
      rw [coeff_X_pow_mul']; simp
    rw [show mk b * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : ℚ⟦X⟧) =
        mk b - C (10:ℚ) * (X ^ 1 * mk b) + C (35:ℚ) * (X ^ 2 * mk b) - C (50:ℚ) * (X ^ 3 * mk b)
          + C (24:ℚ) * (X ^ 4 * mk b) by simp only [map_ofNat]; ring,
      show (4 * X * (11 - 76 * X + 158 * X ^ 2 - 96 * X ^ 3) : ℚ⟦X⟧) =
        C (44:ℚ) * X ^ 1 - C (304:ℚ) * X ^ 2 + C (632:ℚ) * X ^ 3 - C (384:ℚ) * X ^ 4 by
          simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, hX, coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | m <;> simp [hb, Q] <;> ring

end A183634Old

theorem OMA.solution : type_of% @OMA.S_oeis_a183634_c2.main := by
  refine ⟨A183634Old.sol, A183634Gen.gen, fun n => ?_⟩
  rw [OMA.S_oeis_a183634_c2.a, ← A183634Gen.gen n 1 3]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    constructor
    · intro h i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simpa [OMA.S_oeis_a183634_c2.BlockOK] using h i
    · intro h i
      simpa [OMA.S_oeis_a183634_c2.GoodArray, OMA.S_oeis_a183634_c2.BlockOK] using h i 0)
