import OMAStatements.S_oeis_a212797_c2
import Mathlib

/-!
Proof for oeis-a212797-c2. Part (i) is the proof on upstream main (proofs/oeis-a212797.lean),
copied with the namespace renamed. Part (ii) counts spanning trees of C_2 X C_(k+1) column by
column: an edge set of the open ladder on columns 0..m-1 is recorded by which of its four corner
vertices it joins (one of 14 patterns), a finite table gives how the patterns change when a
column is added, the counts have closed forms in A001109, and the two wrap-around edges close
the ladder into C_2 X C_(k+1).
-/

namespace A212797P
open OMA.S_oeis_a212797_c2

variable {n : ℕ}

abbrev V (n : ℕ) := Fin 2 × Fin n

def Acyc (T : Finset (Edge n)) : Prop :=
  ∀ e ∈ T, ¬ Joined n (T.erase e) (ends n e).1 (ends n e).2

lemma adj_symm {T : Finset (Edge n)} {x y : V n} (h : Adj n T x y) : Adj n T y x := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, h.symm⟩

lemma J_symm {T : Finset (Edge n)} {x y : V n} (h : Joined n T x y) : Joined n T y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (adj_symm hst) ih

lemma J_trans {T : Finset (Edge n)} {x y z : V n} (h : Joined n T x y) (h' : Joined n T y z) :
    Joined n T x z := Relation.ReflTransGen.trans h h'

lemma J_refl {T : Finset (Edge n)} {x : V n} : Joined n T x x := Relation.ReflTransGen.refl

lemma J_mono {T T' : Finset (Edge n)} (hs : T ⊆ T') {x y : V n} (h : Joined n T x y) :
    Joined n T' x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨e, hs he, h⟩

lemma J_edge {T : Finset (Edge n)} {e : Edge n} (he : e ∈ T) :
    Joined n T (ends n e).1 (ends n e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

lemma J_insert {T : Finset (Edge n)} {e : Edge n} {x y : V n} :
    Joined n (insert e T) x y ↔ Joined n T x y ∨
      (Joined n T x (ends n e).1 ∧ Joined n T (ends n e).2 y) ∨
      (Joined n T x (ends n e).2 ∧ Joined n T (ends n e).1 y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl J_refl
    | @tail u w _ hst ih =>
      obtain ⟨f, hf, hfe⟩ := hst
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · rcases hfe with h | h <;>
          have k1 := congrArg Prod.fst h <;> have k2 := congrArg Prod.snd h <;>
          simp only at k1 k2 <;> rw [k1, k2] at ih ⊢
        · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨ih, J_refl⟩)
          · exact Or.inl (J_trans h1 (J_symm h2))
          · exact Or.inl h1
        · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨ih, J_refl⟩)
          · exact Or.inl h1
          · exact Or.inl (J_trans h1 (J_symm h2))
      · have hst : Joined n T u w := Relation.ReflTransGen.single ⟨f, hf, hfe⟩
        rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (J_trans ih hst)
        · exact Or.inr (Or.inl ⟨h1, J_trans h2 hst⟩)
        · exact Or.inr (Or.inr ⟨h1, J_trans h2 hst⟩)
  · have hs : T ⊆ insert e T := Finset.subset_insert _ _
    have he : Joined n (insert e T) (ends n e).1 (ends n e).2 := J_edge (Finset.mem_insert_self _ _)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact J_mono hs h
    · exact J_trans (J_mono hs h1) (J_trans he (J_mono hs h2))
    · exact J_trans (J_mono hs h1) (J_trans (J_symm he) (J_mono hs h2))

lemma acyc_mono {T T' : Finset (Edge n)} (hs : T ⊆ T') (h : Acyc T') : Acyc T := by
  intro f hf hj
  exact h f (hs hf) (J_mono (Finset.erase_subset_erase f hs) hj)

lemma acyc_insert {T : Finset (Edge n)} {e : Edge n} (he : e ∉ T) :
    Acyc (insert e T) ↔ Acyc T ∧ ¬ Joined n T (ends n e).1 (ends n e).2 := by
  constructor
  · intro h
    refine ⟨acyc_mono (Finset.subset_insert _ _) h, ?_⟩
    have := h e (Finset.mem_insert_self _ _)
    rwa [Finset.erase_insert he] at this
  · rintro ⟨h1, h2⟩ f hf hj
    rw [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · rw [Finset.erase_insert he] at hj; exact h2 hj
    · have hfe : f ≠ e := fun h => he (h ▸ hf)
      rw [Finset.erase_insert_of_ne (Ne.symm hfe), J_insert] at hj
      have hs : T.erase f ⊆ T := Finset.erase_subset _ _
      have hfT : Joined n T (ends n f).1 (ends n f).2 := J_edge hf
      rcases hj with hj | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact h1 f hf hj
      · exact h2 (J_trans (J_symm (J_mono hs k1)) (J_trans hfT (J_symm (J_mono hs k2))))
      · exact h2 (J_trans (J_mono hs k2) (J_trans (J_symm hfT) (J_mono hs k1)))

lemma J_isolated {T : Finset (Edge n)} {v w : V n}
    (h : ∀ e ∈ T, (ends n e).1 ≠ v ∧ (ends n e).2 ≠ v) (hj : Joined n T v w) : w = v := by
  induction hj with
  | refl => rfl
  | @tail u w _ hst ih =>
    subst ih
    obtain ⟨f, hf, hfe⟩ := hst
    rcases hfe with k | k
    · exact absurd (by rw [k]) (h f hf).1
    · exact absurd (by rw [k]) (h f hf).2

/-! Labelled vertices and their joinedness pattern. -/

def merge {r : ℕ} (f : Fin r → Fin r) (a b : Fin r) : Fin r → Fin r :=
  fun x => if f x = f b then f a else f x

def RepG {r : ℕ} (lab : Fin r → V n) (f : Fin r → Fin r) (T : Finset (Edge n)) : Prop :=
  ∀ x y, Joined n T (lab x) (lab y) ↔ f x = f y

def oins (bit : Bool) (e : Edge n) (T : Finset (Edge n)) : Finset (Edge n) :=
  if bit then insert e T else T

def ofn {r : ℕ} (bit : Bool) (f : Fin r → Fin r) (a b : Fin r) : Fin r → Fin r :=
  if bit then merge f a b else f

lemma opt_step {r : ℕ} {lab : Fin r → V n} {f : Fin r → Fin r} {T : Finset (Edge n)} {e : Edge n}
    {a b : Fin r} (he : ends n e = (lab a, lab b)) (heT : e ∉ T) (h : RepG lab f T) (bit : Bool) :
    RepG lab (ofn bit f a b) (oins bit e T) ∧
      (Acyc (oins bit e T) ↔ Acyc T ∧ (bit = false ∨ f a ≠ f b)) := by
  cases bit
  · simp [oins, ofn, h]
  · simp only [oins, ofn, if_true]
    unfold RepG at h
    refine ⟨?_, ?_⟩
    · intro x y
      rw [J_insert, he]
      simp only [h, merge]
      split_ifs <;> constructor <;> intro hh <;> simp only [Fin.ext_iff] at * <;> omega
    · rw [acyc_insert heT, he]; simp [h]

lemma reach_opt {r : ℕ} {lab : Fin r → V n} {T : Finset (Edge n)} {e : Edge n}
    {a b : Fin r} (he : ends n e = (lab a, lab b)) (bit : Bool) {v : V n}
    (hv : ∃ z, Joined n (oins bit e T) v (lab z)) : ∃ z, Joined n T v (lab z) := by
  obtain ⟨z, hz⟩ := hv
  cases bit
  · exact ⟨z, hz⟩
  · simp only [oins, if_true, J_insert, he] at hz
    rcases hz with hz | ⟨hz, _⟩ | ⟨hz, _⟩
    · exact ⟨z, hz⟩
    · exact ⟨a, hz⟩
    · exact ⟨b, hz⟩

end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

section ladder
variable {k : ℕ}

def col (k i : ℕ) : Fin (k+1) := ⟨min i k, by omega⟩
def vtx (k : ℕ) (s : Fin 2) (i : ℕ) : V (k+1) := (s, col k i)
def rung (k : ℕ) (c : Fin 2) (i : ℕ) : Edge (k+1) := Sum.inl (c, col k i)
def side (k : ℕ) (s : Fin 2) (i : ℕ) : Edge (k+1) := Sum.inr (s, col k i)

lemma col_val {i : ℕ} (h : i ≤ k) : (col k i).val = i := by simp [col]; omega

lemma ends_rung0 (i : ℕ) : ends (k+1) (rung k 0 i) = (vtx k 0 i, vtx k 1 i) := by
  simp [ends, rung, cycEnds, vtx]

lemma ends_rung1 (i : ℕ) : ends (k+1) (rung k 1 i) = (vtx k 1 i, vtx k 0 i) := by
  simp [ends, rung, cycEnds, vtx]

lemma ends_side (s : Fin 2) {i : ℕ} (h : i < k) :
    ends (k+1) (side k s i) = (vtx k s i, vtx k s (i+1)) := by
  simp only [ends, side, cycEnds, vtx, Prod.mk.injEq, true_and]
  apply Fin.ext
  rw [coe_finRotate_of_ne_last, col_val (by omega), col_val (by omega)]
  intro h'; have := congrArg Fin.val h'; rw [col_val (by omega)] at this; simp at this; omega

lemma ends_side_last (s : Fin 2) : ends (k+1) (side k s k) = (vtx k s k, vtx k s 0) := by
  simp only [ends, side, cycEnds, vtx, Prod.mk.injEq, true_and]
  have : col k k = Fin.last k := Fin.ext (by simp [col])
  rw [this, finRotate_last]; rfl

def inE (m : ℕ) : Edge (k+1) → Bool
  | Sum.inl (_, j) => decide (j.val < m)
  | Sum.inr (_, j) => decide (j.val + 1 < m)

def Em (k m : ℕ) : Finset (Edge (k+1)) := Finset.univ.filter (fun e => inE m e = true)

lemma ends_col_lt {m : ℕ} (hm : m ≤ k) {e : Edge (k+1)} (he : e ∈ Em k m) :
    (ends (k+1) e).1.2.val < m ∧ (ends (k+1) e).2.2.val < m := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases e with ⟨c, j⟩ | ⟨s, j⟩
  · simp only [inE, decide_eq_true_eq] at he
    simp [ends, he]
  · simp only [inE, decide_eq_true_eq] at he
    simp only [ends, cycEnds]
    refine ⟨by omega, ?_⟩
    rw [coe_finRotate_of_ne_last]; · omega
    intro h; have := congrArg Fin.val h; simp at this; omega

def lab4 (k m : ℕ) : Fin 4 → V (k+1) := ![vtx k 0 0, vtx k 1 0, vtx k 0 (m-1), vtx k 1 (m-1)]
def lab6 (k m : ℕ) : Fin 6 → V (k+1) :=
  ![vtx k 0 0, vtx k 1 0, vtx k 0 (m-1), vtx k 1 (m-1), vtx k 0 m, vtx k 1 m]
def newE (k m : ℕ) : Fin 4 → Edge (k+1) := ![side k 0 (m-1), side k 1 (m-1), rung k 0 m, rung k 1 m]
def srcs : Fin 4 → Fin 6 := ![2, 3, 4, 5]
def dsts : Fin 4 → Fin 6 := ![4, 5, 5, 4]
def pi4 : Fin 4 → Fin 6 := ![0, 1, 4, 5]

lemma ends_newE {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) (j : Fin 4) :
    ends (k+1) (newE k m j) = (lab6 k m (srcs j), lab6 k m (dsts j)) := by
  have h : m - 1 + 1 = m := by omega
  fin_cases j
  · simp [newE, lab6, srcs, dsts, ends_side 0 (show m - 1 < k by omega), h]
  · simp [newE, lab6, srcs, dsts, ends_side 1 (show m - 1 < k by omega), h]
  · simp [newE, lab6, srcs, dsts, ends_rung0]
  · simp [newE, lab6, srcs, dsts, ends_rung1]

lemma newE_notin {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) (j : Fin 4) : newE k m j ∉ Em k m := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j <;> simp [newE, side, rung, inE, col_val hm, col_val (show m - 1 ≤ k by omega)] <;> omega

lemma newE_mem {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) (j : Fin 4) : newE k m j ∈ Em k (m+1) := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j <;> simp [newE, side, rung, inE, col_val hm, col_val (show m - 1 ≤ k by omega)] <;> omega

lemma newE_inj {m : ℕ} {i j : Fin 4} (h : newE k m i = newE k m j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [newE, side, rung]

lemma Em_mono {m : ℕ} : Em k m ⊆ Em k (m+1) := by
  intro e he
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases e with ⟨c, j⟩ | ⟨s, j⟩ <;> simp_all [inE] <;> omega

lemma Em_succ {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {e : Edge (k+1)} (he : e ∈ Em k (m+1)) :
    e ∈ Em k m ∨ ∃ j, newE k m j = e := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases e with ⟨c, j⟩ | ⟨s, j⟩
  · simp only [inE, decide_eq_true_eq] at he ⊢
    by_cases h : j.val < m
    · exact Or.inl h
    · right
      have hj : col k m = j := Fin.ext (by rw [col_val hm]; omega)
      fin_cases c
      · exact ⟨2, by simp [newE, rung, hj]⟩
      · exact ⟨3, by simp [newE, rung, hj]⟩
  · simp only [inE, decide_eq_true_eq] at he ⊢
    by_cases h : j.val + 1 < m
    · exact Or.inl h
    · right
      have hj : col k (m-1) = j := Fin.ext (by rw [col_val (by omega)]; omega)
      fin_cases s
      · exact ⟨0, by simp [newE, side, hj]⟩
      · exact ⟨1, by simp [newE, side, hj]⟩

end ladder
end A212797P

namespace A212797P

def canon (g : Fin 4 → Fin 6) : Fin 4 → Fin 4 := fun x =>
  if g 0 = g x then 0 else if g 1 = g x then 1 else if g 2 = g x then 2 else 3

def f0 (q : Fin 4 → Fin 4) : Fin 6 → Fin 6 :=
  ![Fin.castLE (by norm_num) (q 0), Fin.castLE (by norm_num) (q 1),
    Fin.castLE (by norm_num) (q 2), Fin.castLE (by norm_num) (q 3), 4, 5]
def f1 (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Fin 6 → Fin 6 := ofn (b 0) (f0 q) 2 4
def f2 (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Fin 6 → Fin 6 := ofn (b 1) (f1 q b) 3 5
def f3 (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Fin 6 → Fin 6 := ofn (b 2) (f2 q b) 4 5
def f4 (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Fin 6 → Fin 6 := ofn (b 3) (f3 q b) 5 4

def okT (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Prop :=
  (b 0 = false ∨ f0 q 2 ≠ f0 q 4) ∧ (b 1 = false ∨ f1 q b 3 ≠ f1 q b 5) ∧
  (b 2 = false ∨ f2 q b 4 ≠ f2 q b 5) ∧ (b 3 = false ∨ f3 q b 5 ≠ f3 q b 4) ∧
  (∃ y, f4 q b 2 = f4 q b (pi4 y)) ∧ (∃ y, f4 q b 3 = f4 q b (pi4 y))

instance (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Decidable (okT q b) := by
  unfold okT; infer_instance

def trRaw (q : Fin 4 → Fin 4) (b : Fin 4 → Bool) : Option (Fin 4 → Fin 4) :=
  if okT q b then some (canon (f4 q b ∘ pi4)) else none

def g1 (q : Fin 4 → Fin 4) (b : Fin 2 → Bool) : Fin 4 → Fin 4 := ofn (b 0) q 2 0
def g2 (q : Fin 4 → Fin 4) (b : Fin 2 → Bool) : Fin 4 → Fin 4 := ofn (b 1) (g1 q b) 3 1

def okC (q : Fin 4 → Fin 4) (b : Fin 2 → Bool) : Prop :=
  (b 0 = false ∨ q 2 ≠ q 0) ∧ (b 1 = false ∨ g1 q b 3 ≠ g1 q b 1) ∧ ∀ x, g2 q b x = g2 q b 0

instance (q : Fin 4 → Fin 4) (b : Fin 2 → Bool) : Decidable (okC q b) := by
  unfold okC; infer_instance

def Lst : Fin 14 → Fin 4 → Fin 4 := ![![0, 0, 0, 0], ![0, 0, 0, 3], ![0, 0, 2, 0], ![0, 0, 2, 2], ![0, 0, 2, 3], ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 0, 3], ![0, 1, 1, 1], ![0, 1, 1, 3], ![0, 1, 2, 0], ![0, 1, 2, 1], ![0, 1, 2, 2], ![0, 1, 2, 3]]
def Mtab : Fin 14 → Fin 14 → ℕ := ![![5, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 2, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 5, 2, 2, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 5, 2], ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1]]
def wtab : Fin 14 → ℕ := ![1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma D1 : ∀ i b, ∀ q ∈ trRaw (Lst i) b, ∃ j, Lst j = q := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma D2 : ∀ i j, (∀ x y, Lst i x = Lst i y ↔ Lst j x = Lst j y) → i = j := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma D3 : ∀ i j, (Finset.univ.filter (fun b => trRaw (Lst j) b = some (Lst i))).card = Mtab i j := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma D4 : ∀ j, (Finset.univ.filter (fun b => okC (Lst j) b)).card = wtab j := by decide

end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

section step
variable {k : ℕ}

def Valid (k m : ℕ) (T : Finset (Edge (k+1))) : Prop :=
  T ⊆ Em k m ∧ Acyc T ∧ ∀ v : V (k+1), v.2.val < m → ∃ x, Joined (k+1) T v (lab4 k m x)

def Rep (k m : ℕ) (q : Fin 4 → Fin 4) (T : Finset (Edge (k+1))) : Prop := RepG (lab4 k m) q T

def U (k m : ℕ) (T : Finset (Edge (k+1))) (b : Fin 4 → Bool) : Finset (Edge (k+1)) :=
  oins (b 3) (newE k m 3) (oins (b 2) (newE k m 2) (oins (b 1) (newE k m 1) (oins (b 0) (newE k m 0) T)))

lemma mem_oins {n : ℕ} {bit : Bool} {e f : Edge n} {T : Finset (Edge n)} :
    e ∈ oins bit f T ↔ (bit = true ∧ e = f) ∨ e ∈ T := by
  cases bit <;> simp [oins]

lemma vtx_eq {s s' : Fin 2} {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    vtx k s i = vtx k s' j ↔ s = s' ∧ i = j := by
  simp only [vtx, Prod.mk.injEq, Fin.ext_iff, col_val hi, col_val hj]

lemma vtx_col {s : Fin 2} {i : ℕ} (hi : i ≤ k) : (vtx k s i).2.val = i := col_val hi

lemma iso {m : ℕ} (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m) (s : Fin 2)
    (w : V (k+1)) : Joined (k+1) T (vtx k s m) w ↔ w = vtx k s m := by
  constructor
  · apply J_isolated
    intro e he
    have := ends_col_lt hm (hT he)
    constructor <;> intro h <;> rw [h, vtx_col hm] at this <;> omega
  · rintro rfl; exact J_refl

lemma iso' {m : ℕ} (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m) (s : Fin 2)
    (w : V (k+1)) : Joined (k+1) T w (vtx k s m) ↔ w = vtx k s m :=
  ⟨fun h => (iso hm hT s w).1 (J_symm h), fun h => h ▸ J_refl⟩

lemma lab6_low {m : ℕ} (x : Fin 4) : lab6 k m (Fin.castLE (by norm_num) x) = lab4 k m x := by
  fin_cases x <;> rfl

lemma f0_low (q : Fin 4 → Fin 4) (x : Fin 4) :
    f0 q (Fin.castLE (by norm_num) x) = Fin.castLE (by norm_num) (q x) := by
  fin_cases x <;> rfl

lemma rep6_init {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m)
    {q : Fin 4 → Fin 4} (hr : Rep k m q T) : RepG (lab6 k m) (f0 q) T := by
  unfold Rep RepG at hr
  have hq := fun x => (q x).isLt
  have h1 : m - 1 ≤ k := by omega
  have hx : ∀ x : Fin 6, (∃ x' : Fin 4, x = Fin.castLE (by norm_num) x') ∨ x = 4 ∨ x = 5 := by
    decide
  have hne : ∀ (x' : Fin 4) (s : Fin 2), lab4 k m x' ≠ vtx k s m := by
    intro x' s h; have := congrArg (fun v => v.2.val) h
    fin_cases x' <;> simp [lab4, vtx_col hm, vtx_col h1, vtx_col (Nat.zero_le k)] at this <;> omega
  have hf4 : ∀ x' : Fin 4, f0 q (Fin.castLE (by norm_num) x') ≠ 4 ∧ f0 q (Fin.castLE (by norm_num) x') ≠ 5 := by
    intro x'; rw [f0_low]; simp only [ne_eq, Fin.ext_iff, Fin.val_castLE]; have := hq x'; constructor <;> simp <;> omega
  have l4 : lab6 k m 4 = vtx k 0 m := rfl
  have l5 : lab6 k m 5 = vtx k 1 m := rfl
  have f4e : f0 q 4 = 4 := rfl
  have f5e : f0 q 5 = 5 := rfl
  intro x y
  obtain ⟨x', rfl⟩ | rfl | rfl := hx x <;> obtain ⟨y', rfl⟩ | rfl | rfl := hx y
  · rw [lab6_low, lab6_low, f0_low, f0_low, hr]; simp [Fin.ext_iff]
  · rw [lab6_low, l4, iso' hm hT, f4e]; simp [hne, (hf4 x').1]
  · rw [lab6_low, l5, iso' hm hT, f5e]; simp [hne, (hf4 x').2]
  · rw [lab6_low, l4, iso hm hT, f4e]; simp [hne, Ne.symm (hf4 y').1]
  · exact iff_of_true J_refl rfl
  · rw [l4, l5, iso hm hT, f4e, f5e]; simp [vtx]
  · rw [lab6_low, l5, iso hm hT, f5e]; simp [hne, Ne.symm (hf4 y').2]
  · rw [l4, l5, iso hm hT, f4e, f5e]; simp [vtx]
  · exact iff_of_true J_refl rfl

lemma lab6_pi {m : ℕ} (x : Fin 4) : lab6 k m (pi4 x) = lab4 k (m+1) x := by
  fin_cases x <;> simp [lab6, lab4, pi4]

lemma chain {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m)
    {q : Fin 4 → Fin 4} (h0 : RepG (lab6 k m) (f0 q) T) (b : Fin 4 → Bool) :
    RepG (lab6 k m) (f4 q b) (U k m T b) ∧
      (Acyc (U k m T b) ↔ Acyc T ∧ ((b 0 = false ∨ f0 q 2 ≠ f0 q 4) ∧ (b 1 = false ∨ f1 q b 3 ≠ f1 q b 5) ∧
        (b 2 = false ∨ f2 q b 4 ≠ f2 q b 5) ∧ (b 3 = false ∨ f3 q b 5 ≠ f3 q b 4))) := by
  have e0 : ends (k+1) (newE k m 0) = (lab6 k m 2, lab6 k m 4) := ends_newE hm1 hm 0
  have e1 : ends (k+1) (newE k m 1) = (lab6 k m 3, lab6 k m 5) := ends_newE hm1 hm 1
  have e2 : ends (k+1) (newE k m 2) = (lab6 k m 4, lab6 k m 5) := ends_newE hm1 hm 2
  have e3 : ends (k+1) (newE k m 3) = (lab6 k m 5, lab6 k m 4) := ends_newE hm1 hm 3
  have nin : ∀ j, newE k m j ∉ T := fun j h => newE_notin hm1 hm j (hT h)
  have ne : ∀ i j : Fin 4, i ≠ j → newE k m i ≠ newE k m j := fun i j h h' => h (newE_inj h')
  have s0 := opt_step e0 (nin 0) h0 (b 0)
  have s1 := opt_step e1 (by simp [mem_oins, nin 1, ne 1 0]) s0.1 (b 1)
  have s2 := opt_step e2 (by simp [mem_oins, nin 2, ne 2 0, ne 2 1]) s1.1 (b 2)
  have s3 := opt_step e3 (by simp [mem_oins, nin 3, ne 3 0, ne 3 1, ne 3 2]) s2.1 (b 3)
  refine ⟨s3.1, ?_⟩
  unfold U
  rw [s3.2, s2.2, s1.2, s0.2]
  simp only [and_assoc]
  exact Iff.rfl

lemma reach_chain {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (b : Fin 4 → Bool)
    {v : V (k+1)} (h : ∃ z, Joined (k+1) (U k m T b) v (lab6 k m z)) :
    ∃ z, Joined (k+1) T v (lab6 k m z) := by
  have e0 : ends (k+1) (newE k m 0) = (lab6 k m 2, lab6 k m 4) := ends_newE hm1 hm 0
  have e1 : ends (k+1) (newE k m 1) = (lab6 k m 3, lab6 k m 5) := ends_newE hm1 hm 1
  have e2 : ends (k+1) (newE k m 2) = (lab6 k m 4, lab6 k m 5) := ends_newE hm1 hm 2
  have e3 : ends (k+1) (newE k m 3) = (lab6 k m 5, lab6 k m 4) := ends_newE hm1 hm 3
  exact reach_opt e0 _ (reach_opt e1 _ (reach_opt e2 _ (reach_opt e3 _ h)))

lemma canon_spec (g : Fin 4 → Fin 6) (x : Fin 4) : g (canon g x) = g x := by
  unfold canon
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · fin_cases x <;> simp_all

lemma canon_eq (g : Fin 4 → Fin 6) (x y : Fin 4) : canon g x = canon g y ↔ g x = g y := by
  constructor
  · intro h; rw [← canon_spec g x, h, canon_spec g y]
  · intro h; unfold canon; rw [h]

end step
end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

section step2
variable {k : ℕ}

lemma hx6 : ∀ x : Fin 6, (∃ x' : Fin 4, x = Fin.castLE (by norm_num) x') ∨ x = 4 ∨ x = 5 := by
  decide

lemma sub_oins {n : ℕ} (bit : Bool) (e : Edge n) (T : Finset (Edge n)) : T ⊆ oins bit e T := by
  cases bit
  · exact subset_rfl
  · exact Finset.subset_insert _ _

lemma sub_U (m : ℕ) (T : Finset (Edge (k+1))) (b : Fin 4 → Bool) : T ⊆ U k m T b :=
  ((((sub_oins _ _ _).trans (sub_oins _ _ _)).trans (sub_oins _ _ _)).trans (sub_oins _ _ _))

lemma mem_U {m : ℕ} {T : Finset (Edge (k+1))} {b : Fin 4 → Bool} {e : Edge (k+1)} :
    e ∈ U k m T b ↔ e ∈ T ∨ ∃ j, b j = true ∧ e = newE k m j := by
  unfold U
  simp only [mem_oins]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | h)
    · exact Or.inr ⟨3, h, rfl⟩
    · exact Or.inr ⟨2, h, rfl⟩
    · exact Or.inr ⟨1, h, rfl⟩
    · exact Or.inr ⟨0, h, rfl⟩
    · exact Or.inl h
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · fin_cases j <;> simp_all

lemma vtx_of {m : ℕ} (hm : m ≤ k) (v : V (k+1)) (h : v.2.val = m) : v = vtx k v.1 m := by
  obtain ⟨s, j⟩ := v
  simp only [vtx, Prod.mk.injEq, true_and]
  exact Fin.ext (by rw [col_val hm]; exact h)

lemma step_fwd {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} {q q' : Fin 4 → Fin 4}
    {b : Fin 4 → Bool} (hv : Valid k m T) (hr : Rep k m q T) (ht : trRaw q b = some q') :
    Valid k (m+1) (U k m T b) ∧ Rep k (m+1) q' (U k m T b) := by
  obtain ⟨hT, hA, hV⟩ := hv
  have h0 := rep6_init hm1 hm hT hr
  obtain ⟨hR, hAc⟩ := chain hm1 hm hT h0 b
  unfold trRaw at ht
  split_ifs at ht with hok
  cases ht
  obtain ⟨o0, o1, o2, o3, r2, r3⟩ := hok
  refine ⟨⟨?_, hAc.2 ⟨hA, o0, o1, o2, o3⟩, ?_⟩, ?_⟩
  · intro e he
    rcases mem_U.1 he with h | ⟨j, _, rfl⟩
    · exact Em_mono (hT h)
    · exact newE_mem hm1 hm j
  · intro v hv
    by_cases hvm : v.2.val < m
    · obtain ⟨x, hx⟩ := hV v hvm
      have hxU : Joined (k+1) (U k m T b) v (lab6 k m (Fin.castLE (by norm_num) x)) := by
        rw [lab6_low]; exact J_mono (sub_U m T b) hx
      have : ∃ y, f4 q b (Fin.castLE (by norm_num) x) = f4 q b (pi4 y) := by
        fin_cases x
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact r2
        · exact r3
      obtain ⟨y, hy⟩ := this
      exact ⟨y, J_trans hxU (by rw [← lab6_pi]; exact (hR _ _).2 hy)⟩
    · have hv' := vtx_of hm v (by omega)
      rw [hv']
      have : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases this with h | h <;> rw [h]
      · exact ⟨2, by simp [lab4]; exact J_refl⟩
      · exact ⟨3, by simp [lab4]; exact J_refl⟩
  · intro x y
    rw [← lab6_pi, ← lab6_pi, hR, canon_eq]
    rfl

lemma step_bwd1 {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} {b : Fin 4 → Bool}
    (hT : T ⊆ Em k m) (hv : Valid k (m+1) (U k m T b)) : Valid k m T := by
  refine ⟨hT, acyc_mono (sub_U m T b) hv.2.1, fun v hvm => ?_⟩
  obtain ⟨x, hx⟩ := hv.2.2 v (by omega)
  have : ∃ z, Joined (k+1) (U k m T b) v (lab6 k m z) := ⟨pi4 x, by rw [lab6_pi]; exact hx⟩
  obtain ⟨z, hz⟩ := reach_chain hm1 hm b this
  rcases hx6 z with ⟨z', rfl⟩ | rfl | rfl
  · exact ⟨z', by rwa [lab6_low] at hz⟩
  · have := (iso' hm hT 0 v).1 hz
    rw [this, vtx_col hm] at hvm; omega
  · have := (iso' hm hT 1 v).1 hz
    rw [this, vtx_col hm] at hvm; omega

lemma step_bwd2 {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} {q : Fin 4 → Fin 4}
    {b : Fin 4 → Bool} (hT : T ⊆ Em k m) (hr : Rep k m q T) (hv : Valid k (m+1) (U k m T b)) :
    ∃ q', trRaw q b = some q' ∧ Rep k (m+1) q' (U k m T b) := by
  have h0 := rep6_init hm1 hm hT hr
  obtain ⟨hR, hAc⟩ := chain hm1 hm hT h0 b
  obtain ⟨_, o0, o1, o2, o3⟩ := hAc.1 hv.2.1
  have r : ∀ z : Fin 6, (lab6 k m z).2.val < m + 1 → ∃ y, f4 q b z = f4 q b (pi4 y) := by
    intro z hz
    obtain ⟨y, hy⟩ := hv.2.2 _ hz
    rw [← lab6_pi, hR] at hy
    exact ⟨y, hy⟩
  have r2 := r 2 (by simp [lab6, vtx_col (show m - 1 ≤ k by omega)])
  have r3 := r 3 (by simp [lab6, vtx_col (show m - 1 ≤ k by omega)])
  refine ⟨canon (f4 q b ∘ pi4), ?_, ?_⟩
  · unfold trRaw; rw [if_pos ⟨o0, o1, o2, o3, r2, r3⟩]
  · intro x y
    rw [← lab6_pi, ← lab6_pi, hR, canon_eq]
    rfl

end step2
end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

section count
variable {k : ℕ}

noncomputable def X (k m : ℕ) (i : Fin 14) : Finset (Finset (Edge (k+1))) := by
  classical exact (Em k m).powerset.filter (fun T => Valid k m T ∧ Rep k m (Lst i) T)

noncomputable def N (k m : ℕ) (i : Fin 14) : ℕ := (X k m i).card

lemma mem_X {m : ℕ} {i : Fin 14} {T : Finset (Edge (k+1))} :
    T ∈ X k m i ↔ Valid k m T ∧ Rep k m (Lst i) T := by
  classical
  simp only [X, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

lemma rep_uniq {m : ℕ} {i j : Fin 14} {T : Finset (Edge (k+1))} (hi : Rep k m (Lst i) T)
    (hj : Rep k m (Lst j) T) : i = j :=
  D2 i j (fun x y => (hi x y).symm.trans (hj x y))

lemma U_new {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m)
    (b : Fin 4 → Bool) (j : Fin 4) : newE k m j ∈ U k m T b ↔ b j = true := by
  rw [mem_U]
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · exact absurd (hT h) (newE_notin hm1 hm j)
    · rwa [newE_inj h]
  · intro h; exact Or.inr ⟨j, h, rfl⟩

lemma U_old {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k m)
    (b : Fin 4 → Bool) (e : Edge (k+1)) : (e ∈ U k m T b ∧ e ∈ Em k m) ↔ e ∈ T := by
  rw [mem_U]
  constructor
  · rintro ⟨h | ⟨j, _, rfl⟩, h'⟩
    · exact h
    · exact absurd h' (newE_notin hm1 hm j)
  · intro h; exact ⟨Or.inl h, hT h⟩

lemma decomp {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) {T : Finset (Edge (k+1))} (hT : T ⊆ Em k (m+1)) :
    T = U k m (T.filter (fun e => e ∈ Em k m)) (fun j => decide (newE k m j ∈ T)) := by
  ext e
  rw [mem_U]
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    rcases Em_succ hm1 hm (hT h) with h' | ⟨j, rfl⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨j, h, rfl⟩
  · rintro (⟨h, _⟩ | ⟨j, h, rfl⟩) <;> exact h

lemma filter_sub {m : ℕ} (T : Finset (Edge (k+1))) : T.filter (fun e => e ∈ Em k m) ⊆ Em k m :=
  fun e he => (Finset.mem_filter.1 he).2

lemma sub_pair {α : Type} [DecidableEq α] {a b : α} {T : Finset α} (h : T ⊆ {a, b}) :
    T = ∅ ∨ T = {a} ∨ T = {b} ∨ T = {a, b} := by
  have hm : ∀ e ∈ T, e = a ∨ e = b := fun e he => by simpa using h he
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
  · right; right; right; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hm e
    · rintro (rfl | rfl) <;> assumption
  · right; left; ext e; simp only [Finset.mem_singleton]
    constructor
    · intro he; rcases hm e he with rfl | rfl; · rfl
      · exact absurd he hb
    · rintro rfl; exact ha
  · right; right; left; ext e; simp only [Finset.mem_singleton]
    constructor
    · intro he; rcases hm e he with rfl | rfl
      · exact absurd he ha
      · rfl
    · rintro rfl; exact hb
  · left; ext e; simp only [Finset.notMem_empty, iff_false]
    intro he; rcases hm e he with rfl | rfl
    · exact ha he
    · exact hb he

lemma Em_one : Em k 1 = {rung k 0 0, rung k 1 0} := by
  ext e
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases e with ⟨c, j⟩ | ⟨s, j⟩
  · simp only [inE, decide_eq_true_eq, rung, Sum.inl.injEq, Prod.mk.injEq]
    have : col k 0 = 0 := Fin.ext (by simp [col])
    rw [this]
    constructor
    · intro h; have hj : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hj; fin_cases c <;> simp
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> simp
  · simp [inE, rung]

lemma J_empty {x y : V (k+1)} : Joined (k+1) ∅ x y ↔ x = y := by
  constructor
  · intro h; exact (J_isolated (by simp) h).symm
  · rintro rfl; exact J_refl

lemma J_r {c : Fin 2} (s s' : Fin 2) : Joined (k+1) {rung k c 0} (vtx k s 0) (vtx k s' 0) := by
  have h : Joined (k+1) {rung k c 0} (vtx k 0 0) (vtx k 1 0) := by
    fin_cases c
    · have := J_edge (Finset.mem_singleton_self (rung k 0 0)); rwa [ends_rung0] at this
    · have := J_edge (Finset.mem_singleton_self (rung k 1 0)); rw [ends_rung1] at this
      exact J_symm this
  fin_cases s <;> fin_cases s'
  · exact J_refl
  · exact h
  · exact J_symm h
  · exact J_refl

lemma lab4_one (x : Fin 4) : lab4 k 1 x = vtx k (if x.val % 2 = 0 then 0 else 1) 0 := by
  fin_cases x <;> rfl

lemma v_one (v : V (k+1)) (h : v.2.val < 1) : v = vtx k v.1 0 := vtx_of (Nat.zero_le k) v (by omega)

lemma valid_one_r (c : Fin 2) : Valid k 1 {rung k c 0} ∧ Rep k 1 (Lst 0) {rung k c 0} := by
  have hc : c = 0 ∨ c = 1 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Em_one]; rcases hc with rfl | rfl <;> simp
  · intro e he
    rw [Finset.mem_singleton] at he; subst he
    rw [Finset.erase_singleton, J_empty]
    rcases hc with rfl | rfl
    · rw [ends_rung0]; simp [vtx]
    · rw [ends_rung1]; simp [vtx]
  · intro v hv
    refine ⟨0, ?_⟩
    rw [v_one v hv, lab4_one]; exact J_r _ _
  · intro x y
    rw [lab4_one, lab4_one]
    simp only [J_r, true_iff]
    fin_cases x <;> fin_cases y <;> rfl

lemma valid_one_e : Valid k 1 ∅ ∧ Rep k 1 (Lst 6) ∅ := by
  refine ⟨⟨by simp, by simp [Acyc], ?_⟩, ?_⟩
  · intro v hv
    have : v.1 = 0 ∨ v.1 = 1 := by omega
    rcases this with h | h
    · exact ⟨0, by rw [v_one v hv, h]; exact J_refl⟩
    · exact ⟨1, by rw [v_one v hv, h]; exact J_refl⟩
  · intro x y
    rw [J_empty, lab4_one, lab4_one]
    fin_cases x <;> fin_cases y <;> simp [vtx, Lst]

lemma not_acyc_two : ¬ Acyc ({rung k 0 0, rung k 1 0} : Finset (Edge (k+1))) := by
  intro h
  have := h (rung k 1 0) (by simp)
  apply this
  have hne : rung k 0 0 ≠ rung k 1 0 := by simp [rung]
  rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton, ends_rung1]
  exact J_r _ _

lemma X_one (i : Fin 14) (T : Finset (Edge (k+1))) :
    T ∈ X k 1 i ↔ (T = ∅ ∧ i = 6) ∨ (T = {rung k 0 0} ∧ i = 0) ∨ (T = {rung k 1 0} ∧ i = 0) := by
  rw [mem_X]
  constructor
  · rintro ⟨hv, hr⟩
    have hT := hv.1
    rw [Em_one] at hT
    rcases sub_pair hT with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rep_uniq hr valid_one_e.2⟩
    · exact Or.inr (Or.inl ⟨rfl, rep_uniq hr (valid_one_r 0).2⟩)
    · exact Or.inr (Or.inr ⟨rfl, rep_uniq hr (valid_one_r 1).2⟩)
    · exact absurd hv.2.1 not_acyc_two
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact valid_one_e
    · exact valid_one_r 0
    · exact valid_one_r 1

lemma N_one (i : Fin 14) : N k 1 i = if i = 0 then 2 else if i = 6 then 1 else 0 := by
  classical
  unfold N
  split_ifs with h0 h6
  · subst h0
    have : X k 1 0 = {{rung k 0 0}, {rung k 1 0}} := by
      ext T; rw [X_one]; simp
    rw [this, Finset.card_pair]
    intro h; have := Finset.singleton_injective h; simp [rung] at this
  · subst h6
    have : X k 1 6 = {∅} := by
      ext T; rw [X_one]; simp
    rw [this, Finset.card_singleton]
  · rw [Finset.card_eq_zero]
    ext T; rw [X_one]; simp [h0, h6]

lemma cover : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ T : Finset (Edge (k+1)), Valid k m T →
    ∃ i, Rep k m (Lst i) T := by
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _ T hv
    have hT := hv.1
    rw [Em_one] at hT
    rcases sub_pair hT with rfl | rfl | rfl | rfl
    · exact ⟨6, valid_one_e.2⟩
    · exact ⟨0, (valid_one_r 0).2⟩
    · exact ⟨0, (valid_one_r 1).2⟩
    · exact absurd hv.2.1 not_acyc_two
  | succ m hm1 ih =>
    intro hm T hv
    have hm' : m ≤ k := by omega
    have hT' := filter_sub (m := m) T
    have hd := decomp hm1 hm' hv.1
    rw [hd] at hv ⊢
    have hv' := step_bwd1 hm1 hm' hT' hv
    obtain ⟨i, hi⟩ := ih (by omega) _ hv'
    obtain ⟨q', hq', hr'⟩ := step_bwd2 hm1 hm' hT' hi hv
    obtain ⟨j, rfl⟩ := D1 i _ q' hq'
    exact ⟨j, hr'⟩

lemma count_step {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) (i' : Fin 14) :
    N k (m+1) i' = ∑ b : Fin 4 → Bool,
      ∑ i ∈ Finset.univ.filter (fun i => trRaw (Lst i) b = some (Lst i')), N k m i := by
  classical
  let Y := Finset.univ.sigma (fun b : Fin 4 → Bool =>
    (Finset.univ.filter (fun i => trRaw (Lst i) b = some (Lst i'))).biUnion (X k m))
  have hY : X k (m+1) i' = Y.image (fun p => U k m p.2 p.1) := by
    ext T
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_filter, Y, mem_X]
    constructor
    · rintro ⟨hv, hr⟩
      have hT' := filter_sub (m := m) T
      have hd := decomp hm1 hm hv.1
      rw [hd] at hv hr
      have hv' := step_bwd1 hm1 hm hT' hv
      obtain ⟨i, hi⟩ := cover m hm1 (by omega) _ hv'
      obtain ⟨q', hq', hr'⟩ := step_bwd2 hm1 hm hT' hi hv
      obtain ⟨j, rfl⟩ := D1 i _ q' hq'
      have := rep_uniq (m := m+1) hr hr'
      subst this
      exact ⟨⟨_, _⟩, ⟨i, hq', hv', hi⟩, hd.symm⟩
    · rintro ⟨⟨b, T'⟩, ⟨i, hq, hv, hi⟩, rfl⟩
      exact step_fwd hm1 hm hv hi hq
  have hinj : Set.InjOn (fun p : (_ : Fin 4 → Bool) × Finset (Edge (k+1)) => U k m p.2 p.1) Y := by
    rintro ⟨b1, T1⟩ h1 ⟨b2, T2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [Y, Finset.mem_sigma, Finset.mem_biUnion] at h1 h2
    obtain ⟨-, i1, -, h1'⟩ := h1
    obtain ⟨-, i2, -, h2'⟩ := h2
    have hv1 := (mem_X.1 h1').1
    have hv2 := (mem_X.1 h2').1
    simp only at heq
    have hb : b1 = b2 := by
      funext j
      have e1 := U_new hm1 hm hv1.1 b1 j
      have e2 := U_new hm1 hm hv2.1 b2 j
      rw [heq] at e1
      exact Bool.eq_iff_iff.2 (e1.symm.trans e2)
    subst hb
    have hT : T1 = T2 := by
      ext e
      rw [← U_old hm1 hm hv1.1 b1 e, ← U_old hm1 hm hv2.1 b1 e, heq]
    rw [hT]
  rw [N, hY, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_biUnion]
  · rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro T hi hj
    rw [mem_X] at hi hj
    exact hij (rep_uniq hi.2 hj.2)

lemma count_step' {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) (i' : Fin 14) :
    N k (m+1) i' = ∑ i, Mtab i' i * N k m i := by
  classical
  rw [count_step hm1 hm]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, ← D3 i' i]

end count
end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

section close
variable {k : ℕ}

def wE (k : ℕ) : Fin 2 → Edge (k+1) := ![side k 0 k, side k 1 k]

def Uc (k : ℕ) (T : Finset (Edge (k+1))) (b : Fin 2 → Bool) : Finset (Edge (k+1)) :=
  oins (b 1) (wE k 1) (oins (b 0) (wE k 0) T)

lemma ends_wE0 : ends (k+1) (wE k 0) = (lab4 k (k+1) 2, lab4 k (k+1) 0) := by
  simp [wE, lab4, ends_side_last]
lemma ends_wE1 : ends (k+1) (wE k 1) = (lab4 k (k+1) 3, lab4 k (k+1) 1) := by
  simp [wE, lab4, ends_side_last]

lemma wE_notin (j : Fin 2) : wE k j ∉ Em k (k+1) := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j <;> simp [wE, side, inE, col_val (le_refl k)]

lemma wE_inj {i j : Fin 2} (h : wE k i = wE k j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [wE, side]

lemma Em_full (e : Edge (k+1)) : e ∈ Em k (k+1) ∨ ∃ j, wE k j = e := by
  simp only [Em, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases e with ⟨c, j⟩ | ⟨s, j⟩
  · left; simp only [inE, decide_eq_true_eq]; exact j.isLt
  · simp only [inE, decide_eq_true_eq]
    by_cases h : j.val + 1 < k + 1
    · exact Or.inl h
    · right
      have hj : col k k = j := Fin.ext (by rw [col_val (le_refl k)]; omega)
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨0, by simp [wE, side, hj]⟩
      · exact ⟨1, by simp [wE, side, hj]⟩

lemma mem_Uc {T : Finset (Edge (k+1))} {b : Fin 2 → Bool} {e : Edge (k+1)} :
    e ∈ Uc k T b ↔ e ∈ T ∨ ∃ j, b j = true ∧ e = wE k j := by
  unfold Uc
  simp only [mem_oins]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | h)
    · exact Or.inr ⟨1, h, rfl⟩
    · exact Or.inr ⟨0, h, rfl⟩
    · exact Or.inl h
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr h)
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp_all

lemma sub_Uc (T : Finset (Edge (k+1))) (b : Fin 2 → Bool) : T ⊆ Uc k T b :=
  (sub_oins _ _ _).trans (sub_oins _ _ _)

lemma chainC {T : Finset (Edge (k+1))} (hT : T ⊆ Em k (k+1)) {q : Fin 4 → Fin 4}
    (hr : Rep k (k+1) q T) (b : Fin 2 → Bool) :
    RepG (lab4 k (k+1)) (g2 q b) (Uc k T b) ∧
      (Acyc (Uc k T b) ↔ Acyc T ∧ ((b 0 = false ∨ q 2 ≠ q 0) ∧ (b 1 = false ∨ g1 q b 3 ≠ g1 q b 1))) := by
  have nin : ∀ j, wE k j ∉ T := fun j h => wE_notin j (hT h)
  have s0 := opt_step ends_wE0 (nin 0) hr (b 0)
  have s1 := opt_step ends_wE1 (by
    simp only [mem_oins, not_or, not_and]
    exact ⟨fun _ h => absurd (wE_inj h) (by decide), nin 1⟩) s0.1 (b 1)
  refine ⟨s1.1, ?_⟩
  unfold Uc
  rw [s1.2, s0.2]
  simp only [and_assoc]
  exact Iff.rfl

lemma tree_iff {T : Finset (Edge (k+1))} (hT : T ⊆ Em k (k+1)) {q : Fin 4 → Fin 4}
    (hr : Rep k (k+1) q T) (b : Fin 2 → Bool) :
    IsSpanningTree (k+1) (Uc k T b) ↔ Valid k (k+1) T ∧ okC q b := by
  obtain ⟨hR, hA⟩ := chainC hT hr b
  constructor
  · rintro ⟨hc, ha⟩
    obtain ⟨hAT, o0, o1⟩ := hA.1 ha
    refine ⟨⟨hT, hAT, fun v _ => ?_⟩, o0, o1, fun x => (hR x 0).1 (hc _ _)⟩
    have h1 : ∃ z, Joined (k+1) (Uc k T b) v (lab4 k (k+1) z) := ⟨0, hc _ _⟩
    exact reach_opt ends_wE0 _ (reach_opt ends_wE1 _ h1)
  · rintro ⟨⟨-, hAT, hV⟩, o0, o1, hall⟩
    refine ⟨fun x y => ?_, hA.2 ⟨hAT, o0, o1⟩⟩
    obtain ⟨a, ha⟩ := hV x (x.2.isLt)
    obtain ⟨a', ha'⟩ := hV y (y.2.isLt)
    have hs := sub_Uc T b
    refine J_trans (J_mono hs ha) (J_trans ?_ (J_symm (J_mono hs ha')))
    exact (hR a a').2 ((hall a).trans (hall a').symm)

open scoped Classical in
lemma count_close : (Finset.univ.filter (fun T => IsSpanningTree (k+1) T)).card =
    ∑ i, wtab i * N k (k+1) i := by
  classical
  let Y := Finset.univ.sigma (fun b : Fin 2 → Bool =>
    (Finset.univ.filter (fun i => okC (Lst i) b)).biUnion (X k (k+1)))
  have hdec : ∀ T : Finset (Edge (k+1)),
      T = Uc k (T.filter (fun e => e ∈ Em k (k+1))) (fun j => decide (wE k j ∈ T)) := by
    intro T
    ext e
    rw [mem_Uc]
    simp only [Finset.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      rcases Em_full e with h' | ⟨j, rfl⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨j, h, rfl⟩
    · rintro (⟨h, _⟩ | ⟨j, h, rfl⟩) <;> exact h
  have hY : Finset.univ.filter (fun T => IsSpanningTree (k+1) T) = Y.image (fun p => Uc k p.2 p.1) := by
    ext T
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_filter, Y, mem_X]
    constructor
    · intro ht
      have hT' := filter_sub (m := k+1) T
      have hd := hdec T
      rw [hd] at ht
      -- validity of the forest part, via any representative
      have hv : Valid k (k+1) (T.filter (fun e => e ∈ Em k (k+1))) := by
        refine ⟨hT', acyc_mono (sub_Uc _ _) ht.2, fun v _ => ?_⟩
        have h1 : ∃ z, Joined (k+1) (Uc k _ _) v (lab4 k (k+1) z) := ⟨0, ht.1 _ _⟩
        exact reach_opt ends_wE0 _ (reach_opt ends_wE1 _ h1)
      obtain ⟨i, hi⟩ := cover (k+1) (by omega) le_rfl _ hv
      have := (tree_iff hT' hi _).1 ht
      exact ⟨⟨_, _⟩, ⟨i, this.2, hv, hi⟩, hd.symm⟩
    · rintro ⟨⟨b, T'⟩, ⟨i, hq, hv, hi⟩, rfl⟩
      exact (tree_iff hv.1 hi b).2 ⟨hv, hq⟩
  have hinj : Set.InjOn (fun p : (_ : Fin 2 → Bool) × Finset (Edge (k+1)) => Uc k p.2 p.1) Y := by
    rintro ⟨b1, T1⟩ h1 ⟨b2, T2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [Y, Finset.mem_sigma, Finset.mem_biUnion] at h1 h2
    obtain ⟨-, i1, -, h1'⟩ := h1
    obtain ⟨-, i2, -, h2'⟩ := h2
    have hv1 := (mem_X.1 h1').1.1
    have hv2 := (mem_X.1 h2').1.1
    simp only at heq
    have hnew : ∀ (T : Finset (Edge (k+1))) (hT : T ⊆ Em k (k+1)) b j,
        wE k j ∈ Uc k T b ↔ b j = true := by
      intro T hT b j
      rw [mem_Uc]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact absurd (hT h) (wE_notin j)
        · rwa [wE_inj h]
      · intro h; exact Or.inr ⟨j, h, rfl⟩
    have hold : ∀ (T : Finset (Edge (k+1))) (hT : T ⊆ Em k (k+1)) b e,
        (e ∈ Uc k T b ∧ e ∈ Em k (k+1)) ↔ e ∈ T := by
      intro T hT b e
      rw [mem_Uc]
      constructor
      · rintro ⟨h | ⟨j, _, rfl⟩, h'⟩
        · exact h
        · exact absurd h' (wE_notin j)
      · intro h; exact ⟨Or.inl h, hT h⟩
    have hb : b1 = b2 := by
      funext j
      have e1 := hnew T1 hv1 b1 j
      have e2 := hnew T2 hv2 b2 j
      rw [heq] at e1
      exact Bool.eq_iff_iff.2 (e1.symm.trans e2)
    subst hb
    have hT : T1 = T2 := by
      ext e
      rw [← hold T1 hv1 b1 e, ← hold T2 hv2 b1 e, heq]
    rw [hT]
  rw [hY, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  have : ∀ b : Fin 2 → Bool, ((Finset.univ.filter (fun i => okC (Lst i) b)).biUnion (X k (k+1))).card
      = ∑ i ∈ Finset.univ.filter (fun i => okC (Lst i) b), N k (k+1) i := by
    intro b
    rw [Finset.card_biUnion]
    · rfl
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro T hi hj
      rw [mem_X] at hi hj
      exact hij (rep_uniq hi.2 hj.2)
  simp only [Y, this]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, ← D4 i]

end close
end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

def cfv : Fin 14 → Fin 6 → ℤ := ![![(0 : ℤ), (0 : ℤ), (4 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)], ![(-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(1 : ℤ), (0 : ℤ), (3 : ℤ), (-1 : ℤ), (2 : ℤ), (0 : ℤ)], ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ)], ![(-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(2 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)], ![(-1 : ℤ), (1 : ℤ), (6 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(1 : ℤ), (-1 : ℤ), (6 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(1 : ℤ), (-1 : ℤ), (6 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(-1 : ℤ), (1 : ℤ), (6 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)], ![(0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ), (-5 : ℤ), (1 : ℤ)], ![(0 : ℤ), (0 : ℤ), (-12 : ℤ), (2 : ℤ), (12 : ℤ), (-2 : ℤ)]]

def cf (i : Fin 14) (m : ℕ) : ℤ :=
  cfv i 0 + cfv i 1 * m + cfv i 2 * c m + cfv i 3 * c (m+1) + cfv i 4 * m * c m +
    cfv i 5 * m * c (m+1)

lemma c_rec (m : ℕ) : c (m+1+1) = 6 * c (m+1) - c m := rfl

lemma closed {k : ℕ} : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ i, 2 * (N k m i : ℤ) = cf i m := by
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _ i
    rw [N_one]
    fin_cases i <;> simp [cf, cfv, c]
  | succ m hm1 ih =>
    intro hm i'
    have ih' := ih (by omega)
    have h : 2 * (N k (m+1) i' : ℤ) = ∑ i, (Mtab i' i : ℤ) * cf i m := by
      rw [count_step' hm1 (by omega)]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← ih' i]; ring
    rw [h]
    have hrec := c_rec m
    fin_cases i' <;> simp [Fin.sum_univ_succ, Mtab, cf, cfv, hrec] <;> push_cast <;> ring

end A212797P

namespace A212797P
open OMA.S_oeis_a212797_c2

/-! Part (i): the parent's proof, copied from upstream main (proofs/oeis-a212797.lean). -/

lemma hs : ∀ n, 2 * squareTriIndex n = c (n+1) - 3 * c n - 1
  | 0 | 1 => rfl
  | n+2 => by have := hs n; have := hs (n+1); simp [squareTriIndex, c] at *; omega

lemma hg : ∀ n, 16 * g n = 3 * (n+1) * c (n+2) - (n+2) * c (n+1)
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => by
    have := hg n; have := hg (n+1); have := hg (n+2); have := hg (n+3)
    push_cast [g, c] at *; linarith

theorem part_i :
    (∀ n : ℕ, 1 ≤ n →
      a n = 16*c (n+1) + 3*c n - 16*(g n - 6*g (n-1)) - (n : ℤ)) ∧
    (∀ n : ℕ, 3 ≤ n →
      a n = 3*g (n-1) - 2*g (n-2) + 3*g (n-3) - (n : ℤ)) := by
  constructor <;> intro n h <;> rw [a, mul_right_comm, hs] <;>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h <;>
    have := hg k <;> have := hg (k+1) <;> have := hg (k+2) <;> push_cast [c] at * <;> linarith

/-! Part (ii): the count of spanning trees. -/

theorem part_ii (k : ℕ) :
    (Nat.card {T : Finset (Edge (k+1)) // IsSpanningTree (k+1) T} : ℤ) = a (k+1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, count_close]
  have h2 : 2 * ((∑ i, wtab i * N k (k+1) i : ℕ) : ℤ) = ∑ i, (wtab i : ℤ) * cf i (k+1) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← closed (k+1) (by omega) le_rfl i]; ring
  have h3 : ∑ i, (wtab i : ℤ) * cf i (k+1) =
      2 * ((k+1 : ℕ) : ℤ) * (c (k+1+1) - 3 * c (k+1) - 1) := by
    simp [Fin.sum_univ_succ, wtab, cf, cfv]; push_cast; ring
  have h4 : 2 * a (k+1) = 2 * ((k+1 : ℕ) : ℤ) * (c (k+1+1) - 3 * c (k+1) - 1) := by
    rw [a, ← hs]; ring
  have := h2.trans (h3.trans h4.symm)
  linarith

end A212797P

theorem OMA.solution : type_of% @OMA.S_oeis_a212797_c2.main := by
  refine ⟨A212797P.part_i, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact A212797P.part_ii k
