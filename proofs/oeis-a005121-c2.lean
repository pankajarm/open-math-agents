import OMAStatements.S_oeis_a005121_c2
import Mathlib

/-
Route. Mohapatra's formula is the parent's proof (KoaOkano, pull request 13799; the version now upstream,
as shortened by umarsxlim, pull request 60548, vavo, pull request 199723, and Ixionnyu, pull request
402268), copied into the namespace Parent below. The count: an ultradissimilarity relation with
ranks below N + 1 on Fin n (n at least 2) is split by its level-one classes, recorded by the map rep
sending each point to the least point of its class; lowering the other levels by one gives a
relation with ranks below N on the fixed points of rep, and back rebuilds the relation. The maps rep
with k fixed points are counted by Stirling2(n, k) (card_repsK), which gives Lengyel's recurrence.
-/

namespace OMA.P_oeis_a005121_c2.Parent

open Finset OMA.S_oeis_a005121_c2

def Z1 (t k : ℕ) : ℕ := Nat.stirlingSecond (t + k) k
def Z2 (n t : ℕ) : ℕ := ∑ k ∈ Icc 1 n, Z1 t k * R n k
lemma Z3 (t j : ℕ) :
    ∑ k ∈ Icc 1 j, Z1 t k * k = Z1 (t + 1) j := by
  induction j with
  | zero => simp [Z1, Nat.stirlingSecond]
  | succ j ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih]
    unfold Z1
    rw [show t + 1 + (j + 1) = (t + (j + 1)) + 1 by omega,
      Nat.stirlingSecond_succ_succ]
    rw [show t + 1 + j = t + (j + 1) by omega]
    ring
lemma Z4 (n t : ℕ) :
    (∑ k ∈ Icc 1 n, Z1 t k * (k * ∑ j ∈ Icc k n, R n j)) =
      Z2 n (t + 1) := by
  simp_rw [← Nat.mul_assoc, mul_sum]
  have swap := sum_Ico_Ico_comm 1 (n + 1) (fun k j => Z1 t k * k * R n j)
  simp only [Ico_add_one_right_eq_Icc] at swap
  rw [swap]
  unfold Z2
  simp_rw [← sum_mul, Z3]
lemma Z5 (n t : ℕ) :
    Z2 (n + 2) t = Z2 (n + 1) (t + 1) + Z1 t (n + 2) * R (n + 2) (n + 2) := by
  rw [Z2, sum_Icc_succ_top (by omega : 1 ≤ (n + 1) + 1), ← Z4]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  rw [R, if_pos ⟨hl, by omega⟩]
lemma Z6 (n : ℕ) : R (n + 2) (n + 2) = Z2 (n + 1) 1 := by
  rw [R]
  simp only [lt_self_iff_false, and_false, if_false, if_true]
  simpa [Z1, Nat.stirlingSecond_self] using Z4 (n + 1) 0
lemma Z7 (n t : ℕ) :
    Z2 (n + 1) t =
      ∑ j ∈ Icc 1 (n + 1), Z1 (t + (n + 1 - j)) j * R j j := by
  induction n generalizing t with
  | zero => simp [Z2]
  | succ n ih =>
    rw [Z5, ih, sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
    simp only [Nat.sub_self, Nat.add_zero]
    congr 1
    exact sum_congr rfl fun k hk => by grind
lemma Z9 (n : ℕ) :
    a (n + 2) = ∑ k ∈ Icc 1 (n + 1), Nat.stirlingSecond (n + 2) k * a k := by
  rw [a, Fin.sum_univ_eq_sum_range (fun k : ℕ => if k = 0 then 0 else Nat.stirlingSecond (n + 2) k * a k),
    sum_range_succ', ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem parent_conj : ∀ n : ℕ, 1 ≤ n → a n = R n n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [a, R]
    | k + 2 =>
      rw [Z9, Z6, Z7]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      simp [Z1, ih j (by omega) hl, show 1 + (k + 1 - j) + j = k + 2 by omega]

end OMA.P_oeis_a005121_c2.Parent

namespace OMA.P_oeis_a005121_c2

open Finset OMA.S_oeis_a005121_c2

def IsRep {n : ℕ} (r : Fin n → Fin n) : Prop := ∀ i, r i ≤ i ∧ r (r i) = r i

def nfix {n : ℕ} (r : Fin n → Fin n) : ℕ := ∑ i, if r i = i then 1 else 0

open Classical in
noncomputable def repsK (n k : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter (fun r => IsRep r ∧ nfix r = k)

def extR {n : ℕ} (r : Fin n → Fin n) (c : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases c (fun i => (r i).castSucc)

def restr {n : ℕ} (r : Fin (n+1) → Fin (n+1)) : Fin n → Fin n :=
  fun i => ⟨min (r i.castSucc).val i.val, lt_of_le_of_lt (min_le_right _ _) i.isLt⟩

variable {n : ℕ}

lemma extR_cs (r : Fin n → Fin n) (c : Fin (n+1)) (i : Fin n) :
    extR r c i.castSucc = (r i).castSucc := by simp [extR]

lemma extR_last (r : Fin n → Fin n) (c : Fin (n+1)) : extR r c (Fin.last n) = c := by simp [extR]

lemma restr_extR {r : Fin n → Fin n} (h : IsRep r) (c : Fin (n+1)) : restr (extR r c) = r := by
  funext i
  apply Fin.ext
  have := (h i).1
  simp only [restr, extR_cs, Fin.val_castSucc]
  exact min_eq_left (Fin.le_iff_val_le_val.mp this)

lemma restr_cs {r : Fin (n+1) → Fin (n+1)} (h : IsRep r) (i : Fin n) :
    (restr r i).castSucc = r i.castSucc := by
  apply Fin.ext
  have := Fin.le_iff_val_le_val.mp (h i.castSucc).1
  simp only [restr, Fin.val_castSucc] at this ⊢
  exact min_eq_left this

lemma extR_restr {r : Fin (n+1) → Fin (n+1)} (h : IsRep r) : extR (restr r) (r (Fin.last n)) = r := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [extR_last]
  | cast i => rw [extR_cs, restr_cs h]

lemma isRep_extR {r : Fin n → Fin n} {c : Fin (n+1)} :
    IsRep (extR r c) ↔ IsRep r ∧ (c = Fin.last n ∨ ∃ a, c = a.castSucc ∧ r a = a) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := (h i.castSucc).1
      have h2 := (h i.castSucc).2
      rw [extR_cs, Fin.castSucc_le_castSucc_iff] at h1
      rw [extR_cs, extR_cs, Fin.castSucc_inj] at h2
      exact ⟨h1, h2⟩
    · by_cases hc : c = Fin.last n
      · exact Or.inl hc
      · right
        obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hc
        refine ⟨a, rfl, ?_⟩
        have h2 := (h (Fin.last n)).2
        rw [extR_last, extR_cs, Fin.castSucc_inj] at h2
        exact h2
  · rintro ⟨hr, hc⟩ i
    induction i using Fin.lastCases with
    | last =>
      rw [extR_last]
      refine ⟨Fin.le_last _, ?_⟩
      rcases hc with hc | ⟨a, rfl, ha⟩
      · rw [hc, extR_last]
      · rw [extR_cs, ha]
    | cast i =>
      rw [extR_cs, extR_cs, Fin.castSucc_le_castSucc_iff, (hr i).2]
      exact ⟨(hr i).1, rfl⟩

lemma nfix_extR (r : Fin n → Fin n) (c : Fin (n+1)) :
    nfix (extR r c) = nfix r + if c = Fin.last n then 1 else 0 := by
  simp only [nfix]
  rw [Fin.sum_univ_castSucc]
  simp only [extR_cs, extR_last, Fin.castSucc_inj]

lemma repsK_zero (k : ℕ) : (repsK 0 k).card = Nat.stirlingSecond 0 k := by
  cases k with
  | zero =>
    have : repsK 0 0 = univ := by
      ext r; simp [repsK, nfix, IsRep]
    rw [this]; simp
  | succ k =>
    have : repsK 0 (k+1) = ∅ := by
      ext r; simp [repsK, nfix]
    rw [this]; simp

lemma repsK_succ_zero : (repsK (n+1) 0).card = 0 := by
  classical
  rw [card_eq_zero, repsK, filter_eq_empty_iff]
  rintro r - ⟨hr, h0⟩
  have h00 : r 0 = 0 := le_antisymm (hr 0).1 (Fin.zero_le _)
  have : (if r 0 = 0 then 1 else 0) ≤ nfix r :=
    Finset.single_le_sum (f := fun i => if r i = i then 1 else 0)
      (fun i _ => Nat.zero_le _) (mem_univ (0 : Fin (n+1)))
  rw [if_pos h00] at this
  omega

lemma repsK_succ_succ (k : ℕ) :
    (repsK (n+1) (k+1)).card = (repsK n k).card + (k+1) * (repsK n (k+1)).card := by
  classical
  rw [← card_filter_add_card_filter_not (s := repsK (n+1) (k+1)) (fun r => r (Fin.last n) = Fin.last n)]
  congr 1
  · refine card_nbij' restr (fun r' => extR r' (Fin.last n)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [repsK, mem_coe, mem_filter, mem_univ, true_and] at hr ⊢
      obtain ⟨⟨hrep, hk⟩, hl⟩ := hr
      have e := extR_restr hrep
      rw [hl] at e
      rw [← e] at hrep hk
      rw [nfix_extR, if_pos rfl] at hk
      exact ⟨(isRep_extR.mp hrep).1, by omega⟩
    · intro r' hr'
      simp only [repsK, mem_coe, mem_filter, mem_univ, true_and] at hr' ⊢
      refine ⟨⟨isRep_extR.mpr ⟨hr'.1, Or.inl rfl⟩, ?_⟩, extR_last _ _⟩
      rw [nfix_extR, if_pos rfl, hr'.2]
    · intro r hr
      simp only [repsK, mem_coe, mem_filter, mem_univ, true_and] at hr
      have e := extR_restr hr.1.1
      rw [hr.2] at e
      exact e
    · intro r' hr'
      simp only [repsK, mem_coe, mem_filter, mem_univ, true_and] at hr'
      exact restr_extR hr'.1 _
  · have hB : ((repsK (n+1) (k+1)).filter (fun r => ¬ r (Fin.last n) = Fin.last n)).card =
        ((repsK n (k+1) ×ˢ (univ : Finset (Fin n))).filter (fun p => p.1 p.2 = p.2)).card := by
      refine card_bij' (fun r hr => (restr r, (r (Fin.last n)).castPred (mem_filter.mp hr).2))
        (fun p _ => extR p.1 p.2.castSucc) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [repsK, mem_filter, mem_univ, true_and] at hr
        obtain ⟨⟨hrep, hk⟩, hl⟩ := hr
        have e := extR_restr hrep
        simp only [repsK, mem_filter, mem_product, mem_univ, true_and, and_true]
        refine ⟨⟨(isRep_extR.mp (e ▸ hrep)).1, ?_⟩, ?_⟩
        · rw [← e, nfix_extR, if_neg hl] at hk
          simpa using hk
        · apply Fin.castSucc_injective
          rw [restr_cs hrep, Fin.castSucc_castPred, (hrep _).2]
      · intro p hp
        simp only [repsK, mem_filter, mem_product, mem_univ, true_and, and_true] at hp ⊢
        obtain ⟨⟨hrep, hk⟩, hfix⟩ := hp
        refine ⟨⟨isRep_extR.mpr ⟨hrep, Or.inr ⟨p.2, rfl, hfix⟩⟩, ?_⟩, ?_⟩
        · rw [nfix_extR, if_neg (Fin.castSucc_ne_last _), hk]
        · rw [extR_last]; exact Fin.castSucc_ne_last _
      · intro r hr
        simp only [repsK, mem_filter, mem_univ, true_and] at hr
        simp only [Fin.castSucc_castPred]
        exact extR_restr hr.1.1
      · intro p hp
        simp only [repsK, mem_filter, mem_product, mem_univ, true_and, and_true] at hp
        apply Prod.ext
        · exact restr_extR hp.1.1 _
        · simp [extR_last]
    rw [hB, card_filter, sum_product]
    have : ∀ r' ∈ repsK n (k+1), (∑ a : Fin n, if r' a = a then 1 else 0) = k + 1 := by
      intro r' hr'
      simp only [repsK, mem_filter, mem_univ, true_and] at hr'
      exact hr'.2
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

theorem card_repsK : ∀ n k : ℕ, (repsK n k).card = Nat.stirlingSecond n k
  | 0, k => repsK_zero k
  | n+1, 0 => by rw [repsK_succ_zero, Nat.stirlingSecond_succ_zero]
  | n+1, k+1 => by
    rw [repsK_succ_succ, Nat.stirlingSecond_succ_succ, card_repsK n k, card_repsK n (k+1)]
    ring


section Ultra

def IsU {β : Type*} (N : ℕ) (d : β → β → ℕ) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j, i ≠ j → d i j ≠ 0) ∧
  (∀ i j k, d i k ≤ max (d i j) (d j k)) ∧
  (∀ i j v, 1 ≤ v → v ≤ d i j → ∃ i' j', d i' j' = v) ∧ (∀ i j, d i j < N)

def UT (β : Type*) (N : ℕ) := {d : β → β → ℕ // IsU N d}

namespace IsU
variable {β : Type*} {N : ℕ} {d : β → β → ℕ}

lemma diag (h : IsU N d) : ∀ i, d i i = 0 := by obtain ⟨h1, -⟩ := h; exact h1
lemma symm (h : IsU N d) : ∀ i j, d i j = d j i := by obtain ⟨-, h2, -⟩ := h; exact h2
lemma pos (h : IsU N d) : ∀ i j, i ≠ j → d i j ≠ 0 := by obtain ⟨-, -, h3, -⟩ := h; exact h3
lemma ultra (h : IsU N d) : ∀ i j k, d i k ≤ max (d i j) (d j k) := by
  obtain ⟨-, -, -, h4, -⟩ := h; exact h4
lemma consec (h : IsU N d) : ∀ i j v, 1 ≤ v → v ≤ d i j → ∃ i' j', d i' j' = v := by
  obtain ⟨-, -, -, -, h5, -⟩ := h; exact h5
lemma bound (h : IsU N d) : ∀ i j, d i j < N := by obtain ⟨-, -, -, -, -, h6⟩ := h; exact h6

lemma iso (h : IsU N d) {x x' y y' : β} (hx : d x x' ≤ 1) (hy : d y y' ≤ 1) (hxy : 2 ≤ d x y) :
    d x' y' = d x y := by
  have a1 := h.ultra x' x y'
  have a2 := h.ultra x y y'
  have a3 := h.ultra x x' y
  have a4 := h.ultra x' y' y
  have s1 := h.symm x x'
  have s2 := h.symm y y'
  omega

lemma comp {γ : Type*} (h : IsU N d) {f : γ → β} (hf : Function.Bijective f) :
    IsU N (fun i j => d (f i) (f j)) := by
  refine ⟨fun i => h.diag _, fun i j => h.symm _ _, fun i j hij => h.pos _ _ (hf.1.ne hij),
    fun i j k => h.ultra _ _ _, fun i j v h1 h2 => ?_, fun i j => h.bound _ _⟩
  obtain ⟨i', j', hv⟩ := h.consec _ _ v h1 h2
  obtain ⟨a, rfl⟩ := hf.2 i'
  obtain ⟨b, rfl⟩ := hf.2 j'
  exact ⟨a, b, hv⟩

end IsU

instance UT.finite {β : Type*} [Finite β] (N : ℕ) : Finite (UT β N) :=
  Finite.of_injective (fun d : UT β N => fun i j => (⟨d.1 i j, d.2.bound i j⟩ : Fin N)) (by
    intro d e hde
    apply Subtype.ext
    funext i j
    have := congrArg Fin.val (congrFun (congrFun hde i) j)
    simpa using this)

def UT.congr {β γ : Type*} (N : ℕ) (e : β ≃ γ) : UT β N ≃ UT γ N where
  toFun d := ⟨fun i j => d.1 (e.symm i) (e.symm j), d.2.comp e.symm.bijective⟩
  invFun d := ⟨fun i j => d.1 (e i) (e j), d.2.comp e.bijective⟩
  left_inv d := by apply Subtype.ext; funext i j; simp
  right_inv d := by apply Subtype.ext; funext i j; simp

/-- the count on `Fin k` -/
noncomputable def gcount (k N : ℕ) : ℕ := Nat.card (UT (Fin k) N)

lemma card_UT {β : Type*} [Fintype β] (N : ℕ) : Nat.card (UT β N) = gcount (Fintype.card β) N :=
  Nat.card_congr (UT.congr N (Fintype.equivFin β))

variable {n N : ℕ}

def cls (d : Fin n → Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  insert i (univ.filter (fun j => d i j ≤ 1))

def rep (d : Fin n → Fin n → ℕ) (i : Fin n) : Fin n := (cls d i).min' (insert_nonempty _ _)

lemma mem_cls {d : Fin n → Fin n → ℕ} (h : IsU N d) {i j : Fin n} : j ∈ cls d i ↔ d i j ≤ 1 := by
  simp only [cls, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | h')
    · rw [h.diag]; omega
    · exact h'
  · intro h'; exact Or.inr h'

lemma rep_char {d : Fin n → Fin n → ℕ} {i c : Fin n} (hc : c ∈ cls d i)
    (hmin : ∀ j ∈ cls d i, c ≤ j) : rep d i = c :=
  le_antisymm (min'_le _ _ hc) (le_min' _ _ _ hmin)

lemma rep_mem (d : Fin n → Fin n → ℕ) (i : Fin n) : rep d i ∈ cls d i := min'_mem _ _

lemma rep_le (d : Fin n → Fin n → ℕ) (i : Fin n) : rep d i ≤ i := min'_le _ _ (mem_insert_self _ _)

lemma cls_eq {d : Fin n → Fin n → ℕ} (h : IsU N d) {i k : Fin n} (hik : d i k ≤ 1) :
    cls d i = cls d k := by
  ext j
  rw [mem_cls h, mem_cls h]
  have a1 := h.ultra k i j
  have a2 := h.ultra i k j
  have s := h.symm i k
  omega

lemma rep_eq_of {d : Fin n → Fin n → ℕ} (h : IsU N d) {i k : Fin n} (hik : d i k ≤ 1) :
    rep d i = rep d k := by
  have e := cls_eq h hik
  refine rep_char (e ▸ rep_mem d k) (fun j hj => min'_le _ _ (e ▸ hj))

lemma d_rep {d : Fin n → Fin n → ℕ} (h : IsU N d) (i : Fin n) : d i (rep d i) ≤ 1 :=
  (mem_cls h).mp (rep_mem d i)

lemma rep_eq_iff {d : Fin n → Fin n → ℕ} (h : IsU N d) {i j : Fin n} :
    rep d i = rep d j ↔ d i j ≤ 1 := by
  constructor
  · intro e
    have a1 := d_rep h i
    have a2 := d_rep h j
    rw [← e] at a2
    have a3 := h.ultra i (rep d i) j
    have s := h.symm j (rep d i)
    omega
  · exact rep_eq_of h

lemma rep_rep {d : Fin n → Fin n → ℕ} (h : IsU N d) (i : Fin n) : rep d (rep d i) = rep d i := by
  apply rep_eq_of h
  rw [h.symm]; exact d_rep h i

lemma isRep_rep {d : Fin n → Fin n → ℕ} (h : IsU N d) : IsRep (rep d) :=
  fun i => ⟨rep_le d i, rep_rep h i⟩

abbrev Fx (r : Fin n → Fin n) := {i : Fin n // r i = i}

def back (r : Fin n → Fin n) (hr : IsRep r) (e : Fx r → Fx r → ℕ) : Fin n → Fin n → ℕ :=
  fun i j => if i = j then 0 else if r i = r j then 1 else e ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ + 1

lemma e_congr {r : Fin n → Fin n} (hr : IsRep r) (e : Fx r → Fx r → ℕ) {i i' j j' : Fin n}
    (h1 : r i = r i') (h2 : r j = r j') :
    e ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ = e ⟨r i', (hr i').2⟩ ⟨r j', (hr j').2⟩ := by
  have q1 : (⟨r i, (hr i).2⟩ : Fx r) = ⟨r i', (hr i').2⟩ := Subtype.ext h1
  have q2 : (⟨r j, (hr j).2⟩ : Fx r) = ⟨r j', (hr j').2⟩ := Subtype.ext h2
  rw [q1, q2]

lemma e_fix {r : Fin n → Fin n} (hr : IsRep r) (e : Fx r → Fx r → ℕ) (a b : Fx r) :
    e ⟨r a.1, (hr a.1).2⟩ ⟨r b.1, (hr b.1).2⟩ = e a b := by
  have q1 : (⟨r a.1, (hr a.1).2⟩ : Fx r) = a := Subtype.ext a.2
  have q2 : (⟨r b.1, (hr b.1).2⟩ : Fx r) = b := Subtype.ext b.2
  rw [q1, q2]

lemma e_pos {r : Fin n → Fin n} (hr : IsRep r) {e : Fx r → Fx r → ℕ} (he : IsU N e) {i j : Fin n}
    (hij : r i ≠ r j) : e ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ ≠ 0 :=
  he.pos _ _ (fun q => hij (congrArg Subtype.val q))

lemma back_isU {r : Fin n → Fin n} (hr : IsRep r) (hnt : ∃ i, r i ≠ i) {e : Fx r → Fx r → ℕ}
    (he : IsU N e) : IsU (N+1) (back r hr e) := by
  have hN : 1 ≤ N := by
    obtain ⟨i, -⟩ := hnt
    have := he.bound ⟨r i, (hr i).2⟩ ⟨r i, (hr i).2⟩
    omega
  have ge1 : ∀ i j, i ≠ j → 1 ≤ back r hr e i j := by
    intro i j hij
    simp only [back, if_neg hij]
    split_ifs <;> omega
  refine ⟨fun i => by simp [back], fun i j => ?_, fun i j hij => ?_, fun i j k => ?_, ?_, ?_⟩
  · simp only [back]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij)]
      by_cases hr' : r i = r j
      · rw [if_pos hr', if_pos hr'.symm]
      · rw [if_neg hr', if_neg (Ne.symm hr'), he.symm]
  · have := ge1 i j hij; omega
  · by_cases hik : i = k
    · subst hik; simp [back]
    by_cases hrik : r i = r k
    · have : back r hr e i k = 1 := by simp [back, hik, hrik]
      rw [this]
      by_cases hji : j = i
      · subst hji; have := ge1 j k hik; omega
      · have := ge1 i j (Ne.symm hji); omega
    · have hv : back r hr e i k = e ⟨r i, (hr i).2⟩ ⟨r k, (hr k).2⟩ + 1 := by
        simp [back, hik, hrik]
      rw [hv]
      by_cases hji : r j = r i
      · have hjk : j ≠ k := fun q => hrik (q ▸ hji.symm)
        have : back r hr e j k = e ⟨r i, (hr i).2⟩ ⟨r k, (hr k).2⟩ + 1 := by
          simp only [back, if_neg hjk, if_neg (hji ▸ hrik : r j ≠ r k)]
          rw [e_congr hr e hji rfl]
        rw [this]; omega
      by_cases hjk : r j = r k
      · have hij : i ≠ j := fun q => hji (q ▸ rfl)
        have : back r hr e i j = e ⟨r i, (hr i).2⟩ ⟨r k, (hr k).2⟩ + 1 := by
          simp only [back, if_neg hij, if_neg (Ne.symm hji)]
          rw [e_congr hr e rfl hjk]
        rw [this]; omega
      · have hij : i ≠ j := fun q => hji (q ▸ rfl)
        have hjk' : j ≠ k := fun q => hjk (q ▸ rfl)
        have h1 : back r hr e i j = e ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ + 1 := by
          simp [back, hij, Ne.symm hji]
        have h2 : back r hr e j k = e ⟨r j, (hr j).2⟩ ⟨r k, (hr k).2⟩ + 1 := by
          simp [back, hjk', hjk]
        rw [h1, h2]
        have := he.ultra ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ ⟨r k, (hr k).2⟩
        omega
  · intro i j v hv1 hv2
    by_cases hv : v = 1
    · subst hv
      obtain ⟨i0, hi0⟩ := hnt
      refine ⟨i0, r i0, ?_⟩
      simp [back, Ne.symm hi0, (hr i0).2]
    · have hij : i ≠ j := by rintro rfl; simp [back] at hv2; omega
      have hrij : r i ≠ r j := by
        intro q; simp [back, hij, q] at hv2; omega
      have hv' : back r hr e i j = e ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ + 1 := by
        simp [back, hij, hrij]
      obtain ⟨a, b, hab⟩ := he.consec ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩ (v - 1) (by omega) (by omega)
      have hab' : a ≠ b := by rintro rfl; rw [he.diag] at hab; omega
      have hab1 : a.1 ≠ b.1 := fun q => hab' (Subtype.ext q)
      refine ⟨a.1, b.1, ?_⟩
      have : r a.1 ≠ r b.1 := by rw [a.2, b.2]; exact hab1
      simp only [back, if_neg hab1, if_neg this]
      rw [e_fix hr e a b]; omega
  · intro i j
    simp only [back]
    split_ifs
    · omega
    · omega
    · have := he.bound ⟨r i, (hr i).2⟩ ⟨r j, (hr j).2⟩; omega

lemma rep_back {r : Fin n → Fin n} (hr : IsRep r) {e : Fx r → Fx r → ℕ}
    (he : IsU N e) (hnt : ∃ i, r i ≠ i) : rep (back r hr e) = r := by
  have hU := back_isU hr hnt he
  funext i
  have key : ∀ j, j ∈ cls (back r hr e) i ↔ r j = r i := by
    intro j
    rw [mem_cls hU]
    simp only [back]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases hr' : r i = r j
      · simp [hr']
      · rw [if_neg hr']
        have := e_pos hr he hr'
        constructor
        · intro; omega
        · intro q; exact absurd q.symm hr'
  refine rep_char ((key _).mpr (hr i).2) (fun j hj => ?_)
  rw [← (key j).mp hj]
  exact (hr j).1

end Ultra


section Count
variable {n N : ℕ}

lemma fwd_isU {d : Fin n → Fin n → ℕ} (h : IsU (N+1) d) {r : Fin n → Fin n} (hd : rep d = r)
    (hnt : ∃ i, r i ≠ i) : IsU N (fun a b : Fx r => d a.1 b.1 - 1) := by
  subst hd
  have hN : 1 ≤ N := by
    obtain ⟨i, hi⟩ := hnt
    have := d_rep h i
    have := h.pos i (rep d i) (Ne.symm hi)
    have := h.bound i (rep d i)
    omega
  have fixne : ∀ a b : Fx (rep d), a.1 ≠ b.1 → 2 ≤ d a.1 b.1 := by
    intro a b hab
    by_contra hc
    have : rep d a.1 = rep d b.1 := (rep_eq_iff h).mpr (by omega)
    rw [a.2, b.2] at this
    exact hab this
  refine ⟨fun a => by simp [h.diag], fun a b => by simp [h.symm a.1 b.1], fun a b hab => ?_,
    fun a b c => ?_, ?_, fun a b => ?_⟩
  · have := fixne a b (fun q => hab (Subtype.ext q)); simp only; omega
  · have := h.ultra a.1 b.1 c.1; simp only; omega
  · intro a b v hv1 hv2
    simp only at hv2
    obtain ⟨i', j', hij⟩ := h.consec a.1 b.1 (v+1) (by omega) (by omega)
    refine ⟨⟨rep d i', rep_rep h i'⟩, ⟨rep d j', rep_rep h j'⟩, ?_⟩
    simp only
    have := h.iso (d_rep h i') (d_rep h j') (by omega)
    omega
  · have := h.bound a.1 b.1; simp only; omega

lemma back_fwd {d : Fin n → Fin n → ℕ} (h : IsU (N+1) d) {r : Fin n → Fin n} (hd : rep d = r)
    (hr : IsRep r) : back r hr (fun a b : Fx r => d a.1 b.1 - 1) = d := by
  subst hd
  funext i j
  simp only [back]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, h.diag]
  rw [if_neg hij]
  by_cases hr' : rep d i = rep d j
  · rw [if_pos hr']
    have := (rep_eq_iff h).mp hr'
    have := h.pos i j hij
    omega
  · rw [if_neg hr']
    have h2 : ¬ d i j ≤ 1 := fun q => hr' ((rep_eq_iff h).mpr q)
    have := h.iso (d_rep h i) (d_rep h j) (by omega)
    omega

def Fib (n N : ℕ) (r : Fin n → Fin n) := {d : UT (Fin n) N // rep d.1 = r}

instance Fib.finite (r : Fin n → Fin n) : Finite (Fib n N r) := Subtype.finite

def fibEquiv (r : Fin n → Fin n) (hr : IsRep r) (hnt : ∃ i, r i ≠ i) :
    Fib n (N+1) r ≃ UT (Fx r) N where
  toFun d := ⟨fun a b => d.1.1 a.1 b.1 - 1, fwd_isU d.1.2 d.2 hnt⟩
  invFun e := ⟨⟨back r hr e.1, back_isU hr hnt e.2⟩, rep_back hr e.2 hnt⟩
  left_inv d := by
    apply Subtype.ext; apply Subtype.ext
    exact back_fwd d.1.2 d.2 hr
  right_inv e := by
    apply Subtype.ext
    funext a b
    simp only [back]
    by_cases hab : a.1 = b.1
    · have : a = b := Subtype.ext hab
      subst this
      rw [if_pos rfl, e.2.diag]
    · rw [if_neg hab]
      have : r a.1 ≠ r b.1 := by rw [a.2, b.2]; exact hab
      rw [if_neg this, e_fix hr e.1 a b]
      omega

lemma nontriv {d : Fin n → Fin n → ℕ} (h : IsU (N+1) d) {i0 j0 : Fin n} (hne : i0 ≠ j0) :
    ∃ i, rep d i ≠ i := by
  have h01 := h.pos i0 j0 hne
  obtain ⟨i', j', hv⟩ := h.consec i0 j0 1 le_rfl (by omega)
  have hij : i' ≠ j' := by rintro rfl; rw [h.diag] at hv; omega
  have he : rep d i' = rep d j' := (rep_eq_iff h).mpr (by omega)
  by_cases hi : rep d i' = i'
  · exact ⟨j', fun q => hij (hi ▸ he ▸ q)⟩
  · exact ⟨i', hi⟩

lemma nfix_lt_iff (r : Fin n → Fin n) : nfix r < n ↔ ∃ i, r i ≠ i := by
  constructor
  · intro hlt
    by_contra hc
    push Not at hc
    simp [nfix, hc] at hlt
  · rintro ⟨i, hi⟩
    have : nfix r < ∑ _i : Fin n, 1 := by
      apply Finset.sum_lt_sum
      · intro j _; split_ifs <;> omega
      · exact ⟨i, mem_univ _, by simp [hi]⟩
    simpa using this

lemma card_Fx (r : Fin n → Fin n) : Fintype.card (Fx r) = nfix r := by
  rw [Fintype.card_subtype, card_filter]
  rfl

open Classical in
lemma card_fib (r : Fin (n+2) → Fin (n+2)) :
    Nat.card (Fib (n+2) (N+1) r) = if IsRep r ∧ nfix r < n + 2 then gcount (nfix r) N else 0 := by
  split_ifs with hv
  · have hnt := (nfix_lt_iff r).mp hv.2
    rw [Nat.card_congr (fibEquiv r hv.1 hnt), card_UT, card_Fx]
  · have : IsEmpty (Fib (n+2) (N+1) r) := by
      constructor
      rintro ⟨d, hd⟩
      apply hv
      rw [← hd]
      refine ⟨isRep_rep d.2, (nfix_lt_iff _).mpr ?_⟩
      exact nontriv d.2 (i0 := 0) (j0 := 1) (by simp)
    exact Nat.card_of_isEmpty

open Classical in
lemma g_succ (m N : ℕ) :
    gcount (m+2) (N+1) = ∑ k ∈ Icc 1 (m+1), Nat.stirlingSecond (m+2) k * gcount k N := by
  have e1 : gcount (m+2) (N+1) = ∑ r, Nat.card (Fib (m+2) (N+1) r) := by
    rw [gcount, ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun d : UT (Fin (m+2)) (N+1) => rep d.1)).symm
  rw [e1]
  simp_rw [card_fib]
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun r : Fin (m+2) → Fin (m+2) =>
      IsRep r ∧ nfix r < m + 2)) (t := range (m+2)) (g := nfix)
      (fun r hr => mem_range.mpr (mem_filter.mp hr).2.2)]
  have e2 : ∀ k ∈ range (m+2), (∑ r ∈ (univ.filter (fun r : Fin (m+2) → Fin (m+2) =>
      IsRep r ∧ nfix r < m + 2)).filter (fun r => nfix r = k), gcount (nfix r) N) =
      Nat.stirlingSecond (m+2) k * gcount k N := by
    intro k hk
    rw [mem_range] at hk
    have : (univ.filter (fun r : Fin (m+2) → Fin (m+2) => IsRep r ∧ nfix r < m + 2)).filter
        (fun r => nfix r = k) = repsK (m+2) k := by
      ext r
      simp only [repsK, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hk⟩, h3⟩
    rw [this, ← card_repsK]
    rw [sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2.2]), sum_const, smul_eq_mul]
  rw [sum_congr rfl e2, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
    Nat.stirlingSecond_succ_zero, zero_mul, zero_add, zero_add, ← Ico_add_one_right_eq_Icc]
  rfl

lemma g_one (N : ℕ) (hN : 1 ≤ N) : gcount 1 N = 1 := by
  rw [gcount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ _ => 0, ?_⟩, ?_⟩
  · refine ⟨fun _ => rfl, fun _ _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ _ _ => by simp, fun _ _ v h1 h2 => by simp at h2; omega, fun _ _ => by show 0 < N; omega⟩
  · intro y
    apply Subtype.ext
    funext i j
    have : i = j := Subsingleton.elim i j
    subst this
    exact y.2.diag i

end Count

lemma gcount_eq_a : ∀ k, 1 ≤ k → ∀ N, k ≤ N → gcount k N = a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk N hN
    rcases k with _ | _ | m
    · omega
    · rw [g_one N hN]; simp [a]
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [g_succ, Parent.Z9]
      refine sum_congr rfl (fun j hj => ?_)
      obtain ⟨h1, h2⟩ := mem_Icc.mp hj
      rw [ih j (by omega) h1 N' (by omega)]

def ultraEquiv (n : ℕ) :
    {d : Fin n → Fin n → Fin n // IsUltradissimilarity d} ≃ UT (Fin n) n where
  toFun d := ⟨fun i j => (d.1 i j : ℕ), by
    obtain ⟨h1, h2, h3, h4, h5⟩ := d.2
    exact ⟨h1, fun i j => congrArg Fin.val (h2 i j), h3, h4, h5, fun i j => (d.1 i j).isLt⟩⟩
  invFun e := ⟨fun i j => ⟨e.1 i j, e.2.bound i j⟩,
    ⟨e.2.diag, fun i j => Fin.ext (e.2.symm i j), e.2.pos, e.2.ultra, e.2.consec⟩⟩
  left_inv d := by apply Subtype.ext; funext i j; rfl
  right_inv e := by apply Subtype.ext; funext i j; rfl

theorem count_eq : ∀ n : ℕ, 1 ≤ n → ultraCount n = a n := by
  intro n hn
  rw [ultraCount, Nat.card_congr (ultraEquiv n)]
  exact gcount_eq_a n hn n le_rfl

end OMA.P_oeis_a005121_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005121_c2.main :=
  ⟨OMA.P_oeis_a005121_c2.Parent.parent_conj, OMA.P_oeis_a005121_c2.count_eq⟩
