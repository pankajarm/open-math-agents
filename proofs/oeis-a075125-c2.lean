import OMAStatements.S_oeis_a075125_c2
import Mathlib

namespace OMA.P_a075125_c2

open OMA.S_oeis_a075125_c2 PowerSeries DyckStep

theorem nof_short (l : List DyckStep) (h : l.length ≤ 2) : NoUDUorDUD l := by
  intro u v
  constructor <;> intro e <;> (have := congrArg List.length e; simp at this; omega)

theorem nof_cons (x : DyckStep) (l : List DyckStep) :
    NoUDUorDUD (x :: l) ↔ (x :: l).take 3 ≠ [U, D, U] ∧ (x :: l).take 3 ≠ [D, U, D] ∧ NoUDUorDUD l := by
  constructor
  · intro h
    refine ⟨fun ht => (h [] ((x :: l).drop 3)).1 ?_, fun ht => (h [] ((x :: l).drop 3)).2 ?_, ?_⟩
    · rw [← List.take_append_drop 3 (x :: l), ht] <;> simp
    · rw [← List.take_append_drop 3 (x :: l), ht] <;> simp
    · intro u v
      exact ⟨fun e => (h (x :: u) v).1 (by rw [e]; simp),
        fun e => (h (x :: u) v).2 (by rw [e]; simp)⟩
  · rintro ⟨h1, h2, h3⟩ u v
    constructor
    · intro e
      cases u with
      | nil => apply h1; rw [e]; simp
      | cons y u =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact (h3 u v).1 (by rw [e.2] <;> simp)
    · intro e
      cases u with
      | nil => apply h2; rw [e]; simp
      | cons y u =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact (h3 u v).2 (by rw [e.2] <;> simp)

theorem nof_rev1 (l : List DyckStep) (h : NoUDUorDUD l) : NoUDUorDUD l.reverse := by
  intro u v
  constructor
  · intro e; apply (h v.reverse u.reverse).1
    rw [← List.reverse_reverse l, e]; simp
  · intro e; apply (h v.reverse u.reverse).2
    rw [← List.reverse_reverse l, e]; simp

theorem nof_rev (l : List DyckStep) : NoUDUorDUD l.reverse ↔ NoUDUorDUD l :=
  ⟨fun h => by simpa using nof_rev1 _ h, nof_rev1 l⟩

theorem take2 (l w : List DyckStep) : (l ++ w).take 2 = (l ++ w.take 2).take 2 := by
  match l with
  | [] => simp
  | [x] => simp [List.take_take]
  | x :: y :: l => simp

theorem nof_append (l w : List DyckStep) : NoUDUorDUD (l ++ w) ↔ NoUDUorDUD (l ++ w.take 2) ∧ NoUDUorDUD w := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨nof_short _ (by simp), h⟩, fun h => h.2⟩
  | cons x l ih =>
    simp only [List.cons_append]
    rw [nof_cons, nof_cons, ih]
    have e : (x :: (l ++ w)).take 3 = (x :: (l ++ w.take 2)).take 3 := by
      simp only [List.take_succ_cons]
      rw [take2]
    rw [e]; tauto

theorem toList_nest_add (a b : DyckWord) :
    (a.nest + b).toList = U :: (a.toList ++ D :: b.toList) := by
  show [U] ++ a.toList ++ [D] ++ b.toList = _
  simp

theorem decomp (p : DyckWord) (hp : p ≠ 0) :
    p = p.insidePart.nest + p.outsidePart := (DyckWord.nest_insidePart_add_outsidePart hp).symm

theorem head_U (d : DyckWord) (hd : d ≠ 0) : ∃ w, d.toList = U :: w := by
  rw [decomp d hd, toList_nest_add]; exact ⟨_, rfl⟩

theorem shape (a : DyckWord) (ha : a ≠ 0) : ∃ m, a.toList = U :: (m ++ [D]) := by
  refine ⟨a.toList.dropLast.tail, ?_⟩
  have := DyckWord.cons_tail_dropLast_concat ha
  rw [List.cons_append] at this
  exact this.symm

theorem len_pos (a : DyckWord) (ha : a ≠ 0) : 2 ≤ a.toList.length := by
  obtain ⟨m, hm⟩ := shape a ha
  rw [hm]; simp

/-- The step lists of a nonempty Dyck word with no UDU and no DUD, glued with D and another
Dyck word. -/
theorem L1 (a b : DyckWord) (ha : a ≠ 0) :
    NoUDUorDUD (U :: (a.toList ++ D :: b.toList)) ↔
      NoUDUorDUD a.toList ∧ NoUDUorDUD b.toList ∧ b.toList.take 2 ≠ [U, D] := by
  obtain ⟨m, hm⟩ := shape a ha
  have s1 : NoUDUorDUD (U :: (a.toList ++ D :: b.toList)) ↔ NoUDUorDUD (a.toList ++ D :: b.toList) := by
    rw [nof_cons, hm]
    simp
  rw [s1, nof_append]
  have s2 : NoUDUorDUD (D :: b.toList) ↔ NoUDUorDUD b.toList ∧ b.toList.take 2 ≠ [U, D] := by
    rw [nof_cons]
    constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨h3, fun e => h2 (by simp [List.take_succ_cons, e])⟩
    · rintro ⟨h3, h2⟩
      refine ⟨by simp [List.take_succ_cons], fun e => h2 ?_, h3⟩
      simp only [List.take_succ_cons, List.cons.injEq, true_and] at e
      exact e
  have s3 : NoUDUorDUD (a.toList ++ (D :: b.toList).take 2) ↔ NoUDUorDUD a.toList := by
    rw [← nof_rev, ← nof_rev a.toList]
    have t : ∃ t : List DyckStep, (D :: b.toList).take 2 = D :: t ∧ (t = [] ∨ t = [U]) := by
      by_cases hb : b = 0
      · subst hb; exact ⟨[], rfl, Or.inl rfl⟩
      · obtain ⟨w, hw⟩ := head_U b hb
        exact ⟨[U], by rw [hw]; rfl, Or.inr rfl⟩
    obtain ⟨t, ht, ht'⟩ := t
    rw [ht, hm]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append]
    rcases ht' with rfl | rfl
    · simp only [List.reverse_nil, List.nil_append]
      simp [nof_cons, List.take_succ_cons]
    · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      simp [nof_cons, List.take_succ_cons]
  rw [s2, s3]

theorem L0 (b : DyckWord) : NoUDUorDUD (U :: (([] : List DyckStep) ++ D :: b.toList)) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨w, hw⟩ := head_U b hb
    rw [hw, nof_cons] at h
    exact h.1 (by simp)
  · rintro rfl
    show NoUDUorDUD [U, D]
    exact nof_short _ (by simp)

end OMA.P_a075125_c2

namespace OMA.P_a075125_c2

open OMA.S_oeis_a075125_c2 PowerSeries DyckStep

def A (p : DyckWord) : Prop := NoUDUorDUD p.toList
def Apos (p : DyckWord) : Prop := p ≠ 0 ∧ A p
def Ane (p : DyckWord) : Prop := A p ∧ p.toList.take 2 ≠ [U, D]
def A1 (p : DyckWord) : Prop := A p ∧ p.toList.take 2 = [U, D]
def A2 (p : DyckWord) : Prop := A p ∧ p.toList.take 3 = [U, U, D]
def Z (p : DyckWord) : Prop := p = 0

theorem nest_add_ne (a b : DyckWord) : a.nest + b ≠ 0 := by
  intro h
  have := congrArg DyckWord.toList h
  rw [toList_nest_add] at this
  exact List.cons_ne_nil _ _ this

theorem zero_toList : (0 : DyckWord).toList = [] := rfl

theorem take_nest (a b : DyckWord) (k : ℕ) :
    (a.nest + b).toList.take (k + 1) = U :: (a.toList ++ D :: b.toList).take k := by
  rw [toList_nest_add, List.take_succ_cons]

theorem iA (a b : DyckWord) : Apos (a.nest + b) ↔ (Z a ∧ Z b) ∨ (Apos a ∧ Ane b) := by
  unfold Apos Ane A Z
  rw [toList_nest_add]
  by_cases ha : a = 0
  · subst ha
    rw [zero_toList, L0]
    simp [nest_add_ne]
  · rw [L1 a b ha]
    simp [ha, nest_add_ne]

theorem iN (a b : DyckWord) : Ane (a.nest + b) ↔ Apos a ∧ Ane b := by
  unfold Apos Ane A
  rw [take_nest a b 1]
  by_cases ha : a = 0
  · subst ha
    simp [zero_toList, List.take_succ_cons]
  · obtain ⟨m, hm⟩ := shape a ha
    have e : (U :: (a.toList ++ D :: b.toList).take 1) ≠ [U, D] := by
      rw [hm]; simp [List.take_succ_cons]
    rw [toList_nest_add, L1 a b ha]
    simp only [ne_eq] at e ⊢
    simp only [e, not_false_eq_true, and_true, ha]
    tauto

theorem i1 (a b : DyckWord) : A1 (a.nest + b) ↔ Z a ∧ Z b := by
  unfold A1 A Z
  rw [take_nest a b 1]
  by_cases ha : a = 0
  · subst ha
    rw [toList_nest_add, zero_toList, L0]
    simp [List.take_succ_cons]
  · obtain ⟨m, hm⟩ := shape a ha
    have e : (U :: (a.toList ++ D :: b.toList).take 1) ≠ [U, D] := by
      rw [hm]; simp [List.take_succ_cons]
    simp [e, ha]

theorem i2 (a b : DyckWord) : A2 (a.nest + b) ↔ A1 a ∧ Ane b := by
  unfold A2 A1 Ane A
  rw [take_nest a b 2]
  by_cases ha : a = 0
  · subst ha
    simp [zero_toList, List.take_succ_cons]
  · have hl := len_pos a ha
    rw [List.take_append_of_le_length hl, toList_nest_add, L1 a b ha]
    simp only [List.cons.injEq, true_and]
    tauto

theorem i3 (a b : DyckWord) : CallanPath (a.nest + b) ↔ A2 a ∧ Ane b := by
  unfold CallanPath A2 Ane A
  rw [take_nest a b 3]
  by_cases ha : a = 0
  · subst ha
    simp [zero_toList, List.take_succ_cons]
  · have hl := len_pos a ha
    rw [toList_nest_add, L1 a b ha]
    have key : (a.toList ++ D :: b.toList).take 3 = [U, U, D] ↔ a.toList.take 3 = [U, U, D] := by
      by_cases h3 : 3 ≤ a.toList.length
      · rw [List.take_append_of_le_length h3]
      · obtain ⟨m, hm⟩ := shape a ha
        have hm0 : m = [] := by
          have hlen := congrArg List.length hm
          simp at hlen
          exact List.length_eq_zero_iff.mp (by omega)
        subst hm0
        rw [hm]; simp [List.take_succ_cons]
    simp only [List.cons.injEq, true_and, key]
    tauto

end OMA.P_a075125_c2

namespace OMA.P_a075125_c2

open OMA.S_oeis_a075125_c2 PowerSeries DyckStep

open scoped Classical in
def W (n : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset {p : DyckWord // p.semilength = n}).map (Function.Embedding.subtype _)

theorem mem_W {n : ℕ} {p : DyckWord} : p ∈ W n ↔ p.semilength = n := by
  simp [W]

open scoped Classical in
noncomputable def cnt (R : DyckWord → Prop) (n : ℕ) : ℕ := ((W n).filter R).card

theorem inj_nest : Function.Injective (fun ab : DyckWord × DyckWord => ab.1.nest + ab.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have h1 := congrArg DyckWord.insidePart h
  have h2 := congrArg DyckWord.outsidePart h
  rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_add DyckWord.nest_ne_zero,
    DyckWord.insidePart_nest, DyckWord.insidePart_nest] at h1
  rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
    DyckWord.outsidePart_nest, DyckWord.outsidePart_nest, zero_add, zero_add] at h2
  exact Prod.ext h1 h2

theorem sl_pos (d : DyckWord) (hd : d ≠ 0) : 0 < d.semilength := by
  rw [decomp d hd, DyckWord.semilength_add, DyckWord.semilength_nest]; omega

open scoped Classical in
theorem split (R : DyckWord → Prop) (n : ℕ) :
    cnt R (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((W ij.1 ×ˢ W ij.2).filter (fun ab => R (ab.1.nest + ab.2))).card := by
  unfold cnt
  have hset : (W (n + 1)).filter R = (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun ij =>
      ((W ij.1 ×ˢ W ij.2).filter (fun ab => R (ab.1.nest + ab.2))).image
        (fun ab : DyckWord × DyckWord => ab.1.nest + ab.2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal, mem_W, Prod.exists]
    constructor
    · rintro ⟨hs, hR⟩
      have hp : p ≠ 0 := by rintro rfl; simp at hs
      have e := decomp p hp
      have hsum : p.insidePart.semilength + p.outsidePart.semilength = n := by
        have := congrArg DyckWord.semilength e
        rw [DyckWord.semilength_add, DyckWord.semilength_nest] at this; omega
      refine ⟨_, _, hsum, p.insidePart, p.outsidePart, ⟨⟨rfl, rfl⟩, ?_⟩, e.symm⟩
      rw [← e]; exact hR
    · rintro ⟨i, j, hij, a, b, ⟨⟨ha, hb⟩, hR⟩, rfl⟩
      refine ⟨?_, hR⟩
      rw [DyckWord.semilength_add, DyckWord.semilength_nest]
      omega
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    exact Finset.card_image_of_injective _ inj_nest
  · intro ij hij ij' hij' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_W] at hp hp'
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, -⟩, rfl⟩ := hp
    obtain ⟨⟨a', b'⟩, ⟨⟨ha', hb'⟩, -⟩, he⟩ := hp'
    have := inj_nest he
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    apply hne
    simp only at ha hb ha' hb'
    exact Prod.ext (ha.symm.trans ha') (hb.symm.trans hb')

open scoped Classical in
theorem prod_card (P Q : DyckWord → Prop) (i j : ℕ) :
    ((W i ×ˢ W j).filter (fun ab => P ab.1 ∧ Q ab.2)).card = cnt P i * cnt Q j := by
  rw [Finset.filter_product, Finset.card_product]; rfl

theorem card_filter_iff {S : Finset (DyckWord × DyckWord)} {P Q : DyckWord × DyckWord → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ S, P x ↔ Q x) :
    (S.filter P).card = (S.filter Q).card := by
  rw [Finset.filter_congr h]

theorem W_zero {d : DyckWord} (hd : d ∈ W 0) : d = 0 := by
  rw [mem_W] at hd
  by_contra h; have := sl_pos d h; omega

theorem W0_eq : W 0 = {0} := by
  ext d; simp only [Finset.mem_singleton]
  exact ⟨W_zero, fun h => h ▸ mem_W.mpr rfl⟩

theorem cnt_pos (R : DyckWord → Prop) (h : R 0) : cnt R 0 = 1 := by
  classical
  unfold cnt
  rw [W0_eq, Finset.filter_singleton, if_pos h, Finset.card_singleton]

theorem cnt_neg (R : DyckWord → Prop) (h : ¬ R 0) : cnt R 0 = 0 := by
  classical
  unfold cnt
  rw [W0_eq, Finset.filter_singleton, if_neg h, Finset.card_empty]

/-- One product term: the recurrence for a property given by a product of two properties. -/
theorem rec1 (R P Q : DyckWord → Prop) (h : ∀ a b, R (a.nest + b) ↔ P a ∧ Q b) (n : ℕ) :
    cnt R (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cnt P ij.1 * cnt Q ij.2 := by
  classical
  rw [split]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [← prod_card]
  exact card_filter_iff (fun ab _ => h ab.1 ab.2)

/-- Two product terms that never hold together. -/
theorem rec2 (R P Q P' Q' : DyckWord → Prop)
    (h : ∀ a b, R (a.nest + b) ↔ (P a ∧ Q b) ∨ (P' a ∧ Q' b))
    (hd : ∀ a, ¬ (P a ∧ P' a)) (n : ℕ) :
    cnt R (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (cnt P ij.1 * cnt Q ij.2 + cnt P' ij.1 * cnt Q' ij.2) := by
  classical
  rw [split]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [← prod_card, ← prod_card, card_filter_iff (fun ab _ => h ab.1 ab.2), Finset.filter_or,
    Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro x _ h1 h2
  exact hd x.1 ⟨h1.1, h2.1⟩

theorem cZ (n : ℕ) : cnt Z (n + 1) = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hz
  rw [mem_W] at hp
  rw [Z] at hz; subst hz; simp at hp

end OMA.P_a075125_c2

namespace OMA.P_a075125_c2

open OMA.S_oeis_a075125_c2 PowerSeries DyckStep

theorem hasSubst_R : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

/-- S squares to R; this step follows the proof on main of the parent. -/
theorem S_sq : S ^ 2 = R := by
  rw [S, ← coe_substAlgHom hasSubst_R, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have e : S - 1 = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
    rw [S, ← coe_substAlgHom hasSubst_R, map_sub, map_one]
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h0 := constantCoeff_subst_eq_zero hc
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have h1 : constantCoeff (S - 1) = 0 := by rw [e]; exact h0
  rw [map_sub, map_one, sub_eq_zero] at h1
  exact h1

noncomputable def ser (P : DyckWord → Prop) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt P n : ℚ)

theorem ser_eq (P : DyckWord → Prop) (F : ℚ⟦X⟧) (c : ℚ) (h0 : (cnt P 0 : ℚ) = c)
    (hs : ∀ n, (cnt P (n + 1) : ℚ) = coeff n F) : ser P = C c + X * F := by
  ext n
  rcases n with _ | n
  · simp [ser, h0]
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add]
    simp only [ser, coeff_mk]
    exact hs n

theorem coeff_prod (P Q : DyckWord → Prop) (n : ℕ) :
    coeff n (ser P * ser Q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (cnt P ij.1 : ℚ) * cnt Q ij.2 := by
  rw [coeff_mul]; simp [ser]

theorem EZ : ser Z = 1 := by
  ext n
  rcases n with _ | n
  · simp [ser, cnt_pos Z rfl]
  · simp [ser, cZ, coeff_one]

theorem A_zero : A 0 := nof_short _ (by simp [zero_toList])

theorem EP : ser Apos = C 0 + X * (ser Z * ser Z + ser Apos * ser Ane) := by
  refine ser_eq _ _ _ (by rw [cnt_neg Apos (fun h => h.1 rfl)]; simp) fun n => ?_
  rw [rec2 Apos Z Z Apos Ane iA (fun a h => h.2.1 h.1) n, map_add, coeff_prod, coeff_prod,
    ← Finset.sum_add_distrib]
  push_cast; rfl

theorem EN : ser Ane = C 1 + X * (ser Apos * ser Ane) := by
  refine ser_eq _ _ _ ?_ fun n => ?_
  · rw [cnt_pos Ane ⟨A_zero, by simp [zero_toList]⟩]; simp
  · rw [rec1 Ane Apos Ane iN n, coeff_prod]; push_cast; rfl

theorem E1 : ser A1 = C 0 + X * (ser Z * ser Z) := by
  refine ser_eq _ _ _ ?_ fun n => ?_
  · rw [cnt_neg A1 (fun h => by simp [A1, zero_toList] at h)]; simp
  · rw [rec1 A1 Z Z i1 n, coeff_prod]; push_cast; rfl

theorem E2 : ser A2 = C 0 + X * (ser A1 * ser Ane) := by
  refine ser_eq _ _ _ ?_ fun n => ?_
  · rw [cnt_neg A2 (fun h => by simp [A2, zero_toList] at h)]; simp
  · rw [rec1 A2 A1 Ane i2 n, coeff_prod]; push_cast; rfl

theorem E3 : ser CallanPath = C 0 + X * (ser A2 * ser Ane) := by
  refine ser_eq _ _ _ ?_ fun n => ?_
  · rw [cnt_neg CallanPath (fun h => by simp [CallanPath, zero_toList] at h)]; simp
  · rw [rec1 CallanPath A2 Ane i3 n, coeff_prod]; push_cast; rfl

theorem count_eq (n : ℕ) : callanCount n = cnt CallanPath n := by
  classical
  unfold callanCount cnt
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => by simp [mem_W])

theorem gf : (X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 + (-X ^ 2 - X ^ 3 + X ^ 4) * S)
      * (2 : PowerSeries ℚ)⁻¹ = X * ser CallanPath := by
  have hZ := EZ
  have hP := EP
  have hN := EN
  have h1 := E1
  have h2 := E2
  have h3 := E3
  simp only [map_zero, map_one, zero_add] at hP hN h1 h2 h3
  rw [hZ] at hP h1
  set N := ser Ane
  set P := ser Apos
  have hPN : P = N - 1 + X := by linear_combination hP - hN
  have quad : X * N ^ 2 + (X ^ 2 - X - 1) * N + 1 = 0 := by
    linear_combination (-1 : ℚ⟦X⟧) * hN - (X * N) * hPN
  have hT : (1 + X - X ^ 2 - 2 * X * N) ^ 2 = R := by
    rw [R]; linear_combination (4 * X) * quad
  have hS : S = 1 + X - X ^ 2 - 2 * X * N := by
    have hm : (S - (1 + X - X ^ 2 - 2 * X * N)) * (S + (1 + X - X ^ 2 - 2 * X * N)) = 0 := by
      linear_combination S_sq - hT
    have hne : S + (1 + X - X ^ 2 - 2 * X * N) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp [S_const] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne)
  have hnum : X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6 + (-X ^ 2 - X ^ 3 + X ^ 4) * S =
      2 * (X ^ 4 * N ^ 2) := by
    linear_combination (-X ^ 2 - X ^ 3 + X ^ 4) * hS - (2 * X ^ 3) * quad
  have hinv : (2 : ℚ⟦X⟧) * 2⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [map_ofNat]; norm_num)
  rw [hnum, h3, h2, h1]
  linear_combination (X ^ 4 * N ^ 2) * hinv

end OMA.P_a075125_c2

namespace OMA.P_a075125_par

open PowerSeries OMA.S_oeis_a075125_c2

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The parent conjunct. The proof below is the proof on main of the parent, filed by
@mikkolaaks0 in PR 292535, with only its theorem line changed. -/
theorem parentPart : ∀ n : ℕ, 5 ≤ n →
    (-4 * (n : ℚ) ^ 3 + 48 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 198) * a n
      + (8 * (n : ℚ) ^ 3 - 108 * (n : ℚ) ^ 2 + 472 * (n : ℚ) - 660) * a (n - 1)
      + (4 * (n : ℚ) ^ 3 - 60 * (n : ℚ) ^ 2 + 317 * (n : ℚ) - 582) * a (n - 2)
      + (8 * (n : ℚ) ^ 3 - 132 * (n : ℚ) ^ 2 + 688 * (n : ℚ) - 1134) * a (n - 3)
      + (-4 * (n : ℚ) ^ 3 + 72 * (n : ℚ) ^ 2 - 383 * (n : ℚ) + 630) * a (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 16 * D (D (D A)) * X ^ 3 + C 32 * D (D (D A)) * X ^ 4 + C 16 * D (D (D A)) * X ^ 5
        + C 32 * D (D (D A)) * X ^ 6 - C 16 * D (D (D A)) * X ^ 7 + C 144 * D (D A) * X ^ 2
        - C 240 * D (D A) * X ^ 3 - C 96 * D (D A) * X ^ 4 - C 144 * D (D A) * X ^ 5
        + C 48 * D (D A) * X ^ 6 - C 540 * D A * X + C 816 * D A * X ^ 2 + C 372 * D A * X ^ 3
        + C 240 * D A * X ^ 4 + C 84 * D A * X ^ 5 + C 792 * A - C 1152 * A * X
        - C 624 * A * X ^ 2 - C 168 * A * X ^ 3 - C 24 * A * X ^ 4 =
      -C 24 * X ^ 4 := by
    refine mul_left_cancel₀ (a := (C 1 * X + C 2 * X ^ 2 - C 1 * X ^ 3 - C 2 * X ^ 4 + C 1 * X ^ 5 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 1) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (-X ^ 2 - X ^ 3 + X ^ 4)
      (A * (2) - (X ^ 2 - X ^ 4 - 2 * X ^ 5 + X ^ 6))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat, map_one] at h h2 h3 ⊢
    linear_combination (4 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4) * h3 + (-44 * X - 48 * X ^ 2
      + 52 * X ^ 3) * h2 + (143 + 165 * X - 195 * X ^ 2) * h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

end OMA.P_a075125_par

open PowerSeries OMA.S_oeis_a075125_c2 OMA.P_a075125_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a075125_c2.main := by
  refine ⟨fun n => ?_, OMA.P_a075125_par.parentPart⟩
  rw [count_eq, a, gf, coeff_succ_X_mul]
  simp [ser]
