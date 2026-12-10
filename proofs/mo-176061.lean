import OMAStatements.S_mo_176061
import Mathlib

namespace OMA.W207d

open OMA.S_mo_176061

theorem memInv {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
  simp [inversions]

theorem swapLt {n : ℕ} (i j x y : Fin n) (h : j.val = i.val + 1) :
    Equiv.swap i j y < Equiv.swap i j x ↔ ((y < x ∧ ¬(x = j ∧ y = i)) ∨ (x = i ∧ y = j)) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

theorem stepInv {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (hij : j.val = i.val + 1)
    (hlt : p i < p j) :
    inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
  ext ⟨a, b⟩
  rw [Finset.mem_insert, memInv, memInv]
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap, swapLt _ _ _ _ hij,
    Equiv.symm_apply_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, (⟨h1, _⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨hab, h1⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hab, h1⟩)
    · exact ⟨hlt, Or.inr ⟨rfl, rfl⟩⟩
    · refine ⟨hab, Or.inl ⟨h1, ?_⟩⟩
      rintro ⟨rfl, rfl⟩
      exact absurd (hlt.trans hab) (lt_irrefl _)

theorem stepNot {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (hij : j.val = i.val + 1) :
    (p i, p j) ∉ inversions p := by
  rw [memInv]
  simp only [Equiv.symm_apply_apply, Fin.lt_def]
  omega

theorem descSub {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : descends p q) :
    inversions p ⊂ inversions q := by
  obtain ⟨i, j, hij, hlt, rfl⟩ := h
  rw [stepInv p i j hij hlt]
  exact Finset.ssubset_insert (stepNot p i j hij)

theorem invInj {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : inversions p = inversions q) :
    p = q := by
  have key : ∀ x y : Fin n, x < y → (p.symm y < p.symm x ↔ q.symm y < q.symm x) := by
    intro x y hxy
    have := Iff.of_eq (congrArg (fun s => (x, y) ∈ s) h)
    simp only [memInv] at this
    constructor
    · intro h1; exact (this.1 ⟨hxy, h1⟩).2
    · intro h1; exact (this.2 ⟨hxy, h1⟩).2
  have hmono : StrictMono (fun k => q.symm (p k)) := by
    intro k l hkl
    have hne : p k ≠ p l := fun e => absurd (p.injective e) (ne_of_lt hkl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · by_contra hc
      have hc' : q.symm (p l) < q.symm (p k) := by
        rcases lt_or_eq_of_le (not_lt.1 hc) with h2 | h2
        · exact h2
        · exact absurd (q.symm.injective h2) (Ne.symm hne)
      have := (key _ _ hlt).2 hc'
      simp only [Equiv.symm_apply_apply] at this
      exact absurd (this.trans hkl) (lt_irrefl _)
    · have := (key _ _ hlt).1 (by simpa using hkl)
      exact this
  have hid := hmono.eq_id
  ext k
  have := congrFun hid k
  simp only [id] at this
  rw [Equiv.symm_apply_eq] at this
  rw [this]

/-- Key lemma: a strict inclusion gives an adjacent descent of q outside inversions p. -/
theorem keyDesc {n : ℕ} (p q : Equiv.Perm (Fin n)) (hsub : inversions p ⊆ inversions q) :
    ∀ d : ℕ, ∀ a b : Fin n, a < b → (q.symm a).val = (q.symm b).val + d →
      (a, b) ∉ inversions p →
      ∃ i j : Fin n, j.val = i.val + 1 ∧ q j < q i ∧ (q j, q i) ∉ inversions p := by
  have hs : ∀ x y : Fin n, x < y → p.symm y < p.symm x → q.symm y < q.symm x := by
    intro x y hxy h
    exact ((memInv q x y).1 (hsub ((memInv p x y).2 ⟨hxy, h⟩))).2
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a b hab hd hnot
  rw [memInv] at hnot
  have hA : p.symm a < p.symm b := by
    rcases lt_trichotomy (p.symm a) (p.symm b) with h | h | h
    · exact h
    · exact absurd (p.symm.injective h) (ne_of_lt hab)
    · exact absurd ⟨hab, h⟩ hnot
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    have : q.symm a = q.symm b := Fin.ext (by simpa using hd)
    exact absurd (q.symm.injective this) (ne_of_lt hab)
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨q.symm b, q.symm a, hd, ?_, ?_⟩
    · simpa using hab
    · simp only [Equiv.apply_symm_apply, memInv]; exact hnot
  -- d ≥ 2: look at the entry right after b in q
  have hk : (q.symm b).val + 1 < n := by have := (q.symm a).isLt; omega
  set k : Fin n := ⟨(q.symm b).val + 1, hk⟩ with hkdef
  set c := q k with hcdef
  have hTc : (q.symm c).val = (q.symm b).val + 1 := by simp [hcdef, hkdef]
  have hca : c ≠ a := by
    intro e; rw [e] at hTc; omega
  have hcb : c ≠ b := by
    intro e; rw [e] at hTc; omega
  have hpca : p.symm c ≠ p.symm a := fun e => hca (p.symm.injective e)
  have hpcb : p.symm c ≠ p.symm b := fun e => hcb (p.symm.injective e)
  -- pair (c, b) when c < b
  have hcbP : c < b → (c, b) ∈ inversions p ∨
      ∃ i j : Fin n, j.val = i.val + 1 ∧ q j < q i ∧ (q j, q i) ∉ inversions p := by
    intro hlt
    by_cases hm : (c, b) ∈ inversions p
    · exact Or.inl hm
    · exact Or.inr (ih 1 (by omega) c b hlt hTc hm)
  have hacP : a < c → (a, c) ∈ inversions p ∨
      ∃ i j : Fin n, j.val = i.val + 1 ∧ q j < q i ∧ (q j, q i) ∉ inversions p := by
    intro hlt
    by_cases hm : (a, c) ∈ inversions p
    · exact Or.inl hm
    · exact Or.inr (ih (d - 1) (by omega) a c hlt (by omega) hm)
  rcases lt_trichotomy c a with h1 | h1 | h1
  · rcases hcbP (h1.trans hab) with hm | h2
    · obtain ⟨_, h2⟩ := (memInv p c b).1 hm
      have h3 := hs c a h1 (hA.trans h2)
      exact absurd h3 (by rw [not_lt, Fin.le_iff_val_le_val]; omega)
    · exact h2
  · exact absurd h1 hca
  · rcases hacP h1 with hm | h2
    · obtain ⟨_, h2⟩ := (memInv p a c).1 hm
      rcases lt_trichotomy c b with h4 | h4 | h4
      · rcases hcbP h4 with hm5 | h5
        · obtain ⟨_, h5⟩ := (memInv p c b).1 hm5
          exact absurd ⟨hab, h5.trans h2⟩ hnot
        · exact h5
      · exact absurd h4 hcb
      · have h3 := hs b c h4 (h2.trans hA)
        exact absurd h3 (by rw [not_lt, Fin.le_iff_val_le_val]; omega)
    · exact h2

end OMA.W207d

namespace OMA.W207d

open OMA.S_mo_176061

theorem toTrans {n : ℕ} : ∀ N : ℕ, ∀ p q : Equiv.Perm (Fin n), (inversions q).card ≤ N →
    inversions p ⊂ inversions q → Relation.TransGen descends p q := by
  intro N
  induction N with
  | zero =>
    intro p q hc hss
    have : inversions q = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    rw [this] at hss
    exact absurd hss (Finset.not_ssubset_empty _)
  | succ N ih =>
    intro p q hc hss
    obtain ⟨x, hxq, hxp⟩ := Finset.exists_of_ssubset hss
    obtain ⟨a, b⟩ := x
    have hx := (memInv q a b).1 hxq
    obtain ⟨i, j, hij, hlt, hnot⟩ := keyDesc p q hss.subset ((q.symm a).val - (q.symm b).val)
      a b hx.1 (by have := hx.2; rw [Fin.lt_def] at this; omega) hxp
    set q' := (Equiv.swap i j).trans q with hq'
    have hq'i : q' i = q j := by simp [hq']
    have hq'j : q' j = q i := by simp [hq']
    have hlt' : q' i < q' j := by rw [hq'i, hq'j]; exact hlt
    have hback : q = (Equiv.swap i j).trans q' := by
      ext k; simp [hq']
    have hstep : descends q' q := ⟨i, j, hij, hlt', hback⟩
    have hinv : inversions q = insert (q j, q i) (inversions q') := by
      have := stepInv q' i j hij hlt'
      rw [← hback, hq'i, hq'j] at this
      exact this
    have hnq' : (q j, q i) ∉ inversions q' := by
      rw [← hq'i, ← hq'j]; exact stepNot q' i j hij
    have hcard : (inversions q').card ≤ N := by
      have := Finset.card_insert_of_notMem hnq'
      rw [← hinv] at this
      omega
    have hsub : inversions p ⊆ inversions q' := by
      intro y hy
      have hy' := hss.subset hy
      rw [hinv, Finset.mem_insert] at hy'
      rcases hy' with rfl | h
      · exact absurd hy hnot
      · exact h
    rcases eq_or_ssubset_of_subset hsub with he | hs
    · rw [invInj p q' he]
      exact Relation.TransGen.single hstep
    · exact Relation.TransGen.tail (ih p q' hcard hs) hstep

theorem fromTrans {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : Relation.TransGen descends p q) :
    inversions p ⊂ inversions q := by
  induction h with
  | single h => exact descSub _ _ h
  | tail _ h2 ih => exact ih.trans (descSub _ _ h2)

end OMA.W207d

open Finset Relation in
theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  classical
  have key : ∀ p q : Equiv.Perm (Fin n), TransGen OMA.S_mo_176061.descends p q ↔
      OMA.S_mo_176061.inversions p ⊂ OMA.S_mo_176061.inversions q := fun p q =>
    ⟨OMA.W207d.fromTrans p q,
      OMA.W207d.toTrans _ p q le_rfl⟩
  refine ⟨key, ?_⟩
  unfold OMA.S_mo_176061.comparableCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext pq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact key pq.1 pq.2
