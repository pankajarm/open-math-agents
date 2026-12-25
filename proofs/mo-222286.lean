import OMAStatements.S_mo_222286
import Mathlib

namespace OMA_H_S
open OMA.S_mo_222286 Cardinal

lemma sigma_mono : ∀ {k n : ℕ} {φ : Fm n}, Sigma k φ → ∀ k', k ≤ k' → Sigma k' φ := by
  intro k n φ h
  induction h with
  | delta0 h => intro k' _; exact .delta0 h
  | neg _ ih =>
    intro k' hk
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    exact .neg (ih j (by omega))
  | ex _ ih =>
    intro k' hk
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    exact .ex (ih (j+1) hk)

lemma adm_mono {m n : ℕ} (h : m ≤ n) {A : ZFSet.{0}} (hA : Admissible n A) : Admissible m A :=
  { hA with coll := fun k φ hφ => hA.coll k φ (sigma_mono hφ n h) }

lemma card_le_iff (x : ZFSet.{0}) (κ : Cardinal.{0}) :
    x.card ≤ κ ↔ #x ≤ Cardinal.lift.{1,0} κ := by
  rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_le]

lemma rank_bound (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (x : ZFSet.{0}) :
    HerCard κ x → x.rank < (Order.succ κ).ord := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have hx' := ZFSet.hereditarily_iff.1 hx
    let e : Shrink.{0} x → ZFSet.{0} := fun i => ((equivShrink x).symm i).1
    have h1 : (⨆ i, Order.succ (e i).rank) < (Order.succ κ).ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [(Cardinal.isRegular_succ hκ).cof_ord]
        exact Order.lt_succ_of_le hx'.1
      · intro i
        have hm : e i ∈ x := ((equivShrink x).symm i).2
        exact (Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))).succ_lt
          (ih _ hm (hx'.2 _ hm))
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun y hy => ?_) h1
    refine lt_of_lt_of_le (Order.lt_succ y.rank) ?_
    have : e (equivShrink x ⟨y, hy⟩) = y := by simp [e]
    have h2 := Ordinal.le_iSup (fun i => Order.succ (e i).rank) (equivShrink x ⟨y, hy⟩)
    rwa [this] at h2

lemma exA (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ A : ZFSet.{0}, (∀ x, x ∈ A ↔ HerCard κ x) ∧ ∀ n, Admissible n A := by
  classical
  let A : ZFSet.{0} := ZFSet.sep (HerCard κ) (ZFSet.vonNeumann (Order.succ κ).ord)
  have hA : ∀ x, x ∈ A ↔ HerCard κ x := by
    intro x
    simp only [A, ZFSet.mem_sep, ZFSet.mem_vonNeumann]
    exact ⟨fun h => h.2, fun h => ⟨rank_bound κ hκ x h, h⟩⟩
  have mk : ∀ x : ZFSet.{0}, x.card ≤ κ → (∀ y ∈ x, y ∈ A) → x ∈ A := fun x h1 h2 =>
    (hA x).2 (ZFSet.hereditarily_iff.2 ⟨h1, fun y hy => (hA y).1 (h2 y hy)⟩)
  have her : ∀ x ∈ A, x.card ≤ κ ∧ ∀ y ∈ x, y ∈ A := fun x hx => by
    have := ZFSet.hereditarily_iff.1 ((hA x).1 hx)
    exact ⟨this.1, fun y hy => (hA y).2 (this.2 y hy)⟩
  refine ⟨A, hA, fun n => ?_⟩
  refine ⟨⟨∅, mk _ (by simp) (by simp)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz
    exact (her y hy).2 z hz
  · intro x hx y hy
    refine mk _ ?_ ?_
    · refine le_trans ZFSet.card_insert_le (le_trans ?_ hκ)
      rw [ZFSet.card_singleton, one_add_one_eq_two]
      exact (Cardinal.nat_lt_aleph0 2).le
    · intro z hz
      rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact hx
      · exact hy
  · intro x hx
    refine mk _ ?_ ?_
    · rw [card_le_iff]
      have e : ((ZFSet.sUnion x : ZFSet) : Set ZFSet) = ⋃ y ∈ (x : Set ZFSet), (y : Set ZFSet) := by
        ext z; simp
      have hinf : ℵ₀ ≤ Cardinal.lift.{1,0} κ := Cardinal.aleph0_le_lift.2 hκ
      change #((ZFSet.sUnion x : ZFSet) : Set ZFSet) ≤ _
      rw [e]
      refine le_trans (Cardinal.mk_biUnion_le _ _) ?_
      refine le_trans (mul_le_mul' ?_ ?_ : _ ≤ Cardinal.lift.{1,0} κ * Cardinal.lift.{1,0} κ)
        (Cardinal.mul_eq_self hinf).le
      · exact (card_le_iff x κ).1 (her x hx).1
      · apply ciSup_le'
        rintro ⟨y, hy⟩
        exact (card_le_iff y κ).1 (her y ((her x hx).2 y hy)).1
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.1 hz
      exact (her y ((her x hx).2 y hy)).2 z hzy
  · intro m φ _ v _ a ha
    let b := ZFSet.sep (fun x => Sat A φ (Fin.cons x v)) a
    have hb : b ⊆ a := fun z hz => (ZFSet.mem_sep.1 hz).1
    exact ⟨b, mk b ((ZFSet.card_mono hb).trans (her a ha).1) (fun z hz => (her a ha).2 z (hb hz)),
      fun x => ZFSet.mem_sep⟩
  · intro m φ _ v _ a ha h
    have h' : ∀ i : Shrink.{0} a, ∃ y ∈ A, Sat A φ (Fin.cons y (Fin.cons ((equivShrink a).symm i).1 v)) :=
      fun i => h _ ((equivShrink a).symm i).2
    choose g hg hs using h'
    refine ⟨ZFSet.range g, mk _ ?_ ?_, fun x hx => ?_⟩
    · rw [card_le_iff]
      have e : ((ZFSet.range g : ZFSet) : Set ZFSet) = Set.range g := by
        ext z; simp
      change #((ZFSet.range g : ZFSet) : Set ZFSet) ≤ _
      rw [e]
      have h2 := Cardinal.mk_range_le_lift (f := g)
      rw [Cardinal.lift_id'.{0,1}] at h2
      exact h2.trans (Cardinal.lift_le.2 (her a ha).1)
    · intro y hy
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hy
      exact hg i
    · refine ⟨g (equivShrink a ⟨x, hx⟩), ZFSet.mem_range.2 ⟨_, rfl⟩, ?_⟩
      have := hs (equivShrink a ⟨x, hx⟩)
      simpa using this

lemma part2 (n : ℕ) (f : ZFSet.{0} → ZFSet.{0}) (hf : ERec n f) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (x : ZFSet.{0}) (hx : HerCard κ x) : HerCard κ (f x) := by
  obtain ⟨φ, _, h⟩ := hf
  obtain ⟨A, hA, hadm⟩ := exA κ hκ
  exact (hA _).1 (h A (hadm n) x ((hA x).2 hx)).1

lemma herOrd : ∀ o : Ordinal.{0}, o ≤ Ordinal.omega0 → HerCard ℵ₀ o.toZFSet := by
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro ho
    refine ZFSet.hereditarily_iff.2 ⟨?_, fun y hy => ?_⟩
    · rw [Ordinal.card_toZFSet, ← Ordinal.card_omega0]
      exact Ordinal.card_le_card ho
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
      exact ih a ha (ha.le.trans ho)

def U : Fm 2 :=
  .and (.neg (.bex 1 (.neg (.bex 1 (.mem 1 0)))))
    (.neg (.bex 0 (.bex 0 (.neg (.mem 0 3)))))

lemma union_rec (n : ℕ) : ERec n ZFSet.sUnion := by
  refine ⟨U, .delta0 (by simp [U, Delta0]), fun A hA x hx => ⟨hA.union x hx, fun y hy => ?_⟩⟩
  have tr : ∀ a ∈ A, ∀ b ∈ a, b ∈ A := fun a ha b hb => hA.trans.mem_trans hb ha
  have h1 : Sat A U ![x, y] ↔ (∀ z ∈ A, z ∈ y → ∃ w ∈ A, w ∈ x ∧ z ∈ w) ∧
      (∀ w ∈ A, w ∈ x → ∀ z ∈ A, z ∈ w → z ∈ y) := by
    change (¬ ∃ z ∈ A, z ∈ y ∧ ¬ ∃ w ∈ A, w ∈ x ∧ z ∈ w) ∧
      (¬ ∃ w ∈ A, w ∈ x ∧ ∃ z ∈ A, z ∈ w ∧ ¬ z ∈ y) ↔ _
    refine and_congr ?_ ?_
    · push Not; rfl
    · push Not; rfl
  rw [h1]
  constructor
  · rintro ⟨a, b⟩
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨w, _, hw⟩ := a z (tr y hy z hz) hz
      exact ⟨w, hw⟩
    · rintro ⟨w, hw, hzw⟩
      exact b w (tr x hx w hw) hw z (tr w (tr x hx w hw) z hzw) hzw
  · rintro rfl
    refine ⟨fun z _ hz => ?_, fun w _ hw z _ hz => ZFSet.mem_sUnion.2 ⟨w, hw, hz⟩⟩
    obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
    exact ⟨w, tr x hx w hw, hw, hzw⟩

end OMA_H_S

open OMA.S_mo_222286 OMA_H_S Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_222286.main := by
  have p4 : ∀ n f, ERec n f → ∀ x, HerCard Cardinal.aleph0 x → (f x).card ≤ Cardinal.aleph0 :=
    fun n f hf x hx => (ZFSet.hereditarily_iff.1 (part2 n f hf _ le_rfl x hx)).1
  refine ⟨?_, part2, ?_, p4, union_rec⟩
  · rintro m n f h ⟨φ, hφ, H⟩
    exact ⟨φ, hφ, fun A hA => H A (adm_mono h hA)⟩
  · intro n hf
    have := p4 n _ hf _ (herOrd _ le_rfl)
    rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0] at this
    exact not_lt_of_ge this (Cardinal.cantor _)
