import OMAStatements.S_mo_352830_c2
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Directed

open OMA.S_mo_352830_c2

namespace LatticeFactors

variable {P : Type} [CompleteLattice P] {M : P → P → Prop}

private theorem necessary (L : P → P → Prop) : ClosedClass (rightClass L) where
  arrow h := h.1
  ident _ := ⟨le_rfl, fun _ _ _ _ h => h⟩
  comp h k := ⟨h.1.trans k.1, fun a b l u v =>
    h.2 a b l u (k.2 a b l (u.trans h.1) v)⟩
  pull h k := ⟨inf_le_right, fun a b l u v =>
    le_inf (h.2 a b l (u.trans inf_le_left) (v.trans k)) v⟩
  prod _ x y h := ⟨iInf_mono fun i => (h i).1, fun a b l u v =>
    le_iInf fun i => (h i).2 a b l (u.trans (iInf_le x i)) (v.trans (iInf_le y i))⟩

private theorem least {x y z : P} (h : x ≤ z) (k : M z y) : middle M x y ≤ z :=
  iInf_le (fun t : {t : P // x ≤ t ∧ M t y} => t.val) ⟨z, h, k⟩

private theorem factor (c : ClosedClass M) (x y : P) (h : x ≤ y) :
    leftClass M x (middle M x y) ∧ M (middle M x y) y := by
  let S := {z : P // x ≤ z ∧ M z y}
  have : Nonempty S := ⟨⟨y, h, c.ident y⟩⟩
  have r : M (middle M x y) y := by
    have hr := c.prod S (fun z => z.val) (fun _ => y) (fun z => z.property.2)
    rw [iInf_const] at hr
    exact hr
  have e : x ≤ middle M x y := le_iInf fun z => z.property.1
  refine ⟨⟨e, ?_⟩, r⟩
  intro u v m xu zv
  have t := c.comp (c.pull m zv) r
  exact (least (le_inf xu e) t).trans inf_le_left

private theorem system (c : ClosedClass M) : WFS (leftClass M) M := by
  refine ⟨rfl, ?_, fun x y h => ⟨middle M x y, factor c x y h⟩⟩
  funext x y
  apply propext
  constructor
  · exact fun h => ⟨c.arrow h, fun _ _ l => l.2 x y h⟩
  · intro h
    obtain ⟨l, r⟩ := factor c x y h.1
    have eq := le_antisymm (h.2 x _ l le_rfl (c.arrow r)) l.1
    rw [eq] at r
    exact r

private theorem functorial (c : ClosedClass M) (x y u v : P)
    (h : x ≤ y) (k : u ≤ v) (a : x ≤ u) (b : y ≤ v) :
    middle M x y ≤ middle M u v := by
  obtain ⟨l, r⟩ := factor c x y h
  obtain ⟨l', r'⟩ := factor c u v k
  exact l.2 _ _ r' (a.trans l'.1) ((c.arrow r).trans b)

private theorem joins (c : ClosedClass M) (I : Type) [Preorder I] :
    ClosedUnderJoins M I ↔ PreservesJoins (middle M) I := by
  constructor
  · intro h x y hx hy f
    let z := fun i => middle M (x i) (y i)
    have hz : Monotone z :=
      fun i j ij => functorial c _ _ _ _ (f i) (f j) (hx ij) (hy ij)
    have r := h z y hz hy (fun i => (factor c _ _ (f i)).2)
    refine le_antisymm (least (iSup_mono fun i => (factor c _ _ (f i)).1.1) r) ?_
    exact iSup_le fun i => functorial c _ _ _ _ (f i) (iSup_mono f)
      (le_iSup x i) (le_iSup y i)
  · intro h x y hx hy f
    have xy := fun i => c.arrow (f i)
    have r := (factor c _ _ (iSup_mono xy)).2
    have fix : (fun i => middle M (x i) (y i)) = x := by
      funext i
      exact le_antisymm (least le_rfl (f i)) (factor c _ _ (xy i)).1.1
    rw [h x y hx hy xy, fix] at r
    exact r

-- Pick one index per distinct arrow in the diagram. A common upper bound
-- realizes the pointwise supremum, independently of the chosen class.
private theorem bounded (I : Type) [Preorder I] [Nonempty I]
    (bound : ∀ f : P × P → I, ∃ i, ∀ p, f p ≤ i) : ClosedUnderJoins M I := by
  intro x y hx hy f
  have rep : ∀ p : P × P, ∃ j : I, ∀ i, (x i, y i) = p → (x j, y j) = p := by
    intro p
    by_cases h : ∃ i, (x i, y i) = p
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨Classical.arbitrary I, fun i hi => (h ⟨i, hi⟩).elim⟩
  let g := fun p => Classical.choose (rep p)
  obtain ⟨j, hj⟩ := bound g
  have cover (i : I) : x i ≤ x j ∧ y i ≤ y j := by
    have eq : (x (g (x i, y i)), y (g (x i, y i))) = (x i, y i) :=
      Classical.choose_spec (rep (x i, y i)) i rfl
    exact ⟨(congrArg Prod.fst eq).ge.trans (hx (hj _)),
      (congrArg Prod.snd eq).ge.trans (hy (hj _))⟩
  rw [le_antisymm (iSup_le fun i => (cover i).1) (le_iSup x j),
      le_antisymm (iSup_le fun i => (cover i).2) (le_iSup y j)]
  exact f j

end LatticeFactors

open LatticeFactors

theorem OMA.solution : type_of% @OMA.S_mo_352830_c2.main := by
  intro P _ M
  refine ⟨⟨fun c => ⟨leftClass M, system c⟩, ?_⟩, ?_⟩
  · rintro ⟨L, h⟩
    rw [h.2.1]
    exact necessary L
  · intro c
    refine ⟨system c, factor c, functorial c, ?_⟩
    intro I _ _ _
    exact ⟨joins c I, fun b => (joins c I).mp (bounded I b)⟩
