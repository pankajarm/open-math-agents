import OMAStatements.S_mo_369529
import Mathlib

namespace OMA.W3061

open OMA.S_mo_369529

/-- Formula: the graph variable embeds the predecessors (in the current order) of element
variable `e` increasingly into the ordinals below ordinal variable `b`.
Uses element variables 2, 3, 4 and ordinal variables 2, 3, 4 internally. -/
def embF (e b : ℕ) : Formula :=
  .conj
    (.allElem 2 (.impl (.rel 2 e) (.not (.allOrd 2 (.not (.conj (.lt 2 b) (.graphMem 2 2)))))))
    (.allElem 3 (.allElem 4 (.allOrd 3 (.allOrd 4
      (.impl (.rel 3 4) (.impl (.rel 4 e)
        (.impl (.graphMem 3 3) (.impl (.graphMem 4 4) (.lt 3 4)))))))))

/-- Semantic counterpart of `embF`. -/
def EmbS {α : Type} (lev : Ordinal.{0}) (r : ElemRel α) (g : OrdGraph α) (x : α)
    (β : Ordinal.{0}) : Prop :=
  (∀ y, r y x → ∃ γ, γ < lev ∧ γ < β ∧ g y γ) ∧
  (∀ y1 y2 : α, ∀ γ1 < lev, ∀ γ2 < lev, r y1 y2 → r y2 x →
    g y1 γ1 → g y2 γ2 → γ1 < γ2)

theorem embF_holds {α : Type} (lev : Ordinal.{0}) (O : Set (ElemRel α)) (Gs : Set (OrdGraph α))
    (e b : ℕ) (he2 : e ≠ 2) (he3 : e ≠ 3) (he4 : e ≠ 4) (hb2 : b ≠ 2)
    (xs : ℕ → α) (os : ℕ → Ordinal.{0}) (g : OrdGraph α) (r : ElemRel α) :
    holds lev O Gs (embF e b) xs os g r ↔ EmbS lev r g (xs e) (os b) := by
  simp only [embF, holds, EmbS, Function.update_apply, he2, he3, he4, hb2, if_true, if_false,
    not_forall, not_not, not_and, Nat.reduceEqDiff, exists_prop]


/-- `∃ h ∈ Gs, ∃ β < lev, β < v ∧ EmbS lev r h y β`. -/
def PS {α : Type} (lev : Ordinal.{0}) (Gs : Set (OrdGraph α)) (r : ElemRel α) (y : α)
    (v : Ordinal.{0}) : Prop :=
  ∃ h ∈ Gs, ∃ β < lev, β < v ∧ EmbS lev r h y β

/-- Formula for `PS` with element variable `e`, bound ordinal variable 0. -/
def PF (e : ℕ) : Formula :=
  .not (.allGraph (.allOrd 1 (.not (.conj (.lt 1 0) (embF e 1)))))

theorem PF_holds {α : Type} (lev : Ordinal.{0}) (O : Set (ElemRel α)) (Gs : Set (OrdGraph α))
    (e : ℕ) (he2 : e ≠ 2) (he3 : e ≠ 3) (he4 : e ≠ 4)
    (xs : ℕ → α) (os : ℕ → Ordinal.{0}) (g : OrdGraph α) (r : ElemRel α) :
    holds lev O Gs (PF e) xs os g r ↔ PS lev Gs r (xs e) (os 0) := by
  simp only [PF, holds, embF_holds lev O Gs e 1 he2 he3 he4 (by decide), Function.update_apply,
    PS, if_true, if_false, not_forall, not_not, not_and, Nat.reduceEqDiff, exists_prop]

/-- The sentence: some bound `v` below the level makes `PS` progressive along every order. -/
def sentence : Formula :=
  .not (.allOrd 0 (.not (.allOrder (.allElem 0
    (.impl (.allElem 1 (.impl (.rel 1 0) (PF 1))) (PF 0))))))

theorem sentence_holds {α : Type} (lev : Ordinal.{0}) (O : Set (ElemRel α))
    (Gs : Set (OrdGraph α)) (xs : ℕ → α) (os : ℕ → Ordinal.{0}) (g : OrdGraph α)
    (r : ElemRel α) :
    holds lev O Gs sentence xs os g r ↔
      ∃ v < lev, ∀ s ∈ O, ∀ x, (∀ y, s y x → PS lev Gs s y v) → PS lev Gs s x v := by
  simp only [sentence, holds, PF_holds lev O Gs 1 (by decide) (by decide) (by decide),
    PF_holds lev O Gs 0 (by decide) (by decide) (by decide), Function.update_apply,
    if_true, if_false, not_forall, Nat.reduceEqDiff, exists_prop, not_exists, not_and, not_not]

/-- The defining formula for the rank graph below a pivot. -/
def psiF : Formula :=
  .conj (.rel 0 1) (.conj (.not (.allGraph (.not (embF 0 1))))
    (.allOrd 5 (.impl (.lt 5 1) (.allGraph (.not (embF 0 5))))))

theorem psi_holds {α : Type} (lev : Ordinal.{0}) (O : Set (ElemRel α)) (Gs : Set (OrdGraph α))
    (z y : α) (β : Ordinal.{0}) (g0 : OrdGraph α) (w : ElemRel α) :
    holds lev O Gs psiF (Function.update (fun _ => z) 0 y) (fun _ => β) g0 w ↔
      (w y z ∧ (∃ h ∈ Gs, EmbS lev w h y β) ∧
        (∀ β' < lev, β' < β → ∀ h ∈ Gs, ¬ EmbS lev w h y β')) := by
  simp only [psiF, holds, embF_holds lev O Gs 0 1 (by decide) (by decide) (by decide) (by decide),
    embF_holds lev O Gs 0 5 (by decide) (by decide) (by decide) (by decide),
    Function.update_apply, if_true, if_false, not_forall, not_not, Nat.reduceEqDiff, exists_prop]

theorem emb_typein_le {α : Type} {lev : Ordinal.{0}} {w : ElemRel α} [IsWellOrder α w]
    {g : OrdGraph α} {x : α} {β : Ordinal.{0}} (h : EmbS lev w g x β) :
    Ordinal.typein w x ≤ β := by
  have key : ∀ y, (w y x → ∀ γ, γ < lev → g y γ → Ordinal.typein w y ≤ γ) := by
    intro y
    refine (IsWellFounded.wf (r := w)).induction
      (C := fun y => w y x → ∀ γ, γ < lev → g y γ → Ordinal.typein w y ≤ γ) y ?_
    intro y IH hyx γ hγ hgy
    refine le_of_forall_lt (fun δ hδ => ?_)
    obtain ⟨z, rfl⟩ := Ordinal.typein_surj w (hδ.trans (Ordinal.typein_lt_type w y))
    have hzy : w z y := (Ordinal.typein_lt_typein w).1 hδ
    have hzx : w z x := _root_.trans hzy hyx
    obtain ⟨γz, hγz, -, hgz⟩ := h.1 z hzx
    exact (IH z hzy hzx γz hγz hgz).trans_lt (h.2 z y γz hγz γ hγ hzy hyx hgz hgy)
  refine le_of_forall_lt (fun δ hδ => ?_)
  obtain ⟨z, rfl⟩ := Ordinal.typein_surj w (hδ.trans (Ordinal.typein_lt_type w x))
  have hzx : w z x := (Ordinal.typein_lt_typein w).1 hδ
  obtain ⟨γz, hγz, hγzβ, hgz⟩ := h.1 z hzx
  exact (key z hzx γz hγz hgz).trans_lt hγzβ

theorem emb_acc {α : Type} {lev : Ordinal.{0}} {r : ElemRel α} [IsTrans α r]
    {g : OrdGraph α} {y : α} {β : Ordinal.{0}} (h : EmbS lev r g y β) : Acc r y := by
  have key : ∀ γ : Ordinal.{0}, γ < lev → ∀ z, r z y → g z γ → Acc r z := by
    intro γ
    refine WellFoundedLT.induction
      (motive := fun γ => γ < lev → ∀ z, r z y → g z γ → Acc r z) γ ?_
    intro γ IH
    · intro hγ z hzy hgz
      refine Acc.intro _ (fun z' hz'z => ?_)
      have hz'y : r z' y := _root_.trans hz'z hzy
      obtain ⟨γ', hγ', -, hg'⟩ := h.1 z' hz'y
      exact IH γ' (h.2 z' z γ' hγ' γ hγ hz'z hzy hg' hgz) hγ' z' hz'y hg'
  refine Acc.intro _ (fun z hzy => ?_)
  obtain ⟨γ, hγ, -, hgz⟩ := h.1 z hzy
  exact key γ hγ z hzy hgz

theorem splice_wf {α : Type} (base r : ElemRel α) [IsTrans α r] (hbase : WellFounded base)
    (x : α) (hx : Acc r x) : WellFounded (spliceOrder base r x) := by
  have hlow : ∀ b, (r b x ∨ b = x) → Acc r b := by
    rintro b (hb | rfl)
    · exact hx.inv hb
    · exact hx
  have low : ∀ b, Acc r b → (r b x ∨ b = x) → Acc (spliceOrder base r x) b := by
    intro b hb
    induction hb with
    | intro b _ IH =>
      intro hbx
      refine Acc.intro _ (fun a hab => ?_)
      have hab' : r a b := by
        simp only [spliceOrder] at hab
        rw [if_pos hbx] at hab
        exact hab
      refine IH a hab' (Or.inl ?_)
      rcases hbx with hbx | rfl
      · exact _root_.trans hab' hbx
      · exact hab'
  refine ⟨fun b => ?_⟩
  refine hbase.induction (C := fun b => Acc (spliceOrder base r x) b) b ?_
  intro b IH
  by_cases hbx : r b x ∨ b = x
  · exact low b (hlow b hbx) hbx
  · refine Acc.intro _ (fun a hab => ?_)
    simp only [spliceOrder] at hab
    rw [if_neg hbx] at hab
    rcases hab with ha | ha
    · exact low a (hlow a ha) ha
    · exact IH a ha

theorem mkWO {α : Type} {s : ElemRel α} (h1 : IsStrictTotalOrder α s) (h2 : WellFounded s) :
    IsWellOrder α s :=
  { toIsWellFounded := ⟨h2⟩, toTrichotomous := h1.toTrichotomous }

theorem rank_emb {α : Type} {lev : Ordinal.{0}} {w : ElemRel α} [IsWellOrder α w]
    {g : OrdGraph α} {y : α}
    (hgc : ∀ y' γ, g y' γ ↔ (w y' y ∧ γ = Ordinal.typein w y'))
    (hlev : Ordinal.typein w y ≤ lev) : EmbS lev w g y (Ordinal.typein w y) := by
  refine ⟨fun y' hy' => ⟨Ordinal.typein w y',
    ((Ordinal.typein_lt_typein w).2 hy').trans_le hlev, (Ordinal.typein_lt_typein w).2 hy',
    (hgc _ _).2 ⟨hy', rfl⟩⟩, ?_⟩
  intro y1 y2 γ1 _ γ2 _ h12 _ hg1 hg2
  rw [((hgc _ _).1 hg1).2, ((hgc _ _).1 hg2).2]
  exact (Ordinal.typein_lt_typein w).2 h12

theorem rank_graph (L : AdmissibleLevel) (w : ElemRel L.Carrier) (hw : w ∈ L.recOrders)
    [IsWellOrder L.Carrier w] (z : L.Carrier) :
    ∃ g ∈ L.graphs (L.height + Ordinal.omega0 + Ordinal.omega0 * Ordinal.typein w z +
        Ordinal.omega0),
      ∀ y γ, g y γ ↔ (w y z ∧ γ = Ordinal.typein w y) := by
  refine (IsWellFounded.wf (r := w)).induction
    (C := fun z => ∃ g ∈ L.graphs (L.height + Ordinal.omega0 +
      Ordinal.omega0 * Ordinal.typein w z + Ordinal.omega0),
      ∀ y γ, g y γ ↔ (w y z ∧ γ = Ordinal.typein w y)) z ?_
  intro z IH
  have hpred : ∀ y, w y z → ∃ g ∈ L.graphs (L.height + Ordinal.omega0 +
      Ordinal.omega0 * Ordinal.typein w z),
      ∀ y' γ, g y' γ ↔ (w y' y ∧ γ = Ordinal.typein w y') := by
    intro y hy
    obtain ⟨g, hg, hgc⟩ := IH y hy
    refine ⟨g, L.graphs_mono ?_ hg, hgc⟩
    rw [add_assoc (L.height + Ordinal.omega0), ← mul_add_one]
    exact add_le_add_right (mul_le_mul_right
      (Order.add_one_le_of_lt ((Ordinal.typein_lt_typein w).2 hy)) _) _
  have hdef := L.graphs_def (L.height + Ordinal.omega0 + Ordinal.omega0 * Ordinal.typein w z)
    le_self_add w hw z psiF
  refine ⟨_, hdef, fun y γ => ?_⟩
  rw [psi_holds]
  have hzl : Ordinal.typein w z ≤
      L.height + Ordinal.omega0 + Ordinal.omega0 * Ordinal.typein w z :=
    (Ordinal.le_mul_right _ Ordinal.omega0_pos).trans le_add_self
  constructor
  · rintro ⟨hγ, hyz, ⟨h, _, hemb⟩, hmin⟩
    refine ⟨hyz, le_antisymm ?_ (emb_typein_le hemb)⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨g, hg, hgc⟩ := hpred y hyz
    exact hmin (Ordinal.typein w y) (hlt.trans hγ) hlt g hg
      (rank_emb hgc ((hlt.trans hγ).le))
  · rintro ⟨hyz, rfl⟩
    have hyl := ((Ordinal.typein_lt_typein w).2 hyz).trans_le hzl
    refine ⟨hyl, hyz, ?_, ?_⟩
    · obtain ⟨g, hg, hgc⟩ := hpred y hyz
      exact ⟨g, hg, rank_emb hgc hyl.le⟩
    · intro β' _ hlt h _ hemb
      exact absurd (emb_typein_le hemb) (not_le.2 hlt)

theorem sat_iff (L : AdmissibleLevel) (level : Ordinal.{0}) :
    L.Satisfies level sentence ↔ L.recSup < level := by
  unfold AdmissibleLevel.Satisfies
  rw [sentence_holds]
  constructor
  · rintro ⟨v, hv, H⟩
    refine lt_of_le_of_lt (Ordinal.iSup_le ?_) hv
    rintro ⟨w, hwO, hwo⟩
    show @Ordinal.type _ w hwo ≤ v
    have hall : ∀ x, PS level (L.graphs level) w x v := fun x =>
      (IsWellFounded.wf (r := w)).induction (C := fun x => PS level (L.graphs level) w x v) x
        (fun x IH => H w hwO x IH)
    have hlt : ∀ x, Ordinal.typein w x < v := fun x => by
      obtain ⟨h, _, β, _, hβv, hemb⟩ := hall x
      exact (emb_typein_le hemb).trans_lt hβv
    by_contra hc
    rw [not_le] at hc
    obtain ⟨x, hx⟩ := Ordinal.typein_surj w hc
    exact (hlt x).ne hx
  · intro hrec
    refine ⟨L.recSup, hrec, fun r hr x H => ?_⟩
    have hso : IsStrictTotalOrder L.Carrier r := L.recOrders_strict r hr
    have hacc : Acc r x := Acc.intro _ (fun y hy => by
      obtain ⟨h, _, β, _, _, hemb⟩ := H y hy
      exact emb_acc hemb)
    have hwO : spliceOrder L.baseOrd r x ∈ L.recOrders := L.recOrders_splice r hr x
    have hwo : IsWellOrder L.Carrier (spliceOrder L.baseOrd r x) :=
      mkWO (L.recOrders_strict _ hwO) (splice_wf L.baseOrd r L.baseOrd_wf x hacc)
    obtain ⟨g, hg, hgc⟩ := rank_graph L _ hwO x
    obtain ⟨s, hsO, hso', hpad⟩ := L.recOrders_pad _ hwO hwo
    have hs_le : @Ordinal.type _ s hso' ≤ L.recSup :=
      Ordinal.le_iSup (fun r : {r : ElemRel L.Carrier // r ∈ L.recOrders ∧
        IsWellOrder L.Carrier r} => @Ordinal.type _ r.val r.property.2) ⟨s, hsO, hso'⟩
    have hP : padStage L.height (Ordinal.type (spliceOrder L.baseOrd r x)) ≤ L.recSup :=
      hpad.trans hs_le
    have hchain : L.height + Ordinal.omega0 +
        Ordinal.omega0 * Ordinal.typein (spliceOrder L.baseOrd r x) x + Ordinal.omega0 ≤
        L.recSup := by
      refine le_trans ?_ hP
      unfold padStage
      rw [add_assoc (L.height + Ordinal.omega0), ← mul_add_one]
      exact add_le_add_right (mul_le_mul_right
        (Order.add_one_le_of_lt (Ordinal.typein_lt_type _ x)) _) _
    have htype : Ordinal.type (spliceOrder L.baseOrd r x) ≤ L.recSup := by
      refine le_trans ?_ hP
      unfold padStage
      exact (Ordinal.le_mul_right _ Ordinal.omega0_pos).trans le_add_self
    have htx : Ordinal.typein (spliceOrder L.baseOrd r x) x < L.recSup :=
      (Ordinal.typein_lt_type _ x).trans_le htype
    have hwr : ∀ a, spliceOrder L.baseOrd r x a x ↔ r a x := fun a => by
      simp only [spliceOrder]
      rw [if_pos (Or.inr rfl)]
    refine ⟨g, L.graphs_mono (hchain.trans hrec.le) hg, _, htx.trans hrec, htx, ?_, ?_⟩
    · intro y hy
      have hyw := (hwr y).2 hy
      exact ⟨_, ((Ordinal.typein_lt_typein _).2 hyw).trans (htx.trans hrec),
        (Ordinal.typein_lt_typein _).2 hyw, (hgc y _).2 ⟨hyw, rfl⟩⟩
    · intro y1 y2 γ1 _ γ2 _ h12 h2x hg1 hg2
      obtain ⟨_, rfl⟩ := (hgc _ _).1 hg1
      obtain ⟨_, rfl⟩ := (hgc _ _).1 hg2
      have h12' : spliceOrder L.baseOrd r x y1 y2 := by
        simp only [spliceOrder]
        rw [if_pos (Or.inl h2x)]
        exact h12
      exact (Ordinal.typein_lt_typein _).2 h12'

theorem aux : ∃ φ : Formula, wellScoped [] [] false false φ = true ∧
    ∀ (levels : Set AdmissibleLevel) (level : Ordinal.{0}),
      ModelsSentence levels level φ ↔ IsRecursivelyClosed levels level :=
  ⟨sentence, by decide, fun _ level =>
    forall₂_congr fun L _ => imp_congr_right fun _ => sat_iff L level⟩

end OMA.W3061

theorem OMA.solution : type_of% @OMA.S_mo_369529.main := OMA.W3061.aux

