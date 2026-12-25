import OMAStatements.S_mo_392085
import Mathlib

namespace OMA_H_S
open OMA.S_mo_392085

noncomputable def F (S : Set Or) : Or → Or :=
  wellFounded_lt.fix fun x ih => sInf {r | ∀ y, ∀ h : y < x, y ∈ S → ih y h < r}

lemma F_eq (S : Set Or) (x : Or) : F S x = sInf {r | ∀ y, y < x → y ∈ S → F S y < r} := by
  unfold F
  rw [WellFounded.fix_eq]

lemma F_le (S : Set Or) (x : Or) : F S x ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rw [F_eq]
    exact csInf_le' fun y hy _ => lt_of_le_of_lt (ih y hy) hy

lemma F_mono (S : Set Or) {x y : Or} (h : y < x) (hy : y ∈ S) : F S y < F S x := by
  have ne : {r | ∀ y, y < x → y ∈ S → F S y < r}.Nonempty :=
    ⟨x, fun y hy _ => lt_of_le_of_lt (F_le S y) hy⟩
  have := csInf_mem ne
  rw [← F_eq] at this
  exact this y h hy

lemma F_down (S : Set Or) (x : Or) : ∀ r < F S x, ∃ y ∈ S, y < x ∧ F S y = r := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro r hr
    rw [F_eq] at hr
    have := notMem_of_lt_csInf' hr
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at this
    obtain ⟨y, hy, hyS, hle⟩ := this
    rcases hle.eq_or_lt with h | h
    · exact ⟨y, hyS, hy, h.symm⟩
    · obtain ⟨z, hz, hzy, e⟩ := ih y hy r h
      exact ⟨z, hz, hzy.trans hy, e⟩

lemma otp_eq (S : Set Or) (c : Or) (hS : ∀ x ∈ S, x < c) : otp S = F S c := by
  unfold otp
  apply le_antisymm
  · exact csInf_le' ⟨F S, fun a ha b _ hab => F_mono S hab ha, fun x hx => F_mono S (hS x hx) hx⟩
  · refine le_csInf ⟨F S c, F S, fun a ha b _ hab => F_mono S hab ha, fun x hx => F_mono S (hS x hx) hx⟩ ?_
    rintro r ⟨h, hm, hr⟩
    have key : ∀ x, x ∈ S → F S x ≤ h x := by
      intro x
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro hx
        rw [F_eq]
        exact csInf_le' fun y hy hyS => lt_of_le_of_lt (ih y hy hyS) (hm hyS hx hy)
    by_contra hc
    obtain ⟨y, hy, _, e⟩ := F_down S c r (not_le.1 hc)
    exact absurd (hr y hy) (not_lt.2 (e ▸ key y hy))

lemma F_cut (S : Set Or) (x : Or) : ∀ z ≤ x, F (S ∩ Set.Iio x) z = F S z := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hz
    rw [F_eq, F_eq S]
    congr 1
    ext r
    constructor
    · intro h y hy hyS
      have hyx := lt_of_lt_of_le hy hz
      rw [← ih y hy hyx.le]
      exact h y hy ⟨hyS, hyx⟩
    · intro h y hy hyS
      rw [ih y hy (lt_of_lt_of_le hy hz).le]
      exact h y hy hyS.1

lemma canon_F (e : Or → Or) (b a x : Or) (hx : x ≤ b) :
    canon e x a = F {y | y < b ∧ e y < a} x := by
  have : {y | y < x ∧ e y < a} = {y | y < b ∧ e y < a} ∩ Set.Iio x := by
    ext y
    exact ⟨fun h => ⟨⟨lt_of_lt_of_le h.1 hx, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  unfold canon
  rw [this, otp_eq _ x (fun y hy => hy.2), F_cut _ _ _ le_rfl]

section
variable {g : Or} {U : Set (Set Or)} (hU : IsNormal g U)
include hU

lemma mono {X Y : Set Or} (h : X ∈ U) (s : X ⊆ Y) : Y ∈ U := hU.up X h Y s

lemma nd {X : Set Or} (h : X ∈ U) (h' : Xᶜ ∈ U) : False := by
  have := hU.inter _ h _ h'
  rw [Set.inter_compl_self] at this
  exact hU.empty this

lemma wf (Fn : Set (Or → Or)) : WellFounded (Lt U Fn) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  let X : ℕ → Set Or := fun n => {a | s (n+1) a < s n a}
  have hX : ∀ n, X n ∈ U := fun n => (hs n).2.2
  have : ∃ a, ∀ n, a ∈ X n := by
    by_contra hc
    push Not at hc
    let h : Or → Or := fun a => ((Nat.find (hc a) : ℕ) : Or)
    have h1 : Set.Ioi Ordinal.omega0 ∈ U := hU.tail _ hU.uncountable
    obtain ⟨t, ht⟩ := hU.normal _ h1 h fun a ha => lt_trans (Ordinal.natCast_lt_omega0 _) ha
    have : ∃ a, a ∈ {a | a ∈ Set.Ioi Ordinal.omega0 ∧ h a = t} := by
      by_contra hn
      push Not at hn
      exact hU.empty (mono hU ht fun a ha => (hn a ha).elim)
    obtain ⟨a0, _, ha0⟩ := this
    refine nd hU (hX (Nat.find (hc a0))) (mono hU ht fun a ha => ?_)
    have : Nat.find (hc a) = Nat.find (hc a0) := by
      have := ha.2.trans ha0.symm
      exact Nat.cast_injective this
    have h2 := Nat.find_spec (hc a)
    rwa [this] at h2
  obtain ⟨a, ha⟩ := this
  exact (wellFounded_iff_isEmpty_descending_chain.1 (wellFounded_lt (α := Or))).false
    ⟨fun n => s n a, fun n => ha n⟩

lemma val_eq (Fn : Set (Or → Or)) (f : Or → Or) : val U Fn f = ((wf hU Fn).apply f).rank := by
  unfold val
  rw [dif_pos (wf hU Fn)]

lemma val_lt {Fn : Set (Or → Or)} {f f' : Or → Or} (h : Lt U Fn f f') : val U Fn f < val U Fn f' := by
  rw [val_eq hU, val_eq hU]
  exact Acc.rank_lt_of_rel _ h

lemma val_congr {Fn : Set (Or → Or)} {f f' : Or → Or} (hf : f ∈ Fn) (hf' : f' ∈ Fn)
    (h : {a | f a = f' a} ∈ U) : val U Fn f = val U Fn f' := by
  have : ∀ p, Lt U Fn p f ↔ Lt U Fn p f' := by
    intro p
    constructor
    · rintro ⟨hp, _, l⟩
      refine ⟨hp, hf', mono hU (hU.inter _ l _ h) fun a ha => ?_⟩
      exact lt_of_lt_of_eq ha.1 ha.2
    · rintro ⟨hp, _, l⟩
      refine ⟨hp, hf, mono hU (hU.inter _ l _ h) fun a ha => ?_⟩
      exact lt_of_lt_of_eq ha.1 ha.2.symm
  rw [val_eq hU, val_eq hU, Acc.rank_eq, Acc.rank_eq]
  exact Equiv.iSup_congr (Equiv.subtypeEquivRight this) fun _ => rfl

variable {b : Or} {e : Or → Or} (inj : Set.InjOn e (Set.Iio b)) (he : ∀ x < b, e x < g)
include inj he

lemma below {c : Or} (hc : c ≤ b) {h : Or → Or} (hl : {a | h a < canon e c a} ∈ U) :
    ∃ c' < c, {a | h a = canon e c' a} ∈ U := by
  classical
  have key : ∀ a, h a < canon e c a → ∃ x, x < c ∧ e x < a ∧ h a = canon e x a := by
    intro a ha
    rw [canon_F e b a c hc] at ha
    obtain ⟨y, hy, hyc, eq⟩ := F_down _ _ _ ha
    exact ⟨y, hyc, hy.2, by rw [canon_F e b a y hy.1.le, eq]⟩
  choose! x hx using key
  obtain ⟨t, ht⟩ := hU.normal _ hl (fun a => e (x a)) fun a ha => (hx a ha).2.1
  have : ∃ a, a ∈ {a | a ∈ {a | h a < canon e c a} ∧ e (x a) = t} := by
    by_contra hn
    push Not at hn
    exact hU.empty (mono hU ht fun a ha => (hn a ha).elim)
  obtain ⟨a0, ha0, t0⟩ := this
  refine ⟨x a0, (hx a0 ha0).1, mono hU ht fun a ha => ?_⟩
  have : x a = x a0 := inj (lt_of_lt_of_le (hx a ha.1).1 hc) (lt_of_lt_of_le (hx a0 ha0).1 hc)
    (ha.2.trans t0.symm)
  show h a = canon e (x a0) a
  rw [← this]
  exact (hx a ha.1).2.2

lemma up {c c' : Or} (hc : c ≤ b) (h : c' < c) : {a | canon e c' a < canon e c a} ∈ U := by
  have hb := lt_of_lt_of_le h hc
  refine mono hU (hU.tail _ (he c' hb)) fun a ha => ?_
  show canon e c' a < canon e c a
  rw [canon_F e b a c hc, canon_F e b a c' (h.le.trans hc)]
  exact F_mono _ h ⟨hb, ha⟩

lemma rep (Fn : Set (Or → Or)) (hF : ∀ c ≤ b, canon e c ∈ Fn) :
    ∀ c ≤ b, val U Fn (canon e c) = Ordinal.lift.{1} c := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    apply le_antisymm
    · rw [val_eq hU, Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨p, hp⟩ => ?_
      obtain ⟨c', h', eq⟩ := below hU inj he hc hp.2.2
      have h1 := val_congr hU hp.1 (hF c' (h'.le.trans hc)) eq
      rw [ih c' h' (h'.le.trans hc), val_eq hU] at h1
      rw [Order.succ_le_iff]
      exact h1.trans_lt (Ordinal.lift_lt.2 h')
    · refine le_of_forall_lt fun r hr => ?_
      obtain ⟨c', rfl⟩ := Ordinal.mem_range_lift_of_le hr.le
      have h' := Ordinal.lift_lt.1 hr
      rw [← ih c' h' (h'.le.trans hc)]
      exact val_lt hU ⟨hF c' (h'.le.trans hc), hF c hc, up hU inj he hc h'⟩

lemma uniq {c : Or} (hc : c ≤ b) {h : Or → Or} (hv : val U Set.univ h = Ordinal.lift.{1} c) :
    {a | h a = canon e c a} ∈ U := by
  have R := rep hU inj he Set.univ (fun _ _ => Set.mem_univ _)
  have n1 : ¬ {a | h a < canon e c a} ∈ U := by
    intro hl
    obtain ⟨c', h', eq⟩ := below hU inj he hc hl
    have h1 := val_congr hU (Fn := Set.univ) (Set.mem_univ h) (Set.mem_univ _) eq
    rw [hv, R c' (h'.le.trans hc)] at h1
    exact h'.ne' (Ordinal.lift_inj.1 h1)
  have n2 : ¬ {a | canon e c a < h a} ∈ U := by
    intro hl
    have := val_lt hU (Fn := Set.univ) ⟨Set.mem_univ _, Set.mem_univ _, hl⟩
    rw [hv, R c hc] at this
    exact lt_irrefl _ this
  have m1 := (hU.ultra _).resolve_left n1
  have m2 := (hU.ultra _).resolve_left n2
  refine mono hU (hU.inter _ m1 _ m2) fun a ha => ?_
  exact le_antisymm (not_lt.1 ha.2) (not_lt.1 ha.1)
end
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_392085.main := by
  intro d o U hN hC W hW hI g hg b hb
  obtain ⟨e, hF, inj, he⟩ := hI g hg b hb
  have hU := hN g hg b hb
  have mem : ∀ c ≤ b, OMA.S_mo_392085.FnIn W g (OMA.S_mo_392085.canon e c) :=
    fun c hc => hW.recursion g hg b e hF inj he c hc
  have R := OMA_H_S.rep hU inj he {f | OMA.S_mo_392085.FnIn W g f} mem
  obtain ⟨h1, h2⟩ := hC g hg b hb
  have ho := OMA_H_S.uniq hU inj he le_rfl h1
  refine ⟨?_, fun b' hb' => ?_⟩
  · rw [OMA_H_S.val_congr hU (Fn := {f | OMA.S_mo_392085.FnIn W g f}) (hW.order g hg) (mem b le_rfl) ho]
    exact R b le_rfl
  · obtain ⟨f, _, hv, hX⟩ := h2 b' hb'
    have hf := OMA_H_S.uniq hU inj he hb'.le hv
    refine ⟨_, mem b' hb'.le, R b' hb'.le, fun X _ => ?_⟩
    rw [hX X (Set.mem_univ _)]
    constructor
    · intro h
      refine OMA_H_S.mono hU (hU.inter _ h _ hf) fun a ha => ?_
      have h1 := ha.1
      have h2 : f a = _ := ha.2
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      rwa [h2] at h1
    · intro h
      refine OMA_H_S.mono hU (hU.inter _ h _ hf) fun a ha => ?_
      have h1 := ha.1
      have h2 : f a = _ := ha.2
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      rwa [h2]
