import OMAStatements.S_mo_496565
import Mathlib
-- Credit: @pankajarm

namespace OMA.X496565

open Monoid

def Fam (G H : Type) : Bool → Type
  | false => G
  | true => H

instance famGroup (G H : Type) [Group G] [Group H] : ∀ b, Group (Fam G H b)
  | false => inferInstanceAs (Group G)
  | true => inferInstanceAs (Group H)

def phi {G H C : Type} [Group G] [Group H] [Group C] (ιG : C →* G) (ιH : C →* H) :
    ∀ b, C →* Fam G H b
  | false => ιG
  | true => ιH

abbrev PP {G H C : Type} [Group G] [Group H] [Group C] (ιG : C →* G) (ιH : C →* H) :=
  Monoid.PushoutI (phi ιG ιH)

section
variable {G H C : Type} [Group G] [Group H] [Group C] (ιG : C →* G) (ιH : C →* H)

theorem phi_inj (hG : Function.Injective ιG) (hH : Function.Injective ιH) :
    ∀ b, Function.Injective (phi ιG ιH b)
  | false => hG
  | true => hH

def toP : OMA.S_mo_496565.AmalgamProd ιG ιH →* PP ιG ιH :=
  QuotientGroup.lift _ (Monoid.Coprod.lift (PushoutI.of (φ := phi ιG ιH) false : G →* PP ιG ιH)
    (PushoutI.of (φ := phi ιG ιH) true : H →* PP ιG ιH)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
    erw [Monoid.Coprod.lift_apply_inl (P := PP ιG ιH), Monoid.Coprod.lift_apply_inr (P := PP ιG ιH)]
    have h1 := PushoutI.of_apply_eq_base (phi ιG ιH) false c
    have h2 := PushoutI.of_apply_eq_base (phi ιG ιH) true c
    exact (congrArg₂ (fun a b => a * b⁻¹) h1 h2).trans (mul_inv_cancel _))

theorem toP_inl (g : G) : toP ιG ιH (OMA.S_mo_496565.amalgamInl ιG ιH g) =
    PushoutI.of (φ := phi ιG ιH) false g := by
  simp [toP, OMA.S_mo_496565.amalgamInl]
  exact Monoid.Coprod.lift_apply_inl _ _ _

theorem toP_inr (h : H) : toP ιG ιH (OMA.S_mo_496565.amalgamInr ιG ιH h) =
    PushoutI.of (φ := phi ιG ιH) true h := by
  simp [toP, OMA.S_mo_496565.amalgamInr]
  exact Monoid.Coprod.lift_apply_inr _ _ _

theorem inl_eq_inr (c : C) : OMA.S_mo_496565.amalgamInl ιG ιH (ιG c) =
    OMA.S_mo_496565.amalgamInr ιG ιH (ιH c) := by
  simp only [OMA.S_mo_496565.amalgamInl, OMA.S_mo_496565.amalgamInr, MonoidHom.coe_comp,
    Function.comp_apply, QuotientGroup.mk'_apply]
  rw [QuotientGroup.eq_iff_div_mem]
  exact Subgroup.subset_normalClosure ⟨c, by simp [div_eq_mul_inv]⟩

def famHom : ∀ b, Fam G H b →* OMA.S_mo_496565.AmalgamProd ιG ιH
  | false => OMA.S_mo_496565.amalgamInl ιG ιH
  | true => OMA.S_mo_496565.amalgamInr ιG ιH

def fromP : PP ιG ιH →* OMA.S_mo_496565.AmalgamProd ιG ιH :=
  PushoutI.lift (famHom ιG ιH) ((OMA.S_mo_496565.amalgamInl ιG ιH).comp ιG) (by
    intro b
    cases b
    · rfl
    · ext c
      exact (inl_eq_inr ιG ιH c).symm)

theorem from_to (a : OMA.S_mo_496565.AmalgamProd ιG ιH) : fromP ιG ιH (toP ιG ιH a) = a := by
  have : (fromP ιG ιH).comp (toP ιG ιH) = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    apply Monoid.Coprod.hom_ext
    · ext g
      simp [toP, fromP]
      rfl
    · ext g
      simp [toP, fromP]
      rfl
  exact DFunLike.congr_fun this a

theorem toP_inj : Function.Injective (toP ιG ιH) :=
  Function.LeftInverse.injective (from_to ιG ιH)

abbrev Lt (G H : Type) := Σ b, Fam G H b

def lp (L : List (Lt G H)) : PP ιG ιH :=
  (L.map fun l => PushoutI.of (φ := phi ιG ιH) l.1 l.2).prod

def invl (l : Lt G H) : Lt G H := ⟨l.1, l.2⁻¹⟩

theorem lp_append (L1 L2 : List (Lt G H)) : lp ιG ιH (L1 ++ L2) = lp ιG ιH L1 * lp ιG ιH L2 := by
  simp [lp]

theorem lp_single (l : Lt G H) : lp ιG ιH [l] = PushoutI.of (φ := phi ιG ιH) l.1 l.2 := by
  simp [lp]

theorem lp_nil : lp ιG ιH ([] : List (Lt G H)) = 1 := by
  simp [lp]

theorem lp_inv (L : List (Lt G H)) : lp ιG ιH (L.map invl).reverse = (lp ιG ιH L)⁻¹ := by
  induction L with
  | nil => simp [lp]
  | cons a L ih =>
    rw [List.map_cons, List.reverse_cons, lp_append, ih, lp_single]
    simp [lp, invl, mul_inv_rev]
    exact map_inv (PushoutI.of (φ := phi ιG ιH) a.fst) a.snd

theorem ofCoprodI_wordprod (w : CoprodI.Word (Fam G H)) :
    PushoutI.ofCoprodI (φ := phi ιG ιH) w.prod = lp ιG ιH w.toList := by
  simp [CoprodI.Word.prod, lp, map_list_prod, List.map_map, Function.comp_def,
    PushoutI.ofCoprodI_of]

theorem KL (hG : Function.Injective ιG) (hH : Function.Injective ιH)
    (L : List (Lt G H)) (hred : ∀ l ∈ L, l.2 ∉ (phi ιG ιH l.1).range)
    (hch : L.IsChain (fun a b => a.1 ≠ b.1)) (z : Lt G H)
    (hz : z.2 ∉ (phi ιG ιH z.1).range) (hl : ∀ l ∈ L.getLast?, l.1 ≠ z.1) :
    lp ιG ιH L * PushoutI.of (φ := phi ιG ιH) z.1 z.2 * (lp ιG ιH L)⁻¹ ∉
      (PushoutI.base (phi ιG ιH)).range := by
  intro hmem
  let M := L ++ [z] ++ (L.map invl).reverse
  have hMred : ∀ l ∈ M, l.2 ∉ (phi ιG ιH l.1).range := by
    intro l hl
    simp only [M, List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_map] at hl
    rcases hl with (h | h) | ⟨a, ha, rfl⟩
    · exact hred l h
    · subst h; exact hz
    · intro hm
      have h3 : (a.2⁻¹)⁻¹ ∈ (phi ιG ιH a.1).range := inv_mem hm
      rw [inv_inv] at h3
      exact hred a ha h3
  have hne1 : ∀ l ∈ M, l.2 ≠ 1 := fun l hl h => hMred l hl (h ▸ one_mem _)
  have hMch : M.IsChain (fun a b => a.1 ≠ b.1) := by
    simp only [M]
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hch, List.isChain_singleton _, by simpa using hl⟩, ?_, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hch.imp (fun a b h => Ne.symm h)
    · intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [List.head?_reverse, List.getLast?_map] at hy
      simp only [Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact Ne.symm (hl a ha)
  let w : CoprodI.Word (Fam G H) := ⟨M, hne1, hMch⟩
  have hw : PushoutI.Reduced (phi ιG ιH) w := fun g hg => hMred g hg
  have hprod : PushoutI.ofCoprodI (φ := phi ιG ιH) w.prod =
      lp ιG ιH L * PushoutI.of (φ := phi ιG ιH) z.1 z.2 * (lp ιG ιH L)⁻¹ := by
    rw [ofCoprodI_wordprod]
    show lp ιG ιH M = _
    simp only [M, lp_append, lp_inv, lp_single]
  have h := hw.eq_empty_of_mem_range (phi_inj ιG ιH hG hH) (hprod ▸ hmem)
  have h2 := congrArg CoprodI.Word.toList h
  simp [w, M, CoprodI.Word.empty] at h2

theorem decomp (hG : Function.Injective ιG) (hH : Function.Injective ιH) (x : PP ιG ιH) :
    ∃ (c : C) (L : List (Lt G H)), (∀ l ∈ L, l.2 ∉ (phi ιG ιH l.1).range) ∧
      L.IsChain (fun a b => a.1 ≠ b.1) ∧ x = PushoutI.base (phi ιG ιH) c * lp ιG ιH L := by
  classical
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty _ (phi_inj ιG ιH hG hH)
  let nw : PushoutI.NormalWord d := x • PushoutI.NormalWord.empty
  have hx : nw.prod = x := by
    simp [nw, PushoutI.NormalWord.prod_smul]
  refine ⟨nw.head, nw.toList, ?_, nw.chain_ne, ?_⟩
  · intro l hl hr
    have hs : l.2 ∈ d.set l.1 := nw.normalized l.1 l.2 hl
    have h1 : l.2 ≠ 1 := nw.ne_one l hl
    apply h1
    have := (d.compl l.1).1 (a₁ := (⟨l.2, hr⟩, ⟨1, d.one_mem l.1⟩))
      (a₂ := (⟨1, one_mem _⟩, ⟨l.2, hs⟩)) (by simp)
    have := congrArg (fun p => (p.1 : Fam G H l.1)) this
    simpa using this
  · rw [← hx]
    simp only [PushoutI.NormalWord.prod, ofCoprodI_wordprod]

theorem conj_of (b : Bool) (x : Fam G H b) (c0 : C) :
    PushoutI.of (φ := phi ιG ιH) b x * PushoutI.base (phi ιG ιH) c0 *
      (PushoutI.of (φ := phi ιG ιH) b x)⁻¹ =
    PushoutI.of (φ := phi ιG ιH) b (x * phi ιG ιH b c0 * x⁻¹) := by
  rw [map_mul, map_mul, map_inv, PushoutI.of_apply_eq_base]

theorem conj_ofG (x : G) (c0 : C) :
    PushoutI.of (φ := phi ιG ιH) false x * PushoutI.base (phi ιG ιH) c0 *
      (PushoutI.of (φ := phi ιG ιH) false x)⁻¹ =
    PushoutI.of (φ := phi ιG ιH) false (x * ιG c0 * x⁻¹) := conj_of ιG ιH false x c0

theorem conj_ofH (x : H) (c0 : C) :
    PushoutI.of (φ := phi ιG ιH) true x * PushoutI.base (phi ιG ιH) c0 *
      (PushoutI.of (φ := phi ιG ιH) true x)⁻¹ =
    PushoutI.of (φ := phi ιG ιH) true (x * ιH c0 * x⁻¹) := conj_of ιG ιH true x c0

theorem malG (hG : Function.Injective ιG) (hmal : OMA.S_mo_496565.IsMalnormal ιG.range)
    (g : G) (hg : g ∉ ιG.range) (c0 : C) (hc0 : c0 ≠ 1) : g * ιG c0 * g⁻¹ ∉ ιG.range := by
  intro h
  have := hmal g hg (ιG c0) ⟨c0, rfl⟩ h
  exact hc0 (hG (by rw [this, map_one]))

theorem P2 (hG : Function.Injective ιG) (hH : Function.Injective ιH)
    (hmal : OMA.S_mo_496565.IsMalnormal ιG.range) (w : PP ιG ιH) (c0 : C) (hc0 : c0 ≠ 1)
    (hw : w * PushoutI.base (phi ιG ιH) c0 * w⁻¹ ∈ (PushoutI.base (phi ιG ιH)).range) :
    w ∈ (PushoutI.of (φ := phi ιG ιH) true).range := by
  obtain ⟨c, L, hred, hch, rfl⟩ := decomp ιG ιH hG hH w
  have hbase : PushoutI.base (phi ιG ιH) c ∈ (PushoutI.of (φ := phi ιG ιH) true).range :=
    ⟨phi ιG ιH true c, PushoutI.of_apply_eq_base _ _ _⟩
  suffices hL : lp ιG ιH L ∈ (PushoutI.of (φ := phi ιG ιH) true).range from mul_mem hbase hL
  have hw' : lp ιG ιH L * PushoutI.base (phi ιG ιH) c0 * (lp ιG ιH L)⁻¹ ∈
      (PushoutI.base (phi ιG ιH)).range := by
    have e : lp ιG ιH L * PushoutI.base (phi ιG ιH) c0 * (lp ιG ιH L)⁻¹ =
        (PushoutI.base (phi ιG ιH) c)⁻¹ * ((PushoutI.base (phi ιG ιH) c * lp ιG ιH L) *
          PushoutI.base (phi ιG ιH) c0 * (PushoutI.base (phi ιG ιH) c * lp ιG ιH L)⁻¹) *
          PushoutI.base (phi ιG ιH) c := by group
    rw [e]
    exact mul_mem (mul_mem (inv_mem ⟨c, rfl⟩) hw) ⟨c, rfl⟩
  clear hw
  rcases L.eq_nil_or_concat with rfl | ⟨L1, l, rfl⟩
  · rw [lp_nil]; exact one_mem _
  simp only [List.concat_eq_append] at hred hch hw' ⊢
  rw [List.isChain_append] at hch
  obtain ⟨b, x⟩ := l
  cases b with
  | false =>
    change G at x
    exfalso
    have hx : x ∉ ιG.range := hred ⟨false, x⟩ (by simp)
    refine KL ιG ιH hG hH L1 (fun l hl => hred l (by simp [hl])) hch.1
      ⟨false, x * ιG c0 * x⁻¹⟩ (malG ιG hG hmal x hx c0 hc0)
      (fun l hl => hch.2.2 l hl ⟨false, x⟩ (by simp)) ?_
    rw [lp_append, lp_single] at hw'
    have e : lp ιG ιH L1 * PushoutI.of (φ := phi ιG ιH) false x * PushoutI.base (phi ιG ιH) c0 *
        (lp ιG ιH L1 * PushoutI.of (φ := phi ιG ιH) false x)⁻¹ =
        lp ιG ιH L1 * (PushoutI.of (φ := phi ιG ιH) false x * PushoutI.base (phi ιG ιH) c0 *
          (PushoutI.of (φ := phi ιG ιH) false x)⁻¹) * (lp ιG ιH L1)⁻¹ := by group
    rw [e, conj_ofG] at hw'
    exact hw'
  | true =>
    change H at x
    rcases L1.eq_nil_or_concat with rfl | ⟨L2, l', rfl⟩
    · rw [List.nil_append, lp_single]; exact ⟨x, rfl⟩
    simp only [List.concat_eq_append] at hred hch hw' ⊢
    obtain ⟨b', g⟩ := l'
    cases b' with
    | true =>
      exfalso
      exact hch.2.2 ⟨true, g⟩ (by simp) ⟨true, x⟩ (by simp) rfl
    | false =>
      change G at g
      have hch2 := List.isChain_append.1 hch.1
      have hg : g ∉ ιG.range := hred ⟨false, g⟩ (by simp)
      rw [lp_append, lp_append, lp_single, lp_single] at hw'
      have e : lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g *
          PushoutI.of (φ := phi ιG ιH) true x * PushoutI.base (phi ιG ιH) c0 *
          (lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g *
            PushoutI.of (φ := phi ιG ιH) true x)⁻¹ =
          (lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g) *
            (PushoutI.of (φ := phi ιG ιH) true x * PushoutI.base (phi ιG ιH) c0 *
            (PushoutI.of (φ := phi ιG ιH) true x)⁻¹) *
            (lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g)⁻¹ := by group
      rw [e, conj_ofH] at hw'
      exfalso
      by_cases hy : x * ιH c0 * x⁻¹ ∈ ιH.range
      · obtain ⟨c1, hc1⟩ := hy
        have hc1' : c1 ≠ 1 := by
          rintro rfl
          rw [map_one] at hc1
          have : ιH c0 = 1 := by
            have h5 : ιH c0 = x⁻¹ * (x * ιH c0 * x⁻¹) * x := by group
            rw [h5, ← hc1]; group
          exact hc0 (hH (by rw [this, map_one]))
        refine KL ιG ιH hG hH L2 (fun l hl => hred l (by simp [hl])) hch2.1
          ⟨false, g * ιG c1 * g⁻¹⟩ (malG ιG hG hmal g hg c1 hc1')
          (fun l hl => hch2.2.2 l hl ⟨false, g⟩ (by simp)) ?_
        have e2 : PushoutI.of (φ := phi ιG ιH) true (x * ιH c0 * x⁻¹) =
            PushoutI.base (phi ιG ιH) c1 := by
          rw [← PushoutI.of_apply_eq_base _ true c1]
          exact congrArg _ hc1.symm
        rw [e2] at hw'
        have e3 : lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g *
            PushoutI.base (phi ιG ιH) c1 *
            (lp ιG ιH L2 * PushoutI.of (φ := phi ιG ιH) false g)⁻¹ =
            lp ιG ιH L2 * (PushoutI.of (φ := phi ιG ιH) false g * PushoutI.base (phi ιG ιH) c1 *
              (PushoutI.of (φ := phi ιG ιH) false g)⁻¹) * (lp ιG ιH L2)⁻¹ := by group
        rw [e3, conj_ofG] at hw'
        exact hw'
      · refine KL ιG ιH hG hH (L2 ++ [⟨false, g⟩])
          (fun l hl => hred l (by simp at hl ⊢; tauto)) hch.1
          ⟨true, x * ιH c0 * x⁻¹⟩ hy (fun l hl => by simp at hl; subst hl; simp) ?_
        rw [lp_append, lp_single]
        exact hw'

open OMA.S_mo_496565 in
theorem mem_sub (x : AmalgamProd ιG ιH) :
    x ∈ amalgamSubgroup ιG ιH ↔ ∃ c, amalgamInl ιG ιH (ιG c) = x := by
  simp [amalgamSubgroup]

open OMA.S_mo_496565 in
theorem toP_sub (c : C) : toP ιG ιH (amalgamInl ιG ιH (ιG c)) = PushoutI.base (phi ιG ιH) c := by
  rw [toP_inl]; exact PushoutI.of_apply_eq_base (phi ιG ιH) false c

open OMA.S_mo_496565 in
theorem inr_injective (hG : Function.Injective ιG) (hH : Function.Injective ιH) :
    Function.Injective (amalgamInr ιG ιH) := by
  intro a b h
  apply PushoutI.of_injective (phi_inj ιG ιH hG hH) true
  rw [← toP_inr, ← toP_inr, h]

open OMA.S_mo_496565 in
theorem inl_injective (hG : Function.Injective ιG) (hH : Function.Injective ιH) :
    Function.Injective (amalgamInl ιG ιH) := by
  intro a b h
  apply PushoutI.of_injective (phi_inj ιG ιH hG hH) false
  rw [← toP_inl, ← toP_inl, h]

open OMA.S_mo_496565 in
theorem A1 (hG : Function.Injective ιG) (hH : Function.Injective ιH) :
    (amalgamInl ιG ιH).range ⊓ (amalgamInr ιG ιH).range = amalgamSubgroup ιG ιH := by
  ext x
  rw [mem_sub, Subgroup.mem_inf]
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩
    have hm : toP ιG ιH (amalgamInl ιG ιH g) ∈ (PushoutI.of (φ := phi ιG ιH) false).range ⊓
        (PushoutI.of (φ := phi ιG ιH) true).range :=
      ⟨⟨g, (toP_inl ιG ιH g).symm⟩, ⟨h, by rw [← toP_inr, hh]⟩⟩
    rw [PushoutI.inf_of_range_eq_base_range (phi_inj ιG ιH hG hH) Bool.false_ne_true] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨c, ?_⟩
    apply toP_inj
    rw [toP_sub, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨⟨ιG c, rfl⟩, ⟨ιH c, (inl_eq_inr ιG ιH c).symm⟩⟩

open OMA.S_mo_496565 in
theorem inr_mem_sub (hG : Function.Injective ιG) (hH : Function.Injective ιH) (k : H)
    (hk : amalgamInr ιG ιH k ∈ amalgamSubgroup ιG ιH) : k ∈ ιH.range := by
  obtain ⟨c, hc⟩ := (mem_sub ιG ιH _).1 hk
  rw [inl_eq_inr] at hc
  exact ⟨c, inr_injective ιG ιH hG hH hc⟩

open OMA.S_mo_496565 in
theorem A2 (hG : Function.Injective ιG) (hH : Function.Injective ιH)
    (hmal : IsMalnormal ιG.range) (w : AmalgamProd ιG ιH)
    (hw : ∃ x ∈ amalgamSubgroup ιG ιH, x ≠ 1 ∧ w * x * w⁻¹ ∈ amalgamSubgroup ιG ιH) :
    w ∈ (amalgamInr ιG ιH).range := by
  obtain ⟨x, hx, hx1, hwx⟩ := hw
  obtain ⟨c0, rfl⟩ := (mem_sub ιG ιH _).1 hx
  obtain ⟨c1, hc1⟩ := (mem_sub ιG ιH _).1 hwx
  have hc0 : c0 ≠ 1 := by rintro rfl; exact hx1 (by simp)
  have := P2 ιG ιH hG hH hmal (toP ιG ιH w) c0 hc0 ⟨c1, by
    rw [← toP_sub, hc1, map_mul, map_mul, map_inv, toP_sub]⟩
  obtain ⟨h, hh⟩ := this
  change H at h
  exact ⟨h, toP_inj ιG ιH (by rw [toP_inr, hh])⟩

open OMA.S_mo_496565 in
theorem A3 (m : ℕ) (hG : Function.Injective ιG) (hH : Function.Injective ιH)
    (hmal : IsMalnormal ιG.range) (hHt : HasHeightLe ιH.range m) :
    HasHeightLe (amalgamSubgroup ιG ιH) m := by
  intro g hg
  by_cases hX : ∀ x ∈ {x : AmalgamProd ιG ιH | ∀ i, (g i)⁻¹ * x * g i ∈ amalgamSubgroup ιG ιH},
      x = 1
  · exact Set.Finite.subset (Set.finite_singleton 1) (fun x hx => hX x hx)
  push Not at hX
  obtain ⟨x0, hx0, hx0ne⟩ := hX
  have hx0' : ∀ i, (g i)⁻¹ * x0 * g i ∈ amalgamSubgroup ιG ιH := hx0
  have hh : ∀ i, ∃ h : H, amalgamInr ιG ιH h = (g 0)⁻¹ * g i := by
    intro i
    refine A2 ιG ιH hG hH hmal _ ⟨(g i)⁻¹ * x0 * g i, hx0' i, ?_, ?_⟩
    · intro h1
      apply hx0ne
      have : x0 = g i * ((g i)⁻¹ * x0 * g i) * (g i)⁻¹ := by group
      rw [this, h1]; group
    · have : (g 0)⁻¹ * g i * ((g i)⁻¹ * x0 * g i) * ((g 0)⁻¹ * g i)⁻¹ =
          (g 0)⁻¹ * x0 * g 0 := by group
      rw [this]; exact hx0' 0
  choose h hh using hh
  have hgi : ∀ i, g i = g 0 * amalgamInr ιG ιH (h i) := by
    intro i; rw [hh i]; group
  have hY := hHt h (by
    intro i j hij hmem
    apply hg i j hij
    obtain ⟨c, hc⟩ := hmem
    refine (mem_sub ιG ιH _).2 ⟨c, ?_⟩
    rw [inl_eq_inr, hc, map_mul, map_inv, hgi i, hgi j]
    group)
  refine (hY.image (fun η => g 0 * amalgamInr ιG ιH η * (g 0)⁻¹)).subset ?_
  intro x hx
  have hx' : ∀ i, (g i)⁻¹ * x * g i ∈ amalgamSubgroup ιG ιH := hx
  obtain ⟨c, hc⟩ := (mem_sub ιG ιH _).1 (hx' 0)
  rw [inl_eq_inr] at hc
  refine ⟨ιH c, ?_, ?_⟩
  · intro i
    apply inr_mem_sub ιG ιH hG hH
    have e : amalgamInr ιG ιH ((h i)⁻¹ * ιH c * h i) = (g i)⁻¹ * x * g i := by
      rw [map_mul, map_mul, map_inv, hc, hgi i]; group
    rw [e]; exact hx' i
  · show g 0 * amalgamInr ιG ιH (ιH c) * (g 0)⁻¹ = x
    rw [hc]; group

open OMA.S_mo_496565 in
theorem A4 (Γ : Type) [Group Γ] (K : Subgroup Γ) :
    ((K : Set Γ).Finite → HasHeightLe K 0) ∧
      (IsMalnormal K → HasHeightLe K 1) ∧
      (HasHeightLe K 1 → ∀ g : Γ, g ∉ K →
        ({x : Γ | x ∈ K ∧ g⁻¹ * x * g ∈ K}).Finite) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hK g _
    refine (hK.image (fun y => g 0 * y * (g 0)⁻¹)).subset ?_
    intro x hx
    refine ⟨(g 0)⁻¹ * x * g 0, hx 0, ?_⟩
    show g 0 * ((g 0)⁻¹ * x * g 0) * (g 0)⁻¹ = x
    group
  · intro hmal g hg
    refine (Set.finite_singleton (1 : Γ)).subset ?_
    intro x hx
    have h0 : (g 0)⁻¹ * x * g 0 ∈ K := hx 0
    have h1 : (g 1)⁻¹ * x * g 1 ∈ K := hx 1
    have hu : ((g 0)⁻¹ * g 1)⁻¹ ∉ K := fun h => hg 0 1 (by decide) (inv_inv ((g 0)⁻¹ * g 1) ▸ K.inv_mem h)
    have := hmal _ hu _ h0 (by
      have e : ((g 0)⁻¹ * g 1)⁻¹ * ((g 0)⁻¹ * x * g 0) * ((g 0)⁻¹ * g 1)⁻¹⁻¹ =
          (g 1)⁻¹ * x * g 1 := by group
      rw [e]; exact h1)
    show x = 1
    have e : x = g 0 * ((g 0)⁻¹ * x * g 0) * (g 0)⁻¹ := by group
    rw [e, this]; group
  · intro hK g hg
    have := hK ![1, g] (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hg
      · simpa using hg
      · exact absurd rfl hij)
    refine this.subset ?_
    intro x hx i
    fin_cases i
    · simpa using hx.1
    · simpa using hx.2

end

open OMA.S_mo_496565 in
theorem sol : type_of% @OMA.S_mo_496565.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H C _ _ _ ιG ιH hG hH
    exact ⟨inl_injective ιG ιH hG hH, inr_injective ιG ιH hG hH, inl_eq_inr ιG ιH, A1 ιG ιH hG hH⟩
  · intro G H C _ _ _ ιG ιH hG hH hmal w hw
    exact A2 ιG ιH hG hH hmal w hw
  · intro G H C _ _ _ ιG ιH m hG hH hmal hHt
    exact A3 ιG ιH m hG hH hmal hHt
  · intro Γ _ K
    exact A4 Γ K

end OMA.X496565

theorem OMA.solution : type_of% @OMA.S_mo_496565.main := OMA.X496565.sol

