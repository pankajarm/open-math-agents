import OMAStatements.S_mo_371129
import Mathlib

namespace OMA_H_O
open OMA.S_mo_371129

theorem bdd_img (g : Ordinal.{0} → Ordinal.{0}) (α : Ordinal.{0}) : BddAbove (g '' Set.Iio α) :=
  Ordinal.bddAbove_iff_small.2 inferInstance

theorem fix_sup {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (s : Set Ordinal.{0})
    (hn : s.Nonempty) (hs : Small.{0} s) (h : ∀ x ∈ s, f x = x) : f (sSup s) = sSup s := by
  have hb : BddAbove s := Ordinal.bddAbove_iff_small.2 hs
  by_cases hm : sSup s ∈ s
  · exact h _ hm
  apply le_antisymm _ (hf.1.le_apply)
  have key : ∀ a < sSup s, ∃ x ∈ s, a < x ∧ x < sSup s := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := exists_lt_of_lt_csSup hn ha
    exact ⟨x, hx, hax, lt_of_le_of_ne (le_csSup hb hx) (fun e => hm (e ▸ hx))⟩
  apply hf.2
  · intro h0
    obtain ⟨x, hx⟩ := hn
    have h1 : x ≤ 0 := h0 ▸ le_csSup hb hx
    have h2 : x = 0 := le_antisymm h1 zero_le
    exact hm (by rw [h0, ← h2]; exact hx)
  · intro a ha
    obtain ⟨x, hx, h1, h2⟩ := key a ha
    exact lt_of_le_of_lt (Order.add_one_le_of_lt h1) h2
  · intro a ha
    obtain ⟨x, hx, h1, h2⟩ := key a ha
    have := hf.1 h1
    rw [h x hx] at this
    exact (this.trans h2).le

theorem enum_eq (P : Ordinal.{0} → Prop) (α : Ordinal.{0}) :
    enumClub P α = sInf {γ : Ordinal.{0} | P γ ∧ ∀ β, β < α → enumClub P β < γ} := by
  unfold enumClub
  rw [WellFoundedLT.fix_eq]

theorem enum_mem {P : Ordinal.{0} → Prop} (hP : OMA.S_mo_371129.IsClub P) (α : Ordinal.{0}) :
    P (enumClub P α) ∧ ∀ β, β < α → enumClub P β < enumClub P α := by
  have hne : {γ : Ordinal.{0} | P γ ∧ ∀ β, β < α → enumClub P β < γ}.Nonempty := by
    obtain ⟨B, hB⟩ := bdd_img (enumClub P) α
    obtain ⟨γ, h1, h2⟩ := hP.1 (Order.succ B)
    exact ⟨γ, h2, fun β hβ => lt_of_le_of_lt (hB ⟨β, hβ, rfl⟩) (lt_of_lt_of_le (Order.lt_succ B) h1)⟩
  have := csInf_mem hne
  rw [← enum_eq] at this
  exact this

theorem enum_le {P : Ordinal.{0} → Prop} {α γ : Ordinal.{0}} (h : P γ)
    (h2 : ∀ β, β < α → enumClub P β < γ) : enumClub P α ≤ γ := by
  rw [enum_eq]
  exact csInf_le' ⟨h, h2⟩

theorem enum_normal {P : Ordinal.{0} → Prop} (hP : OMA.S_mo_371129.IsClub P) : IsNormalFun (enumClub P) := by
  refine ⟨fun a b h => (enum_mem hP b).2 a h, ?_⟩
  intro o ho hl y hy
  have hb := bdd_img (enumClub P) o
  have hn : (enumClub P '' Set.Iio o).Nonempty := ⟨_, 0, pos_iff_ne_zero.2 ho, rfl⟩
  have h1 : P (sSup (enumClub P '' Set.Iio o)) := by
    apply hP.2 _ hn inferInstance
    rintro _ ⟨a, _, rfl⟩
    exact (enum_mem hP a).1
  refine (enum_le h1 ?_).trans (csSup_le hn ?_)
  · intro β hβ
    exact lt_of_lt_of_le ((enum_mem hP (β+1)).2 β (Order.lt_add_one_iff.2 le_rfl))
      (le_csSup hb ⟨β+1, hl β hβ, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact hy a ha

theorem enum_surj {P : Ordinal.{0} → Prop} (hP : OMA.S_mo_371129.IsClub P) (γ : Ordinal.{0}) (h : P γ) :
    ∃ α, enumClub P α = γ := by
  have hne : {α | γ ≤ enumClub P α}.Nonempty := ⟨γ, (enum_normal hP).1.le_apply⟩
  refine ⟨sInf {α | γ ≤ enumClub P α}, le_antisymm (enum_le h ?_) (csInf_mem hne)⟩
  intro β hβ
  by_contra hc
  exact absurd (csInf_le' (show β ∈ {α | γ ≤ enumClub P α} from not_lt.1 hc)) (not_le.2 hβ)

theorem fix_club (α : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (hF : ∀ δ < α, IsNormalFun (F δ)) : OMA.S_mo_371129.IsClub (fun γ => ∀ δ < α, F δ γ = γ) := by
  refine ⟨?_, fun s hn hs h δ hδ => fix_sup (hF δ hδ) s hn hs (fun x hx => h x hx δ hδ)⟩
  intro a0
  have step : ∀ x : Ordinal.{0}, ∃ y, x < y ∧ ∀ δ < α, F δ x ≤ y := by
    intro x
    obtain ⟨B, hB⟩ := bdd_img (fun δ => F δ x) α
    exact ⟨max (Order.succ x) B, lt_of_lt_of_le (Order.lt_succ x) (le_max_left _ _),
      fun δ hδ => (hB ⟨δ, hδ, rfl⟩).trans (le_max_right _ _)⟩
  choose g hg1 hg2 using step
  let x : ℕ → Ordinal.{0} := fun n => g^[n] a0
  have hx : ∀ n, x (n+1) = g (x n) := fun n => Function.iterate_succ_apply' g n a0
  have hb : BddAbove (Set.range x) := Ordinal.bddAbove_iff_small.2 inferInstance
  have hle : ∀ n, x n ≤ sSup (Set.range x) := fun n => le_csSup hb ⟨n, rfl⟩
  have hlt : ∀ n, x n < sSup (Set.range x) := fun n =>
    lt_of_lt_of_le (by rw [hx]; exact hg1 _) (hle (n+1))
  have key : ∀ a < sSup (Set.range x), ∃ n, a < x n := by
    intro a ha
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty x) ha
    exact ⟨n, h⟩
  refine ⟨sSup (Set.range x), hle 0, fun δ hδ => le_antisymm ?_ (hF δ hδ).1.le_apply⟩
  apply (hF δ hδ).2
  · exact (lt_of_le_of_lt zero_le (hlt 0)).ne'
  · intro a ha
    obtain ⟨n, h⟩ := key a ha
    exact lt_of_le_of_lt (Order.add_one_le_of_lt h) (hlt n)
  · intro a ha
    obtain ⟨n, h⟩ := key a ha
    refine ((hF δ hδ).1 h).le.trans ((hg2 (x n) δ hδ).trans ?_)
    rw [← hx]
    exact hle _

theorem fix_club1 {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) :
    OMA.S_mo_371129.IsClub (fun γ => f γ = γ) := by
  have h := fix_club 1 (fun _ => f) (fun _ _ => hf)
  have e : (fun γ => ∀ δ < (1 : Ordinal.{0}), f γ = γ) = (fun γ => f γ = γ) := by
    funext γ
    exact propext ⟨fun h => h 0 zero_lt_one, fun h _ _ => h⟩
  exact e ▸ h

theorem veb_zero (f : Ordinal.{0} → Ordinal.{0}) : veblen f 0 = f := by
  unfold veblen
  rw [WellFoundedLT.fix_eq]
  simp

theorem veb_pos (f : Ordinal.{0} → Ordinal.{0}) {α : Ordinal.{0}} (h : α ≠ 0) :
    veblen f α = enumClub (fun γ => ∀ δ, δ < α → veblen f δ γ = γ) := by
  unfold veblen
  rw [WellFoundedLT.fix_eq, if_neg h]

theorem veb_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (α : Ordinal.{0}) :
    IsNormalFun (veblen f α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · rw [h, veb_zero]; exact hf
    · rw [veb_pos f h]; exact enum_normal (fix_club α _ ih)

theorem veb_fix {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (δ α β : Ordinal.{0})
    (h : δ < α) : veblen f δ (veblen f α β) = veblen f α β := by
  have h0 : α ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rw [veb_pos f h0]
  exact (enum_mem (fix_club α _ (fun d _ => veb_normal hf d)) β).1 δ h

theorem diag_pos {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0)
    (α : Ordinal.{0}) : 0 < veblen f α 0 := by
  by_cases h : α = 0
  · rw [h, veb_zero]; exact h0
  · have := veb_fix hf 0 α 0 (pos_iff_ne_zero.2 h)
    rw [veb_zero] at this
    rw [← this]
    exact lt_of_lt_of_le h0 (hf.1.monotone zero_le)

theorem diag_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0) :
    IsNormalFun (veblenDiag f) := by
  have hm : StrictMono (veblenDiag f) := by
    intro a b h
    show veblen f a 0 < veblen f b 0
    rw [← veb_fix hf a b 0 h]
    exact (veb_normal hf a).1 (diag_pos hf h0 b)
  refine ⟨hm, ?_⟩
  intro o ho hl y hy
  show veblen f o 0 ≤ y
  rw [veb_pos f ho]
  have hb := bdd_img (veblenDiag f) o
  have hn : (veblenDiag f '' Set.Iio o).Nonempty := ⟨_, 0, pos_iff_ne_zero.2 ho, rfl⟩
  refine (enum_le (γ := sSup (veblenDiag f '' Set.Iio o)) ?_
    (fun β hβ => absurd hβ (not_lt.2 zero_le))).trans (csSup_le hn ?_)
  · intro δ hδ
    have e : sSup (veblenDiag f '' Set.Iio o) = sSup (veblenDiag f '' Set.Ioo δ o) := by
      have hs : veblenDiag f '' Set.Ioo δ o ⊆ veblenDiag f '' Set.Iio o :=
        Set.image_mono (fun x hx => hx.2)
      apply le_antisymm
      · apply csSup_le hn
        rintro _ ⟨a, ha, rfl⟩
        have hlt : max a δ < o := max_lt ha hδ
        have h1 : max a δ < max a δ + 1 := Order.lt_add_one_iff.2 le_rfl
        exact (hm (lt_of_le_of_lt (le_max_left a δ) h1)).le.trans
          (le_csSup (hb.mono hs) ⟨_, ⟨lt_of_le_of_lt (le_max_right a δ) h1, hl _ hlt⟩, rfl⟩)
      · apply csSup_le_csSup hb _ hs
        exact ⟨_, δ+1, ⟨Order.lt_add_one_iff.2 le_rfl, hl δ hδ⟩, rfl⟩
    rw [e]
    apply fix_sup (veb_normal hf δ)
    · exact ⟨_, δ+1, ⟨Order.lt_add_one_iff.2 le_rfl, hl δ hδ⟩, rfl⟩
    · exact Ordinal.bddAbove_iff_small.1 (hb.mono (Set.image_mono (fun x hx => hx.2)))
    · rintro _ ⟨a, ha, rfl⟩
      exact veb_fix hf δ a 0 ha.1
  · rintro _ ⟨a, ha, rfl⟩
    exact hy a ha

theorem meta_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0) (n : ℕ) :
    IsNormalFun (metaVeblen f n) ∧ 0 < metaVeblen f n 0 := by
  induction n with
  | zero => exact ⟨hf, h0⟩
  | succ n ih => exact ⟨diag_normal ih.1 ih.2, diag_pos ih.1 ih.2 0⟩

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_371129.main := by
  refine ⟨fun P hP => ⟨enum_normal hP, fun α => (enum_mem hP α).1, enum_surj hP⟩, fix_club, ?_⟩
  intro f hf h0
  have hd := diag_normal hf h0
  have hc := fix_club1 hd
  exact ⟨veb_normal hf, veb_fix hf, ⟨hd, diag_pos hf h0 0⟩,
    ⟨enum_normal hc, fun β => (enum_mem hc β).1, enum_surj hc⟩,
    fun n => ⟨(meta_normal hf h0 n).1, (meta_normal hf h0 n).2,
      (fix_club1 (meta_normal hf h0 n).1).1⟩⟩
