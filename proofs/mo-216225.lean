import OMAStatements.S_mo_216225

namespace OMA.P_mo_216225

open OMA.S_mo_216225 Cardinal

universe u v

noncomputable def wfRank {α : Type} {r : α → α → Prop} (hwf : WellFounded r) : α → Ordinal.{0} :=
  hwf.fix fun a ih => ⨆ b : {b : α // r b a}, Order.succ (ih b.1 b.2)

lemma wfRank_eq {α : Type} {r : α → α → Prop} (hwf : WellFounded r) (a : α) :
    wfRank hwf a = ⨆ b : {b : α // r b a}, Order.succ (wfRank hwf b.1) := by
  exact WellFounded.fix_eq ..

lemma wfRank_lt {α : Type} {r : α → α → Prop} (hwf : WellFounded r) {b a : α} (h : r b a) :
    wfRank hwf b < wfRank hwf a := by
  rw [wfRank_eq hwf a]
  exact lt_of_lt_of_le (Order.lt_succ _) (le_ciSup Ordinal.bddAbove_of_small (⟨b, h⟩ : {b : α // r b a}))

lemma wfRank_lt_omega1 {α : Type} [Countable α] {r : α → α → Prop} (hwf : WellFounded r) :
    ∀ a : α, wfRank hwf a < (Cardinal.aleph 1).ord := by
  have h01 : (ℵ₀ : Cardinal.{0}) < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  intro a
  induction a using hwf.induction with
  | h a ih =>
    rw [wfRank_eq hwf a]
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ ?_
    · simp only [Cardinal.lift_id, Ordinal.lift_id]
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (lt_of_lt_of_le h01 Cardinal.isRegular_aleph_one.2)
    · intro b
      rw [Order.succ_eq_add_one, Cardinal.lt_ord, Ordinal.card_add_one]
      exact Cardinal.add_lt_of_lt h01.le (Cardinal.lt_ord.mp (ih b.1 b.2))
        (lt_of_le_of_lt Cardinal.one_le_aleph0 h01)

lemma disproof_aux :
    ¬ (∀ o : Ordinal.{u}, ∃ (B : Type v) (alg : CompleteBooleanAlgebra B),
      @ForceableRecursive B alg o) := by
  intro hmain
  let o : Ordinal.{u} := Ordinal.lift.{u, 0} (Cardinal.aleph 1).ord
  rcases hmain o with ⟨B, alg, D, p, w, hp, hw⟩
  have hle_p : ∀ a b, w a b ≤ p := fun a b => by
    rw [← hw.rows a]
    exact le_iSup (w a) b
  have hS_nonempty : ∀ a : D.Domain, ∃ b : o.ToType, w a b ≠ ⊥ := by
    intro a
    by_contra hall
    push Not at hall
    apply hp
    rw [← hw.rows a]
    simp [hall]
  let minB : D.Domain → o.ToType := fun a =>
    wellFounded_lt.min {b : o.ToType | w a b ≠ ⊥} (hS_nonempty a)
  have hminB_ne : ∀ a : D.Domain, w a (minB a) ≠ ⊥ := fun a =>
    wellFounded_lt.min_mem {b : o.ToType | w a b ≠ ⊥} (hS_nonempty a)
  have hminB_le : ∀ a b, w a b ≠ ⊥ → minB a ≤ b := fun a b hb =>
    not_lt.mp fun hlt => WellFounded.not_lt_min wellFounded_lt {b : o.ToType | w a b ≠ ⊥} hb hlt
  have hminB_mono : ∀ {a' a : D.Domain}, D.lt a' a → minB a' < minB a := by
    intro a' a hlt
    have hinf : (⨆ b', w a (minB a) ⊓ w a' b') = w a (minB a) := by
      rw [← inf_iSup_eq, hw.rows a', inf_eq_left.mpr (hle_p a (minB a))]
    have hex : ∃ b', w a (minB a) ⊓ w a' b' ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply hminB_ne a
      rw [← hinf]
      simp [hall]
    rcases hex with ⟨b', hb'⟩
    have hb'_comm : w a' b' ⊓ w a (minB a) ≠ ⊥ := by rwa [inf_comm]
    have hlt_b : b' < minB a := (hw.compatible hb'_comm).2.mp hlt
    have hwa'_ne : w a' b' ≠ ⊥ := fun h0 => hb'_comm (by simp [h0])
    exact lt_of_le_of_lt (hminB_le a' b' hwa'_ne) hlt_b
  have hwf : WellFounded D.lt :=
    Subrelation.wf (fun {a' a} h => hminB_mono h) (InvImage.wf minB wellFounded_lt)
  have hbound : ∀ (b : o.ToType) (a : D.Domain), w a b ≠ ⊥ →
      Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) b ≤ Ordinal.lift.{u, 0} (wfRank hwf a) := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro a hne
      by_contra hgt
      have hlt : Ordinal.lift.{u, 0} (wfRank hwf a) <
          Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) b := not_le.mp hgt
      have hlt_type : Ordinal.lift.{u, 0} (wfRank hwf a) <
          Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) :=
        lt_trans hlt (Ordinal.typein_lt_type _ b)
      let b' : o.ToType := Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
        ⟨Ordinal.lift.{u, 0} (wfRank hwf a), hlt_type⟩
      have hb'_typein : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) b' =
          Ordinal.lift.{u, 0} (wfRank hwf a) := Ordinal.typein_enum _ _
      have hb'_lt : b' < b := by
        rw [← Ordinal.typein_lt_typein ((· < ·) : o.ToType → o.ToType → Prop), hb'_typein]
        exact hlt
      have hinf : (⨆ a', w a b ⊓ w a' b') = w a b := by
        rw [← inf_iSup_eq, hw.columns b', inf_eq_left.mpr (hle_p a b)]
      have hex : ∃ a', w a b ⊓ w a' b' ≠ ⊥ := by
        by_contra hall
        push Not at hall
        apply hne
        rw [← hinf]
        simp [hall]
      rcases hex with ⟨a', ha'⟩
      have ha'_comm : w a' b' ⊓ w a b ≠ ⊥ := by rwa [inf_comm]
      have hlt_a : D.lt a' a := (hw.compatible ha'_comm).2.mpr hb'_lt
      have hwa'_ne : w a' b' ≠ ⊥ := fun h0 => ha'_comm (by simp [h0])
      have hih := ih b' hb'_lt a' hwa'_ne
      rw [hb'_typein] at hih
      have hrk : wfRank hwf a' < wfRank hwf a := wfRank_lt hwf hlt_a
      exact not_lt_of_ge hih (Ordinal.lift_lt.mpr hrk)
  let _ : Countable D.Domain := inferInstanceAs (Countable {n : ℕ // D.contains n = true})
  let M : Ordinal.{0} := ⨆ a : D.Domain, Order.succ (wfRank hwf a)
  have hM_lt : M < (Cardinal.aleph 1).ord := by
    have h01 : (ℵ₀ : Cardinal.{0}) < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ ?_
    · simp only [Cardinal.lift_id, Ordinal.lift_id]
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (lt_of_lt_of_le h01 Cardinal.isRegular_aleph_one.2)
    · intro a
      rw [Order.succ_eq_add_one, Cardinal.lt_ord, Ordinal.card_add_one]
      exact Cardinal.add_lt_of_lt h01.le (Cardinal.lt_ord.mp (wfRank_lt_omega1 hwf a))
        (lt_of_le_of_lt Cardinal.one_le_aleph0 h01)
  have hM_lt_type : Ordinal.lift.{u, 0} M < Ordinal.type ((· < ·) : o.ToType → o.ToType → Prop) := by
    rw [Ordinal.type_toType]
    exact Ordinal.lift_lt.mpr hM_lt
  let b0 : o.ToType := Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
    ⟨Ordinal.lift.{u, 0} M, hM_lt_type⟩
  have hb0_typein : Ordinal.typein ((· < ·) : o.ToType → o.ToType → Prop) b0 =
      Ordinal.lift.{u, 0} M := Ordinal.typein_enum _ _
  have hex_a : ∃ a : D.Domain, w a b0 ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hp
    rw [← hw.columns b0]
    simp [hall]
  rcases hex_a with ⟨a0, ha0⟩
  have hle0 := hbound b0 a0 ha0
  rw [hb0_typein] at hle0
  have hlt0 : wfRank hwf a0 < M :=
    lt_of_lt_of_le (Order.lt_succ (wfRank hwf a0)) (le_ciSup Ordinal.bddAbove_of_small a0)
  exact not_lt_of_ge hle0 (Ordinal.lift_lt.mpr hlt0)

end OMA.P_mo_216225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216225.main) :=
  OMA.P_mo_216225.disproof_aux
