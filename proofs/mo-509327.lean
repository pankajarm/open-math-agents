import OMAStatements.S_mo_509327
import Mathlib

open OMA.S_mo_509327

private lemma exists_strictMono_real_of_countable {A : Type*} [LinearOrder A] [Countable A] :
    ∃ f : A → ℝ, StrictMono f := by
  obtain ⟨g, hg⟩ := exists_injective_nat A
  classical
  let term : A → ℕ → ℝ := fun a n =>
    if ∃ b : A, b < a ∧ g b = n then (1 / 2 : ℝ) ^ n else 0
  have hsumm : ∀ a : A, Summable (term a) := by
    intro a
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_geometric_two
    · dsimp [term]
      split_ifs <;> positivity
    · dsimp [term]
      split_ifs
      · exact le_rfl
      · positivity
  refine ⟨fun a => ∑' n, term a n, fun a₁ a₂ hlt => ?_⟩
  refine Summable.tsum_lt_tsum (i := g a₁) (fun n => ?_) ?_ (hsumm a₁) (hsumm a₂)
  · dsimp [term]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exfalso
      obtain ⟨b, hba, hgb⟩ := h₁
      exact h₂ ⟨b, hba.trans hlt, hgb⟩
    · positivity
    · exact le_rfl
  · dsimp [term]
    have h₁ : ¬ ∃ b : A, b < a₁ ∧ g b = g a₁ := by
      rintro ⟨b, hba, hgb⟩
      exact hba.ne (hg hgb)
    have h₂ : ∃ b : A, b < a₂ ∧ g b = g a₁ := ⟨a₁, hlt, rfl⟩
    rw [if_neg h₁, if_pos h₂]
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  intro α hα
  have hcard : α.card ≤ Cardinal.aleph.{0} 1 := by
    have hlt : α.card < Cardinal.aleph.{0} 2 := Cardinal.lt_ord.mp hα
    have h2 : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph.{0} 1) := by
      have : (1 : Ordinal.{0}) + 1 = 2 := by norm_num
      rw [← this, ← Cardinal.succ_aleph]
    rw [h2, Order.lt_succ_iff] at hlt
    exact hlt
  let T := α.ToType
  let W := (Cardinal.aleph.{0} 1).ord.ToType
  have hTW : Cardinal.mk T ≤ Cardinal.mk W := by
    rw [Cardinal.mk_toType, Cardinal.mk_toType, Cardinal.card_ord]
    exact hcard
  obtain ⟨π⟩ := (Cardinal.le_def T W).mp hTW
  have h1_succ : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
    have : (0 : Ordinal.{0}) + 1 = 1 := zero_add 1
    rw [← this, ← Cardinal.succ_aleph, Cardinal.aleph_zero]
  have hWR : Cardinal.mk W ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_real, h1_succ, Order.succ_le_iff]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι⟩ := (Cardinal.le_def W ℝ).mp hWR
  have hIio_lt : ∀ γ : W, Cardinal.mk {δ : W // δ < γ} < Cardinal.aleph.{0} 1 := by
    intro γ
    have htype : Ordinal.type (· < · : Set.Iio γ → Set.Iio γ → Prop) < (Cardinal.aleph.{0} 1).ord := by
      rw [Ordinal.type_Iio_lt γ]
      simpa [W, Ordinal.type_toType] using (Ordinal.typein_lt_type (· < · : W → W → Prop) γ)
    have hcard_lt := Cardinal.lt_ord.mp htype
    simpa [Ordinal.card_type] using hcard_lt
  have hcount : ∀ γ : W, Countable {ξ : T // π ξ < γ} := by
    intro γ
    have hle : Cardinal.mk {ξ : T // π ξ < γ} ≤ Cardinal.mk {δ : W // δ < γ} :=
      Cardinal.mk_le_of_injective (f := fun x => ⟨π x.1, x.2⟩) (fun x y h => by
        ext; exact π.injective (congrArg Subtype.val h))
    have hlt1 : Cardinal.mk {ξ : T // π ξ < γ} < Order.succ Cardinal.aleph0.{0} :=
      lt_of_lt_of_eq (hle.trans_lt (hIio_lt γ)) h1_succ
    exact Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hlt1)
  have hno_top : ∀ δ : W, ∃ γ : W, δ < γ := by
    intro δ
    by_contra h
    push Not at h
    have hle_top : ∀ w : W, w < δ ∨ w = δ := fun w => lt_or_eq_of_le (h w)
    have hWle : Cardinal.mk W ≤ Cardinal.mk (Option {w : W // w < δ}) := by
      refine Cardinal.mk_le_of_injective
        (f := fun w => if hw : w < δ then some ⟨w, hw⟩ else none) (fun a b hab => ?_)
      by_cases ha : a < δ <;> by_cases hb : b < δ
      · simp [ha, hb] at hab; exact hab
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · have ea : a = δ := (hle_top a).resolve_left ha
        have eb : b = δ := (hle_top b).resolve_left hb
        exact ea.trans eb.symm
    have hopt : Cardinal.mk (Option {w : W // w < δ}) < Cardinal.aleph.{0} 1 := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) (hIio_lt δ)
        (lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_aleph 1))
    have hWlt : Cardinal.mk W < Cardinal.aleph.{0} 1 := hWle.trans_lt hopt
    rw [Cardinal.mk_toType, Cardinal.card_ord] at hWlt
    exact lt_irrefl _ hWlt
  choose e he using fun γ : W =>
    @exists_strictMono_real_of_countable {ξ : T // π ξ < γ} _ (hcount γ)
  let C : T → Set (ℝ × ℝ) := fun ξ =>
    { p | ∃ (γ : W) (h : π ξ < γ), p = (ι γ, e γ ⟨ξ, h⟩) }
  have hcurve : ∀ ξ : T, IsCurve (C ξ) := by
    intro ξ x y₁ y₂ h₁ h₂
    rcases h₁ with ⟨γ₁, hγ₁, hp₁⟩
    rcases h₂ with ⟨γ₂, hγ₂, hp₂⟩
    have hx₁ : x = ι γ₁ := congrArg Prod.fst hp₁
    have hx₂ : x = ι γ₂ := congrArg Prod.fst hp₂
    have hγ : γ₁ = γ₂ := ι.injective (hx₁.symm.trans hx₂)
    subst hγ
    have hy₁ : y₁ = e γ₁ ⟨ξ, hγ₁⟩ := congrArg Prod.snd hp₁
    have hy₂ : y₂ = e γ₁ ⟨ξ, hγ₂⟩ := congrArg Prod.snd hp₂
    exact hy₁.trans hy₂.symm
  have hlt_curve : ∀ {ξ η : T}, ξ < η → CurveLt (C ξ) (C η) := by
    intro ξ η hξη
    constructor
    · obtain ⟨γ, hγ⟩ := hno_top (max (π ξ) (π η))
      have hγξ : π ξ < γ := (le_max_left _ _).trans_lt hγ
      have hγη : π η < γ := (le_max_right _ _).trans_lt hγ
      exact ⟨ι γ, ⟨(ι γ, e γ ⟨ξ, hγξ⟩), ⟨γ, hγξ, rfl⟩, rfl⟩,
                  ⟨(ι γ, e γ ⟨η, hγη⟩), ⟨γ, hγη, rfl⟩, rfl⟩⟩
    · intro x y y' hy hy'
      rcases hy with ⟨γ₁, hγ₁, hp₁⟩
      rcases hy' with ⟨γ₂, hγ₂, hp₂⟩
      have hγ : γ₁ = γ₂ := ι.injective ((congrArg Prod.fst hp₁).symm.trans (congrArg Prod.fst hp₂))
      subst hγ
      have hy1 : y = e γ₁ ⟨ξ, hγ₁⟩ := congrArg Prod.snd hp₁
      have hy2 : y' = e γ₁ ⟨η, hγ₂⟩ := congrArg Prod.snd hp₂
      rw [hy1, hy2]
      exact he γ₁ hξη
  have hC_inj : Function.Injective C := by
    intro ξ η hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hc := hlt_curve h
      rw [hEq] at hc
      obtain ⟨_, ⟨⟨x₁, y₁⟩, h₁, rfl⟩, _⟩ := hc.1
      exact lt_irrefl y₁ (hc.2 x₁ y₁ y₁ h₁ h₁)
    · have hc := hlt_curve h
      rw [hEq] at hc
      obtain ⟨_, ⟨⟨x₁, y₁⟩, h₁, rfl⟩, _⟩ := hc.1
      exact lt_irrefl y₁ (hc.2 x₁ y₁ y₁ h₁ h₁)
  refine ⟨Set.range C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    exact hcurve ξ
  · rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
    rcases le_total (π ξ) (π η) with hle | hle
    · right
      rintro x ⟨p, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨(ι γ, e γ ⟨ξ, hle.trans_lt hγ⟩), ⟨γ, hle.trans_lt hγ, rfl⟩, rfl⟩
    · left
      rintro x ⟨p, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨(ι γ, e γ ⟨η, hle.trans_lt hγ⟩), ⟨γ, hle.trans_lt hγ, rfl⟩, rfl⟩
  · rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩ hne
    have hξη : ξ ≠ η := fun h => hne (congrArg C h)
    rcases lt_or_gt_of_ne hξη with h | h
    · exact Or.inl (hlt_curve h)
    · exact Or.inr (hlt_curve h)
  · let eU : T ≃ Set.range C := Equiv.ofInjective C hC_inj
    have hrel : ∀ a b : T, CurveLt (eU a).1 (eU b).1 ↔ a < b := by
      intro a b
      constructor
      · intro h
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · obtain ⟨_, ⟨⟨x₁, y₁⟩, h₁, rfl⟩, _⟩ := h.1
          exact lt_irrefl y₁ (h.2 x₁ y₁ y₁ h₁ h₁)
        · have h' := hlt_curve hba
          obtain ⟨x, ⟨⟨x₁, y₁⟩, h₁, hx₁⟩, ⟨⟨x₂, y₂⟩, h₂, hx₂⟩⟩ := h.1
          dsimp at hx₁ hx₂
          rw [hx₁] at h₁
          rw [hx₂] at h₂
          exact lt_asymm (h.2 x y₁ y₂ h₁ h₂) (h'.2 x y₂ y₁ h₂ h₁)
      · exact hlt_curve
    let iso : ((· < ·) : T → T → Prop) ≃r (fun x y : Set.range C => CurveLt x.1 y.1) :=
      { toEquiv := eU, map_rel_iff' := fun {a b} => hrel a b }
    have hwo : IsWellOrder (Set.range C) (fun x y => CurveLt x.1 y.1) :=
      RelEmbedding.isWellOrder iso.symm.toRelEmbedding
    refine ⟨hwo, ?_⟩
    have htype : @Ordinal.type (Set.range C) (fun x y => CurveLt x.1 y.1) hwo =
        Ordinal.type (· < · : T → T → Prop) := (Ordinal.type_eq.mpr ⟨iso⟩).symm
    rw [htype, Ordinal.type_toType]
