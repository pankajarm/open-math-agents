import OMAStatements.S_mo_479235
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w3G

open Filter

variable {E : Type} [NormedAddCommGroup E]

theorem bddAb (f : ℕ → E) (R : ℝ) (hR : ∀ i, ‖f i‖ ≤ R) (h : E) :
    IsBoundedUnder (· ≤ ·) atTop (fun i => ‖f i - h‖) :=
  isBoundedUnder_of ⟨R + ‖h‖, fun i => (norm_sub_le _ _).trans (by linarith [hR i])⟩

theorem bddBe (f : ℕ → E) (h : E) :
    IsBoundedUnder (· ≥ ·) atTop (fun i => ‖f i - h‖) :=
  isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩

theorem cobdd (f : ℕ → E) (h : E) :
    IsCoboundedUnder (· ≤ ·) atTop (fun i => ‖f i - h‖) :=
  (bddBe f h).isCoboundedUnder_le

theorem lip (f : ℕ → E) (R : ℝ) (hR : ∀ i, ‖f i‖ ≤ R) (h₁ h₂ : E) :
    OMA.S_mo_479235.asympRadius f h₁ ≤ OMA.S_mo_479235.asympRadius f h₂ + ‖h₁ - h₂‖ := by
  unfold OMA.S_mo_479235.asympRadius
  rw [← limsup_add_const atTop _ _ (bddAb f R hR h₂) (cobdd f h₂)]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_) (cobdd f h₁) ?_
  · calc ‖f i - h₁‖ = ‖(f i - h₂) + (h₂ - h₁)‖ := by congr 1; abel
      _ ≤ ‖f i - h₂‖ + ‖h₂ - h₁‖ := norm_add_le _ _
      _ = ‖f i - h₂‖ + ‖h₁ - h₂‖ := by rw [norm_sub_rev h₂ h₁]
  · obtain ⟨b, hb⟩ := bddAb f R hR h₂
    refine ⟨b + ‖h₁ - h₂‖, ?_⟩
    simp only [eventually_map] at hb ⊢
    filter_upwards [hb] with i hi
    linarith

theorem smul_le (f : ℕ → E) (R : ℝ) (hR : ∀ i, ‖f i‖ ≤ R) (h : E) (a : ℝ) (ha : 0 ≤ a) :
    limsup (fun i => a * ‖f i - h‖) atTop ≤ a * OMA.S_mo_479235.asympRadius f h := by
  have := limsup_mul_le (f := atTop) (u := fun _ : ℕ => a) (v := fun i => ‖f i - h‖)
    (Frequently.of_forall fun _ => ha) (isBoundedUnder_const)
    (Eventually.of_forall fun i => norm_nonneg _) (bddAb f R hR h)
  rw [limsup_const] at this
  exact this

end OMA.X200w3G

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f ⟨R, hR⟩
  refine ⟨fun h₁ h₂ => ?_, ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩⟩
  · have e1 := OMA.X200w3G.lip f R hR h₁ h₂
    have e2 := OMA.X200w3G.lip f R hR h₂ h₁
    rw [norm_sub_rev h₂ h₁] at e2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · simp only [smul_eq_mul]
    have hu : ∀ i, ‖f i - (a • x + b • y)‖ ≤ a * ‖f i - x‖ + b * ‖f i - y‖ := by
      intro i
      calc ‖f i - (a • x + b • y)‖ = ‖a • (f i - x) + b • (f i - y)‖ := by
            congr 1
            rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
        _ ≤ ‖a • (f i - x)‖ + ‖b • (f i - y)‖ := norm_add_le _ _
        _ = a * ‖f i - x‖ + b * ‖f i - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have bx := OMA.X200w3G.bddAb f R hR x
    have byy := OMA.X200w3G.bddAb f R hR y
    have bax : IsBoundedUnder (· ≤ ·) atTop (fun i => a * ‖f i - x‖) := by
      obtain ⟨c, hc⟩ := bx
      refine ⟨a * c, ?_⟩
      simp only [eventually_map] at hc ⊢
      filter_upwards [hc] with i hi
      exact mul_le_mul_of_nonneg_left hi ha
    have bby : IsBoundedUnder (· ≤ ·) atTop (fun i => b * ‖f i - y‖) := by
      obtain ⟨c, hc⟩ := byy
      refine ⟨b * c, ?_⟩
      simp only [eventually_map] at hc ⊢
      filter_upwards [hc] with i hi
      exact mul_le_mul_of_nonneg_left hi hb
    have gax : IsBoundedUnder (· ≥ ·) atTop (fun i => a * ‖f i - x‖) :=
      isBoundedUnder_of ⟨0, fun i => mul_nonneg ha (norm_nonneg _)⟩
    have gby : IsBoundedUnder (· ≥ ·) atTop (fun i => b * ‖f i - y‖) :=
      isBoundedUnder_of ⟨0, fun i => mul_nonneg hb (norm_nonneg _)⟩
    calc OMA.S_mo_479235.asympRadius f (a • x + b • y)
        ≤ limsup ((fun i => a * ‖f i - x‖) + (fun i => b * ‖f i - y‖)) atTop := by
          unfold OMA.S_mo_479235.asympRadius
          refine limsup_le_limsup (Eventually.of_forall fun i => hu i)
            (OMA.X200w3G.cobdd f _) ?_
          exact isBoundedUnder_le_add bax bby
      _ ≤ limsup (fun i => a * ‖f i - x‖) atTop + limsup (fun i => b * ‖f i - y‖) atTop :=
          limsup_add_le gax bax gby.isCoboundedUnder_le bby
      _ ≤ a * OMA.S_mo_479235.asympRadius f x + b * OMA.S_mo_479235.asympRadius f y :=
          add_le_add (OMA.X200w3G.smul_le f R hR x a ha) (OMA.X200w3G.smul_le f R hR y b hb)
