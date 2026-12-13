import OMAStatements.S_mo_420403
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_420403

theorem lin_of {Z : Type} [AddCommGroup Z] {A B C D : Z} (h : A = B) (e : C - D = A - B) :
    C = D := sub_eq_zero.mp (e.trans (sub_eq_zero.mpr h))

theorem ck_zero {Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) : ι 0 = 1 := by
  have h := hι.1 0 0
  rw [add_zero] at h
  have : ι 0 * ι 0 = ι 0 * 1 := by rw [← h, mul_one]
  exact mul_left_cancel this

theorem ck_cancel {Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) {a b : Z} {x : G} (h : ι a * x = ι b * x) : a = b :=
  hι.2.1 _ _ (mul_right_cancel h)

theorem cocycle_of {I Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    {g : I → I → G} {α : I → I → I → Z}
    (hι : IsCentralKernel ι) (hg : HasLiftingObstruction ι g α) (i j k l : I) :
    cechDiff2 α i j k l = 0 := by
  have e1 : g i j * g j k * g k l = ι (α i j k + α i k l) * g i l := by
    rw [hg i j k, mul_assoc, hg i k l, ← mul_assoc, ← hι.1]
  have e2 : g i j * (g j k * g k l) = ι (α j k l + α i j l) * g i l := by
    rw [hg j k l, ← mul_assoc, ← hι.2.2, mul_assoc, hg i j l, ← mul_assoc, ← hι.1]
  rw [← mul_assoc, e1] at e2
  have := ck_cancel hι e2
  unfold cechDiff2
  first | (refine lin_of this ?_; abel1) | (refine lin_of this.symm ?_; abel1)

theorem shift_of {I Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    {g : I → I → G} {α : I → I → I → Z}
    (hι : IsCentralKernel ι) (hg : HasLiftingObstruction ι g α) (c : I → I → Z) :
    HasLiftingObstruction ι (fun i j => ι (c i j) * g i j)
        (fun i j k => α i j k + cechDiff1 c i j k) := by
  intro i j k
  show ι (c i j) * g i j * (ι (c j k) * g j k) = ι (α i j k + cechDiff1 c i j k) * (ι (c i k) * g i k)
  rw [mul_assoc, ← mul_assoc (g i j), ← hι.2.2, mul_assoc, hg, ← mul_assoc, ← mul_assoc,
    ← hι.1, ← hι.1, ← mul_assoc, ← hι.1]
  congr 2
  unfold cechDiff1; beta_reduce; abel

theorem glue_iff {I Z G₁ G₂ : Type} [AddCommGroup Z] [Group G₁] [Group G₂]
    (ι₁ : Z → G₁) (ι₂ : Z → G₂) (g : I → I → G₁) (h : I → I → G₂)
    (α β : I → I → I → Z) (h1 : IsCentralKernel ι₁) (h2 : IsCentralKernel ι₂)
    (hg : HasLiftingObstruction ι₁ g α) (hh : HasLiftingObstruction ι₂ h β) :
    (∃ ε : I → I → Z, GluesModDiag ι₁ ι₂ g h ε) ↔ IsCechCohomologous α β := by
  have key := shift_of h1 hg
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨fun i j => - ε i j, fun i j k => ?_⟩
    obtain ⟨d, hd1, hd2⟩ := hε i j k
    have hdb : d = β i j k := by
      rw [hh] at hd2; exact ck_cancel h2 hd2.symm
    have := key ε i j k
    simp only at this
    rw [this, hdb, ← mul_assoc, ← mul_assoc, ← h1.1, ← h1.1] at hd1
    have := ck_cancel h1 hd1
    unfold cechDiff1 at this ⊢
    beta_reduce at *
    first | (refine lin_of this ?_; abel1) | (refine lin_of this.symm ?_; abel1)
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => - c i j, fun i j k => ⟨β i j k, ?_, hh i j k⟩⟩
    have := key (fun i j => - c i j) i j k
    simp only at this
    rw [this, ← mul_assoc, ← mul_assoc, ← h1.1, ← h1.1]
    congr 2
    have := hc i j k
    unfold cechDiff1 at this ⊢
    beta_reduce at *
    first | (refine lin_of this ?_; abel1) | (refine lin_of this.symm ?_; abel1)

theorem coh_rel {I Z : Type} [AddCommGroup Z] (α β γ : I → I → I → Z) :
    (IsCechCohomologous α α ∧
     (IsCechCohomologous α β → IsCechCohomologous β α) ∧
     (IsCechCohomologous α β → IsCechCohomologous β γ → IsCechCohomologous α γ)) := by
  refine ⟨⟨fun _ _ => 0, fun i j k => by simp [cechDiff1]⟩, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => - c i j, fun i j k => ?_⟩
    have := hc i j k
    unfold cechDiff1 at this ⊢
    beta_reduce at *
    first | (refine lin_of this ?_; abel1) | (refine lin_of this.symm ?_; abel1)
  · rintro ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun i j => c i j + d i j, fun i j k => ?_⟩
    have := hc i j k
    have h' := hd i j k
    unfold cechDiff1 at this h' ⊢
    rw [show α i j k - γ i j k = (α i j k - β i j k) + (β i j k - γ i j k) by abel, this, h']
    beta_reduce
    abel

end OMA.S_mo_420403

theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β h1 h2 hg hh
  refine ⟨⟨OMA.S_mo_420403.cocycle_of h1 hg, OMA.S_mo_420403.cocycle_of h2 hh, ?_⟩,
    fun c => ⟨OMA.S_mo_420403.shift_of h1 hg c, ⟨c, fun i j k => by beta_reduce; abel⟩⟩,
    ⟨(OMA.S_mo_420403.coh_rel α β α).1, (OMA.S_mo_420403.coh_rel α β α).2.1,
      fun γ => (OMA.S_mo_420403.coh_rel α β γ).2.2⟩,
    fun _ => OMA.S_mo_420403.glue_iff ι₁ ι₂ g h α β h1 h2 hg hh, fun _ => ?_⟩
  · intro c i j k l
    simp only [OMA.S_mo_420403.cechDiff2, OMA.S_mo_420403.cechDiff1]; abel
  · have hz : OMA.S_mo_420403.HasLiftingObstruction ι₁ g α := hg
    have h0 : OMA.S_mo_420403.HasLiftingObstruction (fun z : Z => ι₁ z) (fun (i j : I) => (1 : G₁))
        (fun (_ _ _ : I) => (0 : Z)) := fun i j k => by simp [OMA.S_mo_420403.ck_zero h1]
    have := OMA.S_mo_420403.glue_iff ι₁ ι₁ g (fun (_ _ : I) => (1 : G₁)) α (fun (_ _ _ : I) => (0 : Z)) h1 h1 hz h0
    rw [← this]
    constructor
    · rintro ⟨ε, hε⟩
      exact ⟨ε, fun i j k => ⟨0, by rw [hε, OMA.S_mo_420403.ck_zero h1, one_mul], by simp [OMA.S_mo_420403.ck_zero h1]⟩⟩
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      obtain ⟨d, hd1, hd2⟩ := hε i j k
      have : d = 0 := h1.2.1 _ _ (by rw [OMA.S_mo_420403.ck_zero h1]; simpa using hd2.symm)
      rw [hd1, this, OMA.S_mo_420403.ck_zero h1, one_mul]
