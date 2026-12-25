import OMAStatements.S_mo_480266
import Mathlib

namespace OMA_H_S
open OMA.S_mo_480266

theorem img {X Y : LogModel} (m : CrepantBirMorphism X Y) :
    m.π '' nkltLocus Y = nkltLocus X := by
  unfold nkltLocus
  rw [Set.image_iUnion₂]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [m.center_image] at h
    exact ⟨m.valEquiv v, by rwa [← m.crepant], h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨m.valEquiv.symm v, ?_, ?_⟩
    · rw [m.crepant]; simpa using hv
    · rw [m.center_image]; simpa using h

theorem plt {X Y : LogModel} (m : CrepantBirMorphism X Y) (vS : X.vals)
    (h : IsPLTAlong X vS) : IsPLTAlong Y (m.valEquiv.symm vS) := by
  intro w hw hne
  rw [m.crepant]
  apply h
  · intro e; apply hw; rw [← e]; simp
  · obtain ⟨y, h1, h2⟩ := hne
    refine ⟨m.π y, ?_, ?_⟩
    · rw [← m.center_image]; exact ⟨y, h1, rfl⟩
    · have := m.center_image (m.valEquiv.symm vS)
      rw [m.valEquiv.apply_symm_apply] at this
      rw [← this]; exact ⟨y, h2, rfl⟩

theorem jiang {X Y : LogModel} (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hc : NkltFiberConnected m) (h0 : X.ld vS = 0)
    (hcl : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)))
    (v : X.vals) (x : X.pts) (hv : v ≠ vS) (hld : X.ld v ≤ 0) (hx : x ∈ X.center v)
    (hxS : x ∈ X.center vS) :
    ∃ w : Y.vals, w ≠ m.valEquiv.symm vS ∧ Y.ld w ≤ 0 ∧
      ∃ y : Y.pts, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm vS) ∧ m.π y = x := by
  letI := Y.instTop
  set s := m.valEquiv.symm vS with hs
  have hsv : m.valEquiv s = vS := m.valEquiv.apply_symm_apply vS
  have hsld : Y.ld s ≤ 0 := by rw [m.crepant, hsv, h0]
  have h1 : x ∈ m.π '' Y.center s := by rw [m.center_image, hsv]; exact hxS
  have h2 : x ∈ m.π '' Y.center (m.valEquiv.symm v) := by
    rw [m.center_image, m.valEquiv.apply_symm_apply]; exact hx
  obtain ⟨a, ha, hax⟩ := h1
  obtain ⟨b, hb, hbx⟩ := h2
  have hws : m.valEquiv.symm v ≠ s := fun e => hv (m.valEquiv.symm.injective e)
  have hwld : Y.ld (m.valEquiv.symm v) ≤ 0 := by
    rw [m.crepant, m.valEquiv.apply_symm_apply]; exact hld
  have hbo : b ∈ otherNkltLocus Y s := by
    simp only [otherNkltLocus, Set.mem_iUnion]
    exact ⟨_, hws, hwld, hb⟩
  have hsub : nkltLocus Y ∩ m.π ⁻¹' {x} ⊆ Y.center s ∪ otherNkltLocus Y s := by
    rintro y ⟨hy, -⟩
    simp only [nkltLocus, Set.mem_iUnion] at hy
    obtain ⟨w, hw, hy⟩ := hy
    by_cases e : w = s
    · left; rwa [← e]
    · right
      simp only [otherNkltLocus, Set.mem_iUnion]
      exact ⟨w, e, hw, hy⟩
  have key := isPreconnected_closed_iff.1 (hc x) (Y.center s) (otherNkltLocus Y s)
    (Y.center_closed s) hcl hsub
    ⟨a, ⟨by simp only [nkltLocus, Set.mem_iUnion]; exact ⟨s, hsld, ha⟩, hax⟩, ha⟩
    ⟨b, ⟨by simp only [nkltLocus, Set.mem_iUnion]; exact ⟨_, hwld, hb⟩, hbx⟩, hbo⟩
  obtain ⟨y, ⟨_, hyx⟩, hyS, hyo⟩ := key
  simp only [otherNkltLocus, Set.mem_iUnion] at hyo
  obtain ⟨w, hw, hwl, hyw⟩ := hyo
  exact ⟨w, hw, hwl, y, hyw, hyS, hyx⟩

theorem iffs {X Y : LogModel} (m : CrepantBirMorphism X Y) (vS : X.vals)
    (hc : NkltFiberConnected m) (h0 : X.ld vS = 0)
    (hcl : @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS))) :
    (HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS)) ∧
      (IsPLTAlong X vS ↔ IsPLTAlong Y (m.valEquiv.symm vS)) := by
  have A : HasNkltMeeting X vS → HasNkltMeeting Y (m.valEquiv.symm vS) := by
    rintro ⟨v, hv, hld, x, hx, hxS⟩
    obtain ⟨w, hw, hwl, y, h1, h2, -⟩ := jiang m vS hc h0 hcl v x hv hld hx hxS
    exact ⟨w, hw, hwl, y, h1, h2⟩
  have B : HasNkltMeeting Y (m.valEquiv.symm vS) → HasNkltMeeting X vS := by
    rintro ⟨w, hw, hwl, y, h1, h2⟩
    refine ⟨m.valEquiv w, ?_, by rwa [← m.crepant], m.π y, ?_, ?_⟩
    · intro e; apply hw; rw [← e]; simp
    · rw [← m.center_image]; exact ⟨y, h1, rfl⟩
    · have := m.center_image (m.valEquiv.symm vS)
      rw [m.valEquiv.apply_symm_apply] at this
      rw [← this]; exact ⟨y, h2, rfl⟩
  refine ⟨⟨A, B⟩, plt m vS, fun h v hv hne => ?_⟩
  by_contra hn
  obtain ⟨w, hw, hwl, hne'⟩ := A ⟨v, hv, not_lt.1 hn, hne⟩
  exact absurd (h w hw hne') (not_lt.2 hwl)

theorem least (X : LogModel) (vS : X.vals) (h : ∀ v, 0 ≤ X.ld v) :
    IsLeast (ldMeeting X vS) 0 ↔ HasNkltMeeting X vS := by
  constructor
  · rintro ⟨⟨v, hv, hne, hl⟩, -⟩
    exact ⟨v, hv, hl.le, hne⟩
  · rintro ⟨v, hv, hl, hne⟩
    refine ⟨⟨v, hv, hne, le_antisymm hl (h v)⟩, ?_⟩
    rintro q ⟨w, -, -, rfl⟩
    exact h w

end OMA_H_S

open OMA.S_mo_480266 in
theorem OMA.solution : type_of% @OMA.S_mo_480266.main := by
  refine ⟨fun X Y m => OMA_H_S.img m, fun X Y m vS => OMA_H_S.plt m vS,
    fun X Y m vS hc h0 hcl => OMA_H_S.jiang m vS hc h0 hcl,
    fun X Y m vS hc h0 hcl => OMA_H_S.iffs m vS hc h0 hcl, ?_, ?_⟩
  · intro X Y m vS hc h0 hcl h
    have hY : ∀ w : Y.vals, 0 ≤ Y.ld w := fun w => by rw [m.crepant]; exact h _
    rw [OMA_H_S.least X vS h, OMA_H_S.least Y _ hY]
    exact (OMA_H_S.iffs m vS hc h0 hcl).1
  · have hno : ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) := by
      rintro ⟨v, hv, -, y, h1, h2⟩
      exact hv (h1.symm.trans h2)
    have hyes : HasNkltMeeting discX false :=
      ⟨true, Bool.true_eq_false_eq_False, le_refl (0 : ℚ), (), Set.mem_univ _, Set.mem_univ _⟩
    have hplt : IsPLTAlong discY (discMor.valEquiv.symm false) := by
      rintro v hv ⟨y, h1, h2⟩
      exact absurd (h1.symm.trans h2) hv
    have hcl : @IsClosed discY.pts discY.instTop
        (otherNkltLocus discY (discMor.valEquiv.symm false)) := by
      letI : TopologicalSpace Bool := ⊥
      haveI : DiscreteTopology Bool := ⟨rfl⟩
      exact isClosed_discrete (α := Bool) _
    refine ⟨rfl, hcl, ?_, hyes, ?_, hno, hplt⟩
    · intro hc
      exact hno ((OMA_H_S.iffs discMor false hc rfl hcl).1.1 hyes)
    · intro h
      obtain ⟨v, hv, hl, hne⟩ := hyes
      exact absurd (h v hv hne) (not_lt.2 hl)
