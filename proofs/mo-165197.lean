import OMAStatements.S_mo_165197
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_165197

theorem memBall {V : Type} [NormedAddCommGroup V] [Module ℝ V] (e : V ≃ₗᵢ[ℝ] V) (v : V) :
    v ∈ Metric.closedBall (0 : V) 1 ↔ e v ∈ Metric.closedBall (0 : V) 1 := by
  simp [mem_closedBall_zero_iff, e.norm_map]

theorem memSphere {V : Type} [NormedAddCommGroup V] [Module ℝ V] (e : V ≃ₗᵢ[ℝ] V) (v : V) :
    v ∈ Metric.sphere (0 : V) 1 ↔ e v ∈ Metric.sphere (0 : V) 1 := by
  simp [mem_sphere_zero_iff_norm, e.norm_map]

def restrictBall {V : Type} [NormedAddCommGroup V] [Module ℝ V] (e : V ≃ₗᵢ[ℝ] V) :
    Metric.closedBall (0 : V) 1 ≃ₜ Metric.closedBall (0 : V) 1 where
  toFun x := ⟨e x.1, (memBall e x.1).1 x.2⟩
  invFun x := ⟨e.symm x.1, (memBall e (e.symm x.1)).2 (by simpa using x.2)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

def restrictSphere {V : Type} [NormedAddCommGroup V] [Module ℝ V] (e : V ≃ₗᵢ[ℝ] V) :
    Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : V) 1 where
  toFun x := ⟨e x.1, (memSphere e x.1).1 x.2⟩
  invFun x := ⟨e.symm x.1, (memSphere e (e.symm x.1)).2 (by simpa using x.2)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem res (G : Type) [Group G] (V : Type) [NormedAddCommGroup V] [Module ℝ V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
      (∀ (g : G) (v : V), v ∈ Metric.closedBall (0 : V) 1 ↔ ρ g v ∈ Metric.closedBall (0 : V) 1) ∧
      (∀ (g : G) (v : V), v ∈ Metric.sphere (0 : V) 1 ↔ ρ g v ∈ Metric.sphere (0 : V) 1) ∧
      (∃ actD : G → Metric.closedBall (0 : V) 1 ≃ₜ Metric.closedBall (0 : V) 1,
        (∀ (g : G) (x : Metric.closedBall (0 : V) 1), (actD g x).1 = ρ g x.1) ∧
        (∀ x, actD 1 x = x) ∧
        (∀ (g h : G) (x : Metric.closedBall (0 : V) 1), actD (g * h) x = actD g (actD h x))) ∧
      (∃ actS : G → Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : V) 1,
        (∀ (g : G) (x : Metric.sphere (0 : V) 1), (actS g x).1 = ρ g x.1) ∧
        (∀ x, actS 1 x = x) ∧
        (∀ (g h : G) (x : Metric.sphere (0 : V) 1), actS (g * h) x = actS g (actS h x))) := by
  refine ⟨fun g v => memBall (ρ g) v, fun g v => memSphere (ρ g) v,
    ⟨fun g => restrictBall (ρ g), fun g x => rfl, ?_, ?_⟩,
    ⟨fun g => restrictSphere (ρ g), fun g x => rfl, ?_, ?_⟩⟩
  · intro x; ext; simp [restrictBall]
  · intro g h x; ext; simp [restrictBall]
  · intro x; ext; simp [restrictSphere]
  · intro g h x; ext; simp [restrictSphere]

end OMA.X216w2_165197

theorem OMA.solution : type_of% @OMA.S_mo_165197.main :=
  fun G _ V _ _ ρ => OMA.X216w2_165197.res G V ρ
