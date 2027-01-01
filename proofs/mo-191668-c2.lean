import OMAStatements.S_mo_191668_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191668_c2.main := by
  intro G _ _ hl hr hnc
  have tr : ∀ a b : G, Isometry (fun x : G => a * x * b⁻¹) := by
    intro a b
    refine Isometry.of_dist_eq fun x y => ?_
    rw [hr, hl]
  have inv : Isometry (fun g : G => g⁻¹) := by
    refine Isometry.of_dist_eq fun g h => ?_
    calc dist g⁻¹ h⁻¹ = dist (h * g⁻¹) (h * h⁻¹) := (hl h _ _).symm
      _ = dist (h * g⁻¹ * g) (h * h⁻¹ * g) := (hr _ _ g).symm
      _ = dist g h := by simp [mul_assoc, dist_comm]
  refine ⟨tr, fun a b => (tr a b).comp inv, fun a b => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h1 := h 1
    simp only [mul_one] at h1
    have hab : a = b := by
      have := congrArg (· * b) h1
      simpa using this
    subst hab
    refine ⟨rfl, fun y => ?_⟩
    have := congrArg (· * a) (h y)
    simpa using this
  · obtain ⟨rfl, hc⟩ := h
    intro x
    rw [hc x, mul_assoc, mul_inv_cancel, mul_one]
  · intro a b c d hab
    obtain ⟨x, y, hxy⟩ := hnc
    -- x⁻¹ = p * x * q with p = a⁻¹ c, q = d⁻¹ b
    have key0 : ∀ x : G, x⁻¹ = (a⁻¹ * c) * x * (d⁻¹ * b) := by
      intro x
      have := hab x
      calc x⁻¹ = a⁻¹ * (a * x⁻¹ * b⁻¹) * b := by group
        _ = a⁻¹ * (c * x * d⁻¹) * b := by rw [this]
        _ = _ := by group
    have hpq : (a⁻¹ * c) * (d⁻¹ * b) = 1 := by simpa using (key0 1).symm
    have conj : ∀ x : G, x⁻¹ = (a⁻¹ * c) * x * (a⁻¹ * c)⁻¹ := by
      intro x; rw [key0 x, eq_inv_of_mul_eq_one_right hpq]
    have hom : ∀ u v : G, v⁻¹ * u⁻¹ = u⁻¹ * v⁻¹ := by
      intro u v
      rw [← mul_inv_rev, conj (u * v), conj u, conj v]
      group
    have := hom y⁻¹ x⁻¹
    simp only [inv_inv] at this
    exact hxy this
