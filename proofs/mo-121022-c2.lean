import OMAStatements.S_mo_121022_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_121022_c2

theorem OMA.solution : type_of% @OMA.S_mo_121022_c2.main := by
  intro K V X _ _ _ s t r ev hs ht ker onfiber
  have rs : r s = 0 := (ker s).2 ⟨1, (one_smul K s).symm⟩
  have coords (v : V) : ∃! p : K × K, v = p.1 • s + p.2 • t := by
    have z : r (v - r v • t) = 0 := by simp [ht]
    obtain ⟨a, ha⟩ := (ker _).1 z
    have hv : v = a • s + r v • t := sub_eq_iff_eq_add.mp ha
    refine ⟨(a, r v), hv, ?_⟩
    rintro ⟨b,c⟩ h
    change v = b • s + c • t at h
    have hc : r v = c := by rw [h]; simp [rs, ht]
    subst c
    have e : b • s = a • s := add_right_cancel (h.symm.trans hv)
    have ba : (b-a) • s = 0 := by rw [sub_smul, e, sub_self]
    have hb : b = a := by
      apply sub_eq_zero.mp
      by_contra bad
      apply hs
      have e' := congrArg (fun x : V => (b-a)⁻¹ • x) ba
      change (b-a)⁻¹ • ((b-a) • s) = (b-a)⁻¹ • (0 : V) at e'
      rwa [← mul_smul, inv_mul_cancel₀ bad, one_smul, smul_zero] at e' 
    exact Prod.ext hb rfl
  refine ⟨coords, ?_, ?_⟩
  · intro x
    by_cases e : ev x s = 0
    · right
      rw [onfiber x e, ht]
      exact one_ne_zero
    · exact Or.inl e
  · intro x y
    constructor
    · intro det v w
      obtain ⟨⟨a,b⟩, hv, _⟩ := coords v
      obtain ⟨⟨c,d⟩, hw, _⟩ := coords w
      rw [hv, hw]
      simp only [map_add, map_smul, smul_eq_mul]
      apply sub_eq_zero.mp
      calc
        _ = (a*d - b*c) * (ev x s * ev y t - ev y s * ev x t) := by ring
        _ = 0 := by rw [det, sub_self, mul_zero]
    · exact fun h => h s t
