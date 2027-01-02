import OMAStatements.S_mo_431910_c2
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_431910_c2

theorem OMA.solution : type_of% @OMA.S_mo_431910_c2.main := by
  intro V P _ _ _ _ _ K ρ D L constant dc scale cont w hw hn l hl sol
  have inj : Function.Injective (fun t : ℝ => t • w) := by
    intro t s he
    change t • w = s • w at he
    by_contra hne
    have h0 : (t-s) • w = 0 := by rw [sub_smul,he,sub_self]
    have h1 := congrArg (fun v : V => (t-s)⁻¹ • v) h0
    rw [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul,smul_zero] at h1
    exact hn h1
  have ray (t : ℝ) (ht : 0 < t) :
      t • w ∈ K ∧ ∀ b : ℝ, ρ + D (L (t • w)) = b • (t • w) ↔ b*t = l := by
    obtain ⟨hK,c,hc⟩ := scale w hw t ht
    refine ⟨hK,fun b => ?_⟩
    rw [hc,map_add,dc,add_zero,sol,smul_smul]
    exact ⟨fun h => inj h.symm,fun h => by rw [h]⟩
  refine ⟨ray, ?_,?_⟩
  · intro t ht
    simpa only [one_smul, one_mul] using (ray t ht).2 1
  intro U hu hwu
  obtain ⟨δ,hd,openRay⟩ := cont w hw U hu hwu
  let t := 1 + δ/2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht' : 0 < t := by linarith
  refine ⟨t • w,openRay t ht (by dsimp [t]; linarith),(ray t ht').1,?_,l/t,
    div_pos hl ht',?_,((ray t ht').2 _).mpr (div_mul_cancel₀ l ht'.ne')⟩
  · intro he
    exact ht.ne' (inj (he.trans (one_smul ℝ w).symm))
  · exact (div_lt_iff₀ ht').mpr (lt_mul_of_one_lt_right hl ht)
