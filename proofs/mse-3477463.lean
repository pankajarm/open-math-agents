import OMAStatements.S_mse_3477463
import Mathlib

namespace OMA_H_S
open OMA.S_mse_3477463 Filter Topology

def line (m : Plane) : Branch := fun s => s • m

lemma hd (m : Plane) (s : ℝ) : HasDerivAt (line m) m s := by
  have := (hasDerivAt_id s).smul_const m
  simp only [one_smul, id] at this
  exact this

lemma mom_line (m : Plane) : mom (line m) = fun _ => m := by
  funext s; exact (hd m s).deriv

lemma free_line (m : Plane) (h1 : 0 < m.1) (h2 : m.1 ^ 2 - m.2 ^ 2 = 1) : free (line m) := by
  intro s
  rw [mom_line]
  exact ⟨(hd m s).differentiableAt, h1, h2, hasDerivAt_const s m⟩

lemma test_line (a b : Plane) (ha : a.1 ≠ 0) : test (line a) (line b) (line a) id := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro s t
    simp only [line, Prod.smul_fst, smul_eq_mul, id]
    exact ⟨fun h => mul_right_cancel₀ ha h, fun h => by rw [h]⟩
  · intro s
    have e : mom (line a) ∘ id = fun _ => a := by rw [mom_line]; rfl
    refine ⟨differentiableAt_id, by simp, by simp, ?_, ?_⟩
    · rw [e, mom_line, mom_line]; simp
    · rw [e, mom_line]; simp
  · rw [mom_line]; simp
  · refine ⟨0, ?_⟩
    have e : mom (line a) ∘ id = fun _ => a := by rw [mom_line]; rfl
    rw [e]; simp

lemma enc (E p : ℝ) (hE : E ≠ 0) (hp : p ≠ 0) (s t : ℝ) :
    line (E, p) s = line (E, -p) t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    simp only [line, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hst : s = t := mul_right_cancel₀ hE h1
    subst hst
    have : s * p = 0 := by linarith
    have hs : s = 0 := (mul_eq_zero.1 this).resolve_right hp
    exact ⟨hs, hs⟩
  · rintro ⟨rfl, rfl⟩
    simp [line]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mse_3477463.main := by
  intro p hp
  open OMA_H_S OMA.S_mse_3477463 in
  have hE : 0 < Real.sqrt (1 + p ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hE2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (1 + p ^ 2) = E at hE hE2
  have fa : OMA.S_mse_3477463.free (OMA_H_S.line (E, p)) :=
    OMA_H_S.free_line _ hE (by simp only; rw [hE2]; ring)
  have fb : OMA.S_mse_3477463.free (OMA_H_S.line (E, -p)) :=
    OMA_H_S.free_line _ hE (by simp only; rw [hE2]; ring)
  refine ⟨OMA_H_S.line (E, p), OMA_H_S.line (E, -p), OMA_H_S.line (E, -p), OMA_H_S.line (E, p), id,
    ?_, ?_, ?_, OMA_H_S.test_line _ _ hE.ne', OMA_H_S.test_line _ _ hE.ne', ?_, ?_⟩
  · refine ⟨fa, fb, fb, fa, by simp [OMA_H_S.line], by simp [OMA_H_S.line], by simp [OMA_H_S.line], OMA_H_S.enc E p hE.ne' hp.ne', ?_, ?_, ?_, rfl, rfl⟩
    · intro s t
      have := OMA_H_S.enc E (-p) hE.ne' (neg_ne_zero.2 hp.ne') s t
      rwa [neg_neg] at this
    · intro s; rw [OMA_H_S.mom_line, OMA_H_S.mom_line, add_comm]
    · rw [OMA_H_S.mom_line, OMA_H_S.mom_line]
      intro h
      have := congrArg Prod.snd h
      simp only at this
      linarith
  · rw [OMA_H_S.mom_line]
  · rw [OMA_H_S.mom_line]
  · intro s; simp
  · intro h
    have e : (fun s : ℝ => (deriv (id : ℝ → ℝ) s)⁻¹) = fun _ => 1 := by
      funext s; simp
    rw [e] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
