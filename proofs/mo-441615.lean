import OMAStatements.S_mo_441615
import Mathlib

namespace OMA_H_S
open OMA.S_mo_441615

lemma key {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : H) (S : Submodule ℝ H) (δ : ℝ) :
    (∀ s ∈ S, ‖w‖ ≤ ‖w + s‖ + δ) ↔ WeakFlux w S δ := by
  constructor
  · intro h
    set T := S.topologicalClosure with hT
    have hcl : ∀ s ∈ T, ‖w‖ ≤ ‖w + s‖ + δ := by
      intro s hs
      have hc : IsClosed {s : H | ‖w‖ ≤ ‖w + s‖ + δ} :=
        isClosed_le continuous_const (by fun_prop)
      have : closure (S : Set H) ⊆ {s : H | ‖w‖ ≤ ‖w + s‖ + δ} := closure_minimal h hc
      exact this hs
    have hq : ‖w‖ - δ ≤ ‖(Submodule.Quotient.mk w : H ⧸ T)‖ := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt (S := T)
        (Submodule.Quotient.mk w) hε
      have hmem : m - w ∈ T := (Submodule.Quotient.eq T).1 hm
      have := hcl _ hmem
      rw [add_sub_cancel] at this
      linarith
    obtain ⟨g, hg, hgw⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk w : H ⧸ T)
    let π : H →L[ℝ] H ⧸ T := LinearMap.mkContinuous T.mkQ 1 (fun x => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le T x)
    let Q : H →L[ℝ] ℝ := g.comp π
    have hQ : ‖Q‖ ≤ 1 := by
      refine Q.opNorm_le_bound zero_le_one fun x => ?_
      rw [one_mul]
      calc ‖Q x‖ ≤ 1 * ‖π x‖ := g.le_of_opNorm_le hg _
        _ ≤ ‖x‖ := by
          rw [one_mul]
          exact Submodule.Quotient.norm_mk_le T x
    have hQw : ‖w‖ ≤ Q w + δ := by
      have : Q w = ‖(Submodule.Quotient.mk w : H ⧸ T)‖ := hgw
      linarith
    have hQle : ∀ x, Q x ≤ ‖x‖ := by
      intro x
      have := Q.le_of_opNorm_le hQ x
      rw [one_mul] at this
      exact (le_abs_self _).trans this
    refine ⟨Q, hQ, hQw, ?_, ?_⟩
    · intro s hs
      have : π s = 0 := (Submodule.Quotient.mk_eq_zero T).2 (S.le_topologicalClosure hs)
      show g (π s) = 0
      rw [this, map_zero]
    · intro x ε hε h1 h2
      have a := (hQle (w + ε • x)).trans h1
      have b := (hQle (w - ε • x)).trans h2
      rw [map_add, map_smul, smul_eq_mul] at a
      rw [map_sub, map_smul, smul_eq_mul] at b
      have : |ε * Q x| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_pos hε] at this
  · rintro ⟨Q, hQ, hw, hS, -⟩ s hs
    have h1 := Q.le_of_opNorm_le hQ (w + s)
    rw [one_mul, map_add, hS s hs, add_zero] at h1
    have := (le_abs_self (Q w)).trans h1
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_441615.main := by
  intro X E Y ι _ _ _ _ _ μ U D V A δ
  refine forall_congr' fun i => ?_
  rw [← OMA_H_S.key]
  constructor
  · rintro h s ⟨ψ, hψ, rfl⟩
    have := h ψ hψ
    rwa [map_add] at this
  · intro h ψ hψ
    rw [map_add]
    exact h _ ⟨ψ, hψ, rfl⟩
