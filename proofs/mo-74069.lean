import OMAStatements.S_mo_74069
import Mathlib

namespace OMA_H_S
open OMA.S_mo_74069 Polynomial

lemma ev {n} (G : Net n) (x : ℝ) (y : Fin n → ℝ[X]) (v : Fin n) :
    (symbolic G y v).eval x = step G x (fun u => (y u).eval x) v := by
  unfold symbolic step
  rw [eval_comp]
  split_ifs <;> simp [eval_finset_sum]

lemma agree {n} (G : Net n) (r : Fin n → ℕ) (hr : ∀ v, ∀ u ∈ G.pred v, r u < r v)
    (p p' : Fin n → ℝ[X]) (t : ℕ) : ∀ v, r v < t → (symbolic G)^[t] p v = (symbolic G)^[t] p' v := by
  induction t with
  | zero => intro v h; omega
  | succ t ih =>
    intro v h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have : ∑ u ∈ G.pred v, (symbolic G)^[t] p u = ∑ u ∈ G.pred v, (symbolic G)^[t] p' u :=
      Finset.sum_congr rfl fun u hu => ih u (by have := hr v u hu; omega)
    show (G.gate v).comp (if (G.pred v).Nonempty then ∑ u ∈ G.pred v, (symbolic G)^[t] p u else X) =
      (G.gate v).comp (if (G.pred v).Nonempty then ∑ u ∈ G.pred v, (symbolic G)^[t] p' u else X)
    rw [this]

lemma cont {n} (G : Net n) (x : ℝ) : Continuous (step G x) := by
  apply continuous_pi
  intro v
  unfold step
  refine (G.gate v).continuous.comp ?_
  split_ifs
  · exact continuous_finset_sum _ fun u _ => continuous_apply u
  · exact continuous_const

end OMA_H_S

open OMA.S_mo_74069 OMA_H_S Filter Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_74069.main := by
  intro n G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x t v
    have h : Function.Semiconj (fun (p : Fin n → ℝ[X]) u => (p u).eval x) (symbolic G) (step G x) :=
      fun y => funext fun v => ev G x y v
    exact congrFun (h.iterate_right t p) v
  · intro r hr
    let B := Finset.univ.sup r
    have hB : ∀ v, r v < B + 1 := fun v =>
      Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
    let q := (symbolic G)^[B + 1] 0
    have hq : symbolic G q = q := by
      funext v
      show symbolic G ((symbolic G)^[B + 1] 0) v = (symbolic G)^[B + 1] 0 v
      rw [← Function.iterate_succ_apply' (symbolic G), Function.iterate_succ_apply]
      exact agree G r hr _ _ _ v (hB v)
    have fix : ∀ t, (symbolic G)^[t] q = q := fun t => Function.iterate_fixed hq t
    refine ⟨q, ⟨hq, fun p t v h => ?_⟩, ?_⟩
    · rw [agree G r hr p q t v h, fix t]
    · rintro q' ⟨hq', _⟩
      funext v
      have := agree G r hr q' q (B + 1) v (hB v)
      rwa [Function.iterate_fixed hq', fix] at this
  · intro x y z h
    have h1 := h.comp (tendsto_add_atTop_nat 1)
    have h2 := ((cont G x).tendsto z).comp h
    refine tendsto_nhds_unique (h2.congr fun t => ?_) h1
    simp [Function.iterate_succ_apply']
  · intro x s _ _ h K hc
    refine ⟨hc.fixedPoint _, ⟨?_, ?_⟩, ?_⟩
    · exact congrArg Subtype.val hc.fixedPoint_isFixedPt
    · intro y
      have := (continuous_subtype_val.tendsto _).comp (hc.tendsto_iterate_fixedPoint y)
      refine this.congr fun t => ?_
      simp [h.iterate_restrict]
    · rintro w ⟨hw, _⟩
      exact hc.fixedPoint_unique (Subtype.ext hw)
