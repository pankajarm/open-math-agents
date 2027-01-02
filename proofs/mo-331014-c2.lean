import OMAStatements.S_mo_331014_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_331014_c2
namespace EigenTrace

noncomputable def det (t : List ℂ) : ℂ := (t.map fun a => 1-a).prod

private lemma series (t : List ℂ) (h : ∀ a ∈ t, ‖a‖ < 1) :
    Summable (fun k => ‖symTrace t k‖) ∧ HasSum (symTrace t) (det t)⁻¹ := by
  induction t with
  | nil =>
    simpa [symTrace,det] using
      And.intro (summable_norm_geometric_of_norm_lt_one (show ‖(0 : ℂ)‖ < 1 by simp))
        (hasSum_geometric_of_norm_lt_one (show ‖(0 : ℂ)‖ < 1 by simp))
  | cons a t ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a (List.mem_cons_self)
    have sa := summable_norm_geometric_of_norm_lt_one ha
    refine ⟨summable_norm_sum_mul_range_of_summable_norm sa h₁,?_⟩
    have hs := hasSum_sum_range_mul_of_summable_norm sa h₁
    rw [(hasSum_geometric_of_norm_lt_one ha).tsum_eq, h₂.tsum_eq] at hs
    simpa only [symTrace,det,List.map_cons,List.prod_cons,mul_inv] using hs

private lemma paired (q : ℂ) (hq : q ≠ 0) (t : List ℂ)
    (h : ∀ a ∈ t, a ≠ 0 ∧ ‖a/q‖ < 1 ∧ ‖a⁻¹‖ < 1) :
    (∀ b ∈ eigen q t, ‖b‖ < 1) ∧ count q t = q^t.length * det (eigen q t) := by
  induction t with
  | nil => simp [eigen,count,det]
  | cons a t ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    obtain ⟨ha,ha₁,ha₂⟩ := h a (List.mem_cons_self)
    constructor
    · simp only [eigen,List.forall_mem_cons]
      exact ⟨ha₁,ha₂,h₁⟩
    · change (1-a)*(1-q/a) * count q t = q^(t.length+1) *
        ((1-a/q)*((1-a⁻¹) * det (eigen q t)))
      rw [h₂,pow_succ]
      field_simp
      ring

end EigenTrace
open EigenTrace

theorem OMA.solution : type_of% @OMA.S_mo_331014_c2.main := by
  intro I _ q g A N aut hq hg hA hN mass
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have s (i : I) : HasSum
      (fun k => symTrace (eigen q (A i)) k * ((q : ℂ)^g * aut i)⁻¹)
      ((N i : ℂ) * aut i)⁻¹ := by
    obtain ⟨hn,hd⟩ := paired q q0 (A i) (hA i)
    rw [hg i] at hd
    rw [hN i,hd,mul_inv,mul_inv]
    have H := (series _ hn).2.mul_right ((q : ℂ)^g * aut i)⁻¹
    simpa only [mul_inv,mul_assoc,mul_left_comm,mul_comm] using H
  have hs : HasSum (weighted q g A aut) mass :=
    hasSum_sum (s := Finset.univ) fun i _ => s i
  refine ⟨hs,?_⟩
  intro trace corr B hc ht
  apply (hc.sub hs).congr_fun
  intro k
  rw [← ht k,sub_sub_cancel]
