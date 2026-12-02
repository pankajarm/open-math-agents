import OMAStatements.S_mo_127106
import Mathlib

namespace OMA.W127106
open OMA.S_mo_127106

noncomputable def ab : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)

lemma ab_c : ab c = 1 := by
  simp [ab, c, x, y]

lemma ab_w : ab w = Multiplicative.ofAdd 1 := by
  simp [ab, w, x, y]

lemma not_conj (g : FreeGroup (Fin 2)) (hg : ab g ≠ 1) : ¬ IsConj c g := by
  intro h
  have := ab.map_isConj h
  rw [isConj_iff_eq] at this
  rw [ab_c] at this
  exact hg this.symm

lemma mem : c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) := by
  set N := Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2)))
  have hw : w ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton w)
  rw [← QuotientGroup.eq_one_iff (N := N)]
  have h1 : (QuotientGroup.mk w : FreeGroup (Fin 2) ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 hw
  simp only [w, QuotientGroup.mk_mul, QuotientGroup.mk_pow] at h1
  have hx : (QuotientGroup.mk x : FreeGroup (Fin 2) ⧸ N) = ((QuotientGroup.mk y : FreeGroup (Fin 2) ⧸ N) ^ 2013)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  have hcomm : Commute (QuotientGroup.mk x : FreeGroup (Fin 2) ⧸ N) (QuotientGroup.mk y) := by
    rw [hx]; exact ((Commute.refl _).pow_left 2013).inv_left
  simp only [c, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hcomm.eq]; group

lemma ne1 : c ≠ 1 := by decide

end OMA.W127106

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  refine ⟨OMA.W127106.mem, OMA.W127106.ne1, OMA.W127106.not_conj _ ?_, OMA.W127106.not_conj _ ?_⟩
  · rw [OMA.W127106.ab_w]; decide
  · rw [map_inv, OMA.W127106.ab_w]; decide
