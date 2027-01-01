import OMAStatements.S_mse_3676029_c2
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Find

open OMA.S_mse_3676029_c2

theorem OMA.solution : type_of% @OMA.S_mse_3676029_c2.main := by
  classical
  intro Y F ne _ w P D pos formula zero
  have test : ∀ m f, sectionAt P D m f ↔ m • D = P f := by
    intro m f
    constructor
    · intro h
      let E := m • D - P f
      have hz : degree w E = 0 := by
        unfold E
        rw [map_sub,map_nsmul,formula,zero,smul_zero,sub_zero]
      apply sub_eq_zero.mp
      apply Finsupp.ext
      intro y
      change E y = 0
      by_contra hn
      have hp : 0 < E y := lt_of_le_of_ne (h y) (Ne.symm hn)
      have mem := Finsupp.mem_support_iff.mpr hn
      have he : w y * E y ≤ ∑ z ∈ E.support, w z * E z :=
        Finset.single_le_sum (f := fun z => w z * E z)
          (fun z _ => Int.mul_nonneg (pos z).le (h z)) mem
      have hpos : 0 < degree w E := lt_of_lt_of_le (Int.mul_pos (pos y) hp) he
      exact (ne_of_gt hpos) hz
    · intro h y
      simp [h]
  have free : ∀ m, freeAt P D m ↔ ∃ f, sectionAt P D m f := by
    intro m
    constructor
    · intro h
      obtain ⟨f,hf,_⟩ := h (Classical.choice ne)
      exact ⟨f,hf⟩
    · rintro ⟨f,hf⟩ x
      exact ⟨f,hf,by simp [(test m f).1 hf]⟩
  have tors : (∃ m : ℕ, 0 < m ∧ freeAt P D m) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ f, m • D = P f := by simp only [free,test]
  refine ⟨test,free,tors,?_⟩
  intro ha
  have existsD := tors.mp ha
  let d := Nat.find existsD
  obtain ⟨hd,f,hf⟩ : 0 < d ∧ ∃ f, d • D = P f := Nat.find_spec existsD
  refine ⟨d,hd,fun n => ?_⟩
  constructor
  · rintro ⟨g,hg⟩
    have eg := (test _ _).mp hg
    have rem : (n%d) • D = P (g - (n/d) • f) := by
      rw [map_sub,map_nsmul,← hf,← eg,← mul_smul,mul_comm (n/d) d]
      apply eq_sub_iff_add_eq.mpr
      rw [← add_smul,Nat.mod_add_div]
    apply Nat.dvd_of_mod_eq_zero
    by_contra hr
    have hmin : d ≤ n%d := Nat.find_min' existsD ⟨Nat.pos_of_ne_zero hr,_,rem⟩
    exact Nat.not_le_of_gt (Nat.mod_lt n hd) hmin
  · rintro ⟨k,rfl⟩
    refine ⟨k • f,(test _ _).2 ?_⟩
    rw [map_nsmul,← hf,← mul_smul,mul_comm k d]
