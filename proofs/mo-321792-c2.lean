import OMAStatements.S_mo_321792_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_321792_c2

namespace DescentExtension

variable {G K : Type} [Field K] (σ : G → K ≃+* K) (c : G → K)

private lemma sectionCriterion : splitProj σ c ↔ coboundary σ c := by
  constructor
  · rintro ⟨s,hs,ht⟩
    refine ⟨(s 1).1, fun g => ?_⟩
    simpa [act,hs] using congrArg Prod.fst (ht g 1)
  · rintro ⟨a,ha⟩
    let s : K →ₗ[K] K × K := {
      toFun := fun x => (a*x,x)
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by intro r x; simp [mul_left_comm] }
    refine ⟨s,fun _ => rfl, fun g x => ?_⟩
    change (σ g (a*x) + c g * σ g x, σ g x) = (a * σ g x, σ g x)
    rw [map_mul, ← add_mul, ha]

private lemma fixedCriterion :
    coboundary σ c ↔ ∃ v : K × K, v.2 ≠ 0 ∧ ∀ g, act σ c g v = v := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(a,1),one_ne_zero,fun g => by simp [act,ha]⟩
  · rintro ⟨v,hv,fix⟩
    refine ⟨v.1 / v.2,fun g => ?_⟩
    have h₂ : σ g v.2 = v.2 := congrArg Prod.snd (fix g)
    have h₁ : σ g v.1 + c g * σ g v.2 = v.1 := congrArg Prod.fst (fix g)
    rw [map_div₀,h₂]
    apply (mul_right_cancel₀ hv)
    rw [add_mul, div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv, ← h₂]
    exact h₁

end DescentExtension

open DescentExtension

theorem OMA.solution : type_of% @OMA.S_mo_321792_c2.main := by
  intro G K _ _ _ _ _ σ c idσ mulσ contσ contc coc
  have e : c 1 = 0 := by
    have h := coc 1 1
    simpa [idσ] using h.symm
  refine ⟨?_,?_,?_,?_,?_,sectionCriterion σ c, fixedCriterion σ c,?_⟩
  · have h₁ : Continuous (fun z : G × (K × K) => σ z.1 z.2.1) :=
      contσ.comp (continuous_fst.prodMk continuous_snd.fst)
    have h₂ : Continuous (fun z : G × (K × K) => σ z.1 z.2.2) :=
      contσ.comp (continuous_fst.prodMk continuous_snd.snd)
    exact (h₁.add ((contc.comp continuous_fst).mul h₂)).prodMk h₂
  · intro v
    simp [act,e,idσ]
  · intro g h v
    simp [act,coc,mulσ]
    ring
  · intro g v w
    simp [act]
    ring
  · intro g r v
    simp [act]
    ring
  · intro p g _ hp hg hs h
    obtain ⟨a,ha⟩ := (sectionCriterion σ c).mp h
    have add : σ g a + 1 = a := by simpa [hg] using ha g
    have iter (n : ℕ) : σ (g^n) a + n = a := by
      induction n with
      | zero => simp [idσ]
      | succ n ih =>
        rw [pow_succ,mulσ,Nat.cast_succ,add_comm (n:K),← add_assoc,
          ← map_one (σ (g^n)), ← map_add, add]
        exact ih
    have fixed := hs a (by simpa [hp] using iter p)
    rw [fixed] at add
    exact one_ne_zero (add_left_cancel (add.trans (add_zero a).symm))
