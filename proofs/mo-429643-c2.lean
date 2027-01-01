import OMAStatements.S_mo_429643_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_429643_c2 Finset

namespace WhittakerSum

private lemma orthog {K R : Type} [Field K] [AddCommGroup R] (s : Finset R)
    (φ : R → K) (hadd : ∀ i j, φ (i+j) = φ i * φ j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i+j ∈ s ∧ i-j ∈ s) :
    (∑ i ∈ s, φ i) = mass φ s := by
  classical
  unfold mass
  split
  · next h =>
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
  · next h =>
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have eq : (∑ i ∈ s, φ i) * φ a = ∑ i ∈ s, φ i := by
      rw [sum_mul]
      refine sum_nbij' (fun i => i+a) (fun i => i-a)
        (fun i hi => (hs i hi a ha).1) (fun i hi => (hs i hi a ha).2)
        (fun i _ => add_sub_cancel_right i a) (fun i _ => sub_add_cancel i a) ?_
      exact fun i _ => (hadd i a).symm
    by_contra hc
    exact hne (mul_left_cancel₀ hc (eq.trans (mul_one _).symm))

end WhittakerSum

open WhittakerSum

theorem OMA.solution : type_of% @OMA.S_mo_429643_c2.main := by
  intro F K R _ _ _ _ _ m rep W V B ψ r t hr ht hm hn hw hu φ c hφ
  have pt : ∀ i ∉ m, term W V B t (r * rep i) = φ i * c := by
    intro i hi
    have hprod : prod2 (prod2 (r*rep i,0) (1,1)) (t,0) =
        prod2 (1,r*rep i) (r*t*rep i,0) := by
      simp [prod2, mul_right_comm]
    obtain ⟨hW,hV,_⟩ := hu i hi (r*t) (mul_ne_zero hr ht)
    simp only [prod2, mul_zero, add_zero] at hW
    have hB := (hu i hi r hr).2.2
    unfold term
    rw [hprod, hw _ (mul_ne_zero (mul_ne_zero hr ht) (hn _ hi)), hW,
      mul_right_comm r (rep i) t, hV, hB]
    dsimp [φ, c]
    ring
  refine ⟨pt, ?_⟩
  have hu' := orthog (univ : Finset R) φ hφ (by simp)
  calc
    _ = ∑ i ∈ univ \ m, φ i * c := sum_congr rfl fun i hi => pt i (mem_sdiff.mp hi).2
    _ = _ := by rw [← sum_mul, sum_sdiff_eq_sub (subset_univ m), hu', orthog m φ hφ hm]
