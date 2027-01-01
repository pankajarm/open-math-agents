import OMAStatements.S_mo_437201_c2
import Mathlib

namespace W4a437201

open MvPolynomial

variable {K : Type} [Field K]

/-- The linear form `∑ t^i z_i`. -/
def ell {m : ℕ} (t : K) (z : Fin m → K) : K := ∑ i : Fin m, t ^ (i : ℕ) * z i

/-- Some `t` makes the linear form injective on a finite set. -/
theorem exists_sep [Infinite K] {m : ℕ} (S : Finset (Fin m → K)) :
    ∃ t : K, Set.InjOn (ell t) (S : Set (Fin m → K)) := by
  classical
  let P : (Fin m → K) → Polynomial K := fun z => ∑ i : Fin m, Polynomial.C (z i) * Polynomial.X ^ (i : ℕ)
  have hP : ∀ z t, (P z).eval t = ell t z := by
    intro z t
    simp only [P, ell, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hP0 : ∀ z, P z = 0 → z = 0 := by
    intro z hz
    funext i
    have := congrArg (fun q => Polynomial.coeff q (i : ℕ)) hz
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using this
  let R : Polynomial K := ∏ p ∈ S ×ˢ S, if p.1 = p.2 then 1 else P (p.1 - p.2)
  have hR : R ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
    split_ifs with h
    · exact one_ne_zero
    · exact fun h0 => h (sub_eq_zero.mp (hP0 _ h0))
  obtain ⟨t, ht⟩ : ∃ t, R.eval t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hR (Polynomial.funext fun r => by simpa using hcon r)
  refine ⟨t, fun a ha b hb hab => ?_⟩
  by_contra hne
  apply ht
  simp only [R, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mk_mem_product ha hb) ?_
  simp only [hne, if_false, hP]
  have : ell t (a - b) = ell t a - ell t b := by
    simp [ell, mul_sub, Finset.sum_sub_distrib]
  rw [this, hab, sub_self]

end W4a437201

open W4a437201 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_437201_c2.main := by
  classical
  intro K _ _ d m hm g S
  obtain ⟨t, ht⟩ := exists_sep S
  let i0 : Fin m := ⟨0, hm⟩
  let z : Fin m → MvPolynomial (Fin d ⊕ Fin m) K := fun i => X (Sum.inr i) - rename Sum.inl (g i)
  let l : MvPolynomial (Fin d ⊕ Fin m) K := ∑ i : Fin m, C (t ^ (i : ℕ)) * z i
  let L : Fin m → Polynomial K := fun i => Lagrange.interpolate S (ell t) fun s => s i
  refine ⟨fun i => if i = i0 then ∏ s ∈ S, (l - C (ell t s)) else z i - Polynomial.aeval l (L i), ?_⟩
  intro x y
  set w : Fin m → K := fun i => y i - eval x (g i) with hw
  have ez : ∀ i, eval (Sum.elim x y) (z i) = w i := by
    intro i
    simp [z, hw, eval_rename]
  have el : eval (Sum.elim x y) l = ell t w := by
    simp [l, ell, ez]
  have eL : ∀ i, eval (Sum.elim x y) (Polynomial.aeval l (L i)) = (L i).eval (ell t w) := by
    intro i
    rw [← el, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext r
    simp
  have hL : ∀ s ∈ S, ∀ i, (L i).eval (ell t s) = s i := fun s hs i =>
    Lagrange.eval_interpolate_at_node _ ht hs
  constructor
  · intro h
    have h0 := h i0
    simp only [if_true, map_prod, map_sub, eval_C, el] at h0
    obtain ⟨s, hs, hs0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hls : ell t w = ell t s := sub_eq_zero.mp hs0
    have hi : ∀ i, i ≠ i0 → w i = s i := by
      intro i hi
      have := h i
      simp only [hi, if_false, map_sub, ez, eL] at this
      rw [sub_eq_zero.mp this, hls, hL s hs]
    have h00 : w i0 = s i0 := by
      unfold ell at hls
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        Finset.sum_congr rfl fun i hi' => by rw [hi i (Finset.ne_of_mem_erase hi')]] at hls
      simpa [i0] using add_right_cancel hls
    have : w = s := by
      funext i
      by_cases hc : i = i0
      · rw [hc, h00]
      · exact hi i hc
    rw [this]
    exact hs
  · intro hs i
    by_cases hc : i = i0
    · simp only [hc, if_true, map_prod, map_sub, eval_C, el]
      exact Finset.prod_eq_zero hs (sub_self _)
    · simp only [hc, if_false, map_sub, ez, eL]
      rw [hL w hs, sub_self]
