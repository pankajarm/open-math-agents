import OMAStatements.S_mo_354568_c2
import Mathlib

namespace ChowFinite
open Polynomial OMA.S_mo_354568_c2

lemma inZ_eq {k ι κ : Type} [Field k] [Fintype ι] (S : Finset (ι → k)) :
    (inZ S : (MvPolynomial (ι ⊕ κ) k)[X][X]) =
      ∏ x ∈ S, (X + C (C (MvPolynomial.rename Sum.inl (linForm x)))) := by
  simp [inZ, chow, Polynomial.map_prod]

lemma inShift_eval {k ι κ : Type} [Field k] [Fintype κ] (T : Finset (κ → k))
    (r : (MvPolynomial (ι ⊕ κ) k)[X]) :
    (inShift T : (MvPolynomial (ι ⊕ κ) k)[X][X]).eval r =
      ∏ y ∈ T, (X - r + C (MvPolynomial.rename Sum.inr (linForm y))) := by
  simp [inShift, chow, Polynomial.map_prod, Polynomial.eval_comp, Polynomial.eval_prod]

lemma linForm_elim {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (x : ι → k) (y : κ → k) :
    linForm (Sum.elim x y) =
      MvPolynomial.rename Sum.inl (linForm x) + MvPolynomial.rename Sum.inr (linForm y) := by
  simp [linForm, Fintype.sum_sum_type]

lemma res_formula {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] [DecidableEq (ι ⊕ κ → k)]
    (S : Finset (ι → k)) (T : Finset (κ → k)) :
    chow (prodSet S T) = resultant (inZ (κ := κ) S) (inShift (ι := ι) T) := by
  have hinj : Function.Injective (fun p : (ι → k) × (κ → k) => Sum.elim p.1 p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : a = c := funext fun i => congrFun h (Sum.inl i)
    have h2 : b = d := funext fun i => congrFun h (Sum.inr i)
    rw [h1, h2]
  have hr : resultant (inZ (κ := κ) S) (inShift (ι := ι) T) =
      ∏ x ∈ S, (inShift (ι := ι) T).eval (-C (MvPolynomial.rename Sum.inl (linForm x))) := by
    rw [inZ_eq, resultant_prod_left]
    · refine Finset.prod_congr rfl fun x _ => ?_
      rw [natDegree_X_add_C, resultant_X_add_C_left _ _ _ le_rfl]
    all_goals first
      | exact le_rfl
      | simp [(monic_X_add_C _).leadingCoeff]
  rw [hr]
  unfold chow prodSet
  rw [Finset.prod_image hinj.injOn, Finset.prod_product]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [inShift_eval]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [linForm_elim, C_add]; ring

lemma vanish {k ι : Type} [Field k] [Fintype ι] (S : Finset (ι → k)) (a₀ : k) (a : ι → k) :
    MvPolynomial.eval a ((chow S).eval (MvPolynomial.C a₀)) = 0 ↔
        ∃ x ∈ S, a₀ + ∑ i, a i * x i = 0 := by
  have : MvPolynomial.eval a ((chow S).eval (MvPolynomial.C a₀)) =
      ∏ x ∈ S, (a₀ + ∑ i, a i * x i) := by
    simp [chow, linForm, Polynomial.eval_prod, Polynomial.eval_finset_sum, mul_comm]
  rw [this, Finset.prod_eq_zero_iff]

lemma linForm_inj {k ι : Type} [Field k] [Fintype ι] :
    Function.Injective (linForm : (ι → k) → MvPolynomial ι k) := by
  classical
  intro x y h
  funext i
  have := congrArg (MvPolynomial.eval (Pi.single i 1)) h
  simpa [linForm, Pi.single_apply] using this

lemma roots_chow {k ι : Type} [Field k] [Fintype ι] (S : Finset (ι → k)) :
    (chow S).roots = S.val.map (fun x => -linForm x) := by
  have : chow S = (S.val.map (fun x => X - C (-linForm x))).prod := by
    unfold chow Finset.prod
    simp only [C_neg, sub_neg_eq_add]
  rw [this, show (S.val.map (fun x => X - C (-linForm x))) =
    (S.val.map (fun x => -linForm x)).map (fun a => X - C a) by rw [Multiset.map_map]; rfl,
    roots_multiset_prod_X_sub_C]

lemma determined {k ι : Type} [Field k] [Fintype ι] (S S' : Finset (ι → k))
    (h : chow S = chow S') : S = S' := by
  have h1 := congrArg roots h
  rw [roots_chow, roots_chow] at h1
  exact Finset.val_injective
    (Multiset.map_injective (fun _ _ e => linForm_inj (neg_injective e)) h1)

end ChowFinite

theorem OMA.solution : type_of% @OMA.S_mo_354568_c2.main :=
  ⟨fun _ _ _ _ _ _ _ S T => ChowFinite.res_formula S T,
    fun _ _ _ _ S => ⟨ChowFinite.vanish S, ChowFinite.determined S⟩⟩
