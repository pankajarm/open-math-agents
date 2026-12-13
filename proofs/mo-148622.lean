import OMAStatements.S_mo_148622
import Mathlib

open OMA.S_mo_148622
open scoped TensorProduct

universe u

theorem W19_tc_zero {R : Type u} [CommRing R] {I : ℤ → ModuleCat.{u} R} :
    ∀ (l : List ℤ), l.length ≠ 1 → twistingCochain (R := R) (I := I) l = 0
  | [], _ => rfl
  | [_], h => absurd rfl h
  | _ :: _ :: _, _ => rfl

theorem W19_tt_zero {R : Type u} [CommRing R] {I M N : ℤ → ModuleCat.{u} R}
    (D : Operations I M N) (w : WordIndex) {n : ℤ} (hw : w.degree = n) (k : ℕ)
    (hk : (w.middle.take k).length ≠ 1) : twistTerm D w hw k = 0 := by
  unfold twistTerm
  simp only []
  rw [W19_tc_zero _ hk]
  simp [TensorProduct.map_zero_left]

theorem W19_gen {R : Type u} [CommRing R] (A B : Type u) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] :
    TensorProduct.map (TensorProduct.rid R A).toLinearMap LinearMap.id ∘ₗ
      (TensorProduct.assoc R A R B).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.lid R B).symm.toLinearMap =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp

theorem W19_key {R : Type u} [CommRing R] {I N : ℤ → ModuleCat.{u} R} (q i : ℤ) (is : List ℤ) :
    (TensorProduct.map (twistingCochain (I := I) [i]) LinearMap.id ∘ₗ
        deconcat (N := N) q (i :: is) (0 + 1) :
          ↑(I i) ⊗[R] ↑(Tail I N q is) →ₗ[R] ↑(I i) ⊗[R] ↑(Tail I N q is)) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp only [deconcat, twistingCochain]
  exact LinearMap.congr_fun (W19_gen (R := R) (I i) (Tail I N q is)) (x ⊗ₜ y)

theorem OMA.solution : type_of% @OMA.S_mo_148622.main := by
  intro R _ I M N D n
  unfold barDifferential twistedDifferential
  congr 1
  funext w
  congr 1
  obtain ⟨⟨p, middle, q⟩, hw⟩ := w
  cases middle with
  | nil =>
    simp only [firstFace, List.length_nil, zero_add, Finset.sum_range_one]
    rw [W19_tt_zero]
    simp
  | cons i is =>
    simp only [List.length_cons]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [W19_tt_zero D _ _ 0 (by simp), add_zero]
    rw [Finset.sum_eq_zero (fun k hk => W19_tt_zero D _ _ (k + 1 + 1)
      (by simp at hk ⊢; rintro rfl; simp at hk)), zero_add]
    have hd : ({ p := p + i, middle := is, q := q } : WordIndex).degree = n - 1 := by
      simp only [WordIndex.degree, tailDegree] at hw ⊢; omega
    show _ = p.negOnePow • (includeWord I M N ⟨p + i, is, q⟩ hd).comp
      ((TensorProduct.map (D.right p i) LinearMap.id).comp
        ((TensorProduct.assoc R (M p) (I i) (Tail I N q is)).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id (TensorProduct.map (twistingCochain (I := I) [i])
            LinearMap.id ∘ₗ deconcat (N := N) q (i :: is) (0 + 1) :
              ↑(I i) ⊗[R] ↑(Tail I N q is) →ₗ[R] ↑(I i) ⊗[R] ↑(Tail I N q is)))))
    rw [W19_key, TensorProduct.map_id, LinearMap.comp_id]
    rfl
