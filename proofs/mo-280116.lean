import OMAStatements.S_mo_280116
import Mathlib

namespace OMA_H_O
open OMA.S_mo_280116 Module

section
variable {K A B : Type} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] {d r : ℕ}

lemma layer_le (a : Fin r → A) (k : ℕ) : layer K a k ≤ layer K a (k+1) := by
  rw [layer]; exact le_sup_left

lemma layer_mul (a : Fin r → A) (k : ℕ) (i : Fin r) {x : A} (hx : x ∈ layer K a k) :
    x * a i ∈ layer K a (k+1) := by
  rw [layer]
  apply (le_sup_right : _ ≤ layer K a k ⊔ _)
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨x, hx, by simp⟩)

lemma one_mem_layer (a : Fin r → A) (k : ℕ) : (1 : A) ∈ layer K a k := by
  induction k with
  | zero => rw [layer]; exact Submodule.mem_span_singleton_self _
  | succ k ih => exact layer_le a k ih

lemma stable (a : Fin r → A) (ha : Algebra.adjoin K (Set.range a) = ⊤) (k : ℕ)
    (h : layer K a k = layer K a (k+1)) : layer K a k = ⊤ := by
  rw [eq_top_iff]
  intro x hx0
  clear hx0
  have hx : x ∈ Algebra.adjoin K (Set.range a) := by rw [ha]; trivial
  have key : ∀ y ∈ layer K a k, y * x ∈ layer K a k := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro y hy
      rw [h]; exact layer_mul a k i hy
    | algebraMap c =>
      intro y hy
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
    | add u v _ _ hu hv =>
      intro y hy
      rw [mul_add]; exact Submodule.add_mem _ (hu y hy) (hv y hy)
    | mul u v _ _ hu hv =>
      intro y hy
      rw [← mul_assoc]; exact hv _ (hu y hy)
  simpa using key 1 (one_mem_layer a k)

lemma layer_dim [Nontrivial A] [FiniteDimensional K A] (a : Fin r → A)
    (ha : Algebra.adjoin K (Set.range a) = ⊤) (k : ℕ) :
    layer K a k = ⊤ ∨ k + 1 ≤ finrank K (layer K a k) := by
  induction k with
  | zero =>
    right
    rw [layer, finrank_span_singleton one_ne_zero]
  | succ k ih =>
    by_cases h : layer K a k = layer K a (k+1)
    · left; rw [← h]; exact stable a ha k h
    · rcases ih with ih | ih
      · left; exact top_le_iff.mp (ih ▸ layer_le a k)
      · right
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (layer_le a k) h)
        omega

lemma part1 [Nontrivial A] (e : Basis (Fin d) K A) (a : Fin r → A) (hd : 0 < d)
    (ha : Algebra.adjoin K (Set.range a) = ⊤) : layer K a (d-1) = ⊤ := by
  haveI : FiniteDimensional K A := Module.Finite.of_basis e
  rcases layer_dim a ha (d-1) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le (layer K a (d-1))
    have h2 : finrank K A = d := by simpa using finrank_eq_card_basis e
    omega

lemma part2 (a : Fin r → A) (ha : Algebra.adjoin K (Set.range a) = ⊤) (x : A) :
    ∃ p, FreeAlgebra.lift K a p = x := by
  have hx : x ∈ Algebra.adjoin K (Set.range a) := by rw [ha]; trivial
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift] at hx
  exact hx

lemma lift_surj (e : Basis (Fin d) K A) (a : Fin r → A) (w : Fin d → FreeAlgebra K (Fin r))
    (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j) (x : A) :
    ∃ p, FreeAlgebra.lift K a p = x := by
  refine ⟨∑ j, e.repr x j • w j, ?_⟩
  simp only [map_sum, map_smul, hw]
  exact e.sum_repr x

lemma lift_map (E : A →ₐ[K] B) (a : Fin r → A) (p : FreeAlgebra K (Fin r)) :
    FreeAlgebra.lift K (fun i => E (a i)) p = E (FreeAlgebra.lift K a p) := by
  have : FreeAlgebra.lift K (fun i => E (a i)) = E.comp (FreeAlgebra.lift K a) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp
  rw [this]; rfl

lemma cand_eq (e : Basis (Fin d) K A) (a : Fin r → A) (w : Fin d → FreeAlgebra K (Fin r))
    (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j) (E : A ≃ₐ[K] B) :
    candidate e w (fun i => E (a i)) = E.toLinearEquiv.toLinearMap := by
  apply e.ext
  intro j
  have := lift_map E.toAlgHom a (w j)
  rw [hw] at this
  rw [candidate, Basis.constr_basis]
  exact this

lemma mul_gen (T : A →ₗ[K] B) (e : Basis (Fin d) K A) (a : Fin r → A) (b : Fin r → B)
    (h : ∀ j i, T (e j * a i) = T (e j) * b i) (i : Fin r) (x : A) :
    T (x * a i) = T x * b i := by
  have : T ∘ₗ LinearMap.mulRight K (a i) = LinearMap.mulRight K (b i) ∘ₗ T := by
    apply e.ext
    intro j
    simpa using h j i
  simpa using LinearMap.congr_fun this x

lemma mul_word (T : A →ₗ[K] B) (a : Fin r → A) (b : Fin r → B)
    (h : ∀ i x, T (x * a i) = T x * b i) (p : FreeAlgebra K (Fin r)) :
    ∀ x, T (x * FreeAlgebra.lift K a p) = T x * FreeAlgebra.lift K b p := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    intro x
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.commutes,
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | grade1 i => intro x; simpa using h i x
  | mul u v hu hv => intro x; rw [map_mul (FreeAlgebra.lift K a), map_mul (FreeAlgebra.lift K b), ← mul_assoc, hv, hu, mul_assoc]
  | add u v hu hv => intro x; rw [map_add, map_add, mul_add, map_add, hu, hv, mul_add]

lemma passes_iff (e : Basis (Fin d) K A) (f : Basis (Fin d) K B) (a : Fin r → A)
    (w : Fin d → FreeAlgebra K (Fin r)) (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j)
    (b : Fin r → B) : passes e f a w b ↔
      ∃ E : A ≃ₐ[K] B, (∀ i, E (a i) = b i) ∧ ∀ x, E x = candidate e w b x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hg := mul_gen _ e a b h3
    have hm := mul_word _ a b hg
    have hmul : ∀ x y, candidate e w b (x * y) = candidate e w b x * candidate e w b y := by
      intro x y
      obtain ⟨p, rfl⟩ := lift_surj e a w hw y
      have h := hm p 1
      rw [one_mul, h2, one_mul] at h
      rw [hm, h]
    refine ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.mpr h1))
      h2 hmul, ?_, fun x => rfl⟩
    intro i
    have h := hg i 1
    rw [one_mul, h2, one_mul] at h
    exact h
  · rintro ⟨E, hE, -⟩
    obtain rfl : (fun i => E (a i)) = b := funext hE
    unfold passes
    rw [cand_eq e a w hw E]
    refine ⟨(LinearEquiv.isUnit_det E.toLinearEquiv e f).ne_zero, map_one E, fun j i => ?_⟩
    exact map_mul E _ _

lemma inj (e : Basis (Fin d) K A) (a : Fin r → A)
    (w : Fin d → FreeAlgebra K (Fin r)) (hw : ∀ j, FreeAlgebra.lift K a (w j) = e j) :
    Function.Injective (fun E : A ≃ₐ[K] B => fun i => E (a i)) := by
  intro E F h
  have h' : (fun i => E (a i)) = fun i => F (a i) := h
  have h1 := cand_eq e a w hw E
  rw [h', cand_eq e a w hw F] at h1
  ext x
  exact (LinearMap.congr_fun h1 x).symm
end

lemma aut0 : automorphismAt 0 := ⟨AlgEquiv.refl, fun z => by simp [pencil]⟩

lemma aut1 : automorphismAt 1 :=
  ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.prodComm (ZMod 5) (ZMod 5) (ZMod 5)) rfl
    (fun _ _ => rfl), fun z => by
      have h : pencil 1 z = (z.2, z.1) := by simp [pencil]
      rw [h]; rfl⟩

lemma bij (t s : ZMod 5) (h : ∀ x y : ZMod 5, pencil s (pencil t (x, y)) = (x, y))
    (h' : ∀ x y : ZMod 5, pencil t (pencil s (x, y)) = (x, y)) :
    Function.Bijective (pencil t) :=
  Function.bijective_iff_has_inverse.mpr ⟨pencil s, fun z => h z.1 z.2, fun z => h' z.1 z.2⟩

lemma bij0 : Function.Bijective (pencil 0) :=
  bij 0 0 (by unfold pencil; decide) (by unfold pencil; decide)
lemma bij1 : Function.Bijective (pencil 1) :=
  bij 1 1 (by unfold pencil; decide) (by unfold pencil; decide)
lemma bij4 : Function.Bijective (pencil 4) :=
  bij 4 2 (by unfold pencil; decide) (by unfold pencil; decide)

lemma naut4 : ¬ automorphismAt 4 := by
  rintro ⟨E, hE⟩
  have h := map_mul E (1, 0) (1, 0)
  rw [hE, hE] at h
  revert h
  unfold pencil
  decide

end OMA_H_O

open OMA_H_O OMA.S_mo_280116 Module in
theorem OMA.solution : type_of% @OMA.S_mo_280116.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨aut0, aut1, bij4, by unfold pencil; decide, naut4⟩, ?_⟩
  · intro K A _ _ _ _ d r e a hd ha
    exact part1 e a hd ha
  · intro K A _ _ _ d r e a ha
    choose w hw using fun j => part2 a ha (e j)
    exact ⟨w, hw⟩
  · intro K A B _ _ _ _ _ d r e f a w hw
    refine ⟨passes_iff e f a w hw, inj e a w hw, ?_, ?_⟩
    · rintro ⟨E⟩
      exact ⟨fun i => E (a i), (passes_iff e f a w hw _).mpr
        ⟨E, fun _ => rfl, fun x => (LinearMap.congr_fun (cand_eq e a w hw E) x).symm⟩⟩
    · rintro ⟨b, hb⟩
      obtain ⟨E, -⟩ := (passes_iff e f a w hw b).mp hb
      exact ⟨E⟩
  · intro K B _ _ _ _ _ d r f
    rw [Fintype.card_fun, Module.card_fintype f, Fintype.card_fin, Fintype.card_fin, pow_mul]
  · rintro k ⟨c, rhs, h⟩
    have h0 := (h 0 bij0).mp aut0
    have h1 := (h 1 bij1).mp aut1
    apply naut4
    rw [h 4 bij4]
    intro i
    have e0 := h0 i
    have e1 := h1 i
    rw [mul_zero] at e0
    rw [mul_one, ← e0] at e1
    rw [e1, zero_mul, e0]
