import OMAStatements.S_mo_371249
import Mathlib

open Polynomial Matrix

namespace OMA_H_S
open OMA.S_mo_371249

lemma eig {K G : Type} [Field K] [Fintype G] [DecidableEq G] (A : Matrix G G K) (μ : K) :
    μ ∈ spectrum K A ↔ ∃ v : G → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact eq_comm

lemma trans {K G : Type} [CommRing K] [Group G] [Fintype G] (a v : G → K) (n x : G) :
    (regular a *ᵥ (fun y => v (y * n))) x = (regular a *ᵥ v) (x * n) := by
  simp only [mulVec, dotProduct, regular, of_apply]
  exact Fintype.sum_equiv (Equiv.mulRight n) _ _ (fun y => by simp [mul_assoc])

lemma pull {K G H : Type} [Field K] [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (a : G → K) (w : H → K) (x : G) :
    (regular a *ᵥ (w ∘ f)) x = (regular (push f a) *ᵥ w) (f x) := by
  have h1 : (regular a *ᵥ (w ∘ f)) x = ∑ z : G, a z * w ((f z)⁻¹ * f x) := by
    simp only [mulVec, dotProduct, regular, of_apply, Function.comp_apply]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _
      (fun y => by simp [mul_assoc])
  have h2 : (regular (push f a) *ᵥ w) (f x) = ∑ h : H, push f a h * w (h⁻¹ * f x) := by
    simp only [mulVec, dotProduct, regular, of_apply]
    refine (Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight (f x))) _ _
      (fun y => ?_)).symm
    simp [mul_assoc]
  rw [h1, h2, ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold push
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(Finset.mem_filter.1 hz).2]

lemma spec_push {K G H : Type} [Field K] [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f : G →* H) (hf : Function.Surjective f) (hp : IsPGroup p f.ker) (a : G → K) :
    spectrum K (regular a) = spectrum K (regular (push f a)) := by
  ext μ
  rw [eig, eig]
  constructor
  · rintro ⟨v, hv0, hv⟩
    let t : f.ker → (G → K) → (G → K) := fun n w y => w (y * (n : G))
    let W : Submodule (ZMod p) (G → K) := Submodule.span (ZMod p) (Set.range fun n => t n v)
    have hW : ∀ n : f.ker, ∀ w ∈ W, t n w ∈ W := by
      intro n w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, rfl⟩ := hz
        refine Submodule.subset_span ⟨n * m, ?_⟩
        funext y
        simp [t, mul_assoc]
      | zero => exact W.zero_mem
      | add z z' _ _ h h' => exact W.add_mem h h'
      | smul c z _ h => exact W.smul_mem c h
    have hE : ∀ w ∈ W, regular a *ᵥ w = μ • w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, rfl⟩ := hz
        funext x
        change (regular a *ᵥ (fun y => v (y * (m : G)))) x = μ * v (x * (m : G))
        rw [trans, hv]
        rfl
      | zero => simp
      | add z z' _ _ h h' => rw [mulVec_add, h, h', smul_add]
      | smul c z _ h =>
        rw [← algebraMap_smul K c z, mulVec_smul, h, smul_comm]
    letI : MulAction f.ker W :=
      { smul := fun n w => ⟨t n w.1, hW n w.1 w.2⟩
        one_smul := fun w => by
          apply Subtype.ext
          funext y
          change w.1 (y * ((1 : f.ker) : G)) = w.1 y
          simp
        mul_smul := fun m n w => by
          apply Subtype.ext
          funext y
          change w.1 (y * ((m * n : f.ker) : G)) = w.1 (y * (m:G) * (n:G))
          simp [mul_assoc] }
    haveI : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (Set.finite_range _)
    haveI : Finite W := Module.finite_of_finite (ZMod p)
    have hvW : v ∈ W := Submodule.subset_span ⟨1, by funext y; simp [t]⟩
    haveI : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hdvd : p ∣ Nat.card W := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := W)).ne'
    have h0 : (0 : W) ∈ MulAction.fixedPoints f.ker W := fun n => by
      apply Subtype.ext
      rfl
    obtain ⟨w, hw, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hdvd h0
    have hfix : ∀ n : f.ker, ∀ y, w.1 (y * (n:G)) = w.1 y := fun n y =>
      congrFun (congrArg Subtype.val (hw n)) y
    let s := Function.surjInv hf
    have hs : (w.1 ∘ s) ∘ f = w.1 := by
      funext y
      have hk : y⁻¹ * s (f y) ∈ f.ker := by
        simp [MonoidHom.mem_ker, s, Function.surjInv_eq hf]
      have := hfix ⟨_, hk⟩ y
      simpa using this
    refine ⟨w.1 ∘ s, ?_, ?_⟩
    · intro h
      apply hne
      apply Subtype.ext
      change 0 = w.1
      rw [← hs, h]
      rfl
    · funext h
      obtain ⟨x, rfl⟩ := hf h
      rw [← pull, hs, hE w.1 w.2]
      change μ * w.1 x = μ * ((w.1 ∘ s) ∘ f) x
      rw [hs]
  · rintro ⟨w, hw0, hw⟩
    refine ⟨w ∘ f, ?_, ?_⟩
    · intro h
      apply hw0
      funext y
      obtain ⟨x, rfl⟩ := hf y
      exact congrFun h x
    · funext x
      rw [pull, hw]
      rfl

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_371249.main := by
  intro p _ R K _ _ _ ρ H _ _ _ I G _ _ _ f hf hp Ω P b hP a vals hpush hchar T B
  have key : ∀ ω i, T ω i = B (b ω) := by
    intro ω i
    have h1 : T ω i = spectrum K (OMA.S_mo_371249.regular (ρ ∘ a ω i)) := by
      ext μ
      have e : OMA.S_mo_371249.regular (ρ ∘ a ω i)
          = (OMA.S_mo_371249.regular (a ω i)).map ρ := rfl
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, e, Matrix.charpoly_map, hchar,
        Polynomial.map_prod, Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff]
      simp only [T, Set.mem_range, Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, Finset.mem_univ, true_and, sub_eq_zero]
      exact exists_congr fun g => eq_comm
    rw [h1, OMA_H_S.spec_push p (f i) (hf i) (hp i), hpush]
  refine ⟨key, fun U => ?_⟩
  have : T ⁻¹' U = b ⁻¹' {c | (fun _ : I => B c) ∈ U} := by
    ext ω
    have : T ω = fun _ => B (b ω) := funext (key ω)
    simp [this]
  rw [this, hP]
  rfl
