import OMAStatements.S_mo_423396
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

namespace OMAW4E423396

open Matrix Finset

lemma expand {ℓ n : ℕ} (A : Matrix (Fin ℓ) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ) :
    (A * B).det = ∑ p : Fin ℓ → Fin n, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.prod_mul_distrib, mul_assoc]
  rfl

lemma det_noninj {ℓ n : ℕ} (A : Matrix (Fin ℓ) (Fin n) ℝ) (p : Fin ℓ → Fin n)
    (hp : ¬ Function.Injective p) : (A.submatrix id p).det = 0 := by
  simp only [Function.Injective, not_forall] at hp
  obtain ⟨i, j, h, hne⟩ := hp
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [h])

lemma cb {ℓ n : ℕ} (A : Matrix (Fin ℓ) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ) :
    (A * B).det = ∑ K : Fin ℓ ↪o Fin n, (A.submatrix id K).det * (B.submatrix K id).det := by
  classical
  rw [expand]
  have h1 : ∑ p : Fin ℓ → Fin n, (A.submatrix id p).det * ∏ i, B (p i) i =
      ∑ p ∈ Finset.univ.filter (fun p : Fin ℓ → Fin n => Function.Injective p),
        (A.submatrix id p).det * ∏ i, B (p i) i := by
    rw [Finset.sum_filter_of_ne]
    intro p _ hp
    by_contra hinj
    exact hp (by rw [det_noninj A p hinj, zero_mul])
  rw [h1, Finset.sum_subtype (p := fun p : Fin ℓ → Fin n => Function.Injective p) _
    (fun p => by simp)]
  let Φ : (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ) → {p : Fin ℓ → Fin n // Function.Injective p} :=
    fun x => ⟨x.1 ∘ x.2, x.1.injective.comp x.2.injective⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨K, σ⟩ ⟨K', σ'⟩ h
      have h' : (K : Fin ℓ → Fin n) ∘ σ = K' ∘ σ' := congrArg Subtype.val h
      have hr : Set.range K = Set.range K' := by
        have a1 : Set.range ((K : Fin ℓ → Fin n) ∘ σ) = Set.range K := σ.surjective.range_comp _
        have a2 : Set.range ((K' : Fin ℓ → Fin n) ∘ σ') = Set.range K' :=
          σ'.surjective.range_comp _
        rw [← a1, ← a2, h']
      have hK : K = K' := OrderEmbedding.range_inj.1 hr
      subst hK
      have : σ = σ' := by
        ext i
        exact congrArg Fin.val (K.injective (congrFun h' i))
      rw [this]
    · rintro ⟨f, hf⟩
      have hcard : (Finset.univ.image f).card = ℓ := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      let K := (Finset.univ.image f).orderEmbOfFin hcard
      have hmem : ∀ i, ∃ j, K j = f i := by
        intro i
        have : f i ∈ Set.range K := by
          rw [Finset.range_orderEmbOfFin]
          simp
        exact this
      let g : Fin ℓ → Fin ℓ := fun i => Classical.choose (hmem i)
      have hg : ∀ i, K (g i) = f i := fun i => Classical.choose_spec (hmem i)
      have hginj : Function.Injective g := by
        intro a b hab
        apply hf
        rw [← hg a, ← hg b, hab]
      let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
      refine ⟨(K, σ), ?_⟩
      apply Subtype.ext
      funext i
      exact hg i
  rw [← Fintype.sum_bijective Φ hΦ
    (fun x => (A.submatrix id (x.1 ∘ x.2)).det * ∏ i, B (x.1 (x.2 i)) i)
    (fun x => (A.submatrix id x.val).det * ∏ i, B (x.val i) i) (fun x => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  have e1 : ∀ σ : Equiv.Perm (Fin ℓ), (A.submatrix id (K ∘ σ)).det =
      Equiv.Perm.sign σ * (A.submatrix id K).det := by
    intro σ
    rw [← det_permute' σ (A.submatrix id K), submatrix_submatrix]
    rfl
  simp only [e1]
  rw [det_apply' (B.submatrix K id), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [submatrix_apply, id]
  ring

end OMAW4E423396

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  have hcb : ∀ {k n m ℓ : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (I : Fin ℓ ↪o Fin k) (J : Fin ℓ ↪o Fin m),
      ((A * B).submatrix I J).det =
        ∑ K : Fin ℓ ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det := by
    intro k n m ℓ A B I J
    rw [Matrix.submatrix_mul A B I id J Function.bijective_id, OMAW4E423396.cb]
    rfl
  refine ⟨hcb, ?_⟩
  intro k n m A B hA hB ℓ I J
  rw [hcb]
  exact Finset.sum_nonneg (fun K _ => mul_nonneg (hA ℓ I K) (hB ℓ K J))
