import OMAStatements.S_arxiv_2002_08737_c2
import Mathlib

open OMA.S_arxiv_2002_08737_c2

namespace CommMat

variable {K : Type} [Field K]

lemma comm_adjoin {ι : Type} {n : ℕ} (A : ι → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i * A j = A j * A i) {X Y : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ genAlg K A) (hY : Y ∈ genAlg K A) : X * Y = Y * X := by
  have h1 : ∀ i, ∀ Z ∈ genAlg K A, Commute (A i) Z := by
    intro i Z hZ
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hZ ?_
    rintro _ ⟨j, rfl⟩
    exact hA i j
  have h2 : Commute Y X := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hX ?_
    rintro _ ⟨j, rfl⟩
    exact (h1 j Y hY).symm
  exact h2.symm.eq

lemma dim_col {ι : Type} {n : ℕ} (A : ι → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i * A j = A j * A i) (v : Fin n → K) (hv : IsCyclicCol K A v) :
    Module.finrank K (genAlg K A) = n := by
  let ev : genAlg K A →ₗ[K] (Fin n → K) :=
    { toFun := fun X => X.1.mulVec v
      map_add' := fun X Y => by simp [Matrix.add_mulVec]
      map_smul' := fun c X => by simp [Matrix.smul_mulVec] }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hX' : X.1.mulVec v = 0 := hX
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨Y, hY, hYv⟩ := hv (Pi.single i 1)
    rw [← hYv, Matrix.mulVec_mulVec, comm_adjoin A hA X.2 hY, ← Matrix.mulVec_mulVec, hX']
    simp
  have hsurj : Function.Surjective ev := by
    intro w
    obtain ⟨Y, hY, hYv⟩ := hv w
    exact ⟨⟨Y, hY⟩, hYv⟩
  rw [(LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).finrank_eq]
  simp

lemma dim_row {ι : Type} {n : ℕ} (A : ι → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i * A j = A j * A i) (v : Fin n → K) (hv : IsCyclicRow K A v) :
    Module.finrank K (genAlg K A) = n := by
  let ev : genAlg K A →ₗ[K] (Fin n → K) :=
    { toFun := fun X => Matrix.vecMul v X.1
      map_add' := fun X Y => by simp [Matrix.vecMul_add]
      map_smul' := fun c X => by simp [Matrix.vecMul_smul] }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hX' : Matrix.vecMul v X.1 = 0 := hX
    apply Subtype.ext
    apply Matrix.ext_of_single_vecMul
    intro i
    obtain ⟨Y, hY, hYv⟩ := hv (Pi.single i 1)
    rw [← hYv, Matrix.vecMul_vecMul, comm_adjoin A hA hY X.2, ← Matrix.vecMul_vecMul, hX']
    simp
  have hsurj : Function.Surjective ev := by
    intro w
    obtain ⟨Y, hY, hYv⟩ := hv w
    exact ⟨⟨Y, hY⟩, hYv⟩
  rw [(LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).finrank_eq]
  simp

lemma dim_three {n : ℕ} (A : Fin 3 → Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i * A j = 0) : Module.finrank K (genAlg K A) ≤ 4 := by
  let g : Fin 4 → Matrix (Fin n) (Fin n) K := ![1, A 0, A 1, A 2]
  have hg : ∀ X ∈ genAlg K A, X ∈ Submodule.span K (Set.range g) := by
    have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ Submodule.span K (Set.range g) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hAi : ∀ i, A i ∈ Submodule.span K (Set.range g) := by
      intro i
      fin_cases i
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    intro X hX
    induction hX using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hAi i
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have key : ∀ a b : Fin 4, g a * g b ∈ Submodule.span K (Set.range g) := by
        intro a b
        have hga : ∀ a, g a ∈ Submodule.span K (Set.range g) := fun a =>
          Submodule.subset_span ⟨a, rfl⟩
        refine Fin.cases ?_ (fun i => ?_) a
        · simpa [g] using hga b
        · refine Fin.cases ?_ (fun j => ?_) b
          · simpa [g] using hga i.succ
          · have hi : ∀ i : Fin 3, g i.succ = A i := by intro i; fin_cases i <;> rfl
            rw [hi, hi, hA]
            exact Submodule.zero_mem _
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine (Submodule.span_le.2 ?_) this
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact key a b
  calc Module.finrank K (genAlg K A)
      = Module.finrank K (Subalgebra.toSubmodule (genAlg K A)) := rfl
    _ ≤ Module.finrank K (Submodule.span K (Set.range g)) := Submodule.finrank_mono hg
    _ ≤ 4 := by
      have := finrank_range_le_card (R := K) g
      rw [Set.finrank, Fintype.card_fin] at this
      exact this

def quad : Fin 4 → Matrix (Fin 4) (Fin 4) K :=
  ![Matrix.single 0 2 1, Matrix.single 0 3 1, Matrix.single 1 2 1, Matrix.single 1 3 1]

lemma quad_mul (i j : Fin 4) : (quad i : Matrix (Fin 4) (Fin 4) K) * quad j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [quad]

lemma quad_dim : 4 < Module.finrank K (genAlg K (quad : Fin 4 → Matrix (Fin 4) (Fin 4) K)) := by
  have hq : ∀ i, (quad i : Matrix (Fin 4) (Fin 4) K) ∈ genAlg K quad := fun i =>
    Algebra.subset_adjoin ⟨i, rfl⟩
  let g : Fin 5 → genAlg K (quad : Fin 4 → Matrix (Fin 4) (Fin 4) K) :=
    ![1, ⟨_, hq 0⟩, ⟨_, hq 1⟩, ⟨_, hq 2⟩, ⟨_, hq 3⟩]
  have hg : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' := congrArg (Subtype.val) hc
    simp only [Fin.sum_univ_five, g] at hc'
    have e : ∀ i j, c 0 * (1 : Matrix (Fin 4) (Fin 4) K) i j
        + c 1 * (Matrix.single 0 2 1 : Matrix (Fin 4) (Fin 4) K) i j
        + c 2 * (Matrix.single 0 3 1 : Matrix (Fin 4) (Fin 4) K) i j
        + c 3 * (Matrix.single 1 2 1 : Matrix (Fin 4) (Fin 4) K) i j
        + c 4 * (Matrix.single 1 3 1 : Matrix (Fin 4) (Fin 4) K) i j = 0 := by
      intro i j
      have := congrFun (congrFun hc' i) j
      exact this
    have h0 := e 0 0
    have h1 := e 0 2
    have h2 := e 0 3
    have h3 := e 1 2
    have h4 := e 1 3
    simp at h0 h1 h2 h3 h4
    intro i
    fin_cases i <;> assumption
  have := hg.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this

end CommMat

open CommMat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_08737_c2.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n ι A hA ⟨v, hv | hv⟩
    · exact dim_col A hA v hv
    · exact dim_row A hA v hv
  · rintro n A B C hAB hAC hBC ⟨v, hv⟩
    refine dim_col _ ?_ v ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hAB, hAC, hBC]
    · intro w
      obtain ⟨X, hX, hXv⟩ := hv w
      refine ⟨X, Algebra.adjoin_mono ?_ hX, hXv⟩
      rintro _ ⟨_, rfl⟩
      exact ⟨0, rfl⟩
  · intro n A hn hA
    exact (dim_three A hA).trans hn
  · exact ⟨quad, quad_mul, quad_dim⟩
