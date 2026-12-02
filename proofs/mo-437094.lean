import OMAStatements.S_mo_437094
import Mathlib

namespace OMA.W227

variable (k : Type) [CommRing k] (G : Type) [Group G]

abbrev P := MvPolynomial (G × Fin 2 × Fin 2) k

noncomputable def gen (g : G) : Matrix (Fin 2) (Fin 2) (P k G) :=
  Matrix.of fun i j => (MvPolynomial.X (g, i, j) : P k G)

noncomputable def rels : Set (P k G) :=
  {q | (∃ g h i j, q = gen k G (g * h) i j - (gen k G g * gen k G h) i j) ∨
       (∃ i j, q = gen k G 1 i j - (1 : Matrix (Fin 2) (Fin 2) (P k G)) i j)}

noncomputable abbrev I : Ideal (P k G) := Ideal.span (rels k G)

abbrev R := P k G ⧸ I k G

noncomputable def mat (g : G) : Matrix (Fin 2) (Fin 2) (R k G) :=
  (gen k G g).map (Ideal.Quotient.mk (I k G))

theorem mat_mul (g h : G) : mat k G (g * h) = mat k G g * mat k G h := by
  have hm : (gen k G g * gen k G h).map (Ideal.Quotient.mk (I k G)) = mat k G g * mat k G h :=
    Matrix.map_mul
  rw [← hm]
  ext i j
  have h1 : gen k G (g * h) i j - (gen k G g * gen k G h) i j ∈ I k G :=
    Ideal.subset_span (Or.inl ⟨g, h, i, j, rfl⟩)
  exact (Ideal.Quotient.eq).2 h1

theorem mat_one : mat k G 1 = 1 := by
  have hm : (1 : Matrix (Fin 2) (Fin 2) (P k G)).map (Ideal.Quotient.mk (I k G)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [← hm]
  ext i j
  have h1 : gen k G 1 i j - (1 : Matrix (Fin 2) (Fin 2) (P k G)) i j ∈ I k G :=
    Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)
  exact (Ideal.Quotient.eq).2 h1

noncomputable def rho0 : G →* Matrix (Fin 2) (Fin 2) (R k G) where
  toFun := mat k G
  map_one' := mat_one k G
  map_mul' := mat_mul k G

theorem aux : ∃ (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) (R k G)),
    ∀ (A : Type) [CommRing A] [Algebra k A] (σ : G →* Matrix.GeneralLinearGroup (Fin 2) A),
      ∃! f : R k G →ₐ[k] A, ∀ (g : G) (i j : Fin 2),
        f ((ρ g : Matrix (Fin 2) (Fin 2) (R k G)) i j) = (σ g : Matrix (Fin 2) (Fin 2) A) i j := by
  refine ⟨(rho0 k G).toHomUnits, ?_⟩
  intro A _ _ σ
  let φ : P k G →ₐ[k] A :=
    MvPolynomial.aeval (fun x : G × Fin 2 × Fin 2 => (σ x.1 : Matrix (Fin 2) (Fin 2) A) x.2.1 x.2.2)
  have hgen : ∀ g i j, φ (gen k G g i j) = (σ g : Matrix (Fin 2) (Fin 2) A) i j := by
    intro g i j
    simp [φ, gen]
  have hker : I k G ≤ RingHom.ker (φ : P k G →+* A) := by
    rw [Ideal.span_le]
    intro q hq
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hq with ⟨g, h, i, j, rfl⟩ | ⟨i, j, rfl⟩
    · have hs : (σ (g * h) : Matrix (Fin 2) (Fin 2) A) i j =
          ((σ g : Matrix (Fin 2) (Fin 2) A) * (σ h : Matrix (Fin 2) (Fin 2) A)) i j := by
        rw [map_mul]; rfl
      change φ (gen k G (g * h) i j - (gen k G g * gen k G h) i j) = 0
      rw [map_sub, hgen, hs, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      simp only [map_mul, hgen]
      exact sub_self _
    · have hs : (σ 1 : Matrix (Fin 2) (Fin 2) A) i j = (1 : Matrix (Fin 2) (Fin 2) A) i j := by
        rw [map_one]; rfl
      change φ (gen k G 1 i j - (1 : Matrix (Fin 2) (Fin 2) (P k G)) i j) = 0
      rw [map_sub, hgen, hs, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  have hI : ∀ a : P k G, a ∈ I k G → φ a = 0 := fun a ha => hker ha
  refine ⟨Ideal.Quotient.liftₐ (I k G) φ hI, ?_, ?_⟩
  · intro g i j
    exact hgen g i j
  · intro f' hf'
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro x
    obtain ⟨g, i, j⟩ := x
    have h1 := hf' g i j
    have h2 := hgen g i j
    simp only [gen, Matrix.of_apply] at h2
    change f' (Ideal.Quotient.mk (I k G) (MvPolynomial.X (g, i, j))) =
      φ (MvPolynomial.X (g, i, j))
    rw [h2]
    exact h1

end OMA.W227

theorem OMA.solution : type_of% @OMA.S_mo_437094.main := by
  intro p _
  exact ⟨OMA.W227.R ℚ_[p] (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), inferInstance, inferInstance,
    OMA.W227.aux ℚ_[p] (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)⟩
