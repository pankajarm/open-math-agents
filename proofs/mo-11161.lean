import OMAStatements.S_mo_11161
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198W5D

open OMA.S_mo_11161

theorem star_root {ℓ : ℕ} [NeZero ℓ] (u : rootsOfUnity ℓ ℂ) :
    star (((u : ℂˣ) : ℂ)) = (((u⁻¹ : rootsOfUnity ℓ ℂ) : ℂˣ) : ℂ) := by
  have := Complex.conj_rootsOfUnity u.2
  simpa using this

theorem monomialMat_mul {ℓ n : ℕ} (d e : Fin n → rootsOfUnity ℓ ℂ) (σ τ : Equiv.Perm (Fin n)) :
    monomialMat d σ * monomialMat e τ = monomialMat (fun i => d i * e (σ i)) (σ.trans τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp only [monomialMat, Equiv.trans_apply, if_true]
    by_cases h : j = τ (σ i) <;> simp [h]
  · intro k _ hk
    simp [monomialMat, hk]
  · simp

theorem monomialMat_conjTranspose {ℓ n : ℕ} [NeZero ℓ] (d : Fin n → rootsOfUnity ℓ ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (monomialMat d σ).conjTranspose = monomialMat (fun i => (d (σ.symm i))⁻¹) σ.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, monomialMat]
  by_cases h : j = σ.symm i
  · subst h
    simp [star_root]
  · have h' : ¬ i = σ j := by
      intro hi; apply h; rw [hi]; simp
    simp [h, h']

theorem monomialMat_one {ℓ n : ℕ} :
    monomialMat (fun _ => (1 : rootsOfUnity ℓ ℂ)) (Equiv.refl (Fin n)) = 1 := by
  ext i j
  simp [monomialMat, Matrix.one_apply, eq_comm]

theorem monomialMat_congr {ℓ n : ℕ} (d e : Fin n → rootsOfUnity ℓ ℂ) (σ τ : Equiv.Perm (Fin n))
    (h1 : d = e) (h2 : σ = τ) : monomialMat d σ = monomialMat e τ := by
  subst h1; subst h2; rfl

theorem monomialMat_inj {ℓ n : ℕ} (d e : Fin n → rootsOfUnity ℓ ℂ) (σ τ : Equiv.Perm (Fin n))
    (h : monomialMat d σ = monomialMat e τ) : d = e ∧ σ = τ := by
  have hs : ∀ i, σ i = τ i := by
    intro i
    have := congrFun (congrFun h i) (σ i)
    simp only [monomialMat, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact (Units.ne_zero _) this
  have hσ : σ = τ := Equiv.ext hs
  subst hσ
  refine ⟨funext fun i => ?_, rfl⟩
  have := congrFun (congrFun h i) (σ i)
  simp only [monomialMat, if_true] at this
  exact Subtype.ext (Units.ext this)

theorem card_eq (ℓ n : ℕ) [NeZero ℓ] : Nat.card (monomialGroup ℓ n) = ℓ ^ n * n.factorial := by
  have hbij : Function.Bijective (fun p : (Fin n → rootsOfUnity ℓ ℂ) × Equiv.Perm (Fin n) =>
      (⟨monomialMat p.1 p.2, p.1, p.2, rfl⟩ : monomialGroup ℓ n)) := by
    constructor
    · intro p q h
      have h' := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := monomialMat_inj _ _ _ _ h'
      exact Prod.ext h1 h2
    · rintro ⟨A, d, σ, rfl⟩
      exact ⟨(d, σ), rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card
    (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin, Nat.card_fin,
    Complex.card_rootsOfUnity]

end OMA.X198W5D

open OMA.S_mo_11161 OMA.X198W5D in
theorem OMA.solution : type_of% @OMA.S_mo_11161.main := by
  intro ℓ n _
  refine ⟨?_, ⟨fun _ => 1, Equiv.refl _, monomialMat_one.symm⟩, ?_, ?_, card_eq ℓ n⟩
  · rintro A ⟨d, σ, rfl⟩
    rw [monomialMat_conjTranspose, monomialMat_mul, monomialMat_mul, ← monomialMat_one]
    constructor
    · apply monomialMat_congr
      · funext i; simp
      · ext i; simp
    · apply monomialMat_congr
      · funext i; simp
      · ext i; simp
  · rintro A ⟨d, σ, rfl⟩ B ⟨e, τ, rfl⟩
    exact ⟨_, _, monomialMat_mul d e σ τ⟩
  · rintro A ⟨d, σ, rfl⟩
    exact ⟨_, _, monomialMat_conjTranspose d σ⟩
