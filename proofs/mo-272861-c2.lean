import OMAStatements.S_mo_272861_c2
import Mathlib

namespace T6W272861

open Matrix
open OMA.S_mo_272861_c2 (InNG InNK InTK)


variable {n : ℕ}

/-- `g` has exactly one nonzero entry in row `i`, in column `σ i`. -/
def Mono (g : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, g i j ≠ 0 ↔ j = σ i

lemma diag_isDiag (e : Fin n → ℂ) : OMA.S_mo_272861_c2.IsDiag (diagonal e) := fun _ _ h => diagonal_apply_ne _ h

lemma isDiag_eq {A : Matrix (Fin n) (Fin n) ℂ} (hA : OMA.S_mo_272861_c2.IsDiag A) : A = diagonal (fun i => A i i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · rw [diagonal_apply_ne _ h, hA i j h]

lemma mono_comm {g : Matrix (Fin n) (Fin n) ℂ} {σ : Equiv.Perm (Fin n)} (hg : Mono g σ)
    (e : Fin n → ℂ) : g * diagonal e = diagonal (e ∘ σ) * g := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : g i j = 0
  · simp [h]
  · have hj := (hg i j).1 h
    subst hj
    simp [mul_comm]

lemma conj_diag (g : GL (Fin n) ℂ) {σ : Equiv.Perm (Fin n)} (hg : Mono (g : Matrix (Fin n) (Fin n) ℂ) σ)
    (e : Fin n → ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ) * diagonal e * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (e ∘ σ) := by
  rw [mono_comm hg e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma conj_diag_inv (g : GL (Fin n) ℂ) {σ : Equiv.Perm (Fin n)} (hg : Mono (g : Matrix (Fin n) (Fin n) ℂ) σ)
    (e : Fin n → ℂ) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * diagonal e * (g : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (e ∘ σ.symm) := by
  have h := mono_comm hg (e ∘ σ.symm)
  have h2 : (e ∘ σ.symm) ∘ σ = e := by
    funext i; simp
  rw [h2] at h
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma mono_NG (g : GL (Fin n) ℂ) {σ : Equiv.Perm (Fin n)} (hg : Mono (g : Matrix (Fin n) (Fin n) ℂ) σ) :
    InNG g := by
  intro h
  simp only [Units.val_mul]
  constructor
  · intro hd
    rw [isDiag_eq hd, conj_diag g hg]
    exact diag_isDiag _
  · intro hd
    have hh : (h : Matrix (Fin n) (Fin n) ℂ) =
        ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((g : Matrix (Fin n) (Fin n) ℂ) * h * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * (g : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [hh, isDiag_eq hd, conj_diag_inv g hg]
    exact diag_isDiag _

lemma inv_val_unitary (g : GL (Fin n) ℂ) (hg : (g : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = star (g : Matrix (Fin n) (Fin n) ℂ) :=
  Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 hg)

lemma mono_NK (g : GL (Fin n) ℂ) {σ : Equiv.Perm (Fin n)} (hg : Mono (g : Matrix (Fin n) (Fin n) ℂ) σ)
    (hu : (g : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ) : InNK g := by
  refine ⟨hu, fun h => ?_⟩
  have hN := mono_NG g hg h
  unfold InTK
  constructor
  · rintro ⟨hd, hhu⟩
    refine ⟨hN.1 hd, ?_⟩
    simp only [Units.val_mul]
    rw [inv_val_unitary g hu]
    exact mul_mem (mul_mem hu hhu) (Unitary.star_mem hu)
  · rintro ⟨hd, hhu⟩
    refine ⟨hN.2 hd, ?_⟩
    have hh : (h : Matrix (Fin n) (Fin n) ℂ) =
        star (g : Matrix (Fin n) (Fin n) ℂ) * ((g * h * g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (g : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Units.val_mul]
      rw [inv_val_unitary g hu]
      have h1 : star (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ) = 1 := mem_unitaryGroup_iff'.1 hu
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [hh]
    exact mul_mem (mul_mem (Unitary.star_mem hu) hhu) hu

lemma mono_of_comm (g : GL (Fin n) ℂ) (d d' : Fin n → ℂ) (hd : Function.Injective d)
    (h : (g : Matrix (Fin n) (Fin n) ℂ) * diagonal d = diagonal d' * (g : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ σ : Equiv.Perm (Fin n), Mono (g : Matrix (Fin n) (Fin n) ℂ) σ := by
  have he : ∀ i j, (g : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 → d j = d' i := by
    intro i j hij
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at this
    exact mul_left_cancel₀ hij (this.trans (mul_comm _ _))
  have hrow : ∀ i, ∃ j, (g : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 := by
    intro i
    have := congrFun (congrFun (Units.mul_inv g) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [this]; exact one_ne_zero)
    exact ⟨j, left_ne_zero_of_mul hj⟩
  choose f hf using hrow
  have huniq : ∀ i j, (g : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 ↔ j = f i := by
    intro i j
    constructor
    · intro hij
      exact hd ((he i j hij).trans (he i (f i) (hf i)).symm)
    · rintro rfl
      exact hf i
  have hsurj : Function.Surjective f := by
    intro j
    have := congrFun (congrFun (Units.inv_mul g) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [this]; exact one_ne_zero)
    exact ⟨k, ((huniq k j).1 (right_ne_zero_of_mul hk)).symm⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  exact ⟨Equiv.ofBijective f hbij, fun i j => by simpa using huniq i j⟩

/-- Distinct complex numbers of modulus one (Cayley transform of `0, 1, 2, ...`). -/
noncomputable def u (j : Fin n) : ℂ := ((j : ℕ) + Complex.I) / ((j : ℕ) - Complex.I)

lemma ne_zero_p (j : ℕ) : ((j : ℂ) + Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

lemma ne_zero_m (j : ℕ) : ((j : ℂ) - Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

lemma star_u (j : Fin n) : star (u j) = ((j : ℕ) - Complex.I) / ((j : ℕ) + Complex.I) := by
  unfold u
  rw [star_div₀]
  congr 1 <;> simp [Complex.conj_I, sub_eq_add_neg]

lemma u_mul_star (j : Fin n) : u j * star (u j) = 1 := by
  rw [star_u]; unfold u
  field_simp [ne_zero_p, ne_zero_m]

lemma star_mul_u (j : Fin n) : star (u j) * u j = 1 := by
  rw [mul_comm]; exact u_mul_star j

lemma u_inj : Function.Injective (u (n := n)) := by
  intro j k h
  unfold u at h
  rw [div_eq_div_iff (ne_zero_m _) (ne_zero_m _)] at h
  have h2 : (((k : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * (2 * Complex.I) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Fin.ext (by exact_mod_cast (sub_eq_zero.1 h3).symm)
  · exfalso; simp at h3

noncomputable def h0 : GL (Fin n) ℂ :=
  ⟨diagonal u, diagonal (fun j => star (u j)),
    by rw [diagonal_mul_diagonal]; simp only [u_mul_star]; exact diagonal_one,
    by rw [diagonal_mul_diagonal]; simp only [star_mul_u]; exact diagonal_one⟩

lemma h0_TK : InTK (h0 (n := n)) := by
  refine ⟨diag_isDiag _, ?_⟩
  rw [mem_unitaryGroup_iff]
  change diagonal u * star (diagonal u) = 1
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp only [Pi.star_apply, u_mul_star]
  exact diagonal_one

lemma mono_of_conj_h0 (g : GL (Fin n) ℂ)
    (hd : OMA.S_mo_272861_c2.IsDiag ((g * h0 * g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ σ : Equiv.Perm (Fin n), Mono (g : Matrix (Fin n) (Fin n) ℂ) σ := by
  apply mono_of_comm g u _ u_inj
  rw [← isDiag_eq hd]
  simp only [Units.val_mul]
  rw [Matrix.mul_assoc _ _ (g : Matrix (Fin n) (Fin n) ℂ), Units.inv_mul, Matrix.mul_one]
  rfl

end T6W272861

open Matrix T6W272861 in
open OMA.S_mo_272861_c2 (InNG InNK InTK) in
theorem OMA.solution : type_of% @OMA.S_mo_272861_c2.main := by
  intro n
  have h4 : ∀ g : GL (Fin n) ℂ, InNG g ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, (g : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 ↔ j = σ i := by
    intro g
    constructor
    · intro hN
      exact mono_of_conj_h0 g ((hN h0).1 h0_TK.1)
    · rintro ⟨σ, hσ⟩
      exact mono_NG g hσ
  refine ⟨?_, ?_, ?_, h4⟩
  · intro g hK
    obtain ⟨σ, hσ⟩ := mono_of_conj_h0 g ((hK.2 h0).1 h0_TK).1
    exact mono_NG g hσ
  · intro g
    constructor
    · rintro ⟨hK, hd⟩
      exact ⟨hd, hK.1⟩
    · rintro ⟨hd, hu⟩
      refine ⟨?_, hd⟩
      have hc : (g : Matrix (Fin n) (Fin n) ℂ) * diagonal u = diagonal u * (g : Matrix (Fin n) (Fin n) ℂ) := by
        rw [isDiag_eq hd, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; funext i; ring
      obtain ⟨σ, hσ⟩ := mono_of_comm g u u u_inj hc
      exact mono_NK g hσ hu
  · intro g hN
    obtain ⟨σ, hσ⟩ := (h4 g).1 hN
    let c : Fin n → ℂ := fun j => (g : Matrix (Fin n) (Fin n) ℂ) (σ.symm j) j
    have hc : ∀ j, c j ≠ 0 := fun j => (hσ (σ.symm j) j).2 (by simp)
    let t : GL (Fin n) ℂ :=
      ⟨diagonal c, diagonal (fun j => (c j)⁻¹),
        by rw [diagonal_mul_diagonal]; simp only [mul_inv_cancel₀ (hc _)]; exact diagonal_one,
        by rw [diagonal_mul_diagonal]; simp only [inv_mul_cancel₀ (hc _)]; exact diagonal_one⟩
    have hKu : σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul]
      simp
    let k : GL (Fin n) ℂ := ⟨σ.permMatrix ℂ, star (σ.permMatrix ℂ), mem_unitaryGroup_iff.1 hKu,
      mem_unitaryGroup_iff'.1 hKu⟩
    have hkval : (k : Matrix (Fin n) (Fin n) ℂ) = σ.permMatrix ℂ := rfl
    have hkmono : Mono (k : Matrix (Fin n) (Fin n) ℂ) σ := by
      intro i j
      rw [hkval]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
    refine ⟨k, t, mono_NK k hkmono (by rw [hkval]; exact hKu), diag_isDiag _, ?_⟩
    apply Units.ext
    ext i j
    simp only [Units.val_mul]
    rw [hkval]
    change (g : Matrix (Fin n) (Fin n) ℂ) i j = (σ.permMatrix ℂ * diagonal c) i j
    rw [mul_diagonal]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, c]
    by_cases hj : σ i = j
    · subst hj; simp
    · rw [if_neg hj, zero_mul]
      by_contra hne
      exact hj ((hσ i j).1 hne).symm
