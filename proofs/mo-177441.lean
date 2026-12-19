import OMAStatements.S_mo_177441
import Mathlib

namespace OMA.W3017d
open Matrix OMA.S_mo_177441
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

lemma dot_self_re {q : ℕ} (w : Fin q → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma dot_self_re_nonneg {q : ℕ} (w : Fin q → ℂ) : 0 ≤ (star w ⬝ᵥ w).re := by
  rw [dot_self_re]; positivity

lemma norm_le_of_mulVec {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u : Fin m → ℂ, (star (A *ᵥ u) ⬝ᵥ (A *ᵥ u)).re ≤ c ^ 2 * (star u ⬝ᵥ u).re) :
    ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have key : ∀ {q : ℕ} (y : EuclideanSpace ℂ (Fin q)), ‖y‖ ^ 2 = (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp y).re := by
    intro q y
    rw [EuclideanSpace.norm_sq_eq, dot_self_re]
  have h1 := h (WithLp.ofLp x)
  have e1 : ‖((toEuclideanLin (𝕜 := ℂ) (m := Fin p) (n := Fin m)).trans LinearMap.toContinuousLinearMap A) x‖ ^ 2
      = (star (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)).re := by
    rw [key]; rfl
  rw [← key x, ← e1] at h1
  have h2 : (c * ‖x‖) ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by ring
  rw [← h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

lemma mem_spectrum_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v ≠ 0, M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact h.symm
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]

lemma isUnit_of_not_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (h : μ ∉ spectrum ℂ M) :
    IsUnit (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- padding a vector on the first `k` coordinates -/
def pad {k j : ℕ} (t : Fin k → ℂ) : Fin j → ℂ := fun a => if h : (a : ℕ) < k then t ⟨a, h⟩ else 0

lemma sum_castLE {k j : ℕ} (hk : k ≤ j) (g : Fin j → ℂ) (hg : ∀ a : Fin j, k ≤ (a : ℕ) → g a = 0) :
    ∑ a, g a = ∑ b : Fin k, g (Fin.castLE hk b) := by
  symm
  have e : ∑ b : Fin k, g (Fin.castLE hk b) = ∑ x ∈ Finset.univ.map (Fin.castLEEmb hk), g x := by
    rw [Finset.sum_map]; rfl
  rw [e]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  apply hg
  by_contra hlt
  push Not at hlt
  apply ha
  rw [Finset.mem_map]
  exact ⟨⟨a, hlt⟩, Finset.mem_univ _, rfl⟩

lemma pad_castLE {k j : ℕ} (hk : k ≤ j) (t : Fin k → ℂ) (b : Fin k) :
    (pad t : Fin j → ℂ) (Fin.castLE hk b) = t b := by
  simp [pad, b.2]

lemma pad_ge {k j : ℕ} (t : Fin k → ℂ) (a : Fin j) (ha : k ≤ (a : ℕ)) :
    (pad t : Fin j → ℂ) a = 0 := by
  simp [pad, not_lt.2 ha]

lemma mulVec_pad {k j q : ℕ} (hk : k ≤ j) (M : Matrix (Fin q) (Fin j) ℂ) (t : Fin k → ℂ) :
    M *ᵥ (pad t : Fin j → ℂ) = (M.submatrix id (Fin.castLE hk)) *ᵥ t := by
  funext a
  simp only [mulVec, dotProduct]
  rw [sum_castLE hk]
  · simp [pad_castLE]
  · intro b hb; rw [pad_ge t b hb, mul_zero]


lemma pad_sq {k j : ℕ} (hk : k ≤ j) (M : Matrix (Fin j) (Fin j) ℂ) (t : Fin k → ℂ) (b : Fin k) :
    (M *ᵥ (pad t : Fin j → ℂ)) (Fin.castLE hk b) = (M.submatrix (Fin.castLE hk) (Fin.castLE hk) *ᵥ t) b := by
  rw [mulVec_pad hk]; rfl

lemma castLE_mk {k j : ℕ} (hk : k ≤ j) (a : Fin j) (ha : (a : ℕ) < k) :
    a = Fin.castLE hk ⟨a, ha⟩ := Fin.ext rfl

lemma cplx_mul {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ) :
    cplx (X * Y) = cplx X * cplx Y := by
  ext i j; simp [cplx, Matrix.mul_apply]

lemma cplx_add {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) : cplx (X + Y) = cplx X + cplx Y := by
  ext i j; simp [cplx]

lemma cplx_sub {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) : cplx (X - Y) = cplx X - cplx Y := by
  ext i j; simp [cplx]

lemma cplx_zero {a b : ℕ} : cplx (0 : Matrix (Fin a) (Fin b) ℝ) = 0 := by
  ext i j; simp [cplx]

lemma cplx_one {a : ℕ} : cplx (1 : Matrix (Fin a) (Fin a) ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [cplx, Matrix.one_apply, h]

lemma cplx_transpose {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : cplx Xᵀ = (cplx X)ᴴ := by
  ext i j; simp [cplx]

noncomputable def Sg {N : ℕ} (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ := diagonal (fun i => (σ i : ℂ))

lemma cplx_diagonal {a : ℕ} (σ : Fin a → ℝ) : cplx (diagonal σ) = Sg σ := by
  ext i j; by_cases h : i = j <;> simp [cplx, Sg, diagonal, h]

lemma Sg_conj {N : ℕ} (σ : Fin N → ℝ) : (Sg σ)ᴴ = Sg σ := by
  ext i j; by_cases h : i = j
  · simp [Sg, diagonal, h]
  · simp [Sg, diagonal, h, Ne.symm h]

lemma Sg_apply {N : ℕ} (σ : Fin N → ℝ) (w : Fin N → ℂ) (a : Fin N) :
    (Sg σ *ᵥ w) a = (σ a : ℂ) * w a := by
  simp [Sg, mulVec_diagonal]

def Bal {N m p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (σ : Fin N → ℝ) : Prop :=
  A * diagonal σ + diagonal σ * Aᵀ + B * Bᵀ = 0 ∧ Aᵀ * diagonal σ + diagonal σ * A + Cᵀ * C = 0

lemma bal_iff {N m p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (σ : Fin N → ℝ) : Bal A B C σ ↔
    (∀ a b, A a b * σ b + σ a * A b a + ∑ i, B a i * B b i = 0) ∧
    (∀ a b, A b a * σ b + σ a * A a b + ∑ i, C i a * C i b = 0) := by
  unfold Bal
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · have := congrFun (congrFun h1 a) b
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply,
        transpose_apply] at this
      simpa [Matrix.mul_apply] using this
    · have := congrFun (congrFun h2 a) b
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply,
        transpose_apply] at this
      simpa [Matrix.mul_apply] using this
  · rintro ⟨h1, h2⟩
    constructor
    · ext a b
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply,
        transpose_apply]
      simpa [Matrix.mul_apply] using h1 a b
    · ext a b
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply,
        transpose_apply]
      simpa [Matrix.mul_apply] using h2 a b

lemma bal_trunc {N m p k : ℕ} (hk : k ≤ N) {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) :
    Bal (truncA k hk A) (truncB k hk B) (truncC k hk C) (fun b => σ (Fin.castLE hk b)) := by
  rw [bal_iff] at h ⊢
  exact ⟨fun a b => h.1 _ _, fun a b => h.2 _ _⟩

lemma ck {N m p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) :
    cplx A * Sg σ + Sg σ * (cplx A)ᴴ + cplx B * (cplx B)ᴴ = 0 ∧
    (cplx A)ᴴ * Sg σ + Sg σ * cplx A + (cplx C)ᴴ * cplx C = 0 := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have := congrArg cplx h1
    simpa [cplx_add, cplx_mul, cplx_transpose, cplx_diagonal, cplx_zero] using this
  · have := congrArg cplx h2
    simpa [cplx_add, cplx_mul, cplx_transpose, cplx_diagonal, cplx_zero] using this

lemma dot_ct {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) (z : Fin b → ℂ) (y : Fin a → ℂ) :
    star z ⬝ᵥ (Xᴴ *ᵥ y) = star (X *ᵥ z) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec]

lemma dot_m {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) (z : Fin a → ℂ) (y : Fin b → ℂ) :
    star z ⬝ᵥ (X *ᵥ y) = star (Xᴴ *ᵥ z) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

lemma dot_sg_re {N : ℕ} (σ : Fin N → ℝ) (v : Fin N → ℂ) :
    (star v ⬝ᵥ (Sg σ *ᵥ v)).re = ∑ a, σ a * ‖v a‖ ^ 2 := by
  simp only [dotProduct, Sg_apply, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma imag_eig {N m p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) (μ : ℂ) (hμ : star μ = -μ)
    (w : Fin N → ℂ) (hw : cplx A *ᵥ w = μ • w) :
    cplx C *ᵥ w = 0 ∧ (cplx A)ᴴ *ᵥ (Sg σ *ᵥ w) = -μ • (Sg σ *ᵥ w) ∧
    (cplx B)ᴴ *ᵥ (Sg σ *ᵥ w) = 0 ∧
    cplx A *ᵥ (Sg σ *ᵥ (Sg σ *ᵥ w)) = μ • (Sg σ *ᵥ (Sg σ *ᵥ w)) := by
  obtain ⟨k1, k2⟩ := ck h
  have e2 : (cplx A)ᴴ *ᵥ (Sg σ *ᵥ w) + μ • (Sg σ *ᵥ w) + (cplx C)ᴴ *ᵥ (cplx C *ᵥ w) = 0 := by
    have := congrArg (fun X => X *ᵥ w) k2
    simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, hw, mulVec_smul] at this
    exact this
  have q2 := congrArg (fun y => star w ⬝ᵥ y) e2
  simp only [dotProduct_add, dotProduct_zero, dot_ct, hw, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hμ] at q2
  have hC : cplx C *ᵥ w = 0 := by
    rw [← dotProduct_star_self_eq_zero]
    linear_combination q2
  have e2' : (cplx A)ᴴ *ᵥ (Sg σ *ᵥ w) = -μ • (Sg σ *ᵥ w) := by
    rw [hC, mulVec_zero, add_zero] at e2
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e2
  set W := Sg σ *ᵥ w
  have e1 : cplx A *ᵥ (Sg σ *ᵥ W) + Sg σ *ᵥ (-μ • W) + cplx B *ᵥ ((cplx B)ᴴ *ᵥ W) = 0 := by
    have := congrArg (fun X => X *ᵥ W) k1
    simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, e2'] at this
    exact this
  have q1 : star W ⬝ᵥ (cplx A *ᵥ (Sg σ *ᵥ W)) + star W ⬝ᵥ (Sg σ *ᵥ (-μ • W)) +
      star W ⬝ᵥ (cplx B *ᵥ ((cplx B)ᴴ *ᵥ W)) = 0 := by
    rw [← dotProduct_add, ← dotProduct_add, e1, dotProduct_zero]
  rw [dot_m (cplx A), dot_m (cplx B), e2', mulVec_smul, dotProduct_smul, star_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, star_neg, hμ] at q1
  have hB : (cplx B)ᴴ *ᵥ W = 0 := by
    rw [← dotProduct_star_self_eq_zero]
    linear_combination q1
  refine ⟨hC, e2', hB, ?_⟩
  rw [hB, mulVec_zero, add_zero, mulVec_smul] at e1
  rw [← sub_eq_zero, ← e1]
  simp [sub_eq_add_neg, neg_smul]


lemma stab {N m p k : ℕ} (hk : k ≤ N) {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) (hpos : ∀ a, 0 < σ a)
    (hH : IsHurwitz A) (hgap : ∀ a b : Fin N, (a : ℕ) < k → k ≤ (b : ℕ) → σ b < σ a) :
    IsHurwitz (truncA k hk A) := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff _ _).1 hμ
  have hk' := bal_trunc hk h
  set σk : Fin k → ℝ := fun b => σ (Fin.castLE hk b) with hσk
  obtain ⟨k1, k2⟩ := ck hk'
  have e2 : (cplx (truncA k hk A))ᴴ *ᵥ (Sg σk *ᵥ v) + μ • (Sg σk *ᵥ v) +
      (cplx (truncC k hk C))ᴴ *ᵥ (cplx (truncC k hk C) *ᵥ v) = 0 := by
    have := congrArg (fun X => X *ᵥ v) k2
    simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, hv, mulVec_smul] at this
    exact this
  have q2 := congrArg (fun y => star v ⬝ᵥ y) e2
  simp only [dotProduct_add, dotProduct_zero, dot_ct, hv, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at q2
  have Wpos : 0 < (star v ⬝ᵥ (Sg σk *ᵥ v)).re := by
    rw [dot_sg_re]
    obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hv0
    apply Finset.sum_pos' (fun a _ => by have := hpos (Fin.castLE hk a); positivity)
    refine ⟨a0, Finset.mem_univ _, ?_⟩
    have := hpos (Fin.castLE hk a0)
    have : 0 < ‖v a0‖ := norm_pos_iff.2 ha0
    positivity
  by_contra hre
  push Not at hre
  have hre0 : μ.re = 0 := by
    have := congrArg Complex.re q2
    have hK := dot_self_re_nonneg (cplx (truncC k hk C) *ᵥ v)
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.zero_re] at this
    nlinarith
  have hμs : star μ = -μ := by
    apply Complex.ext <;> simp [hre0]
  set Ak := cplx (truncA k hk A) with hAk
  let V : Submodule ℂ (Fin k → ℂ) := Module.End.eigenspace (Matrix.toLin' Ak) μ
  have memV : ∀ w, w ∈ V ↔ Ak *ᵥ w = μ • w := by
    intro w; simp [V, Matrix.toLin'_apply]
  have inv : ∀ w ∈ V, Matrix.toLin' (Sg σk * Sg σk) w ∈ V := by
    intro w hw
    rw [memV] at hw ⊢
    rw [Matrix.toLin'_apply, ← mulVec_mulVec]
    exact (imag_eig hk' μ hμs w hw).2.2.2
  have : Nontrivial V := ⟨⟨⟨v, (memV v).2 hv⟩, 0, fun h0 => hv0 (congrArg Subtype.val h0)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' (Sg σk * Sg σk)).restrict inv)
  obtain ⟨⟨v1, hv1V⟩, hv1⟩ := hc.exists_hasEigenvector
  have hv1ne : v1 ≠ 0 := fun h0 => hv1.2 (Subtype.ext h0)
  have hv1eq : (Sg σk * Sg σk) *ᵥ v1 = c • v1 := by
    have := Module.End.mem_eigenspace_iff.1 hv1.1
    have := congrArg Subtype.val this
    simpa [LinearMap.restrict_apply, Matrix.toLin'_apply] using this
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hv1ne
  set s0 : ℝ := σk a0 with hs0
  have hs0pos : 0 < s0 := hpos _
  have hent : ∀ b, (σk b : ℂ) * ((σk b : ℂ) * v1 b) = c * v1 b := by
    intro b
    have := congrFun hv1eq b
    rw [← mulVec_mulVec, Sg_apply, Sg_apply] at this
    simpa using this
  have hc' : ((σk a0 : ℂ) * σk a0) = c := mul_right_cancel₀ ha0 (by rw [← hent a0]; ring)
  have hlevel : Sg σk *ᵥ v1 = (s0 : ℂ) • v1 := by
    funext b
    rw [Sg_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hb : v1 b = 0
    · rw [hb, mul_zero, mul_zero]
    · have hb' : ((σk b : ℂ) * σk b) = c := mul_right_cancel₀ hb (by rw [← hent b]; ring)
      have h3 : σk b * σk b = σk a0 * σk a0 := by exact_mod_cast hb'.trans hc'.symm
      have h4 : σk b = σk a0 := (mul_self_inj (hpos _).le (hpos _).le).1 h3
      rw [h4]
  have hv1A : Ak *ᵥ v1 = μ • v1 := (memV v1).1 hv1V
  obtain ⟨hC1, -, hB1, -⟩ := imag_eig hk' μ hμs v1 hv1A
  rw [hlevel, mulVec_smul] at hB1
  have hB1' : (cplx (truncB k hk B))ᴴ *ᵥ v1 = 0 := by
    rcases smul_eq_zero.1 hB1 with h0 | h0
    · exact absurd (by exact_mod_cast h0 : s0 = 0) hs0pos.ne'
    · exact h0
  set V' : Fin N → ℂ := pad v1 with hV'
  have hSV : Sg σ *ᵥ V' = (s0 : ℂ) • V' := by
    funext a
    rw [Sg_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : (a : ℕ) < k
    · have := congrFun hlevel ⟨a, ha⟩
      rw [Sg_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [hV', pad, ha, dite_true]
      exact this
    · simp [hV', pad, ha]
  have hBV : (cplx B)ᴴ *ᵥ V' = 0 := by
    rw [hV', mulVec_pad hk]; exact hB1'
  have hCV : cplx C *ᵥ V' = 0 := by
    rw [hV', mulVec_pad hk]; exact hC1
  obtain ⟨K1, K2⟩ := ck h
  have f1 : (s0 : ℂ) • (cplx A *ᵥ V') + Sg σ *ᵥ ((cplx A)ᴴ *ᵥ V') = 0 := by
    have := congrArg (fun X => X *ᵥ V') K1
    simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, hSV, hBV, mulVec_zero, add_zero,
      mulVec_smul] at this
    exact this
  have f2 : (s0 : ℂ) • ((cplx A)ᴴ *ᵥ V') + Sg σ *ᵥ (cplx A *ᵥ V') = 0 := by
    have := congrArg (fun X => X *ᵥ V') K2
    simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, hSV, hCV, mulVec_zero, add_zero,
      mulVec_smul] at this
    exact this
  have hAV : cplx A *ᵥ V' = μ • V' := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases ha : (a : ℕ) < k
    · rw [castLE_mk hk a ha, hV', pad_sq hk, pad_castLE]
      have := congrFun hv1A ⟨a, ha⟩
      rw [Pi.smul_apply, smul_eq_mul] at this
      exact this
    · have g1 := congrFun f1 a
      have g2 := congrFun f2 a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sg_apply, Pi.zero_apply] at g1 g2
      have hlt : σ a < s0 := hgap _ _ (by simp) (not_lt.1 ha)
      have hne : ((s0 : ℂ) ^ 2 - (σ a : ℂ) ^ 2) ≠ 0 := by
        have : (s0 ^ 2 - σ a ^ 2 : ℝ) ≠ 0 := by nlinarith [hpos a]
        exact_mod_cast this
      have h5 : ((s0 : ℂ) ^ 2 - (σ a : ℂ) ^ 2) * (cplx A *ᵥ V') a = 0 := by
        linear_combination (s0 : ℂ) * g1 - (σ a : ℂ) * g2
      rw [hV', pad_ge _ _ (not_lt.1 ha), mul_zero]
      exact (mul_eq_zero.1 h5).resolve_left hne
  have hV'ne : V' ≠ 0 := by
    intro h0
    have := congrFun h0 (Fin.castLE hk a0)
    rw [hV', pad_castLE] at this
    exact ha0 this
  have hmem : μ ∈ spectrum ℂ (cplx A) := (mem_spectrum_iff _ _).2 ⟨V', hV'ne, hAV⟩
  have := hH μ hmem
  linarith


section zero
variable {N k : ℕ}

lemma Z1 (σ : Fin N → ℝ) (σ0 : ℝ) (hconst : ∀ a : Fin N, k ≤ (a : ℕ) → σ a = σ0)
    (w y : Fin N → ℂ) (hw : ∀ a : Fin N, (a : ℕ) < k → w a = 0) :
    star w ⬝ᵥ (Sg σ *ᵥ y) = σ0 * (star w ⬝ᵥ y) := by
  simp only [dotProduct, Sg_apply, Finset.mul_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a : ℕ) < k
  · simp [hw a ha]
  · rw [hconst a (not_lt.1 ha)]; ring

lemma Z2 (σ : Fin N → ℝ) (σ0 : ℝ) (hconst : ∀ a : Fin N, k ≤ (a : ℕ) → σ a = σ0)
    (w y : Fin N → ℂ) (hw : ∀ a : Fin N, (a : ℕ) < k → w a = 0) :
    star (Sg σ *ᵥ y) ⬝ᵥ w = σ0 * (star y ⬝ᵥ w) := by
  simp only [dotProduct, Sg_apply, Finset.mul_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a : ℕ) < k
  · simp [hw a ha]
  · rw [hconst a (not_lt.1 ha)]; simp; ring

lemma Z3 (w y z : Fin N → ℂ) (hw : ∀ a : Fin N, (a : ℕ) < k → w a = 0)
    (hz : ∀ a : Fin N, k ≤ (a : ℕ) → z a = y a) :
    star z ⬝ᵥ w = star y ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a : ℕ) < k
  · simp [hw a ha]
  · rw [hz a (not_lt.1 ha)]

lemma Z3' (w y z : Fin N → ℂ) (hw : ∀ a : Fin N, (a : ℕ) < k → w a = 0)
    (hz : ∀ a : Fin N, k ≤ (a : ℕ) → z a = y a) :
    star w ⬝ᵥ z = star w ⬝ᵥ y := by
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a : ℕ) < k
  · simp [hw a ha]
  · rw [hz a (not_lt.1 ha)]

lemma Z4 (w : Fin N → ℂ) (t : Fin k → ℂ) (hw : ∀ a : Fin N, (a : ℕ) < k → w a = 0) :
    star w ⬝ᵥ (pad t : Fin N → ℂ) = 0 := by
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : (a : ℕ) < k
  · simp [hw a ha]
  · simp [pad_ge t a (not_lt.1 ha)]

end zero

lemma expand_re {q : ℕ} (v u : Fin q → ℂ) (c : ℝ) :
    (star (v - (c : ℂ) • u) ⬝ᵥ (v - (c : ℂ) • u)).re =
      (star v ⬝ᵥ v).re - 2 * c * (star v ⬝ᵥ u).re + c ^ 2 * (star u ⬝ᵥ u).re := by
  have h1 : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := star_dotProduct u v
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [h1]
  simp [Complex.sub_re, Complex.mul_re]
  ring

lemma L2 {N m p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) (s : ℂ) (hs : star s = -s)
    (z y : Fin N → ℂ) :
    star (cplx C *ᵥ z) ⬝ᵥ (cplx C *ᵥ y) =
      star ((s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A) *ᵥ z) ⬝ᵥ (Sg σ *ᵥ y) +
      star (Sg σ *ᵥ z) ⬝ᵥ ((s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A) *ᵥ y) := by
  obtain ⟨-, k2⟩ := ck h
  set M := s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A with hM
  have key : Mᴴ * Sg σ + Sg σ * M = (cplx C)ᴴ * cplx C := by
    rw [eq_neg_of_add_eq_zero_right k2, hM, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one, hs]
    simp only [sub_mul, mul_sub, neg_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      mul_one, neg_smul]
    abel
  calc star (cplx C *ᵥ z) ⬝ᵥ (cplx C *ᵥ y) = star z ⬝ᵥ ((cplx C)ᴴ *ᵥ (cplx C *ᵥ y)) :=
        (dot_ct _ z _).symm
    _ = star z ⬝ᵥ ((Mᴴ * Sg σ + Sg σ * M) *ᵥ y) := by rw [key, mulVec_mulVec]
    _ = star z ⬝ᵥ (Mᴴ *ᵥ (Sg σ *ᵥ y)) + star z ⬝ᵥ (Sg σ *ᵥ (M *ᵥ y)) := by
        rw [add_mulVec, dotProduct_add, mulVec_mulVec, mulVec_mulVec]
    _ = _ := by rw [dot_ct M, dot_m (Sg σ) z (M *ᵥ y), Sg_conj]

lemma L1 {N m p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} {σ : Fin N → ℝ} (h : Bal A B C σ) (s : ℂ) (hs : star s = -s)
    (z y : Fin N → ℂ) :
    star ((cplx B)ᴴ *ᵥ z) ⬝ᵥ ((cplx B)ᴴ *ᵥ y) =
      star ((s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A)ᴴ *ᵥ z) ⬝ᵥ (Sg σ *ᵥ y) +
      star (Sg σ *ᵥ z) ⬝ᵥ ((s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A)ᴴ *ᵥ y) := by
  obtain ⟨k1, -⟩ := ck h
  set M := s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A with hM
  have key : M * Sg σ + Sg σ * Mᴴ = cplx B * (cplx B)ᴴ := by
    rw [eq_neg_of_add_eq_zero_right k1, hM, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one, hs]
    simp only [sub_mul, mul_sub, mul_neg, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      mul_one, neg_smul]
    abel
  calc star ((cplx B)ᴴ *ᵥ z) ⬝ᵥ ((cplx B)ᴴ *ᵥ y) = star z ⬝ᵥ (cplx B *ᵥ ((cplx B)ᴴ *ᵥ y)) :=
        (dot_m _ z _).symm
    _ = star z ⬝ᵥ ((M * Sg σ + Sg σ * Mᴴ) *ᵥ y) := by rw [key, mulVec_mulVec]
    _ = star z ⬝ᵥ (M *ᵥ (Sg σ *ᵥ y)) + star z ⬝ᵥ (Sg σ *ᵥ (Mᴴ *ᵥ y)) := by
        rw [add_mulVec, dotProduct_add, mulVec_mulVec, mulVec_mulVec]
    _ = _ := by rw [dot_m M z (Sg σ *ᵥ y), dot_m (Sg σ) z (Mᴴ *ᵥ y), Sg_conj]


lemma one_step {N m p k : ℕ} (hk : k ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin m) ℝ} {C : Matrix (Fin p) (Fin N) ℝ} (D : Matrix (Fin p) (Fin m) ℝ)
    {σ : Fin N → ℝ} (h : Bal A B C σ) (σ0 : ℝ) (hσ0 : 0 ≤ σ0)
    (hconst : ∀ a : Fin N, k ≤ (a : ℕ) → σ a = σ0) (s : ℂ) (hs : star s = -s)
    (hM : IsUnit (s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A).det)
    (hMk : IsUnit (s • (1 : Matrix (Fin k) (Fin k) ℂ) - cplx (truncA k hk A)).det) :
    ‖transferFn A B C D s - transferFn (truncA k hk A) (truncB k hk B) (truncC k hk C) D s‖
      ≤ 2 * σ0 := by
  apply norm_le_of_mulVec _ _ (by positivity)
  intro u
  simp only [transferFn]
  set M := s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx A with hMdef
  set Mk := s • (1 : Matrix (Fin k) (Fin k) ℂ) - cplx (truncA k hk A) with hMkdef
  have hMk' : Mk = M.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext a b
    simp [hMdef, hMkdef, Matrix.one_apply, truncA, cplx, Fin.ext_iff]
  set x := M⁻¹ *ᵥ (cplx B *ᵥ u) with hxdef
  have hx : M *ᵥ x = cplx B *ᵥ u := by
    rw [hxdef, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  set xk := Mk⁻¹ *ᵥ (cplx (truncB k hk B) *ᵥ u) with hxkdef
  have hxk : Mk *ᵥ xk = cplx (truncB k hk B) *ᵥ u := by
    rw [hxkdef, mulVec_mulVec, mul_nonsing_inv _ hMk, one_mulVec]
  set y : Fin N → ℂ := x - pad xk with hydef
  have hdiff : (cplx C * M⁻¹ * cplx B + cplx D -
      (cplx (truncC k hk C) * Mk⁻¹ * cplx (truncB k hk B) + cplx D)) *ᵥ u = cplx C *ᵥ y := by
    rw [add_sub_add_right_eq_sub, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, hydef, mulVec_sub, mulVec_pad hk]
    rfl
  rw [hdiff]
  have hMy : ∀ a : Fin N, (a : ℕ) < k → (M *ᵥ y) a = 0 := by
    intro a ha
    rw [castLE_mk hk a ha, hydef, mulVec_sub, Pi.sub_apply, hx, pad_sq hk, ← hMk', hxk, sub_eq_zero]
    rfl
  set py : Fin N → ℂ := fun a => if k ≤ (a : ℕ) then y a else 0 with hpydef
  set r : Fin k → ℂ := fun b => (Mᴴ *ᵥ py) (Fin.castLE hk b) with hrdef
  have hMkH : IsUnit (Mkᴴ).det := by rw [det_conjTranspose]; exact hMk.star
  set w := (Mkᴴ)⁻¹ *ᵥ r with hwdef
  have hw : Mkᴴ *ᵥ w = r := by
    rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ hMkH, one_mulVec]
  set z : Fin N → ℂ := py - pad w with hzdef
  have hMz : ∀ a : Fin N, (a : ℕ) < k → (Mᴴ *ᵥ z) a = 0 := by
    intro a ha
    have e1 : Mᴴ.submatrix (Fin.castLE hk) (Fin.castLE hk) = Mkᴴ := by
      rw [hMk', conjTranspose_submatrix]
    rw [castLE_mk hk a ha, hzdef, mulVec_sub, Pi.sub_apply, pad_sq hk, e1, hw, hrdef, sub_self]
  have hzy : ∀ a : Fin N, k ≤ (a : ℕ) → z a = y a := by
    intro a ha
    simp [hzdef, hpydef, ha, pad_ge w a ha]
  set Q := star y ⬝ᵥ (M *ᵥ y) with hQ
  have hX : star (cplx C *ᵥ y) ⬝ᵥ (cplx C *ᵥ y) = σ0 * (star Q + Q) := by
    rw [L2 h s hs y y, ← hMdef, Z1 σ σ0 hconst _ _ hMy, Z2 σ σ0 hconst _ _ hMy,
      star_dotProduct (M *ᵥ y) y]
    ring
  have hzz : star z ⬝ᵥ (Mᴴ *ᵥ z) = star Q := by
    rw [Z3 _ y z hMz hzy, dot_ct M y z, Z3' _ y z hMy hzy, star_dotProduct (M *ᵥ y) y]
  have hV : star ((cplx B)ᴴ *ᵥ z) ⬝ᵥ ((cplx B)ᴴ *ᵥ z) = σ0 * (Q + star Q) := by
    rw [L1 h s hs z z, ← hMdef, Z1 σ σ0 hconst _ _ hMz, Z2 σ σ0 hconst _ _ hMz,
      star_dotProduct (Mᴴ *ᵥ z) z, hzz, star_star]
    ring
  have hVU : star ((cplx B)ᴴ *ᵥ z) ⬝ᵥ u = Q := by
    have hxy : x = y + pad xk := by rw [hydef, sub_add_cancel]
    rw [← dot_m (cplx B) z u, ← hx, hxy, mulVec_add, dotProduct_add, Z3 _ y z hMy hzy,
      dot_m M z (pad xk), Z4 _ xk hMz, add_zero]
  have hnn := dot_self_re_nonneg ((cplx B)ᴴ *ᵥ z - ((2 * σ0 : ℝ) : ℂ) • u)
  rw [expand_re, hV, hVU] at hnn
  rw [hX]
  have hU := dot_self_re_nonneg u
  have e3 : (σ0 * (Q + star Q) : ℂ).re = 2 * σ0 * Q.re := by
    simp [Complex.mul_re]; ring
  have e4 : (σ0 * (star Q + Q) : ℂ).re = 2 * σ0 * Q.re := by
    simp [Complex.mul_re]; ring
  rw [e3] at hnn
  rw [e4]
  nlinarith


lemma unit_of_hurwitz {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ} (hX : IsHurwitz X) (s : ℂ)
    (hs : s.re = 0) : IsUnit (s • (1 : Matrix (Fin N) (Fin N) ℂ) - cplx X).det := by
  have h1 : s ∉ spectrum ℂ (cplx X) := fun h => by have := hX s h; linarith
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at h1
  exact h1

lemma eb_nonneg {N : ℕ} (σ : Fin N → ℝ) (hpos : ∀ a, 0 < σ a) (k : ℕ) : 0 ≤ errorBound σ k := by
  unfold errorBound
  have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => k ≤ (i : ℕ)), σ i :=
    Finset.sum_nonneg (fun i _ => (hpos i).le)
  linarith

lemma eb_step {N : ℕ} (σ : Fin N → ℝ) (hpos : ∀ a, 0 < σ a) (k j : ℕ) (hkj : k < j) (hkN : k < N) :
    errorBound σ j + 2 * σ ⟨k, hkN⟩ ≤ errorBound σ k := by
  unfold errorBound
  have : σ ⟨k, hkN⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin N => j ≤ (i : ℕ)), σ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => k ≤ (i : ℕ)), σ i := by
    rw [← Finset.sum_insert (s := Finset.univ.filter (fun i : Fin N => j ≤ (i : ℕ)))
      (a := ⟨k, hkN⟩) (by simp; omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi
      · exact le_refl _
      · omega
    · intro i _ _; exact (hpos i).le
  linarith

lemma trunc_self {N m p : ℕ} (h : N ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) :
    truncA N h A = A ∧ truncB N h B = B ∧ truncC N h C = C :=
  ⟨by ext a b; rfl, by ext a b; rfl, by ext a b; rfl⟩

lemma chain {N m p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin N) ℝ} (D : Matrix (Fin p) (Fin m) ℝ) {σ : Fin N → ℝ}
    (h : Bal A B C σ) (hpos : ∀ a, 0 < σ a) (hanti : Antitone σ) (hH : IsHurwitz A) (s : ℂ)
    (hs : star s = -s) (hs0 : s.re = 0) :
    ∀ d k (hk : k ≤ N), N - k = d → (∀ a b : Fin N, (a : ℕ) < k → k ≤ (b : ℕ) → σ b < σ a) →
      ‖transferFn A B C D s - transferFn (truncA k hk A) (truncB k hk B) (truncC k hk C) D s‖
        ≤ errorBound σ k := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k hk hd hgapk
  rcases eq_or_lt_of_le hk with hkN | hkN
  · subst hkN
    obtain ⟨e1, e2, e3⟩ := trunc_self hk A B C
    rw [e1, e2, e3, sub_self, norm_zero]
    exact eb_nonneg σ hpos _
  · set sk := σ ⟨k, hkN⟩ with hsk
    have hex : ∃ j, k < j ∧ j ≤ N ∧ ∀ b : Fin N, j ≤ (b : ℕ) → σ b < sk :=
      ⟨N, hkN, le_refl _, fun b hb => absurd b.2 (by omega)⟩
    classical
    set j := Nat.find hex with hjdef
    obtain ⟨hkj, hjN, hjlt⟩ := Nat.find_spec hex
    have hconst : ∀ a : Fin N, k ≤ (a : ℕ) → (a : ℕ) < j → σ a = sk := by
      intro a hka haj
      have hle : σ a ≤ sk := hanti (show (⟨k, hkN⟩ : Fin N) ≤ a from hka)
      by_contra hne
      have hlt : σ a < sk := lt_of_le_of_ne hle hne
      have hka' : k < (a : ℕ) := by
        rcases eq_or_lt_of_le hka with h1 | h1
        · exfalso; apply hne; rw [hsk]; congr 1; exact Fin.ext h1.symm
        · exact h1
      have := Nat.find_min hex haj
      apply this
      refine ⟨hka', a.2.le, fun b hb => lt_of_le_of_lt (hanti (show a ≤ b from hb)) hlt⟩
    have hgapj : ∀ a b : Fin N, (a : ℕ) < j → j ≤ (b : ℕ) → σ b < σ a := by
      intro a b ha hb
      have h1 := hjlt b hb
      have h2 : sk ≤ σ a := by
        by_cases hak : (a : ℕ) ≤ k
        · exact hanti (show a ≤ (⟨k, hkN⟩ : Fin N) from hak)
        · exact (hconst a (by omega) ha).ge
      linarith
    have ih' := ih (N - j) (by omega) j hjN rfl hgapj
    have hbj := bal_trunc hjN h
    have hHj := stab hjN h hpos hH hgapj
    have hHk := stab hk h hpos hH hgapk
    have hstep := one_step (Nat.le_of_lt hkj) (A := truncA j hjN A) (B := truncB j hjN B)
      (C := truncC j hjN C) D hbj sk (hpos _).le
      (fun a ha => hconst (Fin.castLE hjN a) ha a.2) s hs (unit_of_hurwitz hHj s hs0)
      (unit_of_hurwitz hHk s hs0)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (transferFn A B C D s) (transferFn (truncA j hjN A) (truncB j hjN B) (truncC j hjN C) D s)
      (transferFn (truncA k hk A) (truncB k hk B) (truncC k hk C) D s)
    have heb := eb_step σ hpos k j hkj hkN
    have hstep' : ‖transferFn (truncA j hjN A) (truncB j hjN B) (truncC j hjN C) D s -
        transferFn (truncA k hk A) (truncB k hk B) (truncC k hk C) D s‖ ≤ 2 * sk := hstep
    linarith


lemma bal_of {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P Q T : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hP : A * P + P * Aᵀ + B * Bᵀ = 0) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) (hT : IsUnit T)
    (hTP : T * P * Tᵀ = diagonal σ) (hTQ : (T⁻¹)ᵀ * Q * T⁻¹ = diagonal σ) :
    Bal (T * A * T⁻¹) (T * B) (C * T⁻¹) σ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have hTi : T⁻¹ * T = 1 := nonsing_inv_mul T hdet
  have hTt : Tᵀ * (T⁻¹)ᵀ = 1 := by rw [← transpose_mul, hTi, transpose_one]
  constructor
  · have e1 : T * A * T⁻¹ * (T * P * Tᵀ) = T * (A * P) * Tᵀ := by
      calc _ = T * A * (T⁻¹ * T) * P * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hTi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e2 : T * P * Tᵀ * (T * A * T⁻¹)ᵀ = T * (P * Aᵀ) * Tᵀ := by
      rw [transpose_mul, transpose_mul]
      calc _ = T * P * (Tᵀ * (T⁻¹)ᵀ) * Aᵀ * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hTt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e3 : T * B * (T * B)ᵀ = T * (B * Bᵀ) * Tᵀ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← hTP, e1, e2, e3, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
      hP, Matrix.mul_zero, Matrix.zero_mul]
  · have f1 : (T * A * T⁻¹)ᵀ * ((T⁻¹)ᵀ * Q * T⁻¹) = (T⁻¹)ᵀ * (Aᵀ * Q) * T⁻¹ := by
      rw [transpose_mul, transpose_mul]
      calc _ = (T⁻¹)ᵀ * Aᵀ * (Tᵀ * (T⁻¹)ᵀ) * Q * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hTt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have f2 : (T⁻¹)ᵀ * Q * T⁻¹ * (T * A * T⁻¹) = (T⁻¹)ᵀ * (Q * A) * T⁻¹ := by
      calc _ = (T⁻¹)ᵀ * Q * (T⁻¹ * T) * A * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hTi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have f3 : (C * T⁻¹)ᵀ * (C * T⁻¹) = (T⁻¹)ᵀ * (Cᵀ * C) * T⁻¹ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← hTQ, f1, f2, f3, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
      hQ, Matrix.mul_zero, Matrix.zero_mul]

lemma hurwitz_sim {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T) (hA : IsHurwitz A) :
    IsHurwitz (T * A * T⁻¹) := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have hTi : T⁻¹ * T = 1 := nonsing_inv_mul T hdet
  have hTT : T * T⁻¹ = 1 := mul_nonsing_inv T hdet
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff _ _).1 hμ
  apply hA μ
  rw [mem_spectrum_iff]
  refine ⟨cplx T⁻¹ *ᵥ v, ?_, ?_⟩
  · intro h0
    apply hv0
    have : cplx (T * T⁻¹) *ᵥ v = cplx T *ᵥ (cplx T⁻¹ *ᵥ v) := by rw [cplx_mul, mulVec_mulVec]
    rw [hTT, cplx_one, one_mulVec, h0, mulVec_zero] at this
    exact this
  · have hAT : T⁻¹ * (T * A * T⁻¹) = A * T⁻¹ := by
      calc _ = (T⁻¹ * T) * A * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hTi, Matrix.one_mul]
    calc cplx A *ᵥ (cplx T⁻¹ *ᵥ v) = cplx (A * T⁻¹) *ᵥ v := by rw [cplx_mul, mulVec_mulVec]
      _ = cplx T⁻¹ *ᵥ (cplx (T * A * T⁻¹) *ᵥ v) := by rw [← hAT, cplx_mul, mulVec_mulVec]
      _ = μ • (cplx T⁻¹ *ᵥ v) := by rw [hv, mulVec_smul]

lemma transfer_sim {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : IsUnit T) (s : ℂ) :
    transferFn (T * A * T⁻¹) (T * B) (C * T⁻¹) D s = transferFn A B C D s := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  have hTi : cplx T⁻¹ * cplx T = 1 := by rw [← cplx_mul, nonsing_inv_mul T hdet, cplx_one]
  have hTT : cplx T * cplx T⁻¹ = 1 := by rw [← cplx_mul, mul_nonsing_inv T hdet, cplx_one]
  have iTi : (cplx T⁻¹)⁻¹ = cplx T := Matrix.inv_eq_left_inv hTT
  have iT : (cplx T)⁻¹ = cplx T⁻¹ := Matrix.inv_eq_left_inv hTi
  have hsim : s • (1 : Matrix (Fin n) (Fin n) ℂ) - cplx (T * A * T⁻¹) =
      cplx T * (s • 1 - cplx A) * cplx T⁻¹ := by
    rw [cplx_mul, cplx_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hTT]
  have hinv : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - cplx (T * A * T⁻¹))⁻¹ =
      cplx T * (s • 1 - cplx A)⁻¹ * cplx T⁻¹ := by
    rw [hsim, Matrix.mul_inv_rev, Matrix.mul_inv_rev, iTi, iT, Matrix.mul_assoc]
  have hc : ∀ {q : ℕ} (Y : Matrix (Fin n) (Fin q) ℂ), cplx T⁻¹ * (cplx T * Y) = Y := by
    intro q Y; rw [← Matrix.mul_assoc, hTi, Matrix.one_mul]
  unfold transferFn
  rw [hinv, cplx_mul, cplx_mul]
  simp only [Matrix.mul_assoc, hc]

end OMA.W3017d

open OMA.W3017d OMA.S_mo_177441 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_177441.main := by
  intro n m p A B C D P Q T σ r hr hH hP hQ hT hTP hTQ hanti hpos hgap
  have hbal := bal_of A B C P Q T σ hP hQ hT hTP hTQ
  have hHb := hurwitz_sim A T hT hH
  refine ⟨stab hr hbal hpos hHb hgap, fun ω => ?_⟩
  have hs : star ((ω : ℂ) * Complex.I) = -((ω : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have hs0 : ((ω : ℂ) * Complex.I).re = 0 := by simp
  rw [← transfer_sim A B C D T hT]
  exact chain D hbal hpos hanti hHb _ hs hs0 (n - r) r hr rfl hgap
