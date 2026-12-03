import OMAStatements.S_mo_309135
import Mathlib

namespace OMA.W296

open Matrix Module

def T (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  add_mem' := by
    intro a b ha hb i j h
    simp [ha i j h, hb i j h]
  zero_mem' := by
    intro i j h
    rfl
  smul_mem' := by
    intro c a ha i j h
    simp [ha i j h]

def S (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | ∀ i j, A i j = A j i}
  add_mem' := by
    intro a b ha hb i j
    simp [ha i j, hb i j]
  zero_mem' := by
    intro i j
    rfl
  smul_mem' := by
    intro c a ha i j
    simp [ha i j]

noncomputable def Teq (n : ℕ) : T n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  invFun f := ⟨fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0, by
    intro i j h
    simp [not_lt.2 h]⟩
  map_add' a b := by
    ext p
    simp
  map_smul' c a := by
    ext p
    simp
  left_inv A := by
    ext i j
    by_cases h : i < j
    · simp [h]
    · simp [h, A.2 i j (not_lt.1 h)]
  right_inv f := by
    ext p
    simp [p.2]

lemma finrank_T (n : ℕ) : finrank ℝ (T n) = n.choose 2 := by
  rw [(Teq n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin]

lemma S_inf_T (n : ℕ) : S n ⊓ T n = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨hS, hT⟩
  rw [Submodule.mem_bot]
  ext i j
  rcases le_total j i with h | h
  · exact hT i j h
  · rw [hS i j]
    exact hT j i h

lemma S_sup_T (n : ℕ) : S n ⊔ T n = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then A i j else A j i
  have hB : B ∈ S n := by
    intro i j
    simp only [B]
    rcases lt_trichotomy i j with h | h | h
    · simp [not_le.2 h, h.le]
    · subst h
      simp
    · simp [not_le.2 h, h.le]
  have hC : A - B ∈ T n := by
    intro i j h
    show A i j - B i j = 0
    simp [B, h]
  have : A = B + (A - B) := by abel
  rw [this]
  exact Submodule.add_mem_sup hB hC

lemma finrank_S (n : ℕ) : finrank ℝ (S n) = (n + 1).choose 2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S n) (T n)
  rw [S_sup_T, S_inf_T, finrank_bot, finrank_top, Module.finrank_matrix, finrank_T,
    Module.finrank_self, Fintype.card_fin] at h1
  have h5 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
  rw [Nat.choose_one_right] at h5
  have h2 := Nat.choose_two_right n
  have h3 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h4 : n * n * 1 = n * (n - 1) + n := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

lemma sym_ev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S n) (hne : A ≠ 0) :
    OMA.S_mo_309135.HasNonzeroEigenvalue A := by
  set B := A.map (algebraMap ℝ ℂ) with hBdef
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [B, hA j i]
  have hBne : B ≠ 0 := by
    intro h0
    apply hne
    ext i j
    have := congrFun (congrFun h0 i) j
    simpa [B] using this
  obtain ⟨v, t, ht, hv, hBv⟩ := hB.exists_eigenvector_of_ne_zero hBne
  refine ⟨t, by exact_mod_cast ht, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv⟩⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hBv]
  ext i
  simp [Complex.real_smul]

lemma nil_ev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ T n) :
    ¬ OMA.S_mo_309135.HasNonzeroEigenvalue A := by
  rintro ⟨μ, hμ, hev⟩
  set B := A.map (algebraMap ℝ ℂ) with hBdef
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have h1 : (B - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0 := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    rw [Matrix.toLin'_apply] at this
    rw [Matrix.sub_mulVec, this, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hdet : (B - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv.2, h1⟩
  have htri : (B - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).BlockTriangular id := by
    intro i j hij
    simp [B, hA i j hij.le]
    exact Or.inr (Matrix.one_apply_ne (ne_of_gt hij))
  rw [Matrix.det_of_isUpperTriangular htri] at hdet
  rw [Finset.prod_eq_zero_iff] at hdet
  obtain ⟨i, _, hi⟩ := hdet
  simp [B, hA i i le_rfl] at hi
  exact hμ hi

theorem aux309 : ∀ n : ℕ, IsGreatest {d : ℕ | ∃ V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        (∀ A ∈ V, A ≠ 0 → OMA.S_mo_309135.HasNonzeroEigenvalue A) ∧ Module.finrank ℝ V = d}
      ((n + 1).choose 2) := by
  intro n
  constructor
  · exact ⟨S n, fun A hA hne => sym_ev A hA hne, finrank_S n⟩
  · rintro d ⟨V, hV, rfl⟩
    have hinf : V ⊓ T n = ⊥ := by
      rw [eq_bot_iff]
      rintro A ⟨hAV, hAT⟩
      rw [Submodule.mem_bot]
      by_contra hne
      exact nil_ev A hAT (hV A hAV hne)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (T n)
    have h2 := Submodule.finrank_le (V ⊔ T n)
    have h3 := finrank_S n
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (S n) (T n)
    rw [hinf, finrank_bot] at h1
    rw [S_sup_T, S_inf_T, finrank_bot, finrank_top] at h4
    omega

end OMA.W296

theorem OMA.solution : type_of% @OMA.S_mo_309135.main := OMA.W296.aux309
