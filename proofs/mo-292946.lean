import OMAStatements.S_mo_292946
import Mathlib

namespace OMA.P292946

open Matrix

theorem quad_diag {n : ℕ} (c : Fin n → ℝ) (y : Fin n → ℂ) :
    star y ⬝ᵥ (diagonal (fun i => (c i : ℂ)) *ᵥ y) = ((∑ i, c i * Complex.normSq (y i) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

theorem nec {n p : ℕ} (a : Fin n → ℝ) (b : Fin p → ℝ) (Z : Matrix (Fin n) (Fin p) ℂ)
    (h : Zᴴ * diagonal (fun i => (a i : ℂ)) * Z = diagonal (fun j => (b j : ℂ))) :
    (Finset.univ.filter fun j => 0 < b j).card ≤ (Finset.univ.filter fun i => 0 < a i).card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  let ext : ({j // 0 < b j} → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
    { toFun := fun z j => if hj : 0 < b j then z ⟨j, hj⟩ else 0
      map_add' := by
        intro z w; funext j; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := by
        intro t z; funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let f : ({j // 0 < b j} → ℂ) →ₗ[ℂ] ({i // 0 < a i} → ℂ) :=
    (LinearMap.pi fun i : {i // 0 < a i} => LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i.1)
      ∘ₗ (Matrix.mulVecLin Z) ∘ₗ ext
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    exact hlt
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  set w := ext z with hw
  set y := Z *ᵥ w with hy
  have hyz : ∀ i, 0 < a i → y i = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.mp hz) ⟨i, hi⟩
    simpa [f] using this
  have key : star w ⬝ᵥ ((Zᴴ * diagonal (fun i => (a i : ℂ)) * Z) *ᵥ w)
      = star y ⬝ᵥ (diagonal (fun i => (a i : ℂ)) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  rw [h, quad_diag, quad_diag] at key
  have key' := Complex.ofReal_injective key
  have h1 : ∑ i, a i * Complex.normSq (y i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < a i
    · rw [hyz i hi]; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (Complex.normSq_nonneg _)
  have h2 : 0 < ∑ j, b j * Complex.normSq (w j) := by
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hz0
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : 0 < b j
      · exact mul_nonneg hj.le (Complex.normSq_nonneg _)
      · have : w j = 0 := by simp [hw, ext, hj]
        rw [this]; simp
    · refine ⟨j0.1, Finset.mem_univ _, ?_⟩
      have : w j0.1 = z j0 := by simp [hw, ext, j0.2]
      rw [this]
      exact mul_pos j0.2 (Complex.normSq_pos.mpr hj0)
  linarith

end OMA.P292946

namespace OMA.P292946

open Matrix

theorem suff {n p : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (b : Fin p → ℝ)
    (h1 : (Finset.univ.filter fun j => 0 < b j).card ≤ (Finset.univ.filter fun i => 0 < a i).card)
    (h2 : (Finset.univ.filter fun j => b j < 0).card ≤ (Finset.univ.filter fun i => a i < 0).card) :
    ∃ Z : Matrix (Fin n) (Fin p) ℂ,
      Zᴴ * diagonal (fun i => (a i : ℂ)) * Z = diagonal (fun j => (b j : ℂ)) := by
  classical
  obtain ⟨σp⟩ : Nonempty ({j // 0 < b j} ↪ {i // 0 < a i}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h1)
  obtain ⟨σn⟩ : Nonempty ({j // b j < 0} ↪ {i // a i < 0}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h2)
  let τ : Fin p → Fin n := fun j =>
    if hj : 0 < b j then (σp ⟨j, hj⟩).1 else if hj' : b j < 0 then (σn ⟨j, hj'⟩).1 else ⟨0, hn⟩
  have hsign : ∀ j, b j ≠ 0 → 0 < b j / a (τ j) := by
    intro j hj
    by_cases hp : 0 < b j
    · have : τ j = (σp ⟨j, hp⟩).1 := by simp [τ, hp]
      rw [this]; exact div_pos hp (σp ⟨j, hp⟩).2
    · have hq : b j < 0 := lt_of_le_of_ne (not_lt.mp hp) hj
      have : τ j = (σn ⟨j, hq⟩).1 := by simp [τ, hp, hq]
      rw [this]; exact div_pos_of_neg_of_neg hq (σn ⟨j, hq⟩).2
  have hinj : ∀ j k, b j ≠ 0 → b k ≠ 0 → τ j = τ k → j = k := by
    intro j k hj hk he
    have sj := hsign j hj
    have sk := hsign k hk
    by_cases hpj : 0 < b j <;> by_cases hpk : 0 < b k
    · have e1 : τ j = (σp ⟨j, hpj⟩).1 := by simp [τ, hpj]
      have e2 : τ k = (σp ⟨k, hpk⟩).1 := by simp [τ, hpk]
      rw [e1, e2] at he
      have := σp.injective (Subtype.ext he)
      exact congrArg Subtype.val this
    · exfalso
      have hqk : b k < 0 := lt_of_le_of_ne (not_lt.mp hpk) hk
      have : 0 < a (τ k) := by rw [← he]; exact (div_pos_iff_of_pos_left hpj).mp sj
      have : a (τ k) < 0 := by
        rcases div_pos_iff.mp sk with h | h
        · linarith [h.1]
        · exact h.2
      linarith
    · exfalso
      have hqj : b j < 0 := lt_of_le_of_ne (not_lt.mp hpj) hj
      have : 0 < a (τ j) := by rw [he]; exact (div_pos_iff_of_pos_left hpk).mp sk
      have : a (τ j) < 0 := by
        rcases div_pos_iff.mp sj with h | h
        · linarith [h.1]
        · exact h.2
      linarith
    · have hqj : b j < 0 := lt_of_le_of_ne (not_lt.mp hpj) hj
      have hqk : b k < 0 := lt_of_le_of_ne (not_lt.mp hpk) hk
      have e1 : τ j = (σn ⟨j, hqj⟩).1 := by simp [τ, hpj, hqj]
      have e2 : τ k = (σn ⟨k, hqk⟩).1 := by simp [τ, hpk, hqk]
      rw [e1, e2] at he
      have := σn.injective (Subtype.ext he)
      exact congrArg Subtype.val this
  let c : Fin p → ℝ := fun j => Real.sqrt (b j / a (τ j))
  have hc : ∀ j, b j ≠ 0 → c j * a (τ j) * c j = b j := by
    intro j hj
    have s := hsign j hj
    have ha : a (τ j) ≠ 0 := by
      intro h0; rw [h0, div_zero] at s; exact lt_irrefl _ s
    have : c j * c j = b j / a (τ j) := Real.mul_self_sqrt s.le
    calc c j * a (τ j) * c j = (c j * c j) * a (τ j) := by ring
      _ = b j := by rw [this]; field_simp
  refine ⟨Matrix.of fun i k => if i = τ k ∧ b k ≠ 0 then (c k : ℂ) else 0, ?_⟩
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ k)]
  · rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    by_cases hjk : j = k
    · subst hjk
      by_cases hb : b j = 0
      · simp [hb]
      · simp only [diagonal_apply_eq, Matrix.of_apply, ne_eq, hb, not_false_eq_true, and_self,
          if_true, Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast hc j hb
    · rw [diagonal_apply_ne _ hjk]
      by_cases hbk : b k = 0
      · simp [hbk]
      by_cases hbj : b j = 0
      · simp [hbj]
      have hne : τ k ≠ τ j := fun he => hjk (hinj j k hbj hbk he.symm)
      simp [hne]
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

end OMA.P292946

namespace OMA.P292946

open Matrix

theorem diag_form {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian) :
    ∃ U Us : Matrix (Fin m) (Fin m) ℂ, Us * U = 1 ∧ U * Us = 1 ∧ Uᴴ = Us ∧
      Us * A * U = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ),
    star (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ),
    Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, rfl, ?_⟩
  have := hA.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this

end OMA.P292946

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_292946.main := by
  intro n p hpn A B hA hB
  obtain ⟨U, Us, hU1, hU2, hUh, hDA⟩ := OMA.P292946.diag_form A hA
  obtain ⟨V, Vs, hV1, hV2, hVh, hDB⟩ := OMA.P292946.diag_form B hB
  have hUs : Usᴴ = U := by rw [← hUh, conjTranspose_conjTranspose]
  have hVs : Vsᴴ = V := by rw [← hVh, conjTranspose_conjTranspose]
  have cU : ∀ {k : ℕ} (Y : Matrix (Fin n) (Fin k) ℂ), U * (Us * Y) = Y := by
    intro k Y; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have cV : ∀ {k : ℕ} (Y : Matrix (Fin p) (Fin k) ℂ), V * (Vs * Y) = Y := by
    intro k Y; rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have cU' : ∀ {k : ℕ} (Y : Matrix (Fin n) (Fin k) ℂ), Us * (U * Y) = Y := by
    intro k Y; rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have cV' : ∀ {k : ℕ} (Y : Matrix (Fin p) (Fin k) ℂ), Vs * (V * Y) = Y := by
    intro k Y; rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have hBV : B = V * (Vs * B * V) * Vs := by
    simp only [Matrix.mul_assoc, cV]
    rw [hV2, Matrix.mul_one]
  constructor
  · rintro ⟨X, hX⟩
    have hZ : (Us * X * V)ᴴ * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Us * X * V)
        = diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      rw [← hDA, ← hDB, ← hX]
      simp only [conjTranspose_mul, hUs, hVh, Matrix.mul_assoc, cU]
    refine ⟨OMA.P292946.nec _ _ _ hZ, ?_⟩
    have hZ' : (Us * X * V)ᴴ * diagonal (fun i => ((-hA.eigenvalues i : ℝ) : ℂ)) * (Us * X * V)
        = diagonal (fun j => ((-hB.eigenvalues j : ℝ) : ℂ)) := by
      have e1 : diagonal (fun i => ((-hA.eigenvalues i : ℝ) : ℂ))
          = -diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
        rw [diagonal_neg]; congr 1; funext i; push_cast; rfl
      have e2 : diagonal (fun j => ((-hB.eigenvalues j : ℝ) : ℂ))
          = -diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
        rw [diagonal_neg]; congr 1; funext i; push_cast; rfl
      rw [e1, e2, Matrix.mul_neg, Matrix.neg_mul, hZ]
    have := OMA.P292946.nec _ _ _ hZ'
    simpa only [neg_pos] using this
  · rintro ⟨h1, h2⟩
    obtain ⟨Z, hZ⟩ := OMA.P292946.suff (by omega) hA.eigenvalues hB.eigenvalues h1 h2
    refine ⟨U * Z * Vs, ?_⟩
    rw [hBV, hDB, ← hZ, ← hDA]
    simp only [conjTranspose_mul, hVs, hUh, Matrix.mul_assoc]

