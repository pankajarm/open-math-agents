import OMAStatements.S_mo_30976
import Mathlib

open Matrix in
theorem OMA.W270.mem_spec_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ S ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ S *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, h.symm⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, h.symm⟩

open Matrix in
theorem OMA.W270.dot_self_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  rcases h0.lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv

open Matrix in
theorem OMA.W270.symm_dot {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have hT : Sᵀ = S := by
    have := hS.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, ← hT, Matrix.vecMul_transpose, hT, dotProduct_comm]

open Matrix in
theorem OMA.W270.le_sSup_of_eig {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) (c : ℝ) (h : S *ᵥ v = c • v) : c ≤ sSup (spectrum ℝ S) :=
  le_csSup (Matrix.finite_real_spectrum).bddAbove ((OMA.W270.mem_spec_iff S c).2 ⟨v, hv, h⟩)

open Matrix in
theorem OMA.W270.sInf_le_of_eig {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) (c : ℝ) (h : S *ᵥ v = c • v) : sInf (spectrum ℝ S) ≤ c :=
  csInf_le (Matrix.finite_real_spectrum).bddBelow ((OMA.W270.mem_spec_iff S c).2 ⟨v, hv, h⟩)

open Matrix in
theorem OMA.W270.sSup_le_of_Q {n : ℕ} (hn : 0 < n) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsHermitian) (c : ℝ) (h : ∀ x, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    sSup (spectrum ℝ S) ≤ c := by
  refine csSup_le ⟨_, hS.eigenvalues_mem_spectrum_real ⟨0, hn⟩⟩ (fun μ hμ => ?_)
  obtain ⟨v, hv, he⟩ := (OMA.W270.mem_spec_iff S μ).1 hμ
  have h1 := h v
  rw [he, dotProduct_smul, smul_eq_mul] at h1
  have hp := OMA.W270.dot_self_pos v hv
  nlinarith

open Matrix in
theorem OMA.W270.le_sInf_of_Q {n : ℕ} (hn : 0 < n) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsHermitian) (c : ℝ) (h : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)) :
    c ≤ sInf (spectrum ℝ S) := by
  refine le_csInf ⟨_, hS.eigenvalues_mem_spectrum_real ⟨0, hn⟩⟩ (fun μ hμ => ?_)
  obtain ⟨v, hv, he⟩ := (OMA.W270.mem_spec_iff S μ).1 hμ
  have h1 := h v
  rw [he, dotProduct_smul, smul_eq_mul] at h1
  have hp := OMA.W270.dot_self_pos v hv
  nlinarith

open Matrix in
theorem OMA.W270.Q_le_sSup {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ sSup (spectrum ℝ S) * (x ⬝ᵥ x) := by
  set M := sSup (spectrum ℝ S)
  have hB : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, hS.eq]
    simp
  have hP : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro i
    obtain ⟨v, hv, he⟩ := (OMA.W270.mem_spec_iff _ _).1 (hB.eigenvalues_mem_spectrum_real i)
    have he2 : S *ᵥ v = (M - hB.eigenvalues i) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
      rw [sub_smul, ← he]; abel
    have := OMA.W270.le_sSup_of_eig S v hv _ he2
    show 0 ≤ hB.eigenvalues i
    linarith
  have := hP.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

open Matrix in
theorem OMA.W270.sInf_le_Q {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsHermitian) (x : Fin n → ℝ) :
    sInf (spectrum ℝ S) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  set M := sInf (spectrum ℝ S)
  have hB : (S - M • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, hS.eq]
    simp
  have hP : (S - M • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro i
    obtain ⟨v, hv, he⟩ := (OMA.W270.mem_spec_iff _ _).1 (hB.eigenvalues_mem_spectrum_real i)
    have he2 : S *ᵥ v = (M + hB.eigenvalues i) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
      rw [add_smul, ← he]; abel
    have := OMA.W270.sInf_le_of_eig S v hv _ he2
    show 0 ≤ hB.eigenvalues i
    linarith
  have := hP.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

open Matrix in
theorem OMA.W270.cut_mulVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a v : Fin n → ℝ) :
    OMA.S_mo_30976.cutUpdate S a *ᵥ v =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) • (S *ᵥ v -
        ((2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ v))) • (S *ᵥ a)) := by
  unfold OMA.S_mo_30976.cutUpdate
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_smul,
    smul_smul]

open Matrix in
theorem OMA.W270.cs {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (a x : Fin n → ℝ)
    (ha : a ≠ 0) : (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (a ⬝ᵥ (S *ᵥ a)) * (x ⬝ᵥ (S *ᵥ x)) := by
  have hp : 0 < a ⬝ᵥ (S *ᵥ a) := by simpa using hS.dotProduct_mulVec_pos ha
  set p := a ⬝ᵥ (S *ᵥ a)
  set b := a ⬝ᵥ (S *ᵥ x)
  set q := x ⬝ᵥ (S *ᵥ x)
  have hsym := OMA.W270.symm_dot S hS.isHermitian x a
  have h0 := hS.posSemidef.dotProduct_mulVec_nonneg (p • x - b • a)
  rw [star_trivial] at h0
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0
  rw [hsym] at h0
  have : 0 ≤ p * (p * q - b ^ 2) := by nlinarith
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_pos hp (sub_pos.mpr hc)]

open Matrix in
theorem OMA.W270.step {n : ℕ} (hn : 2 ≤ n) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (a : Fin n → ℝ) (ha : a ≠ 0) :
    (OMA.S_mo_30976.cutUpdate S a).PosDef ∧
    (∀ x, x ⬝ᵥ (OMA.S_mo_30976.cutUpdate S a *ᵥ x) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (x ⬝ᵥ (S *ᵥ x))) ∧
    (∀ x, ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (OMA.S_mo_30976.cutUpdate S a *ᵥ x)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < a ⬝ᵥ (S *ᵥ a) := by simpa using hS.dotProduct_mulVec_pos ha
  have hC : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have ht : 2 / ((n : ℝ) + 1) = 1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    field_simp; ring
  have hr : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by apply div_pos <;> linarith
  have hr1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hQ : ∀ x, x ⬝ᵥ (OMA.S_mo_30976.cutUpdate S a *ᵥ x) =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (x ⬝ᵥ (S *ᵥ x) -
        (1 - ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a))) := by
    intro x
    rw [OMA.W270.cut_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul,
      OMA.W270.symm_dot S hS.isHermitian x a, ht, smul_eq_mul, smul_eq_mul]
    congr 1
    field_simp
  have hup : ∀ x, x ⬝ᵥ (OMA.S_mo_30976.cutUpdate S a *ᵥ x) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (x ⬝ᵥ (S *ᵥ x)) := by
    intro x
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have : 0 ≤ (1 - ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) := by
      apply div_nonneg _ hp.le
      apply mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hlo : ∀ x, ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (OMA.S_mo_30976.cutUpdate S a *ᵥ x) := by
    intro x
    rw [hQ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hcs := OMA.W270.cs S hS a x ha
    have : (1 - ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) ≤
        (1 - ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (x ⬝ᵥ (S *ᵥ x)) := by
      rw [div_le_iff₀ hp]
      have := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) by linarith)
      nlinarith
    linarith
  refine ⟨?_, hup, hlo⟩
  have hherm : (OMA.S_mo_30976.cutUpdate S a).IsHermitian := by
    have hT : Sᴴ = S := hS.isHermitian.eq
    unfold Matrix.IsHermitian OMA.S_mo_30976.cutUpdate
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT, Matrix.conjTranspose_vecMulVec]
    simp [Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm (fun x hx => ?_)
  rw [star_trivial]
  have h1 := hlo x
  have h2 : 0 < x ⬝ᵥ (S *ᵥ x) := by simpa using hS.dotProduct_mulVec_pos hx
  have : 0 < ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      (x ⬝ᵥ (S *ᵥ x)) := by positivity
  linarith

open Matrix in
theorem OMA.W270.sInf_pos {n : ℕ} (hn : 0 < n) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    0 < sInf (spectrum ℝ S) ∧ sInf (spectrum ℝ S) ≤ sSup (spectrum ℝ S) := by
  have hne : (spectrum ℝ S).Nonempty := ⟨_, hS.isHermitian.eigenvalues_mem_spectrum_real ⟨0, hn⟩⟩
  have hfin : (spectrum ℝ S).Finite := Matrix.finite_real_spectrum
  refine ⟨?_, le_trans (csInf_le hfin.bddBelow hne.some_mem) (le_csSup hfin.bddAbove hne.some_mem)⟩
  obtain ⟨v, hv, he⟩ := (OMA.W270.mem_spec_iff S _).1 (hne.csInf_mem hfin)
  have h1 : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa using hS.dotProduct_mulVec_pos hv
  rw [he, dotProduct_smul, smul_eq_mul] at h1
  have hp := OMA.W270.dot_self_pos v hv
  exact pos_of_mul_pos_left h1 hp.le

open Matrix in
theorem OMA.W270.step2 {n : ℕ} (hn : 2 ≤ n) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (a : Fin n → ℝ) (ha : a ≠ 0) :
    (OMA.S_mo_30976.cutUpdate S a).PosDef ∧
    OMA.S_mo_30976.condNum (OMA.S_mo_30976.cutUpdate S a) ≤
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) * OMA.S_mo_30976.condNum S := by
  obtain ⟨hP, hup, hlo⟩ := OMA.W270.step hn S hS a ha
  refine ⟨hP, ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by apply div_pos <;> linarith
  obtain ⟨hm, hmM⟩ := OMA.W270.sInf_pos hn0 S hS
  set C := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  set ρ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  set M := sSup (spectrum ℝ S)
  set m := sInf (spectrum ℝ S)
  have h1 : sSup (spectrum ℝ (OMA.S_mo_30976.cutUpdate S a)) ≤ C * M := by
    apply OMA.W270.sSup_le_of_Q hn0 _ hP.isHermitian
    intro x
    have := OMA.W270.Q_le_sSup S hS.isHermitian x
    have := hup x
    have : C * (x ⬝ᵥ (S *ᵥ x)) ≤ C * (M * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    linarith
  have h2 : C * ρ * m ≤ sInf (spectrum ℝ (OMA.S_mo_30976.cutUpdate S a)) := by
    apply OMA.W270.le_sInf_of_Q hn0 _ hP.isHermitian
    intro x
    have := OMA.W270.sInf_le_Q S hS.isHermitian x
    have := hlo x
    have : C * ρ * (m * (x ⬝ᵥ x)) ≤ C * ρ * (x ⬝ᵥ (S *ᵥ x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  unfold OMA.S_mo_30976.condNum
  calc sSup (spectrum ℝ (OMA.S_mo_30976.cutUpdate S a)) /
        sInf (spectrum ℝ (OMA.S_mo_30976.cutUpdate S a)) ≤ (C * M) / (C * ρ * m) :=
        div_le_div₀ (mul_nonneg hC.le (by linarith)) h1 (by positivity) h2
    _ = (((n : ℝ) + 1) / ((n : ℝ) - 1)) * (M / m) := by
        have : ((n : ℝ) - 1) ≠ 0 := by linarith
        have : ((n : ℝ) + 1) ≠ 0 := by linarith
        simp only [ρ]
        field_simp

open Matrix in
theorem OMA.W270.part1 {n : ℕ} (hn : 2 ≤ n) (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS : S₀.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (OMA.S_mo_30976.shape S₀ a k).PosDef ∧
    OMA.S_mo_30976.condNum (OMA.S_mo_30976.shape S₀ a k) ≤
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * OMA.S_mo_30976.condNum S₀ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction k with
  | zero => simpa [OMA.S_mo_30976.shape] using hS
  | succ k ih =>
    obtain ⟨hP, hc⟩ := OMA.W270.step2 hn _ ih.1 (a k) (ha k)
    refine ⟨hP, ?_⟩
    have hr : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by apply div_nonneg <;> linarith
    calc _ ≤ _ := hc
      _ ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
          ((((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * OMA.S_mo_30976.condNum S₀) :=
          mul_le_mul_of_nonneg_left ih.2 hr
      _ = _ := by ring

open Matrix in
theorem OMA.W270.eig2 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : a ≠ 0) (k : ℕ) :
    OMA.S_mo_30976.shape 1 (fun _ => a) k *ᵥ a =
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ k • a ∧
    ∀ w, a ⬝ᵥ w = 0 → OMA.S_mo_30976.shape 1 (fun _ => a) k *ᵥ w =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k • w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by apply div_pos <;> linarith
  have ht : 2 / ((n : ℝ) + 1) = 1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    field_simp; ring
  have hA := OMA.W270.dot_self_pos a ha
  induction k with
  | zero => simp [OMA.S_mo_30976.shape]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [OMA.S_mo_30976.shape]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [OMA.W270.cut_mulVec, h1, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (by positivity),
        ht, pow_succ]
      module
    · rw [OMA.W270.cut_mulVec, h2 w hw, dotProduct_smul, hw, smul_zero, mul_zero, zero_smul,
        sub_zero, smul_smul]
      congr 1
      ring

open Matrix in
theorem OMA.W270.part2 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : a ≠ 0) (k : ℕ) :
    OMA.S_mo_30976.condNum (OMA.S_mo_30976.shape 1 (fun _ => a) k) =
      (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hC : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by apply div_pos <;> linarith
  have hr1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := OMA.W270.eig2 hn a ha k
  have hP := (OMA.W270.part1 hn 1 Matrix.PosDef.one (fun _ => a) (fun _ => ha) k).1
  set T := OMA.S_mo_30976.shape 1 (fun _ => a) k
  set C := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  set ρ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have hA := OMA.W270.dot_self_pos a ha
  have hμ : 0 < (C * ρ) ^ k := by positivity
  have hμν : (C * ρ) ^ k ≤ C ^ k := by
    rw [mul_pow]
    have : ρ ^ k ≤ 1 := pow_le_one₀ hr.le hr1
    have : 0 < C ^ k := by positivity
    nlinarith
  have quad : ∀ x : Fin n → ℝ, (C * ρ) ^ k * (x ⬝ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x) ∧
      x ⬝ᵥ (T *ᵥ x) ≤ C ^ k * (x ⬝ᵥ x) := by
    intro x
    set α := (a ⬝ᵥ x) / (a ⬝ᵥ a)
    have haw : a ⬝ᵥ (x - α • a) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simp only [α]
      field_simp
      ring
    have hwa : (x - α • a) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact haw
    have hx : x = α • a + (x - α • a) := by abel
    have hW : 0 ≤ (x - α • a) ⬝ᵥ (x - α • a) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    clear_value α
    generalize x - α • a = w at haw hwa hx hW
    subst hx
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2 w haw]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      haw, hwa]
    constructor <;> nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg α) hA.le]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := exists_ne i
  set w0 : Fin n → ℝ := Pi.single j (a i) - Pi.single i (a j)
  have hw0 : a ⬝ᵥ w0 = 0 := by
    simp only [w0, dotProduct_sub, dotProduct_single]
    ring
  have hw0ne : w0 ≠ 0 := by
    intro h
    have := congrFun h j
    simp [w0, hj] at this
    exact hi this
  have hsup : sSup (spectrum ℝ T) = C ^ k :=
    le_antisymm (OMA.W270.sSup_le_of_Q hn0 T hP.isHermitian _ (fun x => (quad x).2))
      (OMA.W270.le_sSup_of_eig T w0 hw0ne _ (h2 w0 hw0))
  have hinf : sInf (spectrum ℝ T) = (C * ρ) ^ k :=
    le_antisymm (OMA.W270.sInf_le_of_eig T a ha _ h1)
      (OMA.W270.le_sInf_of_Q hn0 T hP.isHermitian _ (fun x => (quad x).1))
  unfold OMA.S_mo_30976.condNum
  rw [hsup, hinf, mul_pow, div_mul_cancel_left₀ (by positivity), ← inv_pow]
  simp only [ρ, inv_div]

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact ⟨fun S₀ hS a ha k => (OMA.W270.part1 hn S₀ hS a ha k).2,
    fun a₀ ha k => OMA.W270.part2 hn a₀ ha k⟩
