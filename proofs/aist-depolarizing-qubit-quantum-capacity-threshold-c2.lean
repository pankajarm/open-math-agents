import OMAStatements.S_aist_depolarizing_qubit_quantum_capacity_threshold_c2
import Mathlib

namespace DQ
open OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold_c2
open Filter Matrix Polynomial
open scoped BigOperators ComplexOrder Matrix Topology Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma ent_roots [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (d : κ → ℝ)
    (h : A.charpoly.roots = Finset.univ.val.map (fun i => (d i : ℂ))) :
    entropy A = (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  have hs : ∑ i, Real.negMulLog (hA.eigenvalues i) = ∑ i, Real.negMulLog (d i) := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    rw [h] at h1
    have h2 := congrArg (fun m => (m.map (fun z : ℂ => Real.negMulLog z.re)).sum) h1
    simpa [Multiset.map_map, Function.comp_def] using h2.symm
  rw [← hs]
  unfold entropy
  rw [dif_pos hA]
  congr!

lemma ent_eig [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    entropy A = (∑ i, Real.negMulLog (hA.eigenvalues i)) / Real.log 2 :=
  ent_roots A hA _ hA.roots_charpoly_eq_eigenvalues

lemma roots_diag [DecidableEq ι] (d : ι → ℂ) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
  rwa [Multiset.map_map] at this

lemma ent_reindex [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (e : κ ≃ ι) :
    entropy (A.submatrix e e) = entropy A := by
  rw [ent_eig A hA]
  refine ent_roots _ (hA.submatrix _) _ ?_
  have h := hA.roots_charpoly_eq_eigenvalues
  rw [← charpoly_reindex e.symm A] at h
  exact h

lemma ent_kron [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (tA : A.trace = 1) (tB : B.trace = 1) :
    entropy (A ⊗ₖ B) = entropy A + entropy B := by
  have hH : (A ⊗ₖ B).IsHermitian := (hA.kronecker hB).1
  have sA : ∑ i, hA.1.eigenvalues i = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [tA] at h
    have h' : (1 : ℂ) = ∑ i, ((hA.1.eigenvalues i : ℝ) : ℂ) := h
    exact_mod_cast h'.symm
  have sB : ∑ i, hB.1.eigenvalues i = 1 := by
    have h := hB.1.trace_eq_sum_eigenvalues
    rw [tB] at h
    have h' : (1 : ℂ) = ∑ i, ((hB.1.eigenvalues i : ℝ) : ℂ) := h
    exact_mod_cast h'.symm
  have key := ent_roots (κ := ι × κ) (A ⊗ₖ B) hH
    (fun q => hA.1.eigenvalues q.1 * hB.1.eigenvalues q.2) (by
      obtain ⟨U, hU, eA⟩ : ∃ U : Matrix ι ι ℂ, star U * U = 1 ∧
          A = U * diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * star U :=
        ⟨hA.1.eigenvectorUnitary, Unitary.coe_star_mul_self _, by
          conv_lhs => rw [hA.1.spectral_theorem]
          rfl⟩
      obtain ⟨V, hV, eB⟩ : ∃ V : Matrix κ κ ℂ, star V * V = 1 ∧
          B = V * diagonal (fun i => (hB.1.eigenvalues i : ℂ)) * star V :=
        ⟨hB.1.eigenvectorUnitary, Unitary.coe_star_mul_self _, by
          conv_lhs => rw [hB.1.spectral_theorem]
          rfl⟩
      have e : A ⊗ₖ B = (U ⊗ₖ V) * (diagonal (fun i => (hA.1.eigenvalues i : ℂ)) ⊗ₖ
          diagonal (fun i => (hB.1.eigenvalues i : ℂ))) * (star U ⊗ₖ star V) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← eA, ← eB]
      rw [e, charpoly_mul_comm, ← Matrix.mul_assoc, ← mul_kronecker_mul, hU, hV, one_kronecker_one,
        Matrix.one_mul, diagonal_kronecker_diagonal, roots_diag]
      simp)
  rw [key, ent_eig A hA.1, ent_eig B hB.1, ← add_div, Fintype.sum_prod_type]
  congr 1
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sA, sB,
    one_mul]

lemma ent_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (tA : A.trace = 1) : 0 ≤ entropy A := by
  classical
  have sA : ∑ i, hA.1.eigenvalues i = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [tA] at h
    have h' : (1 : ℂ) = ∑ i, ((hA.1.eigenvalues i : ℝ) : ℂ) := h
    exact_mod_cast h'.symm
  rw [ent_eig A hA.1]
  refine div_nonneg (Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hA.eigenvalues_nonneg i) ?_)
    (Real.log_nonneg (by norm_num))
  rw [← sA]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma ent_le (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (tA : A.trace = 1) :
    entropy A ≤ Real.log (Fintype.card ι) / Real.log 2 := by
  classical
  have sA : ∑ i, hA.1.eigenvalues i = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [tA] at h
    have h' : (1 : ℂ) = ∑ i, ((hA.1.eigenvalues i : ℝ) : ℂ) := h
    exact_mod_cast h'.symm
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at sA
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [ent_eig A hA.1]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have term : ∀ x : ℝ, 0 ≤ x → Real.negMulLog x ≤ x * Real.log (Fintype.card ι) +
      (1 / (Fintype.card ι) - x) := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · subst h; simp
    · have := Real.log_le_sub_one_of_pos (x := 1 / (Fintype.card ι * x)) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_mul hN.ne' h.ne', Real.log_one] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : x * (1 / (Fintype.card ι * x) - 1) = 1 / (Fintype.card ι) - x := by field_simp
      rw [h3] at h2
      unfold Real.negMulLog; linarith
  calc _ ≤ ∑ i, (hA.1.eigenvalues i * Real.log (Fintype.card ι) +
      (1 / (Fintype.card ι) - hA.1.eigenvalues i)) :=
        Finset.sum_le_sum fun i _ => term _ (hA.eigenvalues_nonneg i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sA, Finset.sum_sub_distrib, sA]
      simp [hN.ne']

/-! the channel -/

lemma pauli_unit (a : Fin 4) (x y : Fin 2) :
    ∑ z, star (pauli a z x) * pauli a z y = if x = y then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauli, Matrix.one_apply]

lemma wt_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) (a : Fin 4) : 0 ≤ errorWeight p a := by
  unfold errorWeight; split_ifs <;> linarith [hp.1, hp.2]

lemma kraus_sq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) {n : ℕ} (e : ErrorString n) :
    (kraus p e).conjTranspose * kraus p e = (∏ i, (errorWeight p (e i) : ℂ)) • 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, kraus, star_prod, ← Finset.prod_mul_distrib,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun i z => star ((Real.sqrt (errorWeight p (e i)) : ℂ) * pauli (e i) z (x i)) *
      ((Real.sqrt (errorWeight p (e i)) : ℂ) * pauli (e i) z (y i)))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have h2 : ∀ i, ∑ z, star ((Real.sqrt (errorWeight p (e i)) : ℂ) * pauli (e i) z (x i)) *
      ((Real.sqrt (errorWeight p (e i)) : ℂ) * pauli (e i) z (y i)) =
      (errorWeight p (e i) : ℂ) * if x i = y i then 1 else 0 := by
    intro i
    have hs : (Real.sqrt (errorWeight p (e i)) : ℂ) * (Real.sqrt (errorWeight p (e i)) : ℂ) =
        (errorWeight p (e i) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (wt_nonneg hp _)]
    rw [← pauli_unit (e i), ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : star (Real.sqrt (errorWeight p (e i)) : ℂ) = (Real.sqrt (errorWeight p (e i)) : ℂ) :=
      Complex.conj_ofReal _
    rw [star_mul', this]; ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_boole]
  simp [funext_iff]

lemma kraus_sum {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) (n : ℕ) :
    ∑ e : ErrorString n, (kraus p e).conjTranspose * kraus p e = 1 := by
  simp only [kraus_sq hp, ← Finset.sum_smul]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 4)))
    (fun _ a => (errorWeight p a : ℂ))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have : ∑ a : Fin 4, (errorWeight p a : ℂ) = 1 := by
    simp [Fin.sum_univ_four, errorWeight]; ring
  simp [this]

section
variable {p : ℝ} {n : ℕ} (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)

lemma out_psd (h : ρ.PosSemidef) : (channelOutput p ρ).PosSemidef := by
  unfold channelOutput
  exact posSemidef_sum _ fun e _ => h.mul_mul_conjTranspose_same _

lemma env_tr : (environmentOutput p ρ).trace = (channelOutput p ρ).trace := by
  unfold channelOutput
  rw [Matrix.trace_sum]; rfl

lemma out_tr (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) : (channelOutput p ρ).trace = ρ.trace := by
  unfold channelOutput
  rw [Matrix.trace_sum]
  have : ∀ e : ErrorString n, (kraus p e * ρ * (kraus p e).conjTranspose).trace =
      ((kraus p e).conjTranspose * kraus p e * ρ).trace := by
    intro e; rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, kraus_sum hp, Matrix.one_mul]

lemma env_psd (h : ρ.PosSemidef) : (environmentOutput p ρ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext e f
    rw [conjTranspose_apply]
    unfold environmentOutput
    rw [← Matrix.trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, h.1.eq, Matrix.mul_assoc]
  · have h1 := (h.mul_mul_conjTranspose_same (∑ e : ErrorString n, star (x e) • kraus p e)).trace_nonneg
    convert h1 using 1
    simp only [conjTranspose_sum, conjTranspose_smul, star_star, Finset.sum_mul, Finset.mul_sum,
      Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, dotProduct,
      mulVec, Pi.star_apply, environmentOutput]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring
end

/-! tensor products -/

def sp (α : Type) (m n : ℕ) : (Fin (m + n) → α) ≃ (Fin m → α) × (Fin n → α) :=
  (Fin.appendEquiv m n).symm

variable {m n : ℕ}

def ten (ρ : Matrix (QubitBasis m) (QubitBasis m) ℂ) (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis (m + n)) (QubitBasis (m + n)) ℂ :=
  (ρ ⊗ₖ σ).submatrix (sp _ m n) (sp _ m n)

lemma kraus_ten (p : ℝ) (e : ErrorString (m + n)) :
    kraus p e = ten (kraus p (sp _ m n e).1) (kraus p (sp _ m n e).2) := by
  ext x y
  simp only [kraus, ten, submatrix_apply, kroneckerMap_apply]
  rw [Fin.prod_univ_add]; rfl

lemma ten_mul (A C : Matrix (QubitBasis m) (QubitBasis m) ℂ) (B D : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    ten A B * ten C D = ten (A * C) (B * D) := by
  unfold ten
  rw [submatrix_mul_equiv, mul_kronecker_mul]

lemma ten_star (A : Matrix (QubitBasis m) (QubitBasis m) ℂ) (B : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (ten A B).conjTranspose = ten A.conjTranspose B.conjTranspose := by
  unfold ten
  rw [conjTranspose_submatrix, conjTranspose_kronecker]

lemma ten_tr (A : Matrix (QubitBasis m) (QubitBasis m) ℂ) (B : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (ten A B).trace = A.trace * B.trace := by
  rw [← trace_kronecker]
  exact Equiv.sum_comp (sp _ m n) (fun q => (A ⊗ₖ B) q q)

lemma out_ten (p : ℝ) (ρ : Matrix (QubitBasis m) (QubitBasis m) ℂ) (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    channelOutput p (ten ρ σ) = ten (channelOutput p ρ) (channelOutput p σ) := by
  unfold channelOutput
  simp only [kraus_ten, ten_mul, ten_star]
  rw [Equiv.sum_comp (sp _ m n) (fun q => ten (kraus p q.1 * ρ * (kraus p q.1).conjTranspose)
    (kraus p q.2 * σ * (kraus p q.2).conjTranspose)), Fintype.sum_prod_type]
  ext x y
  simp only [ten, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]

lemma env_ten (p : ℝ) (ρ : Matrix (QubitBasis m) (QubitBasis m) ℂ) (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    environmentOutput p (ten ρ σ) =
      (environmentOutput p ρ ⊗ₖ environmentOutput p σ).submatrix (sp _ m n) (sp _ m n) := by
  ext e f
  simp only [environmentOutput, submatrix_apply, kroneckerMap_apply]
  rw [kraus_ten p e, kraus_ten p f, ten_star, ten_mul, ten_mul, ten_tr]

lemma coh_ten {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) (ρ : Matrix (QubitBasis m) (QubitBasis m) ℂ)
    (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (h : ρ.PosSemidef) (t : ρ.trace = 1)
    (h' : σ.PosSemidef) (t' : σ.trace = 1) :
    coherentInformation p (ten ρ σ) = coherentInformation p ρ + coherentInformation p σ := by
  unfold coherentInformation
  rw [out_ten, env_ten, ten, ent_reindex _ ((out_psd ρ h).kronecker (out_psd σ h')).1,
    ent_reindex _ ((env_psd ρ h).kronecker (env_psd σ h')).1,
    ent_kron _ _ (out_psd ρ h) (out_psd σ h') (by rw [out_tr ρ hp, t]) (by rw [out_tr σ hp, t']),
    ent_kron _ _ (env_psd ρ h) (env_psd σ h') (by rw [env_tr, out_tr ρ hp, t])
      (by rw [env_tr, out_tr σ hp, t'])]
  ring

def S (p : ℝ) (n : ℕ) : Set ℝ := {v : ℝ | ∃ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ v = coherentInformation p ρ}

lemma S_ne (p : ℝ) (n : ℕ) : (S p n).Nonempty := by
  refine ⟨_, diagonal (Pi.single 0 1), ?_, ?_, rfl⟩
  · apply PosSemidef.diagonal
    intro i; by_cases h : i = 0
    · subst h; simp
    · simp [h]
  · simp [Matrix.trace_diagonal]

lemma S_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) (n : ℕ) : ∀ v ∈ S p n, v ≤ n := by
  rintro v ⟨ρ, h, t, rfl⟩
  have h1 := ent_le _ (out_psd (p := p) ρ h) (by rw [out_tr ρ hp, t])
  have h2 := ent_nonneg _ (env_psd (p := p) ρ h) (by rw [env_tr, out_tr ρ hp, t])
  have h3 : Real.log (Fintype.card (QubitBasis n)) / Real.log 2 = n := by
    have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [QubitBasis, this]
  rw [h3] at h1
  unfold coherentInformation; linarith

lemma S_super {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) (m n : ℕ) :
    sSup (S p m) + sSup (S p n) ≤ sSup (S p (m + n)) := by
  have h : ∀ a ∈ S p m, ∀ b ∈ S p n, a + b ≤ sSup (S p (m + n)) := by
    rintro a ⟨ρ, h, t, rfl⟩ b ⟨σ, h', t', rfl⟩
    refine le_csSup ⟨_, S_le hp _⟩ ⟨ten ρ σ, (h.kronecker h').submatrix _, by rw [ten_tr, t, t', one_mul], ?_⟩
    exact (coh_ten hp ρ σ h t h' t').symm
  have h1 : ∀ a ∈ S p m, a ≤ sSup (S p (m + n)) - sSup (S p n) := by
    intro a ha
    have := csSup_le (S_ne p n) (fun b hb => le_sub_iff_add_le'.2 (h a ha b hb))
    linarith
  have := csSup_le (S_ne p m) h1
  linarith

lemma lim_ex {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ∃ Q : ℝ, Tendsto (capacityRate p) atTop (𝓝 Q) ∧
      IsLUB {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = capacityRate p n} Q := by
  have sub : Subadditive (fun n => - sSup (S p n)) := by
    intro m n; have := S_super hp m n; dsimp only; linarith
  have bd : BddBelow (Set.range fun n : ℕ => - sSup (S p n) / n) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := csSup_le (S_ne p n) (S_le hp n)
    rcases n.eq_zero_or_pos with h | h
    · subst h; simp
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      rw [le_div_iff₀ hn]; linarith
  have tl := (sub.tendsto_lim bd).neg
  have e : ∀ n : ℕ, -(- sSup (S p n) / n) = capacityRate p n := by
    intro n; rw [neg_div, neg_neg]; rfl
  simp only [e] at tl
  refine ⟨_, tl, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    have := sub.lim_le_div bd hn.ne'
    rw [← e]; linarith
  · intro b hb
    exact le_of_tendsto tl (eventually_atTop.2 ⟨1, fun n hn => hb ⟨n, hn, rfl⟩⟩)

end DQ

open OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold_c2 Filter Topology in
theorem OMA.solution :
    type_of% @OMA.S_aist_depolarizing_qubit_quantum_capacity_threshold_c2.main := by
  refine ⟨fun p hp => DQ.lim_ex hp, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, Q, hQ, ht⟩
    refine ⟨hp, ?_⟩
    obtain ⟨n, hn, hn1⟩ := ((ht.eventually (lt_mem_nhds hQ)).and (eventually_ge_atTop 1)).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have : 0 < sSup (DQ.S p n) := by
      have h2 : 0 < sSup (DQ.S p n) / n := hn
      rwa [div_pos_iff_of_pos_right hn'] at h2
    obtain ⟨v, ⟨ρ, h, t, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (DQ.S_ne p n) this
    exact ⟨n, hn1, ρ, h, t, hv⟩
  · rintro ⟨hp, n, hn, ρ, h, t, hpos⟩
    obtain ⟨Q, hQ, hl⟩ := DQ.lim_ex hp
    refine ⟨hp, Q, ?_, hQ⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : coherentInformation p ρ ≤ sSup (DQ.S p n) :=
      le_csSup ⟨_, DQ.S_le hp n⟩ ⟨ρ, h, t, rfl⟩
    have h2 : 0 < sSup (DQ.S p n) / n := div_pos (hpos.trans_le h1) hn'
    exact h2.trans_le (hl.1 ⟨n, hn, rfl⟩)
