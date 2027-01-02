import OMAStatements.S_mo_338889_c2

/-!
Proof of `OMA.S_mo_338889_c2.main`.
Credit: @pankajarm; parent statement statements/mo-338889.lean by @xor2k (pull request 94950);
parent proof proofs/mo-338889.lean by @xor2k (pull request 94977).
-/

namespace OMA.S_mo_338889_c2

open exteriorPower Polynomial

/-! ### Part 1: Basis of W and action of T^k on wedges -/

private def idx {n : ℕ} (S : Finset (Fin n)) (k : Fin n) : Fin n ⊕ Fin n :=
  if k ∈ S then Sum.inl k else Sum.inr k

private lemma vS_eq {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    (if k ∈ S then e n k else f n k) = Pi.single (idx S k) 1 := by
  unfold idx e f
  split_ifs <;> rfl

private lemma wedge_eq {n : ℕ} (S : Finset (Fin n)) :
    wedge n S = ιMulti ℂ n (fun k => (Pi.single (idx S k) 1 : V n)) := by
  unfold wedge
  simp_rw [vS_eq]

private lemma T_single {n : ℕ} (j : Fin n ⊕ Fin n) :
    T n (Pi.single j 1) = Pi.single (shift n j) 1 := by
  have h := (Pi.basisFun ℂ (Fin n ⊕ Fin n)).constr_basis ℂ
    (fun j => (Pi.single (shift n j) 1 : V n)) j
  rw [Pi.basisFun_apply] at h
  exact h

private lemma rot_val {n : ℕ} (k : Fin n) :
    ((finRotate n k : Fin n) : ℕ) = if (k : ℕ) + 1 < n then (k : ℕ) + 1 else 0 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    rw [coe_finRotate]
    have hk := k.isLt
    split_ifs with h1 h2 h2
    · subst h1; simp at h2
    · rfl
    · simp [Fin.ext_iff] at h1; omega
    · simp [Fin.ext_iff] at h1; omega

private def sig {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ¬ (((finRotate n).symm j ∈ S) ↔ ((j : ℕ) = 0)))

private lemma mem_sig_rot {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    finRotate n k ∈ sig S ↔ ¬ ((k ∈ S) ↔ ((finRotate n k : ℕ) = 0)) := by
  unfold sig
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private lemma shift_idx {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    shift n (idx S k) = idx (sig S) (finRotate n k) := by
  have hr := rot_val k
  have hm := mem_sig_rot S k
  unfold idx
  by_cases hk : k ∈ S <;> by_cases hl : (k : ℕ) + 1 < n
  · have h0 : ((finRotate n k : Fin n) : ℕ) ≠ 0 := by rw [hr, if_pos hl]; omega
    have hin : finRotate n k ∈ sig S := by rw [hm]; tauto
    rw [if_pos hk, if_pos hin]
    simp only [shift, dif_pos hl, Sum.inl.injEq]
    apply Fin.ext
    rw [hr, if_pos hl]
  · have h0 : ((finRotate n k : Fin n) : ℕ) = 0 := by rw [hr, if_neg hl]
    have hin : finRotate n k ∉ sig S := by rw [hm]; tauto
    rw [if_pos hk, if_neg hin]
    simp only [shift, dif_neg hl, Sum.inr.injEq]
    apply Fin.ext
    rw [h0]
  · have h0 : ((finRotate n k : Fin n) : ℕ) ≠ 0 := by rw [hr, if_pos hl]; omega
    have hin : finRotate n k ∉ sig S := by rw [hm]; tauto
    rw [if_neg hk, if_neg hin]
    simp only [shift, dif_pos hl, Sum.inr.injEq]
    apply Fin.ext
    rw [hr, if_pos hl]
  · have h0 : ((finRotate n k : Fin n) : ℕ) = 0 := by rw [hr, if_neg hl]
    have hin : finRotate n k ∈ sig S := by rw [hm]; tauto
    rw [if_neg hk, if_pos hin]
    simp only [shift, dif_neg hl, Sum.inl.injEq]
    apply Fin.ext
    rw [h0]

private lemma map_wedge {n : ℕ} (S : Finset (Fin n)) :
    map n (T n) (wedge n S) =
      (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) • wedge n (sig S) := by
  rw [wedge_eq, map_apply_ιMulti, wedge_eq]
  have hc : (T n ∘ fun k => (Pi.single (idx S k) 1 : V n)) =
      (fun k => (Pi.single (idx (sig S) k) 1 : V n)) ∘ finRotate n := by
    funext k
    simp only [Function.comp_apply, T_single, shift_idx]
  rw [hc, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

private lemma map_comp_apply_ιMulti {n : ℕ} (A B : V n →ₗ[ℂ] V n) (v : Fin n → V n) :
    map n (A * B) (ιMulti ℂ n v) = map n A (map n B (ιMulti ℂ n v)) := by
  rw [map_apply_ιMulti, map_apply_ιMulti, map_apply_ιMulti]
  rfl

private lemma map_T_pow_wedge {n : ℕ} :
    ∀ (k : ℕ) (S : Finset (Fin n)),
      map n (T n ^ k) (wedge n S) =
        (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) ^ k • wedge n (sig^[k] S)
  | 0, S => by
      simp only [pow_zero, one_smul, Function.iterate_zero, id_eq]
      rw [wedge_eq, map_apply_ιMulti]
      rfl
  | k + 1, S => by
      rw [pow_succ, wedge_eq, map_comp_apply_ιMulti, ← wedge_eq, map_wedge, map_smul,
        map_T_pow_wedge k (sig S), smul_smul, ← Function.iterate_succ_apply, ← pow_succ']

private noncomputable def phi {n : ℕ} (S : Finset (Fin n)) : Module.Dual ℂ (⋀[ℂ]^n (V n)) :=
  pairingDual ℂ (V n) n (ιMulti ℂ n (fun k => (LinearMap.proj (idx S k) : V n →ₗ[ℂ] ℂ)))

private lemma idx_eq_iff {n : ℕ} (S S' : Finset (Fin n)) (i j : Fin n) :
    idx S i = idx S' j ↔ i = j ∧ (i ∈ S ↔ j ∈ S') := by
  unfold idx
  split_ifs with h1 h2 h2 <;> simp <;> aesop

private lemma phi_wedge {n : ℕ} (S S' : Finset (Fin n)) :
    phi S (wedge n S') = if S = S' then 1 else 0 := by
  rw [wedge_eq, phi, pairingDual_ιMulti_ιMulti]
  split_ifs with hS
  · subst hS
    have h1 : (Matrix.of fun i j => (LinearMap.proj (idx S j) : V n →ₗ[ℂ] ℂ)
        (Pi.single (idx S i) 1)) = 1 := by
      ext i j
      simp only [Matrix.of_apply, LinearMap.proj_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, Pi.single_apply, if_neg]
        rw [idx_eq_iff]; tauto
    rw [h1, Matrix.det_one]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S' ↔ i ∈ S) := by
      by_contra hc
      push Not at hc
      exact hS (Finset.ext fun a => (hc a).symm)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.of_apply, LinearMap.proj_apply, Pi.single_apply]
    rw [if_neg]
    rw [idx_eq_iff]
    rintro ⟨rfl, h⟩
    exact hi h.symm

private lemma lin_indep {n : ℕ} : LinearIndependent ℂ (wedge n) := by
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ phi ?_ ?_
  · intro S S' h
    rw [phi_wedge, if_neg h]
  · intro S
    rw [phi_wedge, if_pos rfl]

private lemma inv_T_pow (n k : ℕ) : ∀ w ∈ W n, map n (T n ^ k) w ∈ W n := by
  intro w hw
  have hle : W n ≤ (W n).comap (map n (T n ^ k)) := by
    unfold W
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [map_T_pow_wedge]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sig^[k] S, rfl⟩)
  exact hle hw

/-! ### Part 2: Question I counterexample for every n ≥ 2 -/

private noncomputable def diagOp {n : ℕ} (d : Fin n ⊕ Fin n → ℂ) : V n →ₗ[ℂ] V n :=
  (Pi.basisFun ℂ (Fin n ⊕ Fin n)).constr ℂ (fun j => d j • Pi.single j 1)

private lemma diagOp_single {n : ℕ} (d : Fin n ⊕ Fin n → ℂ) (j : Fin n ⊕ Fin n) :
    diagOp d (Pi.single j 1) = d j • Pi.single j 1 := by
  have h := (Pi.basisFun ℂ (Fin n ⊕ Fin n)).constr_basis ℂ
    (fun j => (d j • Pi.single j 1 : V n)) j
  rw [Pi.basisFun_apply] at h
  exact h

private lemma map_diagOp_wedge {n : ℕ} (d : Fin n ⊕ Fin n → ℂ) (S : Finset (Fin n)) :
    map n (diagOp d) (wedge n S) = (∏ k : Fin n, d (idx S k)) • wedge n S := by
  rw [wedge_eq, map_apply_ιMulti]
  have hc : (diagOp d ∘ fun k => (Pi.single (idx S k) 1 : V n)) =
      fun k => d (idx S k) • (Pi.single (idx S k) 1 : V n) := by
    funext k
    exact diagOp_single d (idx S k)
  rw [hc]
  exact (ιMulti ℂ n).toMultilinearMap.map_smul_univ (fun k => d (idx S k))
    (fun k => (Pi.single (idx S k) 1 : V n))

private lemma inv_diagOp {n : ℕ} (d : Fin n ⊕ Fin n → ℂ) :
    ∀ w ∈ W n, map n (diagOp d) w ∈ W n := by
  intro w hw
  have hle : W n ≤ (W n).comap (map n (diagOp d)) := by
    unfold W
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [map_diagOp_wedge]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  exact hle hw

private lemma trace_diagOp {n : ℕ} (d : Fin n ⊕ Fin n → ℂ) :
    LinearMap.trace ℂ (W n) ((map n (diagOp d)).restrict (inv_diagOp d)) =
      ∑ S : Finset (Fin n), ∏ k : Fin n, d (idx S k) := by
  let b : Module.Basis (Finset (Fin n)) ℂ (W n) := Module.Basis.span (lin_indep (n := n))
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hb : ∀ S', (b S' : ⋀[ℂ]^n (V n)) = wedge n S' :=
    fun S' => congrArg Subtype.val (Module.Basis.span_apply _ S')
  have himg : (map n (diagOp d)).restrict (inv_diagOp d) (b S) =
      (∏ k : Fin n, d (idx S k)) • b S := by
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul, hb]
    exact map_diagOp_wedge d S
  rw [himg, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

private lemma question1_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A B : V n →ₗ[ℂ] V n) (P : V n ≃ₗ[ℂ] V n)
      (hA : ∀ w ∈ W n, map n A w ∈ W n) (hB : ∀ w ∈ W n, map n B w ∈ W n),
      (∀ j : Fin n ⊕ Fin n, ∃ c : ℂ, A (Pi.single j 1) = c • Pi.single j 1) ∧
      (∀ j : Fin n ⊕ Fin n, ∃ c : ℂ, B (Pi.single j 1) = c • Pi.single j 1) ∧
      P.conj A = B ∧
      LinearMap.trace ℂ (W n) ((map n A).restrict hA) ≠
        LinearMap.trace ℂ (W n) ((map n B).restrict hB) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let dA : Fin n ⊕ Fin n → ℂ := fun j => if j = Sum.inl i0 ∨ j = Sum.inl i1 then 0 else 1
  let dB : Fin n ⊕ Fin n → ℂ := fun j => if j = Sum.inl i0 ∨ j = Sum.inr i0 then 0 else 1
  let σ : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.swap (Sum.inl i1) (Sum.inr i0)
  let P : V n ≃ₗ[ℂ] V n := LinearEquiv.funCongrLeft ℂ ℂ σ
  have hσ_inv : ∀ j, σ (σ j) = j := fun j => Equiv.swap_apply_self _ _ j
  have hP_single : ∀ j : Fin n ⊕ Fin n, P (Pi.single j (1 : ℂ)) = Pi.single (σ j) 1 := by
    intro j
    ext x
    simp only [P, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.single_apply]
    have heq : (σ x = j) ↔ (x = σ j) := by
      constructor
      · intro h; rw [← h, hσ_inv]
      · intro h; rw [h, hσ_inv]
    simp [heq]
  have hPsym_single : ∀ j : Fin n ⊕ Fin n, P.symm (Pi.single j (1 : ℂ)) = Pi.single (σ j) 1 := by
    intro j
    apply P.injective
    rw [LinearEquiv.apply_symm_apply, hP_single, hσ_inv]
  have hd_conj : ∀ j : Fin n ⊕ Fin n, dA (σ j) = dB j := by
    intro j
    dsimp only [dA, dB, σ]
    have h1 : (Equiv.swap (Sum.inl i1) (Sum.inr i0) j = Sum.inl i0) ↔ (j = Sum.inl i0) := by
      have hne1 : Sum.inl i0 ≠ (Sum.inl i1 : Fin n ⊕ Fin n) := fun h =>
        hi01 (Sum.inl.inj h)
      have hne2 : Sum.inl i0 ≠ (Sum.inr i0 : Fin n ⊕ Fin n) := by simp
      constructor
      · intro h
        have := congrArg (Equiv.swap (Sum.inl i1) (Sum.inr i0)) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hne1 hne2] at this
      · intro h
        rw [h, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have h2 : (Equiv.swap (Sum.inl i1) (Sum.inr i0) j = Sum.inl i1) ↔ (j = Sum.inr i0) := by
      constructor
      · intro h
        have := congrArg (Equiv.swap (Sum.inl i1) (Sum.inr i0)) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      · intro h
        rw [h, Equiv.swap_apply_right]
    simp only [h1, h2]
  have hconj : P.conj (diagOp dA) = diagOp dB := by
    apply (Pi.basisFun ℂ (Fin n ⊕ Fin n)).ext
    intro j
    simp only [Pi.basisFun_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, hPsym_single, diagOp_single, map_smul, hP_single, hσ_inv, hd_conj]
  refine ⟨diagOp dA, diagOp dB, P, inv_diagOp dA, inv_diagOp dB,
    fun j => ⟨dA j, diagOp_single dA j⟩,
    fun j => ⟨dB j, diagOp_single dB j⟩, hconj, ?_⟩
  rw [trace_diagOp dA, trace_diagOp dB]
  have htrB : ∑ S : Finset (Fin n), ∏ k : Fin n, dB (idx S k) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    by_cases h : i0 ∈ S <;> simp [idx, dB, h]
  have htrA_re : (1 : ℝ) ≤ (∑ S : Finset (Fin n), ∏ k : Fin n, dA (idx S k)).re := by
    rw [Complex.re_sum]
    have hnonneg : ∀ S : Finset (Fin n), 0 ≤ (∏ k : Fin n, dA (idx S k)).re := by
      intro S
      by_cases h0 : ∃ k : Fin n, dA (idx S k) = 0
      · obtain ⟨k, hk⟩ := h0
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, Complex.zero_re]
      · have hall1 : ∀ k : Fin n, dA (idx S k) = 1 := by
          intro k
          dsimp only [dA] at h0 ⊢
          split_ifs with hcond
          · exfalso; exact h0 ⟨k, by simp [hcond]⟩
          · rfl
        simp [hall1]
    have hempty : (∏ k : Fin n, dA (idx (∅ : Finset (Fin n)) k)).re = 1 := by
      have hall1 : ∀ k : Fin n, dA (idx (∅ : Finset (Fin n)) k) = 1 := by
        intro k
        simp [idx, dA]
      simp [hall1]
    calc (1 : ℝ) = (∏ k : Fin n, dA (idx (∅ : Finset (Fin n)) k)).re := hempty.symm
      _ ≤ ∑ S : Finset (Fin n), (∏ k : Fin n, dA (idx S k)).re :=
          Finset.single_le_sum (fun S _ => hnonneg S) (Finset.mem_univ ∅)
  intro heq
  rw [htrB] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re] at hre
  linarith

/-! ### Part 3: Question II for all powers T^k via antiperiodic ZMod(2n) functions -/

private def toAnti {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (x : ZMod (2 * n)) : Bool :=
  if h : x.val < n then decide (⟨x.val, h⟩ ∈ S)
  else !(decide (⟨x.val - n, by
    have : NeZero (2 * n) := ⟨by omega⟩
    have hlt : x.val < 2 * n := ZMod.val_lt x
    omega⟩ ∈ S))

private lemma toAnti_anti {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (x : ZMod (2 * n)) :
    toAnti hn S (x + (n : ZMod (2 * n))) = !(toAnti hn S x) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hx : x.val < 2 * n := ZMod.val_lt x
  have hval : (x + (n : ZMod (2 * n))).val = (x.val + n) % (2 * n) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  by_cases hlt : x.val < n
  · have hsum_val : (x + (n : ZMod (2 * n))).val = x.val + n := by
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (x + (n : ZMod (2 * n))).val < n := by omega
    have hfin : (⟨(x + (n : ZMod (2 * n))).val - n, by omega⟩ : Fin n) = ⟨x.val, hlt⟩ :=
      Fin.ext (by dsimp; omega)
    unfold toAnti
    rw [dif_pos hlt, dif_neg hnot]
    congr 1
    exact congrArg (fun a : Fin n => decide (a ∈ S)) hfin
  · have hsum_val : (x + (n : ZMod (2 * n))).val = x.val - n := by
      rw [hval]
      have : x.val + n = (x.val - n) + 2 * n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : (x + (n : ZMod (2 * n))).val < n := by omega
    have hfin : (⟨(x + (n : ZMod (2 * n))).val, hlt2⟩ : Fin n) = ⟨x.val - n, by omega⟩ :=
      Fin.ext hsum_val
    unfold toAnti
    rw [dif_neg hlt, dif_pos hlt2, Bool.not_not]
    exact congrArg (fun a : Fin n => decide (a ∈ S)) hfin

private lemma toAnti_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (toAnti (n := n) hn) := by
  intro S1 S2 h
  have : NeZero (2 * n) := ⟨by omega⟩
  ext k
  have hk := congrFun h (k.val : ZMod (2 * n))
  have hval : ((k.val : ZMod (2 * n))).val = k.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hlt : ((k.val : ZMod (2 * n))).val < n := by rw [hval]; exact k.isLt
  unfold toAnti at hk
  rw [dif_pos hlt, dif_pos hlt] at hk
  have hmk : (⟨((k.val : ZMod (2 * n))).val, hlt⟩ : Fin n) = k := Fin.ext hval
  rw [hmk] at hk
  exact decide_eq_decide.mp hk

private lemma toAnti_surjective {n : ℕ} (hn : 1 ≤ n) (φ : ZMod (2 * n) → Bool)
    (hanti : ∀ x : ZMod (2 * n), φ (x + (n : ZMod (2 * n))) = !(φ x)) :
    ∃ S : Finset (Fin n), toAnti hn S = φ := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => φ (k.val : ZMod (2 * n)) = true)
  refine ⟨S, funext fun x => ?_⟩
  have hx : x.val < 2 * n := ZMod.val_lt x
  by_cases hlt : x.val < n
  · unfold toAnti
    rw [dif_pos hlt]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_zmod_val,
      Bool.decide_eq_true]
  · unfold toAnti
    rw [dif_neg hlt]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
    have hadd : ((x.val - n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) = x := by
      rw [← Nat.cast_add, show x.val - n + n = x.val by omega, ZMod.natCast_zmod_val]
    have ha := hanti ((x.val - n : ℕ) : ZMod (2 * n))
    rw [hadd] at ha
    exact ha.symm

private lemma toAnti_sig {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (x : ZMod (2 * n)) :
    toAnti hn (sig S) x = toAnti hn S (x - 1) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hx : x.val < 2 * n := ZMod.val_lt x
  have hsub_val : (x - 1).val = if x.val = 0 then 2 * n - 1 else x.val - 1 := by
    by_cases hx0 : x.val = 0
    · have hxz : x = 0 := (ZMod.val_eq_zero x).mp hx0
      subst hxz
      simp only [zero_sub, hx0, ↓reduceIte]
      have hneg1 : (-1 : ZMod (2 * n)) = ((2 * n - 1 : ℕ) : ZMod (2 * n)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · simp only [hx0, ↓reduceIte]
      have h1 : x - 1 = ((x.val - 1 : ℕ) : ZMod (2 * n)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ x.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hrot_inv : ∀ (j : Fin n), ((finRotate n).symm j : ℕ) =
      if j.val = 0 then n - 1 else j.val - 1 := by
    intro j
    have hval_eq := rot_val ((finRotate n).symm j)
    rw [Equiv.apply_symm_apply] at hval_eq
    have hlt := ((finRotate n).symm j).isLt
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      split_ifs at hval_eq with h1 <;> omega
    · simp only [hj0, ↓reduceIte]
      split_ifs at hval_eq with h1 <;> omega
  have hmem_sig : ∀ (j : Fin n), (j ∈ sig S) ↔
      if j.val = 0 then (⟨n - 1, by omega⟩ : Fin n) ∉ S
      else (⟨j.val - 1, by omega⟩ : Fin n) ∈ S := by
    intro j
    unfold sig
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj0 : j.val = 0
    · have hsym : (finRotate n).symm j = ⟨n - 1, by omega⟩ :=
        Fin.ext (by rw [hrot_inv j, if_pos hj0])
      rw [hsym]
      simp [hj0]
    · have hsym : (finRotate n).symm j = ⟨j.val - 1, by omega⟩ :=
        Fin.ext (by rw [hrot_inv j, if_neg hj0])
      rw [hsym]
      simp [hj0]
  by_cases hlt : x.val < n
  · by_cases hx0 : x.val = 0
    · have hxm1 : (x - 1).val = 2 * n - 1 := by rw [hsub_val, if_pos hx0]
      have hnot : ¬ (x - 1).val < n := by omega
      unfold toAnti
      rw [dif_pos hlt, dif_neg hnot]
      have hm := hmem_sig ⟨x.val, hlt⟩
      simp only [hx0, ↓reduceIte] at hm
      have hfinL : (⟨x.val, hlt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hx0
      have hfin : (⟨(x - 1).val - n, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfinL, hfin]
      by_cases hS : (⟨n - 1, by omega⟩ : Fin n) ∈ S <;> simp [hm, hS]
    · have hxm1 : (x - 1).val = x.val - 1 := by rw [hsub_val, if_neg hx0]
      have hlt2 : (x - 1).val < n := by omega
      unfold toAnti
      rw [dif_pos hlt, dif_pos hlt2]
      have hm := hmem_sig ⟨x.val, hlt⟩
      simp only [hx0, ↓reduceIte] at hm
      have hfin : (⟨(x - 1).val, hlt2⟩ : Fin n) = ⟨x.val - 1, by omega⟩ := Fin.ext hxm1
      rw [hfin]
      by_cases hS : (⟨x.val - 1, by omega⟩ : Fin n) ∈ S <;> simp [hm, hS]
  · by_cases hxn : x.val = n
    · have hx0 : x.val ≠ 0 := by omega
      have hxm1 : (x - 1).val = n - 1 := by rw [hsub_val, if_neg hx0]; omega
      have hlt2 : (x - 1).val < n := by omega
      unfold toAnti
      rw [dif_neg hlt, dif_pos hlt2]
      have hm := hmem_sig ⟨x.val - n, by omega⟩
      have hsub0 : x.val - n = 0 := by omega
      simp only [hsub0, ↓reduceIte] at hm
      have hfinL : (⟨x.val - n, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hsub0
      have hfin : (⟨(x - 1).val, hlt2⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hxm1
      rw [hfinL, hfin]
      by_cases hS : (⟨n - 1, by omega⟩ : Fin n) ∈ S <;> simp [hm, hS]
    · have hx0 : x.val ≠ 0 := by omega
      have hxm1 : (x - 1).val = x.val - 1 := by rw [hsub_val, if_neg hx0]
      have hnot : ¬ (x - 1).val < n := by omega
      unfold toAnti
      rw [dif_neg hlt, dif_neg hnot]
      have hm := hmem_sig ⟨x.val - n, by omega⟩
      have hsubne : x.val - n ≠ 0 := by omega
      simp only [hsubne, ↓reduceIte] at hm
      have hfin : (⟨(x - 1).val - n, by omega⟩ : Fin n) = ⟨x.val - n - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hxm1]; omega)
      rw [hfin]
      by_cases hS : (⟨x.val - n - 1, by omega⟩ : Fin n) ∈ S <;> simp [hm, hS]

private lemma toAnti_sig_iter {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (S : Finset (Fin n)) (x : ZMod (2 * n)),
      toAnti hn (sig^[k] S) x = toAnti hn S (x - (k : ZMod (2 * n)))
  | 0, S, x => by simp
  | k + 1, S, x => by
      rw [Function.iterate_succ_apply', toAnti_sig hn, toAnti_sig_iter hn k S (x - 1)]
      congr 1
      push_cast
      ring

private lemma sig_iter_eq_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (S : Finset (Fin n)) :
    sig^[k] S = S ↔ ∀ x : ZMod (2 * n), toAnti hn S (x + (k : ZMod (2 * n))) = toAnti hn S x := by
  constructor
  · intro h x
    have hx := congrFun (congrArg (toAnti hn) h) (x + (k : ZMod (2 * n)))
    rw [toAnti_sig_iter hn k S, add_sub_cancel_right] at hx
    exact hx.symm
  · intro h
    apply toAnti_injective hn
    funext x
    rw [toAnti_sig_iter hn k S]
    have hx := h (x - (k : ZMod (2 * n)))
    rw [sub_add_cancel] at hx
    exact hx.symm

private lemma period_nat_mul {m : ℕ} (φ : ZMod m → Bool) (c : ZMod m)
    (h : ∀ x, φ (x + c) = φ x) : ∀ t : ℕ, ∀ x, φ (x + (t : ZMod m) * c) = φ x
  | 0, x => by simp
  | t + 1, x => by
      push_cast
      rw [add_mul, one_mul, ← add_assoc, h, period_nat_mul φ c h t x]

private lemma period_int_mul {m : ℕ} (φ : ZMod m → Bool) (c : ZMod m)
    (h : ∀ x, φ (x + c) = φ x) : ∀ z : ℤ, ∀ x, φ (x + (z : ZMod m) * c) = φ x := by
  have hneg : ∀ x, φ (x + (-c)) = φ x := by
    intro x
    have hx := h (x - c)
    rw [sub_add_cancel] at hx
    simpa [sub_eq_add_neg] using hx.symm
  intro z x
  cases z with
  | ofNat t =>
    simpa using period_nat_mul φ c h t x
  | negSucc t =>
    have hcast : ((Int.negSucc t : ℤ) : ZMod m) * c = ((t + 1 : ℕ) : ZMod m) * (-c) := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [hcast]
    exact period_nat_mul φ (-c) hneg (t + 1) x

private lemma period_iff_gcd {n : ℕ} (k : ℕ) (φ : ZMod (2 * n) → Bool) :
    (∀ x, φ (x + (k : ZMod (2 * n))) = φ x) ↔
      (∀ x, φ (x + ((Nat.gcd k (2 * n) : ℕ) : ZMod (2 * n))) = φ x) := by
  set d := Nat.gcd k (2 * n)
  constructor
  · intro hk x
    have hbez : (d : ℤ) = (k : ℤ) * Nat.gcdA k (2 * n) + ((2 * n : ℕ) : ℤ) * Nat.gcdB k (2 * n) :=
      Nat.gcd_eq_gcd_ab k (2 * n)
    have hdZ : ((d : ℕ) : ZMod (2 * n)) =
        ((Nat.gcdA k (2 * n) : ℤ) : ZMod (2 * n)) * (k : ZMod (2 * n)) := by
      have hcast := congrArg (Int.cast (R := ZMod (2 * n))) hbez
      rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hcast
      exact hcast.trans (mul_comm _ _)
    rw [hdZ]
    exact period_int_mul φ (k : ZMod (2 * n)) hk (Nat.gcdA k (2 * n)) x
  · intro hd x
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left k (2 * n)
    have hkZ : (k : ZMod (2 * n)) = (t : ZMod (2 * n)) * ((d : ℕ) : ZMod (2 * n)) := by
      have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) ht
      rw [Nat.cast_mul] at hcast
      exact hcast.trans (mul_comm _ _)
    rw [hkZ]
    exact period_nat_mul φ ((d : ℕ) : ZMod (2 * n)) hd t x

private lemma anti_nat_mul {m : ℕ} (φ : ZMod m → Bool) (c : ZMod m)
    (h : ∀ x, φ (x + c) = !(φ x)) :
    ∀ t : ℕ, ∀ x, φ (x + (t : ZMod m) * c) = if t % 2 = 0 then φ x else !(φ x)
  | 0, x => by simp
  | t + 1, x => by
      push_cast
      rw [add_mul, one_mul, ← add_assoc, h, anti_nat_mul φ c h t x]
      by_cases ht : t % 2 = 0
      · have h1 : (t + 1) % 2 ≠ 0 := by omega
        simp [ht, h1]
      · have h1 : (t + 1) % 2 = 0 := by omega
        simp [ht, h1]

private lemma card_fixed_sets {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => sig^[k] S = S)).card =
      if Nat.gcd k (2 * n) ∣ n then 0 else 2 ^ (Nat.gcd k (2 * n) / 2) := by
  set d := Nat.gcd k (2 * n)
  have hd_dvd : d ∣ 2 * n := Nat.gcd_dvd_right k (2 * n)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k (by omega)
  by_cases hdn : d ∣ n
  · rw [if_pos hdn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hfix
    have hper_k := (sig_iter_eq_iff hn k S).mp hfix
    have hper_d := (period_iff_gcd k (toAnti hn S)).mp hper_k
    obtain ⟨m, hm⟩ := hdn
    have hm_eq : (n : ZMod (2 * n)) = (m : ZMod (2 * n)) * (d : ZMod (2 * n)) := by
      have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) hm
      rw [Nat.cast_mul] at hcast
      exact hcast.trans (mul_comm _ _)
    have h1 := period_nat_mul (toAnti hn S) (d : ZMod (2 * n)) hper_d m 0
    rw [← hm_eq, toAnti_anti hn S 0] at h1
    cases h0 : toAnti hn S 0 <;> simp [h0] at h1
  · rw [if_neg hdn]
    have hd_even : d % 2 = 0 := by
      by_contra hodd
      have hcop : Nat.Coprime d 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      exact hdn (hcop.dvd_of_dvd_mul_left hd_dvd)
    set h := d / 2
    have hd_eq : d = 2 * h := by omega
    have hh_pos : 0 < h := by omega
    have hh_dvd_n : h ∣ n := by
      obtain ⟨q, hq⟩ := hd_dvd
      refine ⟨q, ?_⟩
      nlinarith
    obtain ⟨q, hq⟩ := hh_dvd_n
    have hq_odd : q % 2 = 1 := by
      by_contra hnot
      have h2q : 2 ∣ q := by omega
      obtain ⟨t, rfl⟩ := h2q
      exact hdn ⟨t, by nlinarith⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    -- Bijection between fixed subsets and functions Fin h → Bool
    let f_to : {S : Finset (Fin n) // sig^[k] S = S} → (Fin h → Bool) :=
      fun S r => toAnti hn S.1 (r.val : ZMod (2 * n))
    let extFun : (Fin h → Bool) → (ZMod (2 * n) → Bool) := fun ψ x =>
      if (x.val / h) % 2 = 0 then ψ ⟨x.val % h, Nat.mod_lt _ hh_pos⟩
      else !(ψ ⟨x.val % h, Nat.mod_lt _ hh_pos⟩)
    have hext_anti_h : ∀ (ψ : Fin h → Bool) (x : ZMod (2 * n)),
        extFun ψ (x + (h : ZMod (2 * n))) = !(extFun ψ x) := by
      intro ψ x
      have hx : x.val < 2 * n := ZMod.val_lt x
      have hval : (x + (h : ZMod (2 * n))).val = (x.val + h) % (2 * n) := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      by_cases hlt : x.val + h < 2 * n
      · have hv : (x + (h : ZMod (2 * n))).val = x.val + h := by
          rw [hval, Nat.mod_eq_of_lt hlt]
        have hmod : (x.val + h) % h = x.val % h := Nat.add_mod_right x.val h
        have hdiv : (x.val + h) / h = x.val / h + 1 := Nat.add_div_right x.val hh_pos
        dsimp only [extFun]
        rw [hv]
        simp only [hmod, hdiv]
        by_cases hp : (x.val / h) % 2 = 0
        · have hp1 : (x.val / h + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : (x.val / h + 1) % 2 = 0 := by omega
          simp [hp, hp1]
      · have hge : 2 * n ≤ x.val + h := by omega
        have hh_le_n : h ≤ n := by
          have hq_pos : 1 ≤ q := by nlinarith
          nlinarith
        have hv : (x + (h : ZMod (2 * n))).val = x.val + h - 2 * n := by
          rw [hval]
          have heq : x.val + h = (x.val + h - 2 * n) + 2 * n := by omega
          conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2n_eq : 2 * n = (2 * q) * h := by nlinarith
        have hdiv_ge : 2 * q ≤ (x.val + h) / h := by
          rw [Nat.le_div_iff_mul_le hh_pos]
          omega
        have hsub_eq : x.val + h = (x.val + h - 2 * n) + (2 * q) * h := by omega
        have hmod : (x.val + h - 2 * n) % h = x.val % h := by
          have h1 : (x.val + h) % h = (x.val + h - 2 * n) % h := by
            conv_lhs => rw [hsub_eq, Nat.add_mul_mod_self_right]
          rw [← h1, Nat.add_mod_right]
        have hdiv : (x.val + h - 2 * n) / h + 2 * q = x.val / h + 1 := by
          have h1 : (x.val + h) / h = (x.val + h - 2 * n) / h + 2 * q := by
            conv_lhs => rw [hsub_eq, Nat.add_mul_div_right _ _ hh_pos]
          rw [← h1, Nat.add_div_right x.val hh_pos]
        dsimp only [extFun]
        rw [hv]
        simp only [hmod]
        by_cases hp : (x.val / h) % 2 = 0
        · have hp1 : ((x.val + h - 2 * n) / h) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : ((x.val + h - 2 * n) / h) % 2 = 0 := by omega
          simp [hp, hp1]
    have hext_anti_n : ∀ (ψ : Fin h → Bool) (x : ZMod (2 * n)),
        extFun ψ (x + (n : ZMod (2 * n))) = !(extFun ψ x) := by
      intro ψ x
      have hnZ : (n : ZMod (2 * n)) = (q : ZMod (2 * n)) * (h : ZMod (2 * n)) := by
        have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) hq
        rw [Nat.cast_mul] at hcast
        exact hcast.trans (mul_comm _ _)
      rw [hnZ, anti_nat_mul (extFun ψ) (h : ZMod (2 * n)) (hext_anti_h ψ) q x]
      have hq0 : q % 2 ≠ 0 := by omega
      simp [hq0]
    have hext_per_d : ∀ (ψ : Fin h → Bool) (x : ZMod (2 * n)),
        extFun ψ (x + (d : ZMod (2 * n))) = extFun ψ x := by
      intro ψ x
      have hdZ : (d : ZMod (2 * n)) = (h : ZMod (2 * n)) + (h : ZMod (2 * n)) := by
        have hdh : d = h + h := by omega
        have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) hdh
        rw [Nat.cast_add] at hcast
        exact hcast
      rw [hdZ, ← add_assoc, hext_anti_h ψ, hext_anti_h ψ, Bool.not_not]
    have hbij : Function.Bijective f_to := by
      constructor
      · intro S1 S2 hEq
        have hanti_h : ∀ (S : {S : Finset (Fin n) // sig^[k] S = S}) (x : ZMod (2 * n)),
            toAnti hn S.1 (x + (h : ZMod (2 * n))) = !(toAnti hn S.1 x) := by
          intro S x
          have hper_d := (period_iff_gcd k (toAnti hn S.1)).mp ((sig_iter_eq_iff hn k S.1).mp S.2)
          let t := q / 2
          have hqt : q = 2 * t + 1 := by omega
          have hnh : (n : ZMod (2 * n)) = (t : ZMod (2 * n)) * (d : ZMod (2 * n)) + (h : ZMod (2 * n)) := by
            have hnh_nat : n = t * d + h := by nlinarith
            have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) hnh_nat
            rw [Nat.cast_add, Nat.cast_mul] at hcast
            exact hcast
          have h1 := toAnti_anti hn S.1 x
          rw [hnh, ← add_assoc] at h1
          have h2 := period_nat_mul (toAnti hn S.1) (d : ZMod (2 * n)) hper_d t (x + (h : ZMod (2 * n)))
          rw [add_right_comm] at h2
          rw [← h2, h1]
        apply Subtype.ext
        apply toAnti_injective hn
        funext x
        have hx : x.val < 2 * n := ZMod.val_lt x
        have hdecomp : x = ((x.val % h : ℕ) : ZMod (2 * n)) +
            ((x.val / h : ℕ) : ZMod (2 * n)) * (h : ZMod (2 * n)) := by
          have hdiv : x.val % h + (x.val / h) * h = x.val := by
            have := Nat.div_add_mod x.val h
            linarith
          have hcast := congrArg (Nat.cast (R := ZMod (2 * n))) hdiv
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hcast
          exact hcast.symm
        rw [hdecomp, anti_nat_mul (toAnti hn S1.1) (h : ZMod (2 * n)) (hanti_h S1),
          anti_nat_mul (toAnti hn S2.1) (h : ZMod (2 * n)) (hanti_h S2)]
        have hr := congrFun hEq ⟨x.val % h, Nat.mod_lt _ hh_pos⟩
        dsimp only [f_to] at hr
        rw [hr]
      · intro ψ
        obtain ⟨S, hS⟩ := toAnti_surjective hn (extFun ψ) (hext_anti_n ψ)
        have hfix : sig^[k] S = S := by
          rw [sig_iter_eq_iff hn k S, period_iff_gcd k (toAnti hn S), hS]
          exact hext_per_d ψ
        refine ⟨⟨S, hfix⟩, funext fun r => ?_⟩
        dsimp only [f_to]
        rw [hS]
        dsimp only [extFun]
        have hr_lt : r.val < 2 * n := by
          have hq_pos : 1 ≤ q := by nlinarith
          have : h ≤ n := by nlinarith
          omega
        have hval : ((r.val : ZMod (2 * n))).val = r.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
        rw [hval, Nat.div_eq_of_lt r.isLt, Nat.zero_mod, if_pos rfl]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have hcard_eq : Fintype.card {S : Finset (Fin n) // sig^[k] S = S} =
        Fintype.card (Fin h → Bool) := Fintype.card_of_bijective hbij
    rw [Fintype.card_subtype] at hcard_eq
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hcard_eq

private lemma trace_T_pow_closed {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    LinearMap.trace ℂ (W n) ((map n (T n ^ k)).restrict (inv_T_pow n k)) =
      if Nat.gcd k (2 * n) ∣ n then (0 : ℂ) else (2 : ℂ) ^ (Nat.gcd k (2 * n) / 2) := by
  let b : Module.Basis (Finset (Fin n)) ℂ (W n) := Module.Basis.span (lin_indep (n := n))
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ S : Finset (Fin n),
      (LinearMap.toMatrix b b ((map n (T n ^ k)).restrict (inv_T_pow n k))) S S =
        if sig^[k] S = S then (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) ^ k else 0 := by
    intro S
    rw [LinearMap.toMatrix_apply]
    have hb : ∀ S', (b S' : ⋀[ℂ]^n (V n)) = wedge n S' :=
      fun S' => congrArg Subtype.val (Module.Basis.span_apply _ S')
    have himg : (map n (T n ^ k)).restrict (inv_T_pow n k) (b S) =
        (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) ^ k • b (sig^[k] S) := by
      apply Subtype.ext
      simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul, hb]
      exact map_T_pow_wedge k S
    rw [himg, map_smul, Module.Basis.repr_self, Finsupp.smul_apply]
    by_cases hfix : sig^[k] S = S
    · rw [if_pos hfix, hfix, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [if_neg hfix, Finsupp.single_eq_of_ne (Ne.symm hfix), smul_zero]
  have hsum : ∑ S : Finset (Fin n),
      (LinearMap.toMatrix b b ((map n (T n ^ k)).restrict (inv_T_pow n k))) S S =
      ((Finset.univ.filter (fun S : Finset (Fin n) => sig^[k] S = S)).card : ℂ) *
        (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) ^ k := by
    simp_rw [hdiag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ∑ S : Finset (Fin n),
    (LinearMap.toMatrix b b ((map n (T n ^ k)).restrict (inv_T_pow n k))) S S = _
  rw [hsum, card_fixed_sets hn k]
  by_cases hdn : Nat.gcd k (2 * n) ∣ n
  · simp [hdn]
  · rw [if_neg hdn, if_neg hdn]
    have hd_even : Nat.gcd k (2 * n) % 2 = 0 := by
      by_contra hodd
      have hcop : Nat.Coprime (Nat.gcd k (2 * n)) 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      exact hdn (hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right k (2 * n)))
    have hk_even : 2 ∣ k := dvd_trans (Nat.dvd_of_mod_eq_zero hd_even) (Nat.gcd_dvd_left k (2 * n))
    obtain ⟨t, rfl⟩ := hk_even
    have hsgn_sq : (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate n)) with h | h <;> simp [h]
    rw [pow_mul, hsgn_sq, one_pow, mul_one]
    push_cast
    rfl

/-! ### Part 4: Cyclic-sieving product identity -/

private lemma prod_one_add_primRoot_odd {m : ℕ} (hm_odd : m % 2 = 1) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    ∏ r ∈ Finset.range m, (1 + ζ ^ r) = 2 := by
  have hm_pos : 0 < m := by omega
  let P : Polynomial ℂ := ∏ r ∈ Finset.range m, (X - C (ζ ^ r))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hX_monic : (X ^ m - 1 : Polynomial ℂ).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hP_deg : P.natDegree = m := by
    have h := Polynomial.natDegree_prod_of_monic (Finset.range m) (fun r => X - C (ζ ^ r))
      (fun _ _ => Polynomial.monic_X_sub_C _)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one] at h
    exact h
  have hX_deg : (X ^ m - 1 : Polynomial ℂ).natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hP_dvd : P ∣ X ^ m - 1 := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro r1 hr1 r2 hr2 hne
      have hneZ : ζ ^ r2 - ζ ^ r1 ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hne (hζ.injOn_pow (Finset.mem_coe.mpr hr1) (Finset.mem_coe.mpr hr2) heq.symm))
      refine ⟨C (ζ ^ r2 - ζ ^ r1)⁻¹, -C (ζ ^ r2 - ζ ^ r1)⁻¹, ?_⟩
      have hsub : (X - C (ζ ^ r1)) - (X - C (ζ ^ r2)) = C (ζ ^ r2 - ζ ^ r1) := by
        rw [map_sub]
        ring
      calc C (ζ ^ r2 - ζ ^ r1)⁻¹ * (X - C (ζ ^ r1)) + (-C (ζ ^ r2 - ζ ^ r1)⁻¹) * (X - C (ζ ^ r2))
          = C (ζ ^ r2 - ζ ^ r1)⁻¹ * ((X - C (ζ ^ r1)) - (X - C (ζ ^ r2))) := by ring
        _ = C (ζ ^ r2 - ζ ^ r1)⁻¹ * C (ζ ^ r2 - ζ ^ r1) := by rw [hsub]
        _ = C ((ζ ^ r2 - ζ ^ r1)⁻¹ * (ζ ^ r2 - ζ ^ r1)) := by rw [← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hneZ, map_one]
    · intro r _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hpoly_eq : X ^ m - 1 = P :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hX_monic hP_dvd (by omega)
  have heval := congrArg (Polynomial.eval (-1 : ℂ)) hpoly_eq
  simp only [P, eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at heval
  have hneg1_pow : (-1 : ℂ) ^ m = -1 := by
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    rw [pow_succ, pow_mul]
    norm_num
  have hprod_neg : ∏ r ∈ Finset.range m, (-1 - ζ ^ r) =
      (-1 : ℂ) ^ m * ∏ r ∈ Finset.range m, (1 + ζ ^ r) := by
    have h1 : ∀ r : ℕ, (-1 - ζ ^ r : ℂ) = (-1 : ℂ) * (1 + ζ ^ r) := fun r => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_neg, hneg1_pow] at heval
  linear_combination heval

private lemma prod_Icc_periodic {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζm : ζ ^ m = 1) :
    ∀ h : ℕ, ∏ j ∈ Finset.Icc 1 (h * m), (1 + ζ ^ j) = (∏ r ∈ Finset.range m, (1 + ζ ^ r)) ^ h
  | 0 => by simp
  | h + 1 => by
      have hm_add : (h + 1) * m = h * m + m := by ring
      have hsplit : Finset.Icc 1 ((h + 1) * m) =
          Finset.Icc 1 (h * m) ∪ Finset.Icc (h * m + 1) ((h + 1) * m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (h * m)) (Finset.Icc (h * m + 1) ((h + 1) * m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      rw [hsplit, Finset.prod_union hdisj, prod_Icc_periodic hm hζm h, pow_succ]
      congr 1
      have hblock : ∏ j ∈ Finset.Icc (h * m + 1) ((h + 1) * m), (1 + ζ ^ j) =
          ∏ r ∈ Finset.range m, (1 + ζ ^ r) := by
        refine Finset.prod_bij (fun j _ => j % m) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_range.mpr (Nat.mod_lt j (by omega))
        · intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_Icc] at hj1 hj2
          have h1 : j1 - h * m ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
          have h2 : j2 - h * m ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
          have hm1 : (j1 - h * m) % m = j1 % m := by
            have : j1 = (j1 - h * m) + h * m := by omega
            conv_rhs => rw [this, Nat.add_mul_mod_self_right]
          have hm2 : (j2 - h * m) % m = j2 % m := by
            have : j2 = (j2 - h * m) + h * m := by omega
            conv_rhs => rw [this, Nat.add_mul_mod_self_right]
          have hmeq : (j1 - h * m) % m = (j2 - h * m) % m := by rw [hm1, hm2, heq]
          by_cases h1m : j1 - h * m = m
          · have h20 : (j2 - h * m) % m = 0 := by rw [← hmeq, h1m, Nat.mod_self]
            have h2m : j2 - h * m = m := by
              have hdvd : m ∣ j2 - h * m := Nat.dvd_of_mod_eq_zero h20
              have hle : m ≤ j2 - h * m := Nat.le_of_dvd (by omega) hdvd
              omega
            omega
          · have hlt1 : j1 - h * m < m := by omega
            have h2ne : j2 - h * m ≠ m := by
              intro h2m
              rw [h2m, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hmeq
              omega
            have hlt2 : j2 - h * m < m := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq
            omega
        · intro r hr
          have hrm : r < m := Finset.mem_range.mp hr
          by_cases hr0 : r = 0
          · subst hr0
            refine ⟨(h + 1) * m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Nat.mul_mod_left (h + 1) m⟩
          · refine ⟨h * m + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [mul_comm h m, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
        · intro j _
          have hdiv : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
          conv_lhs => rw [hdiv, pow_add, pow_mul, hζm, one_pow, one_mul]
      exact hblock

private lemma prod_xi_pow_closed {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (2 * n)) :
    ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ (k * j)) =
      if Nat.gcd k (2 * n) ∣ n then (0 : ℂ) else (2 : ℂ) ^ (Nat.gcd k (2 * n) / 2) := by
  set d := Nat.gcd k (2 * n)
  set m := 2 * n / d
  set ζ : ℂ := ξ ^ k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k (by omega)
  have hd_dvd_2n : d ∣ 2 * n := Nat.gcd_dvd_right k (2 * n)
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_left k (2 * n)
  have hdm : d * m = 2 * n := Nat.mul_div_cancel' hd_dvd_2n
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', mul_zero] at hdm
    omega
  have hζ_prim : IsPrimitiveRoot ζ m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl => ?_⟩
    · dsimp only [ζ]
      rw [← pow_mul]
      have hmul : k * m = 2 * n * (k / d) := by
        have hk : k = d * (k / d) := (Nat.mul_div_cancel' hd_dvd_k).symm
        calc k * m = d * (k / d) * m := by rw [← hk]
          _ = (d * m) * (k / d) := by ring
          _ = 2 * n * (k / d) := by rw [hdm]
      rw [hmul, pow_mul, hξ.pow_eq_one, one_pow]
    · dsimp only [ζ] at hl
      rw [← pow_mul] at hl
      have hdvd : 2 * n ∣ k * l := hξ.dvd_of_pow_eq_one (k * l) hl
      have hk : k = d * (k / d) := (Nat.mul_div_cancel' hd_dvd_k).symm
      rw [← hdm, hk, mul_assoc] at hdvd
      have hm_dvd : m ∣ (k / d) * l := (mul_dvd_mul_iff_left (ne_of_gt hd_pos)).mp hdvd
      have hcop : Nat.Coprime m (k / d) := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
      exact hcop.dvd_of_dvd_mul_left hm_dvd
  have hrew : ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ (k * j)) = ∏ j ∈ Finset.Icc 1 n, (1 + ζ ^ j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [ζ]
    rw [pow_mul]
  rw [hrew]
  by_cases hdn : d ∣ n
  · rw [if_pos hdn]
    obtain ⟨r, hr⟩ := hdn
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      rw [this, mul_zero] at hr
      omega
    have hr_le : r ≤ n := by nlinarith
    have hm_eq : m = 2 * r := by
      have : d * m = d * (2 * r) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩) ?_
    have hsq : (ζ ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hm_eq, hζ_prim.pow_eq_one]
    have hne1 : ζ ^ r ≠ 1 := hζ_prim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hfac : (ζ ^ r - 1) * (ζ ^ r + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact absurd (sub_eq_zero.mp h1) hne1
    · linear_combination hm1
  · rw [if_neg hdn]
    have hd_even : d % 2 = 0 := by
      by_contra hodd
      have hcop : Nat.Coprime d 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      exact hdn (hcop.dvd_of_dvd_mul_left hd_dvd_2n)
    set h := d / 2
    have hd_eq : d = 2 * h := by omega
    have hn_eq : n = h * m := by nlinarith
    have hm_odd : m % 2 = 1 := by
      by_contra hnot
      have h2m : 2 ∣ m := by omega
      obtain ⟨t, ht⟩ := h2m
      exact hdn ⟨t, by nlinarith⟩
    rw [hn_eq, prod_Icc_periodic hm_pos hζ_prim.pow_eq_one h, prod_one_add_primRoot_odd hm_odd hζ_prim]

private lemma question2_all_powers (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (ξ : ℂ)
    (hξ : IsPrimitiveRoot ξ (2 * n)) :
    ∃ hW : ∀ w ∈ W n, map n (T n ^ k) w ∈ W n,
      LinearMap.trace ℂ (W n) ((map n (T n ^ k)).restrict hW) =
        (if Nat.gcd k (2 * n) ∣ n then (0 : ℂ) else (2 : ℂ) ^ (Nat.gcd k (2 * n) / 2)) ∧
      LinearMap.trace ℂ (W n) ((map n (T n ^ k)).restrict hW) =
        ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ (k * j)) := by
  refine ⟨inv_T_pow n k, trace_T_pow_closed hn k, ?_⟩
  rw [trace_T_pow_closed hn k, prod_xi_pow_closed hn k hξ]

end OMA.S_mo_338889_c2

open OMA.S_mo_338889_c2 exteriorPower

theorem OMA.solution : type_of% @OMA.S_mo_338889_c2.main := by
  refine ⟨?_, question1_counterexample, question2_all_powers⟩
  intro n hn ξ hξ
  obtain ⟨hW, _, hprod⟩ := question2_all_powers n hn 1 ξ hξ
  have hT1 : T n ^ 1 = T n := pow_one (T n)
  have hW1 : ∀ w ∈ W n, map n (T n) w ∈ W n := by simpa [hT1] using hW
  refine ⟨hW1, ?_⟩
  have hprod1 : ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ (1 * j)) = ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ j) := by
    simp
  have hres : (map n (T n)).restrict hW1 = (map n (T n ^ 1)).restrict hW := by
    ext ⟨w, hw⟩
    simp [hT1]
  rw [hres, hprod, hprod1]
