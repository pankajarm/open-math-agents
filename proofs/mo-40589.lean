import OMAStatements.S_mo_40589

open OMA.S_mo_40589 Matrix

def W26cc {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ) : Subgroup Γ where
  carrier := connectedComponentIn (A : Set Γ) 1
  one_mem' := mem_connectedComponentIn A.one_mem
  mul_mem' := by
    intro x y hx hy
    have hxA : x ∈ A := connectedComponentIn_subset _ _ hx
    have h1 : (fun z => x * z) '' connectedComponentIn (A : Set Γ) 1 ⊆
        connectedComponentIn (A : Set Γ) x := by
      apply IsPreconnected.subset_connectedComponentIn
      · exact isPreconnected_connectedComponentIn.image _
          (continuous_const.mul continuous_id).continuousOn
      · exact ⟨1, mem_connectedComponentIn A.one_mem, mul_one x⟩
      · rintro _ ⟨z, hz, rfl⟩; exact A.mul_mem hxA (connectedComponentIn_subset _ _ hz)
    rw [← connectedComponentIn_eq hx] at h1
    exact h1 ⟨y, hy, rfl⟩
  inv_mem' := by
    intro x hx
    have h1 : (fun z => z⁻¹) '' connectedComponentIn (A : Set Γ) 1 ⊆
        connectedComponentIn (A : Set Γ) 1 := by
      apply IsPreconnected.subset_connectedComponentIn
      · exact isPreconnected_connectedComponentIn.image _ continuous_inv.continuousOn
      · exact ⟨1, mem_connectedComponentIn A.one_mem, inv_one⟩
      · rintro _ ⟨z, hz, rfl⟩; exact A.inv_mem (connectedComponentIn_subset _ _ hz)
    exact h1 ⟨x, hx, rfl⟩

lemma W26cc_le {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ) : W26cc A ≤ A := fun x hx => connectedComponentIn_subset _ _ hx

lemma W26cc_closed {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ) (hA : IsClosed (A : Set Γ)) : IsClosed (W26cc A : Set Γ) := by
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn A.one_mem))
    (closure_minimal (connectedComponentIn_subset _ _) hA)

lemma W26cc_conn {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ) : IsConnected (W26cc A : Set Γ) :=
  isConnected_connectedComponentIn_iff.2 A.one_mem

lemma W26cc_path {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Subgroup Γ) (f : ℝ → Γ) (hf : Continuous f) (hf0 : f 0 = 1) (hfA : ∀ t, f t ∈ A)
    (t : ℝ) : f t ∈ W26cc A :=
  (isPreconnected_range hf).subset_connectedComponentIn ⟨0, hf0⟩
    (Set.range_subset_iff.2 hfA) ⟨t, rfl⟩

lemma W26cc_sub {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A B : Subgroup Γ) (hBA : B ≤ A) (hB : IsPreconnected (B : Set Γ)) : B ≤ W26cc A :=
  fun _ hx => hB.subset_connectedComponentIn B.one_mem hBA hx

def W26SL : Subgroup (RealGL 3) where
  carrier := {g | (g : RealMatrix 3).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, det_mul] at *
    rw [ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have := congrArg det (Units.inv_mul a)
    rw [det_mul, ha, mul_one, det_one] at this
    exact this

def W26SO : Subgroup (RealGL 3) where
  carrier := {g | ((g⁻¹ : RealGL 3) : RealMatrix 3) = (g : RealMatrix 3)ᵀ ∧
    (g : RealMatrix 3).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, _root_.mul_inv_rev, Units.val_mul, det_mul, transpose_mul] at *
    rw [ha.1, hb.1, ha.2, hb.2, one_mul]; exact ⟨rfl, rfl⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, inv_inv] at *
    refine ⟨by rw [ha.1, transpose_transpose], ?_⟩
    have := congrArg det (Units.inv_mul a)
    rw [det_mul, ha.2, mul_one, det_one] at this
    exact this

lemma W26SL_closed : IsClosed (W26SL : Set (RealGL 3)) :=
  isClosed_eq (Units.continuous_val.matrix_det) continuous_const

lemma W26SO_closed : IsClosed (W26SO : Set (RealGL 3)) :=
  (isClosed_eq Units.continuous_coe_inv Units.continuous_val.matrix_transpose).inter
    (isClosed_eq (Units.continuous_val.matrix_det) continuous_const)

lemma W26SO_le : W26SO ≤ W26SL := fun _ h => h.2

def W26trv (i j : Fin 3) (h : i ≠ j) (s : ℝ) : RealGL 3 :=
  ⟨transvection i j s, transvection i j (-s),
    by rw [transvection_mul_transvection_same i j h]; simp,
    by rw [transvection_mul_transvection_same i j h]; simp⟩

lemma W26trv_cont (i j : Fin 3) (h : i ≠ j) : Continuous (W26trv i j h) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun s : ℝ => transvection i j s)
    apply continuous_matrix; intro a b
    simp only [transvection, Matrix.add_apply, single_apply]
    split_ifs <;> fun_prop
  · show Continuous (fun s : ℝ => transvection i j (-s))
    apply continuous_matrix; intro a b
    simp only [transvection, Matrix.add_apply, single_apply]
    split_ifs <;> fun_prop

lemma W26trv_mem (i j : Fin 3) (h : i ≠ j) (s : ℝ) : W26trv i j h s ∈ W26cc W26SL :=
  W26cc_path W26SL (W26trv i j h) (W26trv_cont i j h)
    (Units.ext (by simp [W26trv])) (fun t => det_transvection_of_ne i j h t) s

lemma W26_extract (A X Y : RealMatrix 3)
    (h : ∀ t : ℝ, A * ((1 + t • X + t^2 • Y) * A * (1 + (-t) • X + t^2 • Y)) =
      ((1 + t • X + t^2 • Y) * A * (1 + (-t) • X + t^2 • Y)) * A) :
    (2:ℝ) • (A * X * A) = A * A * X + X * A * A := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc] at h1 h2 h3 h4
  simp only [Matrix.mul_assoc]
  linear_combination (norm := module) (2/3 : ℝ) • h1 - (2/3 : ℝ) • h2 - (1/12 : ℝ) • h3 +
    (1/12 : ℝ) • h4

def W26N (K D : RealMatrix 3) (t : ℝ) : RealMatrix 3 := 1 + t • ((2:ℝ) • K) + t^2 • D

lemma W26_pos (t : ℝ) : (1 + t^2) ≠ 0 := by positivity

noncomputable def W26rot (K D : RealMatrix 3)
    (hN : ∀ t : ℝ, W26N K D t * W26N K D (-t) = ((1 + t^2)^2 : ℝ) • (1 : RealMatrix 3))
    (t : ℝ) : RealGL 3 :=
  ⟨(1 + t^2)⁻¹ • W26N K D t, (1 + t^2)⁻¹ • W26N K D (-t),
    by rw [smul_mul_smul_comm, hN, smul_smul]; field_simp; simp,
    by
      have := hN (-t)
      rw [neg_neg, neg_sq] at this
      rw [smul_mul_smul_comm, this, smul_smul]; field_simp; simp⟩

lemma W26rot_val (K D : RealMatrix 3) (hN) (t : ℝ) :
    ((W26rot K D hN t : RealGL 3) : RealMatrix 3) = (1 + t^2)⁻¹ • W26N K D t := rfl

lemma W26rot_inv (K D : RealMatrix 3) (hN) (t : ℝ) :
    (((W26rot K D hN t)⁻¹ : RealGL 3) : RealMatrix 3) = (1 + t^2)⁻¹ • W26N K D (-t) := rfl

lemma W26rot_cont (K D : RealMatrix 3) (hN) : Continuous (W26rot K D hN) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun t : ℝ => (1 + t^2)⁻¹ • W26N K D t)
    unfold W26N
    fun_prop (disch := intro; positivity)
  · show Continuous (fun t : ℝ => (1 + t^2)⁻¹ • W26N K D (-t))
    unfold W26N
    fun_prop (disch := intro; positivity)

lemma W26rot_mem (K D : RealMatrix 3) (hN)
    (hT : ∀ t : ℝ, (W26N K D t)ᵀ = W26N K D (-t))
    (hdet : ∀ t : ℝ, (W26N K D t).det = (1 + t^2)^3) (t : ℝ) :
    W26rot K D hN t ∈ W26cc W26SO := by
  apply W26cc_path W26SO (W26rot K D hN) (W26rot_cont K D hN)
  · apply Units.ext; simp [W26rot_val, W26N]
  · intro s
    refine ⟨?_, ?_⟩
    · rw [W26rot_inv, W26rot_val, transpose_smul, hT]
    · rw [W26rot_val, det_smul, hdet]
      simp only [Fintype.card_fin]
      field_simp

def W26Kz : RealMatrix 3 := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
def W26Dz : RealMatrix 3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
def W26Kx : RealMatrix 3 := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def W26Dx : RealMatrix 3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
def W26Ky : RealMatrix 3 := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def W26Dy : RealMatrix 3 := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

lemma W26hNz (t : ℝ) : W26N W26Kz W26Dz t * W26N W26Kz W26Dz (-t) =
    ((1 + t^2)^2 : ℝ) • (1 : RealMatrix 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W26N, W26Kz, W26Dz, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
lemma W26hNx (t : ℝ) : W26N W26Kx W26Dx t * W26N W26Kx W26Dx (-t) =
    ((1 + t^2)^2 : ℝ) • (1 : RealMatrix 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W26N, W26Kx, W26Dx, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
lemma W26hNy (t : ℝ) : W26N W26Ky W26Dy t * W26N W26Ky W26Dy (-t) =
    ((1 + t^2)^2 : ℝ) • (1 : RealMatrix 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W26N, W26Ky, W26Dy, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma W26hTz (t : ℝ) : (W26N W26Kz W26Dz t)ᵀ = W26N W26Kz W26Dz (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W26N, W26Kz, W26Dz]
lemma W26hTx (t : ℝ) : (W26N W26Kx W26Dx t)ᵀ = W26N W26Kx W26Dx (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W26N, W26Kx, W26Dx]
lemma W26hTy (t : ℝ) : (W26N W26Ky W26Dy t)ᵀ = W26N W26Ky W26Dy (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W26N, W26Ky, W26Dy]

lemma W26hdz (t : ℝ) : (W26N W26Kz W26Dz t).det = (1 + t^2)^3 := by
  simp [W26N, W26Kz, W26Dz, det_fin_three]; ring
lemma W26hdx (t : ℝ) : (W26N W26Kx W26Dx t).det = (1 + t^2)^3 := by
  simp [W26N, W26Kx, W26Dx, det_fin_three]; ring
lemma W26hdy (t : ℝ) : (W26N W26Ky W26Dy t).det = (1 + t^2)^3 := by
  simp [W26N, W26Ky, W26Dy, det_fin_three]; ring

lemma W26_rot_comm (K D : RealMatrix 3) (hN) (A : RealMatrix 3)
    (h : ∀ t, A * (((W26rot K D hN t : RealGL 3) : RealMatrix 3) * A *
      (((W26rot K D hN t)⁻¹ : RealGL 3) : RealMatrix 3)) =
      (((W26rot K D hN t : RealGL 3) : RealMatrix 3) * A *
      (((W26rot K D hN t)⁻¹ : RealGL 3) : RealMatrix 3)) * A) :
    (2:ℝ) • (A * ((2:ℝ) • K) * A) = A * A * ((2:ℝ) • K) + ((2:ℝ) • K) * A * A := by
  apply W26_extract A ((2:ℝ) • K) D
  intro t
  have := h t
  rw [W26rot_val, W26rot_inv] at this
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at this
  have hc : ((1 + t^2)⁻¹ * (1 + t^2)⁻¹ : ℝ) ≠ 0 := by positivity
  have := smul_right_injective (RealMatrix 3) hc this
  unfold W26N at this
  rw [neg_sq] at this
  exact this

lemma W26_SO_minor (A K : RealMatrix 3) (hAAt : A * Aᵀ = 1) (hAtA : Aᵀ * A = 1)
    (E : (2:ℝ) • (A * ((2:ℝ) • K) * A) = A * A * ((2:ℝ) • K) + ((2:ℝ) • K) * A * A) :
    (4:ℝ) • K = (2:ℝ) • (A * (K * Aᵀ)) + (2:ℝ) • (Aᵀ * (K * A)) := by
  have hL : ∀ X : RealMatrix 3, Aᵀ * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hAtA, Matrix.one_mul]
  have E' := congrArg (fun M => Aᵀ * M * Aᵀ) E
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    smul_smul, hAAt, Matrix.mul_one, hL] at E'
  rw [show (4:ℝ) = 2 * 2 by norm_num, E']

lemma W26_SO_final (A : RealMatrix 3) (hAAt : A * Aᵀ = 1) (hdet : A.det = 1)
    (m1 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) (m2 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = 1)
    (m3 : A 0 0 * A 2 2 - A 0 2 * A 2 0 = 1) : A = 1 := by
  have r : ∀ i : Fin 3, A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hAAt i) i
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    nlinarith [this]
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have k1 : (A 0 0 ^ 2 + A 0 1 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2) =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0)^2 + (A 0 0 * A 1 0 + A 0 1 * A 1 1)^2 := by ring
  have k2 : (A 1 1 ^ 2 + A 1 2 ^ 2) * (A 2 1 ^ 2 + A 2 2 ^ 2) =
      (A 1 1 * A 2 2 - A 1 2 * A 2 1)^2 + (A 1 1 * A 2 1 + A 1 2 * A 2 2)^2 := by ring
  have k3 : (A 0 0 ^ 2 + A 0 2 ^ 2) * (A 2 0 ^ 2 + A 2 2 ^ 2) =
      (A 0 0 * A 2 2 - A 0 2 * A 2 0)^2 + (A 0 0 * A 2 0 + A 0 2 * A 2 2)^2 := by ring
  rw [m1] at k1
  rw [m2] at k2
  rw [m3] at k3
  have z : ∀ x y p q s : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ p → 0 ≤ q → p + x = 1 → q + y = 1 →
      p * q = 1 ^ 2 + s ^ 2 → x = 0 ∧ y = 0 := by
    intro x y p q s hx hy hp hq h1 h2 h3
    constructor <;> nlinarith [mul_nonneg hp hy, mul_nonneg hq hx, sq_nonneg s]
  obtain ⟨a02, a12⟩ := z (A 0 2 ^ 2) (A 1 2 ^ 2) _ _ _ (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) (by linarith) (by linarith) k1
  obtain ⟨a10, a20⟩ := z (A 1 0 ^ 2) (A 2 0 ^ 2) _ _ _ (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) (by linarith) (by linarith) k2
  obtain ⟨a01, a21⟩ := z (A 0 1 ^ 2) (A 2 1 ^ 2) _ _ _ (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity) (by linarith) (by linarith) k3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at a02 a12 a10 a20 a01 a21
  rw [det_fin_three, a02, a12, a10, a20, a01, a21] at hdet
  rw [a01, a10] at m1
  rw [a12, a21] at m2
  rw [a02, a20] at m3
  have h22 : A 2 2 = 1 := by
    have : A 0 0 * A 1 1 * A 2 2 = 1 := by linarith
    rw [show A 0 0 * A 1 1 = 1 by linarith, one_mul] at this; exact this
  have h00 : A 0 0 = 1 := by rw [h22] at m3; linarith
  have h11 : A 1 1 = 1 := by rw [h22] at m2; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, a01, a02, a10, a12, a20, a21]

lemma W26_trv_comm (A : RealMatrix 3) (i j : Fin 3) (h : i ≠ j)
    (hc : ∀ s, A * (((W26trv i j h s : RealGL 3) : RealMatrix 3) * A *
      (((W26trv i j h s)⁻¹ : RealGL 3) : RealMatrix 3)) =
      (((W26trv i j h s : RealGL 3) : RealMatrix 3) * A *
      (((W26trv i j h s)⁻¹ : RealGL 3) : RealMatrix 3)) * A) :
    (2:ℝ) • (A * single i j 1 * A) = A * A * single i j 1 + single i j 1 * A * A := by
  apply W26_extract A (single i j 1) 0
  intro t
  have e1 : ((W26trv i j h t : RealGL 3) : RealMatrix 3) = 1 + t • single i j 1 + t^2 • 0 := by
    simp [W26trv, transvection, smul_single]
  have e2 : (((W26trv i j h t)⁻¹ : RealGL 3) : RealMatrix 3) =
      1 + (-t) • single i j 1 + t^2 • 0 := by
    show transvection i j (-t) = _
    simp only [transvection, smul_single, smul_zero, add_zero, smul_eq_mul, mul_one]
  have := hc t
  rw [e1, e2] at this
  exact this

lemma W26_trv_off (A : RealMatrix 3) (i j : Fin 3) (h : i ≠ j)
    (E : (2:ℝ) • (A * single i j 1 * A) = A * A * single i j 1 + single i j 1 * A * A) :
    A j i = 0 ∧ 2 * A i i * A j j = (A * A) i i + (A * A) j j := by
  have e1 := congrFun (congrFun E j) i
  have e2 := congrFun (congrFun E i) j
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, single_apply] at e1 e2 ⊢ <;>
    exact ⟨by nlinarith, by linarith⟩

lemma W26_solv {K : Type*} [Group K]
    (hK : ∀ a : K, (∀ g : K, a * (g * a * g⁻¹) = (g * a * g⁻¹) * a) → a = 1)
    (N : Subgroup K) (hN : N.Normal) (hs : IsSolvable N) : N = ⊥ := by
  let D : ℕ → Subgroup K := fun m => (derivedSeries N m).map N.subtype
  have hD0 : D 0 = N := by
    simp only [D, derivedSeries_zero]
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hDs : ∀ m, D (m+1) = ⁅D m, D m⁆ := by
    intro m; simp only [D, derivedSeries_succ, Subgroup.map_commutator]
  have hDn : ∀ m, (D m).Normal := by
    intro m
    induction m with
    | zero => rw [hD0]; exact hN
    | succ m ih => rw [hDs]; exact Subgroup.commutator_normal (D m) (D m)
  have hab : ∀ m, D (m+1) = ⊥ → D m = ⊥ := by
    intro m h
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    apply hK
    intro g
    have hga : g * a * g⁻¹ ∈ D m := (hDn m).conj_mem a ha g
    have hmem := Subgroup.commutator_mem_commutator ha hga
    rw [← hDs, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  obtain ⟨k, hk⟩ := (Group.isSolvable_def (G := N)).mp hs
  have hDk : D k = ⊥ := by simp [D, hk]
  have key : ∀ j, D j = ⊥ → D 0 = ⊥ := by
    intro j
    induction j with
    | zero => exact id
    | succ j ih => exact fun h => ih (hab j h)
  rw [← hD0]; exact key k hDk

lemma W26_G_triv (a : ↥(W26cc W26SL))
    (ha : ∀ g : ↥(W26cc W26SL), a * (g * a * g⁻¹) = (g * a * g⁻¹) * a) : a = 1 := by
  set A : RealMatrix 3 := ((a : RealGL 3) : RealMatrix 3) with hAdef
  have hdet : A.det = 1 := W26cc_le W26SL a.2
  have hE : ∀ i j (h : i ≠ j),
      (2:ℝ) • (A * single i j 1 * A) = A * A * single i j 1 + single i j 1 * A * A := by
    intro i j h
    apply W26_trv_comm A i j h
    intro s
    have := ha ⟨W26trv i j h s, W26trv_mem i j h s⟩
    have := congrArg (fun x : ↥(W26cc W26SL) => ((x : RealGL 3) : RealMatrix 3)) this
    simpa using this
  have off := fun i j h => W26_trv_off A i j h (hE i j h)
  obtain ⟨a10, d01⟩ := off 0 1 (by decide)
  obtain ⟨a01, _⟩ := off 1 0 (by decide)
  obtain ⟨a20, _⟩ := off 0 2 (by decide)
  obtain ⟨a02, _⟩ := off 2 0 (by decide)
  obtain ⟨a21, d12⟩ := off 1 2 (by decide)
  obtain ⟨a12, _⟩ := off 2 1 (by decide)
  simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a01, a20, a02, a21, a12] at d01 d12
  have e1 : A 0 0 = A 1 1 := by nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  have e2 : A 1 1 = A 2 2 := by nlinarith [sq_nonneg (A 1 1 - A 2 2)]
  rw [det_fin_three, a10, a01, a20, a02, a21, a12, ← e2, ← e1] at hdet
  have h00 : A 0 0 = 1 := by
    have : (A 0 0 - 1) * ((A 0 0 + 1/2)^2 + 3/4) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith [sq_nonneg (A 0 0 + 1/2)]
  have hA : A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a10, a01, a20, a02, a21, a12, ← e2, ← e1, h00]
  apply Subtype.ext; apply Units.ext
  simpa [hAdef] using hA

lemma W26_G2_triv (a : ↥(W26cc W26SO))
    (ha : ∀ g : ↥(W26cc W26SO), a * (g * a * g⁻¹) = (g * a * g⁻¹) * a) : a = 1 := by
  set A : RealMatrix 3 := ((a : RealGL 3) : RealMatrix 3) with hAdef
  have hSO := W26cc_le W26SO a.2
  have hAAt : A * Aᵀ = 1 := by rw [hAdef, ← hSO.1]; exact Units.mul_inv _
  have hAtA : Aᵀ * A = 1 := by rw [hAdef, ← hSO.1]; exact Units.inv_mul _
  have hrot : ∀ (K D : RealMatrix 3) (hN : ∀ t : ℝ, W26N K D t * W26N K D (-t) =
      ((1 + t^2)^2 : ℝ) • (1 : RealMatrix 3))
      (hT : ∀ t : ℝ, (W26N K D t)ᵀ = W26N K D (-t))
      (hd : ∀ t : ℝ, (W26N K D t).det = (1 + t^2)^3),
      (4:ℝ) • K = (2:ℝ) • (A * (K * Aᵀ)) + (2:ℝ) • (Aᵀ * (K * A)) := by
    intro K D hN hT hd
    apply W26_SO_minor A K hAAt hAtA
    apply W26_rot_comm K D hN A
    intro t
    have := ha ⟨W26rot K D hN t, W26rot_mem K D hN hT hd t⟩
    have := congrArg (fun x : ↥(W26cc W26SO) => ((x : RealGL 3) : RealMatrix 3)) this
    simpa using this
  have hz := congrFun (congrFun (hrot W26Kz W26Dz W26hNz W26hTz W26hdz) 1) 0
  have hx := congrFun (congrFun (hrot W26Kx W26Dx W26hNx W26hTx W26hdx) 2) 1
  have hy := congrFun (congrFun (hrot W26Ky W26Dy W26hNy W26hTy W26hdy) 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, W26Kz, W26Kx, W26Ky, vecMul, dotProduct,
    transpose_apply] at hz hx hy
  have hA : A = 1 := W26_SO_final A hAAt hSO.2 (by linarith) (by linarith) (by linarith)
  apply Subtype.ext; apply Units.ext
  simpa [hAdef] using hA

lemma W26_G_ss : IsConnectedSemisimple (W26cc W26SL) :=
  ⟨W26cc_closed _ W26SL_closed, W26cc_conn _, fun N hN _ _ hs => W26_solv W26_G_triv N hN hs⟩

lemma W26_G2_ss : IsConnectedSemisimple (W26cc W26SO) :=
  ⟨W26cc_closed _ W26SO_closed, W26cc_conn _, fun N hN _ _ hs => W26_solv W26_G2_triv N hN hs⟩

lemma W26_bot_ss : IsConnectedSemisimple (⊥ : Subgroup (RealGL 3)) := by
  refine ⟨?_, ?_, fun N _ _ _ _ => Subgroup.eq_bot_of_subsingleton N⟩
  · rw [Subgroup.coe_bot]; exact isClosed_singleton
  · rw [Subgroup.coe_bot]; exact isConnected_singleton

lemma W26_rowbd (M : RealMatrix 3) (hM : M * Mᵀ = 1) (i j : Fin 3) :
    -1 ≤ M i j ∧ M i j ≤ 1 := by
  have := congrFun (congrFun hM i) i
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  have hsq : M i j ^ 2 ≤ M i 0 * M i 0 + M i 1 * M i 1 + M i 2 * M i 2 := by
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (M i 0), sq_nonneg (M i 1), sq_nonneg (M i 2)]
  constructor <;> nlinarith [hsq]

lemma W26SO_compact : IsCompact (W26SO : Set (RealGL 3)) := by
  rw [Units.isInducing_embedProduct.isCompact_iff]
  let S : Set (RealMatrix 3) := {M | M * Mᵀ = 1 ∧ M.det = 1}
  have hS : IsCompact S := by
    have hB : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 =>
        Set.Icc (-1:ℝ) 1) :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
    apply IsCompact.of_isClosed_subset hB
    · exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
        continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
    · intro M hM
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
      intro i j
      exact W26_rowbd M hM.1 i j
  have hEq : Units.embedProduct (RealMatrix 3) '' (W26SO : Set (RealGL 3)) =
      (fun M => (M, MulOpposite.op Mᵀ)) '' S := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.val, ⟨?_, hu.2⟩, ?_⟩
      · rw [← hu.1]; exact u.mul_inv
      · simp [hu.1]
    · rintro ⟨M, hM, rfl⟩
      have hM2 : Mᵀ * M = 1 := mul_eq_one_comm.mp hM.1
      refine ⟨⟨M, Mᵀ, hM.1, hM2⟩, ⟨rfl, hM.2⟩, ?_⟩
      simp
  rw [hEq]
  exact hS.image (continuous_id.prodMk
    (MulOpposite.continuous_op.comp continuous_id.matrix_transpose))

lemma W26G2_compact : IsCompact (W26cc W26SO : Set (RealGL 3)) :=
  W26SO_compact.of_isClosed_subset (W26cc_closed _ W26SO_closed) (W26cc_le W26SO)

lemma W26G_noncompact : ¬ IsCompact (W26cc W26SL : Set (RealGL 3)) := by
  intro hc
  have hcont : Continuous (fun u : RealGL 3 => (u : RealMatrix 3) 0 1) :=
    Units.continuous_val.matrix_elem 0 1
  obtain ⟨B, hB⟩ := (hc.image hcont).bddAbove
  have hmem := W26trv_mem 0 1 (by decide) (B + 1)
  have := hB ⟨_, hmem, rfl⟩
  simp [W26trv, transvection, single_apply] at this
  linarith

lemma W26_bot_cs : IsCartanStable (⊥ : Subgroup (RealGL 3)) := by
  intro g hg
  rw [Subgroup.mem_bot] at hg ⊢
  rw [hg, inv_one, star_one]

lemma W26_G2_cs : IsCartanStable (W26cc W26SO) := by
  intro g hg
  have hSO := W26cc_le W26SO hg
  have : star g⁻¹ = g := by
    apply Units.ext
    rw [Units.coe_star, hSO.1, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  rw [this]; exact hg

lemma W26_G_cs : IsCartanStable (W26cc W26SL) := by
  intro g hg
  have hφ : Continuous (fun u : RealGL 3 => star u⁻¹) := continuous_star.comp continuous_inv
  have hsub : (fun u : RealGL 3 => star u⁻¹) '' (W26cc W26SL : Set (RealGL 3)) ⊆
      (W26cc W26SL : Set (RealGL 3)) := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_connectedComponentIn.image _ hφ.continuousOn
    · exact ⟨1, mem_connectedComponentIn W26SL.one_mem, by simp⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hdet : (u : RealMatrix 3).det = 1 := W26cc_le W26SL hu
      show ((star u⁻¹ : RealGL 3) : RealMatrix 3).det = 1
      rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, det_transpose]
      have := congrArg det (Units.inv_mul u)
      rw [det_mul, hdet, mul_one, det_one] at this
      exact this
  exact hsub ⟨g, hg, rfl⟩

lemma W26SL_alg : IsRealAlgebraicSubgroup W26SL := by
  refine ⟨{(Matrix.of fun i j => (MvPolynomial.X (Sum.inl (i, j)) :
      MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℝ)).det - 1}, fun g => ?_⟩
  simp only [Set.mem_singleton_iff, forall_eq, map_sub, map_one]
  rw [RingHom.map_det]
  have : (MvPolynomial.eval (Sum.elim (fun ij => (g : RealMatrix 3) ij.1 ij.2)
      (fun ij => (↑(g⁻¹) : RealMatrix 3) ij.1 ij.2))).mapMatrix
      (Matrix.of fun i j => (MvPolynomial.X (Sum.inl (i, j)) :
        MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℝ)) = (g : RealMatrix 3) := by
    ext i j; simp
  rw [this, sub_eq_zero]
  rfl

lemma W26_cent : HasCompactCentralizer (W26cc W26SO) (W26cc W26SL) := by
  unfold HasCompactCentralizer
  apply Set.Subsingleton.isCompact
  suffices h : ∀ x ∈ ((Subgroup.centralizer (W26cc W26SO : Set (RealGL 3)) ⊓ W26cc W26SL :
      Subgroup (RealGL 3)) : Set (RealGL 3)), x = 1 by
    intro x hx y hy; rw [h x hx, h y hy]
  intro x hx
  obtain ⟨hc, hG⟩ := Subgroup.mem_inf.mp hx
  have hdet : (x : RealMatrix 3).det = 1 := W26cc_le W26SL hG
  have hz := Subgroup.mem_centralizer_iff.mp hc _
    (W26rot_mem W26Kz W26Dz W26hNz W26hTz W26hdz 1)
  have hxr := Subgroup.mem_centralizer_iff.mp hc _
    (W26rot_mem W26Kx W26Dx W26hNx W26hTx W26hdx 1)
  have ez := congrArg (fun u : RealGL 3 => (u : RealMatrix 3)) hz
  have ex := congrArg (fun u : RealGL 3 => (u : RealMatrix 3)) hxr
  simp only [Units.val_mul, W26rot_val] at ez ex
  have hRz : (1 + (1:ℝ)^2)⁻¹ • W26N W26Kz W26Dz 1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W26N, W26Kz, W26Dz] <;> norm_num
  have hRx : (1 + (1:ℝ)^2)⁻¹ • W26N W26Kx W26Dx 1 = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W26N, W26Kx, W26Dx] <;> norm_num
  rw [hRz] at ez
  rw [hRx] at ex
  set X := (x : RealMatrix 3) with hX
  have z02 := congrFun (congrFun ez 0) 2
  have z12 := congrFun (congrFun ez 1) 2
  have z20 := congrFun (congrFun ez 2) 0
  have z21 := congrFun (congrFun ez 2) 1
  have z01 := congrFun (congrFun ez 0) 1
  have x01 := congrFun (congrFun ex 0) 1
  have x10 := congrFun (congrFun ex 1) 0
  have x02 := congrFun (congrFun ex 0) 2
  have x20 := congrFun (congrFun ex 2) 0
  have x12 := congrFun (congrFun ex 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at z02 z12 z20 z21 z01 x01 x10 x02 x20 x12
  have e02 : X 0 2 = 0 := by linarith
  have e12 : X 1 2 = 0 := by linarith
  have e20 : X 2 0 = 0 := by linarith
  have e21 : X 2 1 = 0 := by linarith
  have e01 : X 0 1 = 0 := by linarith
  have e10 : X 1 0 = 0 := by linarith
  have d1 : X 0 0 = X 1 1 := by linarith
  have d2 : X 1 1 = X 2 2 := by linarith
  rw [det_fin_three, e02, e12, e20, e21, e01, e10, ← d2, ← d1] at hdet
  have h00 : X 0 0 = 1 := by
    have : (X 0 0 - 1) * ((X 0 0 + 1/2)^2 + 3/4) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith [sq_nonneg (X 0 0 + 1/2)]
  apply Units.ext
  rw [← hX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, e12, e20, e21, e01, e10, ← d2, ← d1, h00]

lemma W26_cbot (H : Subgroup (RealGL 3)) :
    (Subgroup.centralizer ((⊥ : Subgroup (RealGL 3)) : Set (RealGL 3)) ⊓ H) = H := by
  have : Subgroup.centralizer ((⊥ : Subgroup (RealGL 3)) : Set (RealGL 3)) = ⊤ := by
    ext g; simp [Subgroup.mem_centralizer_iff]
  rw [this, top_inf_eq]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40589.main) := by
  intro h
  have hG2G : W26cc W26SO ≤ W26cc W26SL :=
    W26cc_sub W26SL (W26cc W26SO) (le_trans (W26cc_le _) W26SO_le) (W26cc_conn _).isPreconnected
  have h12 : HasCompactCentralizer (⊥ : Subgroup (RealGL 3)) (W26cc W26SO) := by
    unfold HasCompactCentralizer; rw [W26_cbot]; exact W26G2_compact
  have hc := h 3 ⊥ (W26cc W26SO) (W26cc W26SL) bot_le hG2G ⟨W26SL, W26SL_alg, rfl⟩
    W26_bot_ss W26_G2_ss W26_G_ss W26_bot_cs W26_G2_cs W26_G_cs h12 W26_cent
  apply W26G_noncompact
  unfold HasCompactCentralizer at hc
  rwa [W26_cbot] at hc
