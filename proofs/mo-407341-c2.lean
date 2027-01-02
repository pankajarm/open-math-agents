import OMAStatements.S_mo_407341_c2
import Mathlib

open OMA.S_mo_407341_c2

namespace OMA.P_mo_407341_c2

section elem
variable {D : Type*} [DivisionRing D]

lemma upper_mul (x y : D) : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) D) * !![1, y; 0, 1] =
    !![1, x + y; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma lower_mul (x y : D) : (!![1, 0; x, 1] : Matrix (Fin 2) (Fin 2) D) * !![1, 0; y, 1] =
    !![1, 0; x + y, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper elementary matrix. -/
def up (x : D) : GL2 D where
  val := !![1, x; 0, 1]
  inv := !![1, -x; 0, 1]
  val_inv := by rw [upper_mul]; simp [Matrix.one_fin_two]
  inv_val := by rw [upper_mul]; simp [Matrix.one_fin_two]

/-- Lower elementary matrix. -/
def lo (x : D) : GL2 D where
  val := !![1, 0; x, 1]
  inv := !![1, 0; -x, 1]
  val_inv := by rw [lower_mul]; simp [Matrix.one_fin_two]
  inv_val := by rw [lower_mul]; simp [Matrix.one_fin_two]

lemma up_mem (x : D) : up x ∈ E2 D := Subgroup.subset_closure ⟨x, Or.inl rfl⟩
lemma lo_mem (x : D) : lo x ∈ E2 D := Subgroup.subset_closure ⟨x, Or.inr rfl⟩

/-- Diagonal matrix. -/
def dg (x y : Dˣ) : GL2 D where
  val := !![(x : D), 0; 0, (y : D)]
  inv := !![((x⁻¹ : Dˣ) : D), 0; 0, ((y⁻¹ : Dˣ) : D)]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma dg_mul (x y z w : Dˣ) : dg x y * dg z w = dg (x * z) (y * w) := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

lemma dg_inv_mem (x : Dˣ) : dg x x⁻¹ ∈ E2 D := by
  have h : dg x x⁻¹ = up (x : D) * lo (-((x⁻¹ : Dˣ) : D)) * up (x : D) * (up (-1) * lo 1 * up (-1)) := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dg, up, lo, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  exact mul_mem (mul_mem (mul_mem (up_mem _) (lo_mem _)) (up_mem _))
    (mul_mem (mul_mem (up_mem _) (lo_mem _)) (up_mem _))

lemma dg_comm_mem (x y l : Dˣ) : dg (x * y * x⁻¹ * y⁻¹ * l) l⁻¹ ∈ E2 D := by
  have h : dg (x * y * x⁻¹ * y⁻¹ * l) l⁻¹ =
      dg x x⁻¹ * dg y y⁻¹ * dg (y * x)⁻¹ (y * x)⁻¹⁻¹ * dg l l⁻¹ := by
    simp only [dg_mul]
    congr 1 <;> group
  rw [h]
  exact mul_mem (mul_mem (mul_mem (dg_inv_mem _) (dg_inv_mem _)) (dg_inv_mem _)) (dg_inv_mem _)

/-- A matrix commuting with all elementary matrices is scalar, with central entry. -/
lemma scalar_of_comm (Z : Matrix (Fin 2) (Fin 2) D)
    (hu : ∀ x : D, Z * !![1, x; 0, 1] = !![1, x; 0, 1] * Z)
    (hl : ∀ x : D, Z * !![1, 0; x, 1] = !![1, 0; x, 1] * Z) :
    ∃ z : D, Z = !![z, 0; 0, z] ∧ ∀ x, z * x = x * z := by
  have h1 := fun x => congrFun (congrFun (hu x) 0) 0
  have h2 := fun x => congrFun (congrFun (hu x) 0) 1
  have h3 := fun x => congrFun (congrFun (hl x) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  have hc : Z 1 0 = 0 := by have := h1 1; simpa using this
  have hb : Z 0 1 = 0 := by have := h3 1; simpa using this
  have h4 : ∀ x, Z 0 0 * x = x * Z 1 1 := by
    intro x; have := h2 x; rw [hb] at this; simpa using this
  have hd : Z 0 0 = Z 1 1 := by simpa using h4 1
  refine ⟨Z 0 0, ?_, fun x => by rw [h4 x, ← hd]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd]

lemma center_scalar {G : Subgroup (GL2 D)} (hG : E2 D ≤ G) {Z : G} (hZ : Z ∈ Subgroup.center G) :
    ∃ z : D, Z.val.val = !![z, 0; 0, z] ∧ ∀ x, z * x = x * z := by
  rw [Subgroup.mem_center_iff] at hZ
  refine scalar_of_comm _ (fun x => ?_) (fun x => ?_)
  · have := congrArg (fun g : G => g.val.val) (hZ ⟨up x, hG (up_mem x)⟩)
    exact this.symm
  · have := congrArg (fun g : G => g.val.val) (hZ ⟨lo x, hG (lo_mem x)⟩)
    exact this.symm

/-- Lifting a factorization into two elements of square one. -/
lemma lift {H : Type*} [Group H] {A : H} {s t : ModCenter H} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (h : (A : ModCenter H) = s * t) :
    ∃ T Z : H, Z ∈ Subgroup.center H ∧ A * T * A = T * Z := by
  obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective t
  have h1 : S ^ 2 ∈ Subgroup.center H := by
    rw [← QuotientGroup.eq_one_iff]; exact hs
  have h2 : T ^ 2 ∈ Subgroup.center H := by
    rw [← QuotientGroup.eq_one_iff]; exact ht
  have h3 : (S * T)⁻¹ * A ∈ Subgroup.center H := by
    rw [← QuotientGroup.eq]; exact h.symm
  set W := (S * T)⁻¹ * A with hW
  have hA : A = S * T * W := by rw [hW]; group
  refine ⟨T, S ^ 2 * T ^ 2 * W ^ 2, mul_mem (mul_mem h1 h2) (pow_mem h3 2), ?_⟩
  rw [Subgroup.mem_center_iff] at h1 h2 h3
  calc A * T * A = S * T * (W * T) * (S * T * W) := by rw [hA]; group
    _ = S * T ^ 2 * (W * (S * T * W)) := by rw [← h3 T]; simp only [pow_two, mul_assoc]
    _ = (S * T ^ 2) * (S * T * W * W) := by rw [← h3 (S * T * W)]
    _ = T ^ 2 * S * (S * T * W * W) := by rw [h2 S]
    _ = T ^ 2 * (S ^ 2 * T) * W ^ 2 := by simp only [pow_two, mul_assoc]
    _ = T ^ 2 * (T * S ^ 2) * W ^ 2 := by rw [h1 T]
    _ = T * (T ^ 2 * S ^ 2) * W ^ 2 := by group
    _ = T * (S ^ 2 * T ^ 2) * W ^ 2 := by rw [h2 (S ^ 2)]
    _ = _ := by group

end elem

section noncomm
variable {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
  [FiniteDimensional F D]

/-- If all multiplicative commutators are central, the division ring is commutative. -/
lemma exists_comm (h : ∃ x y : D, x * y ≠ y * x) :
    ∃ x y : Dˣ, ¬ ∀ w : D, ((x * y * x⁻¹ * y⁻¹ : Dˣ) : D) * w = w * ((x * y * x⁻¹ * y⁻¹ : Dˣ) : D) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, hxy⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp at hxy
  have hy : y ≠ 0 := by rintro rfl; simp at hxy
  have hx1 : 1 + x ≠ 0 := by
    intro h0
    have : x = -1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
    rw [this] at hxy; simp at hxy
  have e : ∀ x : D, ∀ hx : x ≠ 0, ∃ z : D, (∀ w, z * w = w * z) ∧ x * y = z * (y * x) := by
    intro x hx
    refine ⟨_, hcon (Units.mk0 x hx) (Units.mk0 y hy), ?_⟩
    simp [mul_assoc, hx, hy]
  obtain ⟨z, hz, e1⟩ := e x hx
  obtain ⟨z', hz', e2⟩ := e (1 + x) hx1
  have e3 : y * (1 + z * x) = y * (z' + z' * x) := by
    have : y + z * (y * x) = z' * y + z' * (y * x) := by
      rw [← e1, ← mul_add]
      have e4 := e2
      rw [add_mul, one_mul, mul_add, mul_one] at e4
      exact e4
    calc y * (1 + z * x) = y + z * (y * x) := by rw [mul_add, mul_one, ← mul_assoc, ← hz y, mul_assoc]
      _ = _ := this
      _ = _ := by rw [mul_add, ← mul_assoc y z' x, ← hz' y, mul_assoc]
  have e5 := mul_left_cancel₀ hy e3
  have e6 : (z - z') * x = z' - 1 := by
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (z * x), e5]
  by_cases hzz : z = z'
  · rw [hzz, sub_self, zero_mul] at e6
    have : z = 1 := by rw [hzz]; exact (sub_eq_zero.mp e6.symm)
    rw [this, one_mul] at e1
    exact hxy e1
  · have hne : z - z' ≠ 0 := sub_ne_zero.mpr hzz
    apply hxy
    apply mul_left_cancel₀ hne
    have hc : ∀ w, (z - z') * w = w * (z - z') := by
      intro w; rw [sub_mul, mul_sub, hz, hz']
    calc (z - z') * (x * y) = (z' - 1) * y := by rw [← mul_assoc, e6]
      _ = y * (z' - 1) := by rw [sub_mul, mul_sub, hz', one_mul, mul_one]
      _ = y * ((z - z') * x) := by rw [e6]
      _ = (z - z') * (y * x) := by rw [← mul_assoc, ← hc, mul_assoc]

omit [Algebra.IsCentral F D] in
include F in
lemma infinite_center (h : ∃ x y : D, x * y ≠ y * x) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite D := Module.finite_of_finite F
  obtain ⟨x, y, hxy⟩ := h
  exact hxy ((Finite.isDomain_to_isField D).mul_comm x y)

lemma exists_scalar [Infinite F] (n : ℕ) (hn : 0 < n) : ∃ l : F, l ≠ 0 ∧ l ^ n ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hfin : ({0} ∪ {x : F | x ∈ (Polynomial.nthRootsFinset n (1 : F))}).Finite :=
    (Set.finite_singleton _).union (Finset.finite_toSet _)
  apply Set.infinite_univ (α := F)
  refine hfin.subset fun x _ => ?_
  by_cases hx : x = 0
  · left; exact hx
  · right
    change x ∈ Polynomial.nthRootsFinset n (1 : F)
    rw [Polynomial.mem_nthRootsFinset hn]; exact hcon x hx

omit [Algebra.IsCentral F D] in
include F in
theorem witness (h : ∃ x y : D, x * y ≠ y * x) :
    ∃ A : GL2 D, A ∈ E2 D ∧ ∀ (G : Subgroup (GL2 D)) (hA : A ∈ G), E2 D ≤ G →
      ∀ s t : ModCenter G, s ^ 2 = 1 → t ^ 2 = 1 →
        ((⟨A, hA⟩ : G) : ModCenter G) ≠ s * t := by
  have := infinite_center (F := F) h
  obtain ⟨x, y, hc⟩ := exists_comm h
  have hdim : 0 < Module.finrank F D := Module.finrank_pos
  obtain ⟨l, hl0, hl⟩ := exists_scalar (F := F) (4 * Module.finrank F D) (by omega)
  have hNc : Algebra.norm F ((x * y * x⁻¹ * y⁻¹ : Dˣ) : D) = 1 := by
    have : (Units.map (Algebra.norm F : D →* F)) (x * y * x⁻¹ * y⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      exact (mul_inv_eq_one.mpr (mul_inv_eq_iff_eq_mul.mpr (mul_comm _ _)))
    exact congrArg Units.val this
  set c : Dˣ := x * y * x⁻¹ * y⁻¹ with hcdef
  set L : Dˣ := Units.map (algebraMap F D : F →* D) (Units.mk0 l hl0) with hL
  have hLv : (L : D) = algebraMap F D l := rfl
  have hLi : ((L⁻¹ : Dˣ) : D) = algebraMap F D l⁻¹ := by
    rw [hL, ← map_inv]; rfl
  refine ⟨dg (c * L) L⁻¹, dg_comm_mem x y L, ?_⟩
  intro G hA hG s t hs ht hst
  obtain ⟨T, Z, hZ, e⟩ := lift hs ht hst
  obtain ⟨z, hzv, hzc⟩ := center_scalar hG hZ
  have e' := congrArg (fun g : G => g.val.val) e
  simp only [Subgroup.coe_mul, Units.val_mul, hzv] at e'
  have e00 := congrFun (congrFun e' 0) 0
  have e10 := congrFun (congrFun e' 1) 0
  simp only [dg, Units.val_mul, hLv, hLi, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero,
    zero_add] at e00 e10
  have e11 := congrFun (congrFun e' 1) 1
  simp only [dg, Units.val_mul, hLv, hLi, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    zero_add] at e11
  have hll : algebraMap F D l⁻¹ * algebraMap F D l = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hl0, map_one]
  by_cases hr : T.val.val 1 0 = 0
  · have hp : T.val.val 0 0 ≠ 0 := by
      intro h0
      have := congrFun (congrFun T.val.inv_mul 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0, hr] at this
    have hq : T.val.val 1 1 ≠ 0 := by
      intro h0
      have := congrFun (congrFun T.val.mul_inv 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0, hr] at this
    have hN : ∀ a : F, Algebra.norm F (algebraMap F D a) = a ^ Module.finrank F D :=
      fun a => Algebra.norm_algebraMap a
    have n1 := congrArg (Algebra.norm F) e00
    have n2 := congrArg (Algebra.norm F) e11
    have hp' : Algebra.norm F (T.val.val 0 0) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hp
    have hq' : Algebra.norm F (T.val.val 1 1) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hq
    have hNc' : Algebra.norm F (c : D) = 1 := hNc
    simp only [map_mul, hN, hNc', one_mul, inv_pow] at n1 n2
    apply hl
    have hk : l ^ Module.finrank F D ≠ 0 := pow_ne_zero _ hl0
    have m1 : Algebra.norm F z = l ^ Module.finrank F D * l ^ Module.finrank F D :=
      mul_left_cancel₀ hp' (by rw [← n1]; ring)
    have m2 : Algebra.norm F z * (l ^ Module.finrank F D * l ^ Module.finrank F D) = 1 := by
      apply mul_left_cancel₀ hq'
      rw [← mul_assoc, ← n2]; field_simp
    rw [m1] at m2
    rw [mul_comm 4, pow_mul, ← m2]; ring
  · apply hc
    have : (c : D) = z := by
      apply mul_left_cancel₀ hr
      rw [← e10, Algebra.commutes, mul_assoc, ← mul_assoc (algebraMap F D l⁻¹),
        Algebra.commutes, mul_assoc, hll, mul_one]
    intro w
    have h5 := hzc w
    rw [← this] at h5
    exact h5

end noncomm

section red

lemma det_unip {K : Type*} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (h : N * N = 0) :
    (1 + N).det = 1 := by
  have hn : IsNilpotent (-N) := ⟨2, by rw [pow_two, neg_mul_neg, h]⟩
  have h1 := sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  have h2 := congrArg (Polynomial.evalRingHom (1 : K)) h1
  rw [Matrix.charpoly, RingHom.map_det] at h2
  have h3 : (Polynomial.evalRingHom (1 : K)).mapMatrix (-N).charmatrix = 1 + N := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h3] at h2
  simpa using h2

variable {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]

lemma E2_le : E2 D ≤ SL2 F D := by
  rw [E2, Subgroup.closure_le]
  rintro u ⟨x, hx⟩ m _ φ
  have h : (u.val - 1) * (u.val - 1) = 0 := by
    rcases hx with hx | hx <;> rw [hx] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : φ u.val = 1 + φ (u.val - 1) := by rw [map_sub, map_one]; abel
  rw [h2]
  apply det_unip
  rw [← map_mul, h, map_zero]

lemma mem_E2_of_det (M : GL2 F) (h : M.val.det = 1) : M ∈ E2 F := by
  have key : ∀ M : GL2 F, M.val.det = 1 → M.val 1 0 ≠ 0 → M ∈ E2 F := by
    intro M h hc
    have e : M = up ((M.val 0 0 - 1) / M.val 1 0) * lo (M.val 1 0) *
        up ((M.val 1 1 - 1) / M.val 1 0) := by
      rw [Matrix.det_fin_two] at h
      apply Units.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [up, lo, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination h | linear_combination -h
    rw [e]
    exact mul_mem (mul_mem (up_mem _) (lo_mem _)) (up_mem _)
  by_cases hc : M.val 1 0 = 0
  · have h1 : M * lo 1 ∈ E2 F := by
      apply key
      · rw [Units.val_mul, Matrix.det_mul, h]; simp [lo, Matrix.det_fin_two]
      · rw [Matrix.det_fin_two, hc] at h
        simp only [lo, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hc]
        rintro h0; simp [h0] at h
    have := mul_mem h1 (inv_mem (lo_mem (1 : F)))
    simpa using this
  · exact key M h hc

lemma mem_SL2_iff (M : GL2 F) : M ∈ SL2 F F ↔ M.val.det = 1 := by
  refine ⟨fun h => ?_, fun h => E2_le (mem_E2_of_det M h)⟩
  have h1 := h 2 (by simp [Module.finrank_matrix]) (Algebra.ofId F (AlgebraicClosure F)).mapMatrix
  have h2 : ((Algebra.ofId F (AlgebraicClosure F)).mapMatrix M.val).det =
      algebraMap F (AlgebraicClosure F) M.val.det := by
    rw [RingHom.map_det]; rfl
  rw [h2] at h1
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [h1, map_one]

end red

section field
variable {F : Type*} [Field F]

lemma center_iff (Z : SL2 F F) : Z ∈ Subgroup.center (SL2 F F) ↔
    ∃ z : F, Z.val.val = !![z, 0; 0, z] := by
  constructor
  · intro h
    obtain ⟨z, h, _⟩ := center_scalar E2_le h
    exact ⟨z, h⟩
  · rintro ⟨z, h⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext; apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, h]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Order two in the quotient means trace zero. -/
lemma order_iff (h2 : (2 : F) ≠ 0) (S : SL2 F F) :
    orderOf (S : PSL2 F F) = 2 ↔ S.val.val 0 0 + S.val.val 1 1 = 0 := by
  have hd := (mem_SL2_iff S.val).mp S.2
  rw [Matrix.det_fin_two] at hd
  rw [orderOf_eq_prime_iff, ← QuotientGroup.mk_pow, ne_eq, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff, center_iff, center_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, hn⟩
    by_contra ht
    apply hn
    have e01 := congrFun (congrFun hz 0) 1
    have e10 := congrFun (congrFun hz 1) 0
    have e00 := congrFun (congrFun hz 0) 0
    have e11 := congrFun (congrFun hz 1) 1
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e00 e11
    have b : S.val.val 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination e01 : (S.val.val 0 0 + S.val.val 1 1) * S.val.val 0 1 = 0)).resolve_left ht
    have c : S.val.val 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination e10 : (S.val.val 0 0 + S.val.val 1 1) * S.val.val 1 0 = 0)).resolve_left ht
    have d : S.val.val 0 0 - S.val.val 1 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination e00 - e11 : (S.val.val 0 0 + S.val.val 1 1) * (S.val.val 0 0 - S.val.val 1 1) = 0)).resolve_left ht
    refine ⟨S.val.val 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, c, ← sub_eq_zero.mp d]
  · intro ht
    have h11 : S.val.val 1 1 = - S.val.val 0 0 := by linear_combination ht
    rw [h11] at hd
    constructor
    · refine ⟨-1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
        first | ring1 | linear_combination hd | linear_combination -hd
    · rintro ⟨z, hz⟩
      have e01 := congrFun (congrFun hz 0) 1
      have e00 := congrFun (congrFun hz 0) 0
      have e11 := congrFun (congrFun hz 1) 1
      simp at e01 e00 e11
      have : (2 : F) * z = 0 := by linear_combination ht - e00 - e11
      have hz0 := (mul_eq_zero.mp this).resolve_left h2
      rw [e01, e00, hz0] at hd
      simp at hd

lemma companion (h2 : (2 : F) ≠ 0) (a : F) (A : SL2 F F) (hA : A.val.val = !![0, 1; -1, a]) :
    IsProductOfTwoInvolutions (A : PSL2 F F) ↔ ∃ p q : F, p ^ 2 + a * p * q + q ^ 2 = -1 := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨S, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective t
    have h3 : (S * T)⁻¹ * A ∈ Subgroup.center (SL2 F F) := by
      rw [← QuotientGroup.eq]; exact h.symm
    have hs := (order_iff h2 S).mp hs
    have ht := (order_iff h2 T).mp ht
    have hd := (mem_SL2_iff S.val).mp S.2
    have hdT := (mem_SL2_iff T.val).mp T.2
    obtain ⟨z, hz⟩ := (center_iff _).mp h3
    have e : A = S * T * ((S * T)⁻¹ * A) := by group
    generalize (S * T)⁻¹ * A = W at e h3 hz
    have e' := congrArg (fun g : SL2 F F => g.val.val) e
    simp only [Subgroup.coe_mul, Units.val_mul, hz, hA] at e'
    have hz' : Matrix.det (!![z, 0; 0, z]) = 1 := by
      rw [← hz]; exact (mem_SL2_iff _).mp W.2
    have e00 := congrFun (congrFun e' 0) 0
    have e01 := congrFun (congrFun e' 0) 1
    have e10 := congrFun (congrFun e' 1) 0
    have e11 := congrFun (congrFun e' 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    rw [Matrix.det_fin_two] at hd hdT hz'
    simp at hz'
    have h11 : S.val.val 1 1 = - S.val.val 0 0 := by linear_combination hs
    have hT11 : T.val.val 1 1 = - T.val.val 0 0 := by linear_combination ht
    rw [h11] at hd e10 e11
    rw [hT11] at hdT e01 e11
    generalize S.val.val 0 0 = p at *
    generalize S.val.val 0 1 = q at *
    generalize S.val.val 1 0 = r at *
    generalize T.val.val 0 0 = u at *
    generalize T.val.val 0 1 = v at *
    generalize T.val.val 1 0 = w at *
    have hr : r = q + a * p := by
      have e00' : 0 = (p * u + q * w) * z := by
        rcases e00 with h0 | h0 <;> rw [h0] <;> ring
      linear_combination p * e00' + q * e10 + r * e01 - p * e11
    refine ⟨p, q, ?_⟩
    rw [hr] at hd
    linear_combination -hd
  · rintro ⟨p, q, h⟩
    have hdS : Matrix.det (!![p, q; q + a * p, -p]) = 1 := by
      rw [Matrix.det_fin_two]; simp; linear_combination -h
    have hdT : Matrix.det (!![q, -p - a * q; -p, -q]) = 1 := by
      rw [Matrix.det_fin_two]; simp; linear_combination -h
    obtain ⟨S, hS⟩ : ∃ S : GL2 F, S.val = !![p, q; q + a * p, -p] :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdS]; exact isUnit_one)
    obtain ⟨T, hT⟩ : ∃ T : GL2 F, T.val = !![q, -p - a * q; -p, -q] :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdT]; exact isUnit_one)
    let S' : SL2 F F := ⟨S, (mem_SL2_iff S).mpr (by rw [hS, hdS])⟩
    let T' : SL2 F F := ⟨T, (mem_SL2_iff T).mpr (by rw [hT, hdT])⟩
    refine ⟨S', T', (order_iff h2 S').mpr (by simp [S', hS]),
      (order_iff h2 T').mpr (by simp [T', hT]), ?_⟩
    have : A = S' * T' := by
      apply Subtype.ext; apply Units.ext
      simp only [Subgroup.coe_mul, Units.val_mul, hA, S', T', hS, hT]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h | linear_combination -h | linear_combination a * h
    rw [this]; rfl

lemma real_ex : ∃ A : SL2 ℝ ℝ, A.val.val = !![0, 1; -1, 0] ∧
    ¬ IsProductOfTwoInvolutions (A : PSL2 ℝ ℝ) := by
  have hd : Matrix.det (!![(0 : ℝ), 1; -1, 0]) = 1 := by simp [Matrix.det_fin_two]
  obtain ⟨S, hS⟩ : ∃ S : GL2 ℝ, S.val = !![0, 1; -1, 0] :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  refine ⟨⟨S, (mem_SL2_iff S).mpr (by rw [hS, hd])⟩, hS, ?_⟩
  rw [companion two_ne_zero 0 _ hS]
  rintro ⟨p, q, h⟩
  nlinarith [sq_nonneg p, sq_nonneg q]

end field

section fin

lemma exists_not {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    [FiniteDimensional F D] (h : ∃ x y : D, x * y ≠ y * x) :
    ∃ g : PSL2 F D, ¬ IsProductOfTwoInvolutions g := by
  obtain ⟨A, hA, hw⟩ := witness (F := F) h
  refine ⟨((⟨A, E2_le hA⟩ : SL2 F D) : PSL2 F D), ?_⟩
  rintro ⟨s, t, hs, ht, e⟩
  have hs' := pow_orderOf_eq_one s
  have ht' := pow_orderOf_eq_one t
  rw [hs] at hs'
  rw [ht] at ht'
  exact hw _ (E2_le hA) E2_le s t hs' ht' e

lemma qk (a b : Quaternion ℝ) (h : a * b = b * a) :
    a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re =
      b.re * a.imK + b.imI * a.imJ - b.imJ * a.imI + b.imK * a.re := by
  rw [← Quaternion.imK_mul, ← Quaternion.imK_mul, h]

lemma qj (a b : Quaternion ℝ) (h : a * b = b * a) :
    a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI =
      b.re * a.imJ - b.imI * a.imK + b.imJ * a.re + b.imK * a.imI := by
  rw [← Quaternion.imJ_mul, ← Quaternion.imJ_mul, h]

lemma quat_central : Algebra.IsCentral ℝ (Quaternion ℝ) := by
  constructor
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  have h1 := qk _ _ (hz ⟨0, 1, 0, 0⟩)
  have h2 := qk _ _ (hz ⟨0, 0, 1, 0⟩)
  have h3 := qj _ _ (hz ⟨0, 1, 0, 0⟩)
  norm_num at h1 h2 h3
  rw [Algebra.mem_bot]
  refine ⟨z.re, ?_⟩
  ext
  · rfl
  · change (0 : ℝ) = z.imI; linarith
  · change (0 : ℝ) = z.imJ; linarith
  · change (0 : ℝ) = z.imK; linarith

lemma quat_ex : ∃ g : PSL2 ℝ (Quaternion ℝ), ¬ IsProductOfTwoInvolutions g := by
  have := quat_central
  apply exists_not
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h => ?_⟩
  have := qk _ _ h
  norm_num at this

end fin
end OMA.P_mo_407341_c2

theorem OMA.solution : type_of% @OMA.S_mo_407341_c2.main :=
  ⟨fun F _ _ _ _ _ _ h => ⟨OMA.P_mo_407341_c2.exists_not h, OMA.P_mo_407341_c2.E2_le,
      OMA.P_mo_407341_c2.witness (F := F) h⟩,
    OMA.P_mo_407341_c2.quat_ex, fun _ _ M => OMA.P_mo_407341_c2.mem_SL2_iff M,
    fun _ _ h2 a A hA => OMA.P_mo_407341_c2.companion h2 a A hA, OMA.P_mo_407341_c2.real_ex⟩
