import OMAStatements.S_mo_77612
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_77612

open Matrix

section gen

variable {K : Type} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}

theorem D_par (C : FramedComplex K r) (S : StrictContraction C) (p q : TotalIdx r)
    (h : p.1.1 % 2 = q.1.1 % 2) : (C.d + S.s) p q = 0 := by
  rw [Matrix.add_apply, C.deg_d p q (by omega), S.deg_s p q (by omega), add_zero]

theorem sum_restrict (P : TotalIdx r → Prop) [DecidablePred P] (f : TotalIdx r → K)
    (hf : ∀ m, ¬ P m → f m = 0) : ∑ m, f m = ∑ m : {m // P m}, f m.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun m : {m // ¬ P m} => f m.1)
      (fun m _ => hf m.1 m.2), add_zero]

theorem D_sq (C : FramedComplex K r) (S : StrictContraction C) :
    (C.d + S.s) * (C.d + S.s) = 1 := by
  rw [add_mul, mul_add, mul_add, C.d_sq, S.s_sq, ← S.homotopy]
  abel

theorem eo_oe (C : FramedComplex K r) (S : StrictContraction C) :
    evenToOdd C S * oddToEven C S = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [evenToOdd, oddToEven]
  have h := congrFun (congrFun (D_sq C S) p.1) q.1
  rw [Matrix.mul_apply, sum_restrict (fun m => m.1.1 % 2 = 0)] at h
  · rw [h]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Matrix.one_apply_ne hpq, Matrix.one_apply_ne (fun h => hpq (Subtype.ext h))]
  · intro m hm
    have := p.2
    rw [D_par C S p.1 m (by omega), zero_mul]

theorem oe_eo (C : FramedComplex K r) (S : StrictContraction C) :
    oddToEven C S * evenToOdd C S = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [evenToOdd, oddToEven]
  have h := congrFun (congrFun (D_sq C S) p.1) q.1
  rw [Matrix.mul_apply, sum_restrict (fun m => m.1.1 % 2 = 1)] at h
  · rw [h]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Matrix.one_apply_ne hpq, Matrix.one_apply_ne (fun h => hpq (Subtype.ext h))]
  · intro m hm
    have := p.2
    rw [D_par C S p.1 m (by omega), zero_mul]

theorem card_eq_of_inv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β K) (N : Matrix β α K) (h1 : N * M = 1) (h2 : M * N = 1) :
    Fintype.card α = Fintype.card β := by
  let f : (β → K) ≃ₗ[K] (α → K) := LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' N)
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
  have := f.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
  exact this.symm

theorem torsion_mul_inv (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
    (S : StrictContraction C) :
    torsion e C S * ((evenToOdd C S).submatrix e id).det = 1 := by
  rw [torsion, ← Matrix.det_mul, Matrix.submatrix_mul_equiv, oe_eo, Matrix.submatrix_id_id,
    Matrix.det_one]

theorem part1 (C : FramedComplex K r) (S : StrictContraction C) :
    evenToOdd C S * oddToEven C S = 1 ∧
      oddToEven C S * evenToOdd C S = 1 ∧
      Fintype.card (EvenIdx r) = Fintype.card (OddIdx r) ∧
      ∀ e : EvenIdx r ≃ OddIdx r, torsion e C S ≠ 0 :=
  ⟨eo_oe C S, oe_eo C S, card_eq_of_inv _ _ (eo_oe C S) (oe_eo C S),
    fun e => left_ne_zero_of_mul_eq_one (torsion_mul_inv e C S)⟩

/-! ## Part 2 -/

theorem det_one_add_nil {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι K)
    (h : N * N = 0) : (1 + N).det = 1 := by
  have hnil : IsNilpotent N := ⟨2, by rw [pow_two, h]⟩
  have hc : N.charpoly = Polynomial.X ^ Fintype.card ι :=
    sub_eq_zero.mp (IsNilpotent.eq_zero (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil))
  have := Matrix.eval_charpoly N (-1)
  rw [hc] at this
  have e : Matrix.scalar ι (-1 : K) - N = -(1 + N) := by
    rw [map_neg, map_one]; abel
  rw [e, Matrix.det_neg, Polynomial.eval_pow, Polynomial.eval_X] at this
  have hne : ((-1 : K)) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have := mul_left_cancel₀ hne (this.symm.trans (mul_one _).symm)
  exact this

/-- degree shift -/
def Shift (X : Matrix (TotalIdx r) (TotalIdx r) K) (k : ℤ) : Prop :=
  ∀ p q, X p q ≠ 0 → (p.1.1 : ℤ) = q.1.1 + k

theorem shift_d (C : FramedComplex K r) : Shift C.d (-1) := by
  intro p q h
  by_contra hc
  exact h (C.deg_d p q (by omega))

theorem shift_s {C : FramedComplex K r} (S : StrictContraction C) : Shift S.s 1 := by
  intro p q h
  by_contra hc
  exact h (S.deg_s p q (by omega))

theorem shift_mul {X Y : Matrix (TotalIdx r) (TotalIdx r) K} {a b : ℤ} (hX : Shift X a)
    (hY : Shift Y b) : Shift (X * Y) (a + b) := by
  intro p q h
  rw [Matrix.mul_apply] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hX p m (left_ne_zero_of_mul hm)
  have h2 := hY m q (right_ne_zero_of_mul hm)
  omega

theorem shift_sub {X Y : Matrix (TotalIdx r) (TotalIdx r) K} {a : ℤ} (hX : Shift X a)
    (hY : Shift Y a) : Shift (X - Y) a := by
  intro p q h
  rw [Matrix.sub_apply] at h
  by_cases hx : X p q = 0
  · rw [hx, zero_sub, neg_ne_zero] at h; exact hY p q h
  · exact hX p q hx

theorem dsd (C : FramedComplex K r) (S : StrictContraction C) : C.d * (S.s * C.d) = C.d := by
  have := congrArg (· * C.d) S.homotopy
  simp only [add_mul, mul_assoc, C.d_sq, mul_zero, add_zero, one_mul] at this
  exact this

theorem X_eq (C : FramedComplex K r) (S1 S2 : StrictContraction C) :
    (C.d + S2.s) * (C.d + S1.s) = 1 + (S2.s - S1.s) * C.d + S2.s * S1.s := by
  rw [add_mul, mul_add, mul_add, C.d_sq, sub_mul, ← S1.homotopy]
  abel

theorem A_sq (C : FramedComplex K r) (S1 S2 : StrictContraction C) :
    (S2.s - S1.s) * C.d * ((S2.s - S1.s) * C.d) = 0 := by
  simp only [sub_mul, mul_sub, mul_assoc, dsd]
  abel

theorem sum_block {P : TotalIdx r → Prop} [DecidablePred P] {Q : {x // P x} → Prop}
    [DecidablePred Q] (g : TotalIdx r → K)
    (hg : ∀ x : TotalIdx r, g x ≠ 0 → ∃ h : P x, Q ⟨x, h⟩) :
    ∑ m : {y : {x // P x} // Q y}, g m.1.1 = ∑ x : TotalIdx r, g x := by
  rw [sum_restrict P g (fun x hx => by
    by_contra hne
    obtain ⟨h, -⟩ := hg x hne
    exact hx h)]
  rw [Fintype.sum_subtype_add_sum_subtype Q (fun y => g y.1) |>.symm]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun y : {y : {x // P x} // ¬ Q y} => g y.1.1)
    (fun y _ => by
      by_contra hne
      obtain ⟨h, hq⟩ := hg y.1.1 hne
      exact y.2 hq), add_zero]

theorem part2 (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
    (S₁ S₂ : StrictContraction C) : torsion e C S₁ = torsion e C S₂ := by
  set T : Matrix (EvenIdx r) (EvenIdx r) K := oddToEven C S₂ * evenToOdd C S₁ with hT
  have hM : oddToEven C S₂ = T * oddToEven C S₁ := by
    rw [hT, Matrix.mul_assoc, eo_oe, Matrix.mul_one]
  have htor : torsion e C S₂ = T.det * torsion e C S₁ := by
    rw [torsion, torsion, hM, ← Matrix.det_mul]
    congr 1
  set X := (C.d + S₂.s) * (C.d + S₁.s) with hX
  set A := (S₂.s - S₁.s) * C.d with hA
  set Bm := S₂.s * S₁.s with hBm
  have hTX : ∀ p q, T p q = X p.1 q.1 := by
    intro p q
    rw [hT, hX, Matrix.mul_apply, Matrix.mul_apply, sum_restrict (fun m => m.1.1 % 2 = 1)]
    · rfl
    · intro m hm
      have := p.2
      rw [D_par C S₂ p.1 m (by omega), zero_mul]
  have hXe : X = 1 + A + Bm := X_eq C S₁ S₂
  have sA : Shift A 0 := by
    have := shift_mul (shift_sub (shift_s S₂) (shift_s S₁)) (shift_d C)
    simpa using this
  have sB : Shift Bm 2 := by
    have := shift_mul (shift_s S₂) (shift_s S₁)
    simpa using this
  have hAA : A * A = 0 := A_sq C S₁ S₂
  let b : EvenIdx r → (Fin (n + 1))ᵒᵈ := fun p => OrderDual.toDual p.1.1
  have hBT : T.BlockTriangular b := by
    intro i j hij
    have hlt : i.1.1.1 < j.1.1.1 := hij
    rw [hTX, hXe, Matrix.add_apply, Matrix.add_apply]
    have h1 : (1 : Matrix (TotalIdx r) (TotalIdx r) K) i.1 j.1 = 0 := by
      apply Matrix.one_apply_ne
      intro h; rw [h] at hlt; omega
    have h2 : A i.1 j.1 = 0 := by
      by_contra h; have := sA _ _ h; omega
    have h3 : Bm i.1 j.1 = 0 := by
      by_contra h; have := sB _ _ h; omega
    rw [h1, h2, h3]; ring
  have hdetT : T.det = 1 := by
    rw [hBT.det]
    apply Finset.prod_eq_one
    intro a _
    let N : Matrix {i // b i = a} {i // b i = a} K := fun i j => A i.1.1 j.1.1
    have hblock : T.toSquareBlock b a = 1 + N := by
      ext i j
      rw [Matrix.toSquareBlock_def]
      simp only [Matrix.of_apply]
      rw [hTX, hXe, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
      have hij : i.1.1.1.val = j.1.1.1.val := by
        have := i.2.trans j.2.symm
        exact congrArg Fin.val (OrderDual.toDual.injective this)
      have h3 : Bm i.1.1 j.1.1 = 0 := by
        by_contra h; have := sB _ _ h; omega
      rw [h3, add_zero]
      congr 1
      by_cases h : i = j
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne]
        intro h'
        exact h (Subtype.ext (Subtype.ext h'))
    rw [hblock]
    apply det_one_add_nil
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have := congrFun (congrFun hAA i.1.1) j.1.1
    rw [Matrix.mul_apply, Matrix.zero_apply] at this
    rw [← this]
    exact sum_block (P := fun m => m.1.1 % 2 = 0) (Q := fun y => b y = a)
      (fun m => A i.1.1 m * A m j.1.1) (by
        intro x hx
        have hx1 := sA _ _ (left_ne_zero_of_mul hx)
        have hi := i.1.2
        have hix : i.1.1.1.1 = x.1.1 := by omega
        refine ⟨by show x.1.1 % 2 = 0; omega, ?_⟩
        refine Eq.trans ?_ i.2
        show OrderDual.toDual x.1 = OrderDual.toDual i.1.1.1
        congr 1
        exact Fin.ext hix.symm)
  rw [htor, hdetT, one_mul]

/-! ## Part 3 -/

theorem det_bd {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : ι → ℕ)
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) K) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(blockTriangular_blockDiagonal' M).det]
  rw [← Finset.prod_subset (Finset.subset_univ
    ((Finset.univ : Finset ((i : ι) × Fin (m i))).image Sigma.fst))]
  · apply Finset.prod_congr rfl
    intro a _
    have : (blockDiagonal' M).toSquareBlock Sigma.fst a =
        (M a).submatrix (Equiv.sigmaSubtype a) (Equiv.sigmaSubtype a) := by
      ext ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩
      simp only at hx hy
      subst hx; subst hy
      simp [Matrix.toSquareBlock_def, Equiv.sigmaSubtype]
    rw [this, det_submatrix_equiv_self]
  · intro a _ ha
    have : IsEmpty (Fin (m a)) :=
      ⟨fun x => ha (Finset.mem_image.mpr ⟨⟨a, x⟩, Finset.mem_univ _, rfl⟩)⟩
    exact Matrix.det_isEmpty

theorem G_restrict_det (c : ℕ) (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    Matrix.det (fun p q : {p : TotalIdx r // p.1.1 % 2 = c} => blockDiagMatrix g p.1 q.1) =
      ∏ k : {k : Fin (n + 1) // k.1 % 2 = c}, (g k.1).det := by
  let φ : {p : TotalIdx r // p.1.1 % 2 = c} ≃ Σ k : {k : Fin (n + 1) // k.1 % 2 = c}, Fin (r k.1) :=
    { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl }
  have : (fun p q : {p : TotalIdx r // p.1.1 % 2 = c} => blockDiagMatrix g p.1 q.1) =
      (blockDiagonal' (fun k : {k : Fin (n + 1) // k.1 % 2 = c} => g k.1)).submatrix φ φ := by
    ext ⟨⟨k, i⟩, hk⟩ ⟨⟨k', j⟩, hk'⟩
    simp only [Matrix.submatrix_apply, blockDiagMatrix, φ, Equiv.coe_fn_mk, blockDiagonal'_apply']
    by_cases h : k = k'
    · subst h; simp
    · rw [dif_neg h, dif_neg]
      intro h'
      exact h (congrArg Subtype.val h')
  rw [this, det_submatrix_equiv_self, det_bd]

theorem part3 (e : EvenIdx r ≃ OddIdx r)
    (C : FramedComplex K r) (S : StrictContraction C)
    (g g_inv : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K)
    (hgi : ∀ k : Fin (n + 1), g_inv k * g k = 1)
    (C' : FramedComplex K r) (S' : StrictContraction C')
    (hd : C'.d = blockDiagMatrix g * C.d * blockDiagMatrix g_inv)
    (hs : S'.s = blockDiagMatrix g * S.s * blockDiagMatrix g_inv) :
    torsion e C' S' =
      (∏ k : EvenDeg n, (g k.1).det) * (∏ k : OddDeg n, (g k.1).det)⁻¹ * torsion e C S := by
  set G := blockDiagMatrix g with hG
  set Gi := blockDiagMatrix g_inv with hGi
  have hG0 : ∀ p q, G p q ≠ 0 → p.1 = q.1 := by
    intro p q h
    by_contra hc
    exact h (by simp only [hG, blockDiagMatrix, dif_neg hc])
  have hGi0 : ∀ p q, Gi p q ≠ 0 → p.1 = q.1 := by
    intro p q h
    by_contra hc
    exact h (by simp only [hGi, blockDiagMatrix, dif_neg hc])
  let Gee : Matrix (EvenIdx r) (EvenIdx r) K := fun p q => G p.1 q.1
  let Gio : Matrix (OddIdx r) (OddIdx r) K := fun p q => Gi p.1 q.1
  have key : oddToEven C' S' = Gee * oddToEven C S * Gio := by
    ext p q
    simp only [oddToEven]
    rw [hd, hs, ← Matrix.add_mul, ← Matrix.mul_add]
    rw [Matrix.mul_apply, sum_restrict (fun m => m.1.1 % 2 = 1)]
    · rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      rw [Matrix.mul_apply, sum_restrict (fun m => m.1.1 % 2 = 0)]
      · rfl
      · intro m' hm'
        have hp := p.2
        have : G p.1 m' = 0 := by
          by_contra h
          have := hG0 _ _ h
          rw [← this] at hm'
          exact hm' hp
        rw [this, zero_mul]
    · intro m hm
      have hq := q.2
      have : Gi m q.1 = 0 := by
        by_contra h
        have := hGi0 _ _ h
        rw [this] at hm
        exact hm hq
      rw [this, mul_zero]
  rw [torsion, key]
  rw [← Matrix.submatrix_mul_equiv (Gee * oddToEven C S) Gio id e e]
  rw [← Matrix.submatrix_mul_equiv Gee (oddToEven C S) id (Equiv.refl _) e]
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [det_mul, det_mul, det_submatrix_equiv_self, ← torsion]
  have h1 : Gee.det = ∏ k : EvenDeg n, (g k.1).det := G_restrict_det 0 g
  have h2 : Gio.det = ∏ k : OddDeg n, (g_inv k.1).det := G_restrict_det 1 g_inv
  have h3 : ∀ k, (g_inv k).det = ((g k).det)⁻¹ := by
    intro k
    apply eq_inv_of_mul_eq_one_left
    rw [← det_mul, hgi k, det_one]
  rw [h1, h2, ← Finset.prod_inv_distrib]
  simp only [h3]
  ring

/-! ## Part 4 -/

theorem part4 (X : Type) [TopologicalSpace X]
    (K : Type) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (n : ℕ) (r : Fin (n + 1) → ℕ) (e : EvenIdx r ≃ OddIdx r)
    (C : X → FramedComplex K r) (S : ∀ x : X, StrictContraction (C x))
    (hC : ∀ p q : TotalIdx r, Continuous (fun x => (C x).d p q))
    (hS : ∀ p q : TotalIdx r, Continuous (fun x => (S x).s p q)) :
    Continuous (fun x => torsion e (C x) (S x)) ∧
      ∀ x : X, torsion e (C x) (S x) ≠ 0 := by
  refine ⟨?_, fun x => (part1 (C x) (S x)).2.2.2 e⟩
  unfold torsion
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.submatrix_apply, oddToEven, Matrix.add_apply, id]
  exact (hC _ _).add (hS _ _)

end gen

/-! ## Part 5 -/

/-- dims -/
abbrev r5 : Fin 3 → ℕ := ![1, 2, 1]

/-- basis element -/
def ea : TotalIdx r5 := ⟨0, ⟨0, by decide⟩⟩
/-- basis element -/
def eb1 : TotalIdx r5 := ⟨1, ⟨0, by decide⟩⟩
/-- basis element -/
def eb2 : TotalIdx r5 := ⟨1, ⟨1, by decide⟩⟩
/-- basis element -/
def ec : TotalIdx r5 := ⟨2, ⟨0, by decide⟩⟩

theorem idx_cases (p : TotalIdx r5) : p = ea ∨ p = eb1 ∨ p = eb2 ∨ p = ec := by
  rcases p with ⟨k, i⟩
  have hi := i.2
  fin_cases k
  · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp at hi; simp [ea]; omega)))
  · have : i.val = 0 ∨ i.val = 1 := by simp at hi; omega
    rcases this with h | h
    · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [eb1, h])))
    · right; right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [eb2, h])))
  · right; right; right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp at hi; simp [ec]; omega)))

theorem univ_eq : (Finset.univ : Finset (TotalIdx r5)) = {ea, eb1, eb2, ec} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact idx_cases p

theorem sum_four {K : Type} [Field K] (f : TotalIdx r5 → K) :
    ∑ p, f p = f ea + f eb1 + f eb2 + f ec := by
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem ne_ab1 : ea ≠ eb1 := by decide
theorem ne_ab2 : ea ≠ eb2 := by decide
theorem ne_ac : ea ≠ ec := by decide
theorem ne_b1b2 : eb1 ≠ eb2 := by decide
theorem ne_b1c : eb1 ≠ ec := by decide
theorem ne_b2c : eb2 ≠ ec := by decide

section fam

variable {K : Type} [Field K]

/-- differential -/
def dM (t : K) : Matrix (TotalIdx r5) (TotalIdx r5) K := fun p q =>
  if p = ea ∧ q = eb1 then t else if p = eb2 ∧ q = ec then 1 else 0

/-- contraction -/
def sM (t : K) : Matrix (TotalIdx r5) (TotalIdx r5) K := fun p q =>
  if p = eb1 ∧ q = ea then t⁻¹ else if p = ec ∧ q = eb2 then 1 else 0

theorem dM_deg (t : K) (p q : TotalIdx r5) (h : q.1.1 ≠ p.1.1 + 1) : dM t p q = 0 := by
  unfold dM
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; exact absurd rfl h
  · obtain ⟨rfl, rfl⟩ := h2; exact absurd rfl h
  · rfl

theorem sM_deg (t : K) (p q : TotalIdx r5) (h : p.1.1 ≠ q.1.1 + 1) : sM t p q = 0 := by
  unfold sM
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; exact absurd rfl h
  · obtain ⟨rfl, rfl⟩ := h2; exact absurd rfl h
  · rfl

theorem dM_sq (t : K) : dM t * dM t = 0 := by
  ext p q
  rw [Matrix.mul_apply, sum_four]
  rcases idx_cases p with rfl | rfl | rfl | rfl <;> rcases idx_cases q with rfl | rfl | rfl | rfl <;>
    simp [dM, ne_ab1, ne_ab2, ne_ac, ne_b1b2, ne_b1c, ne_b2c, ne_ab1.symm, ne_ab2.symm,
      ne_ac.symm, ne_b1b2.symm, ne_b1c.symm, ne_b2c.symm]

theorem sM_sq (t : K) : sM t * sM t = 0 := by
  ext p q
  rw [Matrix.mul_apply, sum_four]
  rcases idx_cases p with rfl | rfl | rfl | rfl <;> rcases idx_cases q with rfl | rfl | rfl | rfl <;>
    simp [sM, ne_ab1, ne_ab2, ne_ac, ne_b1b2, ne_b1c, ne_b2c, ne_ab1.symm, ne_ab2.symm,
      ne_ac.symm, ne_b1b2.symm, ne_b1c.symm, ne_b2c.symm]

theorem dM_hom (t : K) (ht : t ≠ 0) : dM t * sM t + sM t * dM t = 1 := by
  ext p q
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_four, sum_four]
  rcases idx_cases p with rfl | rfl | rfl | rfl <;> rcases idx_cases q with rfl | rfl | rfl | rfl <;>
    simp [dM, sM, ht, ne_ab1, ne_ab2, ne_ac, ne_b1b2, ne_b1c, ne_b2c, ne_ab1.symm, ne_ab2.symm,
      ne_ac.symm, ne_b1b2.symm, ne_b1c.symm, ne_b2c.symm, Matrix.one_apply]

/-- the family -/
def Cfam (t : {t : K // t ≠ 0}) : FramedComplex K r5 :=
  ⟨dM t.1, dM_deg t.1, dM_sq t.1⟩

/-- the contraction family -/
def Sfam (t : {t : K // t ≠ 0}) : StrictContraction (Cfam t) :=
  ⟨sM t.1, sM_deg t.1, sM_sq t.1, dM_hom t.1 t.2⟩

end fam

theorem pa : ea.1.1 % 2 = 0 := by decide
theorem pc : ec.1.1 % 2 = 0 := by decide
theorem pb1 : eb1.1.1 % 2 = 1 := by decide
theorem pb2 : eb2.1.1 % 2 = 1 := by decide

/-- framing bijection -/
def e5 : EvenIdx r5 ≃ OddIdx r5 where
  toFun p := if p.1 = ea then ⟨eb1, pb1⟩ else ⟨eb2, pb2⟩
  invFun q := if q.1 = eb1 then ⟨ea, pa⟩ else ⟨ec, pc⟩
  left_inv := by
    rintro ⟨p, hp⟩
    rcases idx_cases p with rfl | rfl | rfl | rfl
    · simp
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · simp [ne_ac.symm, ne_b1b2.symm]
  right_inv := by
    rintro ⟨p, hp⟩
    rcases idx_cases p with rfl | rfl | rfl | rfl
    · exact absurd hp (by decide)
    · simp
    · simp [ne_ac.symm, ne_b1b2.symm]
    · exact absurd hp (by decide)

theorem even_cases (p : EvenIdx r5) : p = ⟨ea, pa⟩ ∨ p = ⟨ec, pc⟩ := by
  rcases p with ⟨p, hp⟩
  rcases idx_cases p with rfl | rfl | rfl | rfl
  · left; rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · right; rfl

theorem part5 (K : Type) [Field K] :
    let r : Fin 3 → ℕ := ![1, 2, 1]
    ∃ (e : EvenIdx r ≃ OddIdx r)
      (C : { t : K // t ≠ 0 } → FramedComplex K r)
      (S : ∀ t : { t : K // t ≠ 0 }, StrictContraction (C t)),
      ∀ t : { t : K // t ≠ 0 }, torsion e (C t) (S t) = t.1 := by
  intro r
  refine ⟨e5, Cfam, Sfam, ?_⟩
  intro t
  unfold torsion
  have hdiag : (oddToEven (Cfam t) (Sfam t)).submatrix id e5 =
      Matrix.diagonal (fun p : EvenIdx r5 => if p.1 = ea then t.1 else 1) := by
    ext p q
    rcases even_cases p with rfl | rfl <;> rcases even_cases q with rfl | rfl <;>
      simp [oddToEven, e5, Cfam, Sfam, dM, sM, ne_ab1, ne_ab2, ne_ac, ne_b1b2, ne_b1c, ne_b2c,
        ne_ab1.symm, ne_ab2.symm, ne_ac.symm, ne_b1b2.symm, ne_b1c.symm, ne_b2c.symm,
        Matrix.diagonal]
  rw [hdiag, Matrix.det_diagonal]
  have huniv : (Finset.univ : Finset (EvenIdx r5)) = {⟨ea, pa⟩, ⟨ec, pc⟩} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact even_cases p
  rw [huniv, Finset.prod_pair (by decide)]
  simp [ne_ac.symm]

end OMA.S_mo_77612

theorem OMA.solution : type_of% @OMA.S_mo_77612.main :=
  ⟨fun _ _ _ _ C S => OMA.S_mo_77612.part1 C S,
    fun _ _ _ _ e C S₁ S₂ => OMA.S_mo_77612.part2 e C S₁ S₂,
    fun _ _ _ _ e C S g g_inv _ hgi C' S' hd hs =>
      OMA.S_mo_77612.part3 e C S g g_inv hgi C' S' hd hs,
    OMA.S_mo_77612.part4,
    OMA.S_mo_77612.part5⟩
