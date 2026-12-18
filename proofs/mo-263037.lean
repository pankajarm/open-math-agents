import OMAStatements.S_mo_263037

namespace OMA.S_mo_263037.Proof

open OMA.S_mo_263037

/-! ### Section 1: Rank-1 Determinant Identity `det (1 + vecMulVec u v) = 1 + dotProduct v u` -/

lemma det_one_add_vecMulVec {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]
    (u v : n → k) :
    (1 + Matrix.vecMulVec u v).det = 1 + dotProduct v u := by
  by_cases hu : u = 0
  · subst hu
    have h1 : (1 + Matrix.vecMulVec (0 : n → k) v) = 1 := by
      ext i j; simp [Matrix.vecMulVec]
    rw [h1, Matrix.det_one]
    simp [dotProduct]
  · have hex : ∃ i0 : n, u i0 ≠ 0 := by
      by_contra h
      apply hu
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    rcases hex with ⟨i0, hi0⟩
    let P : Matrix n n k := Matrix.of fun i j =>
      (if i = j then 1 else 0) - (if i ≠ i0 ∧ j = i0 then u i / u i0 else 0)
    let Q : Matrix n n k := Matrix.of fun i j =>
      (if i = j then 1 else 0) + (if i ≠ i0 ∧ j = i0 then u i / u i0 else 0)
    have hPQ : P * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp [P, Q]
      by_cases hi : i = i0
      · subst hi
        simp [Finset.sum_ite_eq]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        by_cases hj : j = i0
        · subst hj
          have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single j]
          · simp [hi]
          · intro b hbi hb
            have hib : i ≠ b := Ne.symm (Finset.mem_erase.mp hbi).1
            simp [hib, hb]
          · intro h; exact absurd hmem h
        · have hzero : ∀ b ∈ Finset.univ.erase i,
              ((if i = b then (1 : k) else 0) - if i ≠ i0 ∧ b = i0 then u i / u i0 else 0) *
              ((if b = j then 1 else 0) + if b ≠ i0 ∧ j = i0 then u b / u i0 else 0) = 0 := by
            intro b hb
            have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
            have hib : i ≠ b := Ne.symm hbi
            by_cases hbi0 : b = i0
            · subst hbi0; simp [hib, hj, Ne.symm hj]
            · simp [hib, hbi0]
          rw [Finset.sum_eq_zero hzero, add_zero]
          simp [hi, hj]
    let M : Matrix n n k := 1 + Matrix.vecMulVec u v
    let A : Matrix n n k := P * M * Q
    have hdetM : M.det = A.det := by
      dsimp [A]
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det M.det, mul_assoc, ← Matrix.det_mul,
        hPQ, Matrix.det_one, mul_one]
    have hPM : ∀ i j, (P * M) i j =
        (if i = j then 1 else 0) - (if i ≠ i0 ∧ j = i0 then u i / u i0 else 0) +
        (if i = i0 then u i0 * v j else 0) := by
      intro i j
      rw [Matrix.mul_apply]
      dsimp [P, M, Matrix.vecMulVec]
      by_cases hi : i = i0
      · subst hi
        simp [Matrix.one_apply, mul_add, Finset.sum_add_distrib]
      · have h1 : ∑ x : n,
            ((if i = x then (1 : k) else 0) - if i ≠ i0 ∧ x = i0 then u i / u i0 else 0) *
            ((if x = j then 1 else 0) + u x * v j) =
            ((if i = j then 1 else 0) + u i * v j) -
            (u i / u i0) * ((if i0 = j then 1 else 0) + u i0 * v j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hmem : i0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single i0]
          · simp [hi]; ring
          · intro b hb hbi0
            have hib : i ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
            simp [hib, hbi0]
          · intro h; exact absurd hmem h
        simpa [Matrix.one_apply] using h1.trans (by
          by_cases hj : j = i0
          · subst hj; simp [hi]; field_simp [hi0]; ring
          · simp [hi, hj, Ne.symm hj]; field_simp [hi0]; ring)
    have hA_ne : ∀ i j, i ≠ i0 → A i j = if i = j then 1 else 0 := by
      intro i j hi
      dsimp [A]
      rw [Matrix.mul_apply]
      have hsum : ∑ x : n, (P * M) i x * Q x j =
          ∑ x : n, ((if i = x then (1 : k) else 0) - if i ≠ i0 ∧ x = i0 then u i / u i0 else 0) *
            ((if x = j then 1 else 0) + if x ≠ i0 ∧ j = i0 then u x / u i0 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hPM i x]; simp [hi, Q]
      rw [hsum]
      have hPQij := congrArg (fun X : Matrix n n k => X i j) hPQ
      rw [Matrix.mul_apply, Matrix.one_apply] at hPQij
      exact hPQij
    have hA_i0 : A i0 i0 = 1 + dotProduct v u := by
      dsimp [A]
      rw [Matrix.mul_apply]
      have hsum : ∑ x : n, (P * M) i0 x * Q x i0 =
          ∑ x : n, ((if i0 = x then (1 : k) else 0) + u i0 * v x) *
            ((if x = i0 then 1 else 0) + if x ≠ i0 then u x / u i0 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hPM i0 x]; simp [Q]
      rw [hsum]
      have hterm : ∀ x : n,
          ((if i0 = x then (1 : k) else 0) + u i0 * v x) *
          ((if x = i0 then 1 else 0) + if x ≠ i0 then u x / u i0 else 0) =
          (if x = i0 then 1 else 0) + v x * u x := by
        intro x
        by_cases hx : x = i0
        · subst hx; simp; ring
        · simp [hx, Ne.symm hx]
          field_simp [hi0]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [dotProduct]
    rw [hdetM, Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Finset.prod_eq_single i0]
      · exact hA_i0
      · intro i _ hi; exact (hA_ne i i hi).trans (if_pos rfl)
      · intro h; exact absurd (Finset.mem_univ i0) h
    · intro σ _ hσ
      have hne : ∃ j : n, σ j ≠ i0 ∧ σ j ≠ j := by
        by_cases h0 : σ i0 = i0
        · have hex : ∃ i : n, σ i ≠ i := by
            by_contra hall; push Not at hall; apply hσ; ext x; exact hall x
          rcases hex with ⟨i, hi⟩
          have hi0' : σ i ≠ i0 := fun heq => hi (by
            have : i = i0 := σ.injective (heq.trans h0.symm)
            rw [this, h0])
          exact ⟨i, hi0', hi⟩
        · exact ⟨i0, h0, h0⟩
      rcases hne with ⟨j, hσj0, hσj⟩
      have h0 : A (σ j) j = 0 := (hA_ne (σ j) j hσj0).trans (if_neg hσj)
      have hprod0 : ∏ i : n, A (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      simp [hprod0]
    · intro h; exact absurd (Finset.mem_univ 1) h

/-! ### Section 2: Symmetric Bilinear Form `bilin` and Hyperbolic Torus Elements in `SO_4(k)` -/

lemma bilin_symm {k : Type} [Field k] (c : k) (u v : Fin 5 → k) :
    bilin c u v = bilin c v u := by
  dsimp [bilin, formJ, dotProduct, Matrix.mulVec]
  simp [Fin.sum_univ_five]
  ring

lemma bilin_add_left {k : Type} [Field k] (c : k) (u₁ u₂ v : Fin 5 → k) :
    bilin c (u₁ + u₂) v = bilin c u₁ v + bilin c u₂ v := by
  dsimp [bilin]
  exact add_dotProduct u₁ u₂ ((formJ k c).mulVec v)

lemma bilin_add_right {k : Type} [Field k] (c : k) (u v₁ v₂ : Fin 5 → k) :
    bilin c u (v₁ + v₂) = bilin c u v₁ + bilin c u v₂ := by
  rw [bilin_symm, bilin_add_left, bilin_symm c v₁ u, bilin_symm c v₂ u]

lemma bilin_smul_left {k : Type} [Field k] (c : k) (r : k) (u v : Fin 5 → k) :
    bilin c (r • u) v = r * bilin c u v := by
  dsimp [bilin]
  exact smul_dotProduct r u ((formJ k c).mulVec v)

lemma bilin_smul_right {k : Type} [Field k] (c : k) (r : k) (u v : Fin 5 → k) :
    bilin c u (r • v) = r * bilin c u v := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

lemma bilin_anisoVec {k : Type} [Field k] (c : k) (u : Fin 5 → k) :
    bilin c u (anisoVec k) = c * u 2 := by
  dsimp [bilin, formJ, anisoVec, dotProduct, Matrix.mulVec]
  simp
  ring

lemma bilin_anisoVec_self {k : Type} [Field k] (c : k) :
    bilin c (anisoVec k) (anisoVec k) = c := by
  rw [bilin_anisoVec]; simp [anisoVec]

lemma formJ_transpose {k : Type} [Field k] (c : k) :
    (formJ k c).transpose = formJ k c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formJ]

/-- Hyperbolic 1-parameter torus element `T(e, f, a)` acting by `a` on `e`, `a⁻¹` on `f`,
    and `1` on `span(e, f)⊥`. -/
def hypTorusMat' {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ) :
    Matrix (Fin 5) (Fin 5) k :=
  1 + Matrix.vecMulVec (((a : k) - 1) • e) ((formJ k c).mulVec f) +
      Matrix.vecMulVec ((((a⁻¹ : kˣ) : k) - 1) • f) ((formJ k c).mulVec e)

lemma hypTorusMat'_mulVec {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ)
    (x : Fin 5 → k) :
    (hypTorusMat' c e f a).mulVec x =
      x + (((a : k) - 1) * bilin c f x) • e +
          ((((a⁻¹ : kˣ) : k) - 1) * bilin c e x) • f := by
  ext i
  dsimp [hypTorusMat', Matrix.vecMulVec, bilin]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  have h1 : (Matrix.of fun r s => (((a : k) - 1) * e r) * ((formJ k c).mulVec f) s).mulVec x i =
      (((a : k) - 1) * dotProduct ((formJ k c).mulVec f) x) * e i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (Matrix.of fun r s => ((((a⁻¹ : kˣ) : k) - 1) * f r) * ((formJ k c).mulVec e) s).mulVec x i =
      ((((a⁻¹ : kˣ) : k) - 1) * dotProduct ((formJ k c).mulVec e) x) * f i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hbf : dotProduct ((formJ k c).mulVec f) x = dotProduct f ((formJ k c).mulVec x) := by
    rw [dotProduct_comm, ← bilin, bilin_symm, bilin]
  have hbe : dotProduct ((formJ k c).mulVec e) x = dotProduct e ((formJ k c).mulVec x) := by
    rw [dotProduct_comm, ← bilin, bilin_symm, bilin]
  rw [h1, h2, hbf, hbe]

lemma hypTorusMat'_so5 {k : Type} [Field k] (c : k) (e f : Fin 5 → k) (a : kˣ)
    (he : bilin c e e = 0) (hf : bilin c f f = 0) (hef : bilin c e f = 1) :
    (hypTorusMat' c e f a).transpose * formJ k c * hypTorusMat' c e f a = formJ k c ∧
    (hypTorusMat' c e f a).det = 1 := by
  have hfe : bilin c f e = 1 := by rw [bilin_symm, hef]
  have ha : (a : k) * ((a⁻¹ : kˣ) : k) = 1 := by exact_mod_cast a.mul_inv
  constructor
  · -- Orthogonality: check `uᵀ (Tᵀ J T) v = uᵀ J v` on basis vectors `Pi.single`
    ext i j
    have hbil : ∀ u v : Fin 5 → k,
        bilin c ((hypTorusMat' c e f a).mulVec u) ((hypTorusMat' c e f a).mulVec v) = bilin c u v := by
      intro u v
      rw [hypTorusMat'_mulVec, hypTorusMat'_mulVec]
      simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
        he, hf, hef, hfe]
      have hmul : ((a : k) - 1) * (((a⁻¹ : kˣ) : k) - 1) + ((a : k) - 1) +
          (((a⁻¹ : kˣ) : k) - 1) = 0 := by
        calc ((a : k) - 1) * (((a⁻¹ : kˣ) : k) - 1) + ((a : k) - 1) + (((a⁻¹ : kˣ) : k) - 1)
            = (a : k) * ((a⁻¹ : kˣ) : k) - 1 := by ring
          _ = 1 - 1 := by rw [ha]
          _ = 0 := sub_self 1
      rw [bilin_symm c u e, bilin_symm c u f]
      calc bilin c u v + ((a : k) - 1) * bilin c f u * bilin c e v +
              (((a⁻¹ : kˣ) : k) - 1) * bilin c e u * bilin c f v +
            ((a : k) - 1) * bilin c f v *
              (bilin c e u + ((a : k) - 1) * bilin c f u * 0 + (((a⁻¹ : kˣ) : k) - 1) * bilin c e u * 1) +
            (((a⁻¹ : kˣ) : k) - 1) * bilin c e v *
              (bilin c f u + ((a : k) - 1) * bilin c f u * 1 + (((a⁻¹ : kˣ) : k) - 1) * bilin c e u * 0)
          = bilin c u v + (bilin c f u * bilin c e v + bilin c e u * bilin c f v) *
              (((a : k) - 1) * (((a⁻¹ : kˣ) : k) - 1) + ((a : k) - 1) + (((a⁻¹ : kˣ) : k) - 1)) := by ring
        _ = bilin c u v + (bilin c f u * bilin c e v + bilin c e u * bilin c f v) * 0 := by rw [hmul]
        _ = bilin c u v := by ring
    have hspec := hbil (Pi.single i 1) (Pi.single j 1)
    dsimp [bilin] at hspec
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at hspec
    simpa [Matrix.mulVec_single] using hspec
  · -- Determinant: factor `T = (1 + u₁ v₁ᵀ) * (1 + u₂ v₂ᵀ)` since `v₁ᵀ u₂ = B(f, f) = 0`
    let M1 : Matrix (Fin 5) (Fin 5) k :=
      1 + Matrix.vecMulVec (((a : k) - 1) • e) ((formJ k c).mulVec f)
    let M2 : Matrix (Fin 5) (Fin 5) k :=
      1 + Matrix.vecMulVec ((((a⁻¹ : kˣ) : k) - 1) • f) ((formJ k c).mulVec e)
    have hfac : hypTorusMat' c e f a = M1 * M2 := by
      ext i j
      dsimp [hypTorusMat', M1, M2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      have hzero : Matrix.vecMulVec (((a : k) - 1) • e) ((formJ k c).mulVec f) *
          Matrix.vecMulVec ((((a⁻¹ : kˣ) : k) - 1) • f) ((formJ k c).mulVec e) = 0 := by
        ext r s
        rw [Matrix.mul_apply]
        dsimp [Matrix.vecMulVec]
        have hsum : ∑ x : Fin 5,
            ((((a : k) - 1) * e r) * ((formJ k c).mulVec f) x) *
            (((((a⁻¹ : kˣ) : k) - 1) * f x) * ((formJ k c).mulVec e) s) =
            ((((a : k) - 1) * e r) * ((((a⁻¹ : kˣ) : k) - 1) * ((formJ k c).mulVec e) s)) *
            bilin c f f := by
          dsimp [bilin, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsum, hf, mul_zero]
      rw [hzero, add_zero]
      simp only [Matrix.add_apply]
      ring
    rw [hfac, Matrix.det_mul, det_one_add_vecMulVec, det_one_add_vecMulVec]
    have hd1 : dotProduct ((formJ k c).mulVec f) (((a : k) - 1) • e) = (a : k) - 1 := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      change ((a : k) - 1) * bilin c e f = (a : k) - 1
      rw [hef, mul_one]
    have hd2 : dotProduct ((formJ k c).mulVec e) ((((a⁻¹ : kˣ) : k) - 1) • f) =
        ((a⁻¹ : kˣ) : k) - 1 := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      change (((a⁻¹ : kˣ) : k) - 1) * bilin c f e = ((a⁻¹ : kˣ) : k) - 1
      rw [hfe, mul_one]
    rw [hd1, hd2]
    calc (1 + ((a : k) - 1)) * (1 + (((a⁻¹ : kˣ) : k) - 1))
        = (a : k) * ((a⁻¹ : kˣ) : k) := by ring
      _ = 1 := ha

/-- Index reversal on `Fin 5`: `0 ↔ 4, 1 ↔ 3, 2 ↔ 2`. -/
def rev5 (i : Fin 5) : Fin 5 :=
  ⟨4 - i.val, by omega⟩

/-- Given linearly independent `e, u ∈ v₀⊥` (`e 2 = u 2 = 0`) with `e` isotropic and `B(e, u) = 0`,
    there exists isotropic `f ∈ v₀⊥` with `B(e, f) = 1` and `B(u, f) = 0`. -/
lemma exists_dual_iso_in_W {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (c : k)
    (e u : Fin 5 → k) (he2 : e 2 = 0) (hu2 : u 2 = 0)
    (he_iso : bilin c e e = 0) (heu : bilin c e u = 0)
    (hindep : ∀ a b : k, a • e + b • u = 0 → a = 0 ∧ b = 0) :
    ∃ f : Fin 5 → k, f 2 = 0 ∧ bilin c e f = 1 ∧ bilin c f f = 0 ∧ bilin c u f = 0 := by
  have hex : ∃ p q : Fin 5, p ≠ 2 ∧ q ≠ 2 ∧ e p * u q - e q * u p ≠ 0 := by
    by_contra hall
    push Not at hall
    have he_ne : ∃ p : Fin 5, p ≠ 2 ∧ e p ≠ 0 := by
      by_contra h0
      push Not at h0
      have he0 : e = 0 := by
        funext i
        by_cases hi : i = 2
        · subst hi; exact he2
        · exact h0 i hi
      have := hindep 1 0 (by simp [he0])
      exact one_ne_zero this.1
    rcases he_ne with ⟨p, hp2, hep⟩
    have hlin : (u p) • e + (- e p) • u = 0 := by
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hq2 : q = 2
      · subst hq2; simp [he2, hu2]
      · have hdet := hall p q hp2 hq2
        calc u p * e q + -e p * u q = -(e p * u q - e q * u p) := by ring
          _ = -0 := by rw [hdet]
          _ = 0 := neg_zero
    have := hindep (u p) (- e p) hlin
    exact hep (neg_eq_zero.mp this.2)
  rcases hex with ⟨p, q, hp2, hq2, hD⟩
  have hpq : p ≠ q := by
    intro h; subst h; exact hD (sub_self _)
  let D : k := e p * u q - e q * u p
  let f' : Fin 5 → k := fun j =>
    if j = rev5 p then u q / D else if j = rev5 q then - (u p) / D else 0
  have hrev_ne2 : ∀ i : Fin 5, i ≠ 2 → rev5 i ≠ 2 := by
    intro i hi h; apply hi; apply Fin.ext
    have := congrArg Fin.val h; dsimp [rev5] at this; omega
  have hf'2 : f' 2 = 0 := by
    dsimp [f']
    rw [if_neg (Ne.symm (hrev_ne2 p hp2)), if_neg (Ne.symm (hrev_ne2 q hq2))]
  have hbil_W : ∀ x : Fin 5 → k, x 2 = 0 →
      bilin c x f' = x p * (u q / D) + x q * (- (u p) / D) := by
    intro x hx2
    have hsum : bilin c x f' = ∑ i : Fin 5, if i = 2 then 0 else x i * f' (rev5 i) := by
      dsimp [bilin, formJ, dotProduct, Matrix.mulVec]
      simp [Fin.sum_univ_five, rev5, hx2]
    rw [hsum]
    have hterm : ∀ i : Fin 5, (if i = 2 then (0 : k) else x i * f' (rev5 i)) =
        (if i = p then x p * (u q / D) else 0) + (if i = q then x q * (- (u p) / D) else 0) := by
      intro i
      by_cases hi2 : i = 2
      · subst hi2
        rw [if_pos rfl, if_neg (Ne.symm hp2), if_neg (Ne.symm hq2), add_zero]
      · rw [if_neg hi2]
        dsimp [f']
        have hrev : ∀ a b : Fin 5, rev5 a = rev5 b ↔ a = b := by
          intro a b; constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rev5] at this; omega
          · intro h; subst h; rfl
        simp only [hrev i p, hrev i q]
        by_cases hip : i = p
        · subst hip; rw [if_pos rfl, if_pos rfl, if_neg hpq, add_zero]
        · rw [if_neg hip, if_neg hip, zero_add]
          by_cases hiq : i = q
          · subst hiq; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hiq, if_neg hiq, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hef' : bilin c e f' = 1 := by
    rw [hbil_W e he2]
    dsimp [D]
    field_simp [hD]
    ring
  have huf' : bilin c u f' = 0 := by
    rw [hbil_W u hu2]
    ring
  let f : Fin 5 → k := f' + (- (bilin c f' f' / 2)) • e
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp [f]; simp [hf'2, he2]
  · dsimp [f]
    rw [bilin_add_right, bilin_smul_right, hef', he_iso, mul_zero, add_zero]
  · dsimp [f]
    rw [bilin_add_left, bilin_add_right, bilin_add_right,
      bilin_smul_left, bilin_smul_right, bilin_smul_left, bilin_smul_right,
      he_iso, hef', bilin_symm c f' e, hef']
    field_simp [h2]
    ring
  · dsimp [f]
    rw [bilin_add_right, bilin_smul_right, huf', bilin_symm c u e, heu, mul_zero, add_zero]

/-! ### Section 3: Proof of Part (1) — Master Orbit-Torus Dichotomy -/

lemma part1_dichotomy (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (F : IsotropicFlag k c) :
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g a 1) ∨
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g 1 a) := by
  by_cases he1 : F.e1 2 = 0
  · left
    -- Case A: `e1 ∈ W = v₀⊥`
    let u2 : Fin 5 → k := F.e2 + (- F.e2 2) • anisoVec k
    have hu2_2 : u2 2 = 0 := by dsimp [u2, anisoVec]; simp
    have he1_u2 : bilin c F.e1 u2 = 0 := by
      dsimp [u2]
      rw [bilin_add_right, bilin_smul_right, F.ortho12, bilin_anisoVec, he1, mul_zero, mul_zero, add_zero]
    have hindep : ∀ a b : k, a • F.e1 + b • u2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h2eq : (a • F.e1 + b • u2) = a • F.e1 + b • F.e2 + (- (b * F.e2 2)) • anisoVec k := by
        funext i; dsimp [u2]; simp; ring
      rw [h2eq] at hab
      have hbil := congrArg (fun v => bilin c v v) hab
      have h0 : bilin c (0 : Fin 5 → k) 0 = 0 := by simp [bilin]
      rw [h0] at hbil
      simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
        F.iso1, F.iso2, F.ortho12, bilin_symm c F.e2 F.e1,
        bilin_symm c (anisoVec k) F.e1, bilin_symm c (anisoVec k) F.e2,
        bilin_anisoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, anisoVec, ite_true, he1] at hbil
      have hb2 : b * F.e2 2 = 0 := by
        have hsq : (b * F.e2 2) * (b * F.e2 2) * c = 0 := by
          have : -(b * F.e2 2) * (b * F.e2 2) * c = 0 := by
            calc -(b * F.e2 2) * (b * F.e2 2) * c
                = a * (a * 0 + b * 0 + -(b * F.e2 2) * (c * 0)) +
                  b * (a * 0 + b * 0 + -(b * F.e2 2) * (c * F.e2 2)) +
                  -(b * F.e2 2) * (c * (a * 0 + b * F.e2 2 + -(b * F.e2 2) * 1)) := by ring
              _ = 0 := hbil
          calc (b * F.e2 2) * (b * F.e2 2) * c = -(-(b * F.e2 2) * (b * F.e2 2) * c) := by ring
            _ = -0 := by rw [this]
            _ = 0 := neg_zero
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hc)
      rw [hb2, neg_zero, zero_smul, add_zero] at hab
      exact F.indep a b hab
    rcases exists_dual_iso_in_W h2 c F.e1 u2 he1 hu2_2 F.iso1 he1_u2 hindep with
      ⟨f, hf2, he1f, hff, hu2f⟩
    have he2f : bilin c F.e2 f = 0 := by
      have : F.e2 = u2 + (F.e2 2) • anisoVec k := by
        funext i; dsimp [u2]; simp
      rw [this, bilin_add_left, bilin_smul_left, hu2f, bilin_symm c (anisoVec k) f,
        bilin_anisoVec, hf2, mul_zero, mul_zero, add_zero]
    intro a
    have hso := hypTorusMat'_so5 c F.e1 f a F.iso1 hff he1f
    refine ⟨⟨hypTorusMat' c F.e1 f a, hso.1, hso.2⟩, ?_, ?_, 0, ?_⟩
    · dsimp [inSO4]
      rw [hypTorusMat'_mulVec, bilin_anisoVec, bilin_anisoVec, he1, hf2]
      simp
    · rw [hypTorusMat'_mulVec, bilin_symm c f F.e1, he1f, F.iso1]
      ext i; simp; ring
    · rw [hypTorusMat'_mulVec, bilin_symm c f F.e2, he2f, F.ortho12]
      ext i; simp
  · right
    -- Case B: `e1 2 ≠ 0`
    let r : k := F.e2 2 / F.e1 2
    let e2' : Fin 5 → k := F.e2 + (- r) • F.e1
    have he2'_2 : e2' 2 = 0 := by
      dsimp [e2', r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [he1]; ring
    have he2'_iso : bilin c e2' e2' = 0 := by
      dsimp [e2']
      rw [bilin_add_left, bilin_add_right, bilin_add_right,
        bilin_smul_left, bilin_smul_right, bilin_smul_left, bilin_smul_right,
        F.iso1, F.iso2, F.ortho12, bilin_symm c F.e2 F.e1, F.ortho12]
      ring
    have he2'_e1 : bilin c e2' F.e1 = 0 := by
      dsimp [e2']
      rw [bilin_add_left, bilin_smul_left, bilin_symm c F.e2 F.e1, F.ortho12, F.iso1]
      ring
    let u1 : Fin 5 → k := F.e1 + (- F.e1 2) • anisoVec k
    have hu1_2 : u1 2 = 0 := by dsimp [u1, anisoVec]; simp
    have he2'_u1 : bilin c e2' u1 = 0 := by
      dsimp [u1]
      rw [bilin_add_right, bilin_smul_right, he2'_e1, bilin_anisoVec, he2'_2, mul_zero, mul_zero, add_zero]
    have hindep : ∀ a b : k, a • e2' + b • u1 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h2eq : a • e2' + b • u1 = (b - a * r) • F.e1 + a • F.e2 + (- (b * F.e1 2)) • anisoVec k := by
        funext i; dsimp [e2', u1]; simp; ring
      rw [h2eq] at hab
      have hbil := congrArg (fun v => bilin c v v) hab
      have h0 : bilin c (0 : Fin 5 → k) 0 = 0 := by simp [bilin]
      rw [h0] at hbil
      simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
        F.iso1, F.iso2, F.ortho12, bilin_symm c F.e2 F.e1,
        bilin_symm c (anisoVec k) F.e1, bilin_symm c (anisoVec k) F.e2,
        bilin_anisoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, anisoVec, ite_true] at hbil
      have hzero_coeff : (b - a * r) * F.e1 2 + a * F.e2 2 = b * F.e1 2 := by
        dsimp [r]; field_simp [he1]; ring
      have hb2 : b * F.e1 2 = 0 := by
        have hsq : (b * F.e1 2) * (b * F.e1 2) * c = 0 := by
          have h1 : -(b * F.e1 2) * (b * F.e1 2) * c = 0 := by
            calc -(b * F.e1 2) * (b * F.e1 2) * c
                = (b - a * r) * ((b - a * r) * 0 + a * 0 + -(b * F.e1 2) * (c * F.e1 2)) +
                  a * ((b - a * r) * 0 + a * 0 + -(b * F.e1 2) * (c * F.e2 2)) +
                  -(b * F.e1 2) * (c * ((b - a * r) * F.e1 2 + a * F.e2 2 + -(b * F.e1 2) * 1)) -
                  2 * (-(b * F.e1 2)) * c * ((b - a * r) * F.e1 2 + a * F.e2 2 - b * F.e1 2) := by ring
              _ = 0 - 2 * (-(b * F.e1 2)) * c * (b * F.e1 2 - b * F.e1 2) := by rw [hbil, hzero_coeff]
              _ = 0 := by ring
          calc (b * F.e1 2) * (b * F.e1 2) * c = -(-(b * F.e1 2) * (b * F.e1 2) * c) := by ring
            _ = -0 := by rw [h1]
            _ = 0 := neg_zero
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hc)
      have hb0 : b = 0 := (mul_eq_zero.mp hb2).resolve_right he1
      subst hb0
      simp only [zero_mul, neg_zero, zero_smul, add_zero, zero_sub] at hab
      exact ⟨(F.indep (- (a * r)) a hab).2, rfl⟩
    rcases exists_dual_iso_in_W h2 c e2' u1 he2'_2 hu1_2 he2'_iso he2'_u1 hindep with
      ⟨f, hf2, he2'f, hff, hu1f⟩
    have he1f : bilin c F.e1 f = 0 := by
      have : F.e1 = u1 + (F.e1 2) • anisoVec k := by
        funext i; dsimp [u1]; simp
      rw [this, bilin_add_left, bilin_smul_left, hu1f, bilin_symm c (anisoVec k) f,
        bilin_anisoVec, hf2, mul_zero, mul_zero, add_zero]
    intro a
    have hso := hypTorusMat'_so5 c e2' f a he2'_iso hff he2'f
    refine ⟨⟨hypTorusMat' c e2' f a, hso.1, hso.2⟩, ?_, ?_, (1 - (a : k)) * r, ?_⟩
    · dsimp [inSO4]
      rw [hypTorusMat'_mulVec, bilin_anisoVec, bilin_anisoVec, he2'_2, hf2]
      simp
    · rw [hypTorusMat'_mulVec, bilin_symm c f F.e1, he1f, he2'_e1]
      ext i; simp
    · have he2_eq : F.e2 = e2' + r • F.e1 := by
        funext i; dsimp [e2']; simp
      have hbf2 : bilin c f F.e2 = 1 := by
        rw [he2_eq, bilin_add_right, bilin_smul_right, bilin_symm c f e2', he2'f,
          bilin_symm c f F.e1, he1f, mul_zero, add_zero]
      have hbe2 : bilin c e2' F.e2 = 0 := by
        rw [he2_eq, bilin_add_right, bilin_smul_right, he2'_iso, he2'_e1, mul_zero, add_zero]
      rw [hypTorusMat'_mulVec, hbf2, hbe2]
      ext i
      dsimp [e2']
      simp only [mul_one, mul_zero]
      ring

/-! ### Section 4: Parts (2), (3), and (4) -/

lemma part2_obstruction (k E : Type) [Field k] [Field E] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (F : IsotropicFlag k c) (chi1 chi2 delta1 delta2 : kˣ →* Eˣ)
    (hdist : OrbitDistinguished F chi1 chi2 delta1 delta2) :
    chi1 = delta1 ∨ chi2 = delta2 := by
  rcases part1_dichotomy k h2 c hc F with hL | hR
  · left
    ext a
    rcases hL a with ⟨g, hg4, hstab⟩
    have h := hdist g a 1 hg4 hstab
    simp only [map_one, mul_one] at h
    exact congrArg Units.val h
  · right
    ext a
    rcases hR a with ⟨g, hg4, hstab⟩
    have h := hdist g 1 a hg4 hstab
    simp only [map_one, one_mul] at h
    exact congrArg Units.val h

lemma part3_mackey (H E V : Type) [Field E] [AddCommGroup V] [Module E V]
    (act : H → V →ₗ[E] V) (m : ℕ) (fil : MackeyFiltration H E V act m)
    (hstep : ∀ (r : Fin m) (f : V →ₗ[E] E),
      (∀ h x, f (act h x) = f x) →
      (∀ x ∈ fil.step r.castSucc, f x = 0) →
      ∀ x ∈ fil.step r.succ, f x = 0)
    (f : V →ₗ[E] E) (hinv : ∀ h x, f (act h x) = f x) :
    f = 0 := by
  have hind : ∀ (r : ℕ) (hr : r ≤ m), ∀ x ∈ fil.step ⟨r, Nat.lt_succ_of_le hr⟩, f x = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ x hx
      have h0 : fil.step ⟨0, Nat.zero_lt_succ m⟩ = ⊥ := fil.bot_eq
      rw [h0] at hx
      rw [(Submodule.mem_bot E).mp hx, map_zero]
    | succ r ih =>
      intro hr x hx
      exact hstep ⟨r, hr⟩ f hinv (ih (Nat.le_of_succ_le hr)) x hx
  ext x
  have htop : x ∈ fil.step (Fin.last m) := by rw [fil.top_eq]; trivial
  exact hind m (le_refl m) x htop

lemma part4_generic_params (k E : Type) [Field k] [Field E] [CharZero E]
    (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
    (v : SurjectiveValuation k) (m : ℕ)
    (orbits : Fin m → IsotropicFlag k c)
    (delta1 delta2 : Fin m → (kˣ →* Eˣ))
    (bad : Finset Eˣ) :
    ∃ s1 s2 : Eˣ,
      s1 ∉ bad ∧ s2 ∉ bad ∧ s1 * s2 ∉ bad ∧ s1 * s2⁻¹ ∉ bad ∧
      ∀ r : Fin m,
        ¬ OrbitDistinguished (orbits r)
            (unramChar v s1) (unramChar v s2) (delta1 r) (delta2 r) := by
  classical
  have hinf : ∀ S : Finset Eˣ, ∃ s : Eˣ, s ∉ S := by
    intro S
    let natUnit : ℕ → Eˣ := fun n =>
      Units.mk0 ((n + 1 : ℕ) : E) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hinj : Function.Injective natUnit := by
      intro a b hab
      have hval : ((a + 1 : ℕ) : E) = ((b + 1 : ℕ) : E) := congrArg Units.val hab
      exact Nat.succ.inj (Nat.cast_injective hval)
    have hfin : ¬ Set.Infinite (S : Set Eˣ) := S.finite_toSet.not_infinite
    by_contra hall
    push Not at hall
    have hsub : Set.range natUnit ⊆ (S : Set Eˣ) := by
      rintro _ ⟨n, rfl⟩; exact hall (natUnit n)
    exact hfin ((Set.infinite_range_of_injective hinj).mono hsub)
  rcases v.surj 1 with ⟨a0, ha0⟩
  let bad1 : Finset Eˣ := bad ∪ Finset.univ.image (fun r : Fin m => delta1 r a0)
  rcases hinf bad1 with ⟨s1, hs1⟩
  have hs1_bad : s1 ∉ bad := fun h => hs1 (Finset.mem_union_left _ h)
  have hs1_d1 : ∀ r : Fin m, s1 ≠ delta1 r a0 := fun r heq =>
    hs1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩))
  let bad2 : Finset Eˣ :=
    bad ∪ Finset.univ.image (fun r : Fin m => delta2 r a0) ∪
    bad.image (fun b => s1⁻¹ * b) ∪ bad.image (fun b => b⁻¹ * s1)
  rcases hinf bad2 with ⟨s2, hs2⟩
  have hs2_bad : s2 ∉ bad := fun h =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hs2_d2 : ∀ r : Fin m, s2 ≠ delta2 r a0 := fun r heq =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩))))
  have hs12_bad : s1 * s2 ∉ bad := fun h =>
    hs2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s1 * s2, h, by group⟩)))
  have hs12inv_bad : s1 * s2⁻¹ ∉ bad := fun h =>
    hs2 (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s1 * s2⁻¹, h, by group⟩))
  refine ⟨s1, s2, hs1_bad, hs2_bad, hs12_bad, hs12inv_bad, ?_⟩
  intro r hdist
  rcases part2_obstruction k E h2 c hc (orbits r)
      (unramChar v s1) (unramChar v s2) (delta1 r) (delta2 r) hdist with h1 | h2eq
  · have h := congrArg (fun f : kˣ →* Eˣ => f a0) h1
    dsimp [unramChar] at h
    rw [ha0, zpow_one] at h
    exact hs1_d1 r h
  · have h := congrArg (fun f : kˣ →* Eˣ => f a0) h2eq
    dsimp [unramChar] at h
    rw [ha0, zpow_one] at h
    exact hs2_d2 r h

end OMA.S_mo_263037.Proof

theorem OMA.solution : type_of% @OMA.S_mo_263037.main :=
  ⟨OMA.S_mo_263037.Proof.part1_dichotomy,
   OMA.S_mo_263037.Proof.part2_obstruction,
   OMA.S_mo_263037.Proof.part3_mackey,
   OMA.S_mo_263037.Proof.part4_generic_params⟩
