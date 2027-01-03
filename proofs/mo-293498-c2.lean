import OMAStatements.S_mo_293498_c2

/-!
Proof of `OMA.S_mo_293498_c2.main`.

Source: https://mathoverflow.net/questions/293498 (asked by Ali Taghavi).
Live review status: `mo-293498` is absent from both live `open_review.json` and live
`community_review.json` (not ruled faithful; the site lists `mo-293498` as a known result
for the `SL(2, ℤ)` sub-question).

Credit: @pankajarm; extending `mo-293498` by @xor2k (parent statement PR #94999, blob
`377a6099a606`; first proof PR #95022, blob `55230f9b836a`), with shorter proofs by
@jacksundaynature, @koolkao, and @dreadloop (current shortest proof on `main`, PR #292697,
blob `e28087e05ce6`, whose `ZMod 2` reduction is adapted in Part 1).

Structure of the proof:
1. Part 1 adapts @dreadloop's `ZMod 2` reduction to prove `SL(2, ℤ)` is not divisible.
2. Part 2 proves `torusLinearMap A` is `C^∞` on `Circle × Circle` and constructs the
   explicit smooth diffeomorphism `g : Diffeomorph I2 I2 T2 T2 ∞` induced by
   `A = !![1, 1; 1, 0]` (with inverse `!![0, 1; 1, -1]`) satisfying `g ∘ g = f`.
3. Part 3 classifies all integer matrices with `A ^ 2 = !![2, 1; 1, 1]` via determinant and
   trace identities (`(a + d)^2 - 2 * det A = 3`), obtaining `A = ± !![1, 1; 1, 0]` and
   non-existence in `SL(2, ℤ)`.
4. Part 4 uses connectedness of `ℝ × ℝ` to show that any continuous lift `G : ℝ × ℝ → ℝ × ℝ`
   of a continuous square root `g` of `f` has constant integer deck translations forming a
   matrix `A` with `A ^ 2 = catMatrix`, hence `A = ± !![1, 1; 1, 0]` and `A.det = -1`.
-/

open OMA.S_mo_293498_c2
open scoped Manifold ContDiff

namespace MO293498C2Proof

private lemma sl2z_not_divisible :
    ¬ ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℕ), 1 ≤ n →
      ∃ h : Matrix.SpecialLinearGroup (Fin 2) ℤ, h ^ n = g := by
  intro H
  obtain ⟨h, hh⟩ := H ⟨!![1, 1; 0, 1], by simp⟩ 2 (by omega)
  have e := congrArg (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))) hh
  rw [map_pow] at e
  revert e
  generalize Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) h = k
  revert k
  decide

private lemma torusLinearMap_comp (A B : Matrix (Fin 2) (Fin 2) ℤ) (p : T2) :
    torusLinearMap A (torusLinearMap B p) = torusLinearMap (A * B) p := by
  ext1
  · simp only [torusLinearMap, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul,
      zpow_add]
    rw [mul_mul_mul_comm, mul_comm (B 0 0), mul_comm (B 1 0), mul_comm (B 0 1), mul_comm (B 1 1)]
  · simp only [torusLinearMap, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul,
      zpow_add]
    rw [mul_mul_mul_comm, mul_comm (B 0 0), mul_comm (B 1 0), mul_comm (B 0 1), mul_comm (B 1 1)]

private lemma torusLinearMap_one (p : T2) : torusLinearMap 1 p = p := by
  ext1 <;> simp [torusLinearMap]

private lemma torusLinearMap_contMDiff (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContMDiff I2 I2 ∞ (torusLinearMap A) := by
  have h1 : ContMDiff I2 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (Prod.fst : T2 → Circle) :=
    contMDiff_fst
  have h2 : ContMDiff I2 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (Prod.snd : T2 → Circle) :=
    contMDiff_snd
  have hz : ∀ (n : ℤ) (f : T2 → Circle),
      ContMDiff I2 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ f →
      ContMDiff I2 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun p => f p ^ n) := by
    intro n f hf
    induction n using Int.induction_on with
    | zero => simpa using contMDiff_const
    | succ k ih =>
      simp_rw [zpow_add, zpow_one]
      exact ih.mul hf
    | pred k ih =>
      simp_rw [zpow_sub, zpow_one]
      exact ih.div hf
  exact ((hz (A 0 0) Prod.fst h1).mul (hz (A 0 1) Prod.snd h2)).prodMk
    ((hz (A 1 0) Prod.fst h1).mul (hz (A 1 1) Prod.snd h2))

private lemma exists_smooth_sqrt :
    ∃ g : Diffeomorph I2 I2 T2 T2 ∞,
      (∀ x : T2, g (g x) = torusLinearMap catMatrix x) ∧
      (∀ x : T2, g x = torusLinearMap !![1, 1; 1, 0] x) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]
  have hAB : A * B = 1 := by decide
  have hBA : B * A = 1 := by decide
  have hA2 : A * A = catMatrix := by decide
  refine ⟨{
    toFun := torusLinearMap A
    invFun := torusLinearMap B
    left_inv := fun p => by rw [torusLinearMap_comp, hBA, torusLinearMap_one]
    right_inv := fun p => by rw [torusLinearMap_comp, hAB, torusLinearMap_one]
    contMDiff_toFun := torusLinearMap_contMDiff A
    contMDiff_invFun := torusLinearMap_contMDiff B
  }, ?_, fun _ => rfl⟩
  intro x
  change torusLinearMap A (torusLinearMap A x) = torusLinearMap catMatrix x
  rw [torusLinearMap_comp, hA2]

private lemma matrix_sqrt_classification (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ^ 2 = catMatrix ↔ A = !![1, 1; 1, 0] ∨ A = !![-1, -1; -1, 0] := by
  constructor
  · intro hA
    have h00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 2 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hA
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, catMatrix] using this
    have h01 : A 0 0 * A 0 1 + A 0 1 * A 1 1 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hA
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, catMatrix] using this
    have h10 : A 1 0 * A 0 0 + A 1 1 * A 1 0 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hA
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, catMatrix] using this
    have h11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hA
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, catMatrix] using this
    have hdet2 : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 = 1 := by
      have hd := congrArg Matrix.det hA
      have hc : catMatrix.det = 1 := by decide
      rw [Matrix.det_pow, Matrix.det_fin_two, hc] at hd
      exact hd
    have htr : (A 0 0 + A 1 1) ^ 2 - 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 3 := by
      linarith
    have hdet_cases : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 ∨
        A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by
      have : (A 0 0 * A 1 1 - A 0 1 * A 1 0 - 1) * (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hdet_cases with hdet | hdet
    · exfalso
      have hsq5 : (A 0 0 + A 1 1) ^ 2 = 5 := by linarith
      set t := A 0 0 + A 1 1
      have ht_le : t ≤ 2 := by nlinarith
      have ht_ge : -2 ≤ t := by nlinarith
      interval_cases t <;> norm_num at hsq5
    · have htr1 : (A 0 0 + A 1 1) ^ 2 = 1 := by linarith
      have htr_cases : A 0 0 + A 1 1 = 1 ∨ A 0 0 + A 1 1 = -1 := by
        have : (A 0 0 + A 1 1 - 1) * (A 0 0 + A 1 1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases htr_cases with ht | ht
      · left
        have hb : A 0 1 = 1 := by nlinarith
        have hc : A 1 0 = 1 := by nlinarith
        have ha : A 0 0 = 1 := by nlinarith
        have hd : A 1 1 = 0 := by linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      · right
        have hb : A 0 1 = -1 := by nlinarith
        have hc : A 1 0 = -1 := by nlinarith
        have ha : A 0 0 = -1 := by nlinarith
        have hd : A 1 1 = 0 := by linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · rintro (rfl | rfl) <;> decide

private lemma no_sl2z_sqrt :
    ¬ ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A.val ^ 2 = catMatrix := by
  rintro ⟨A, hA⟩
  have hcls := (matrix_sqrt_classification A.val).mp hA
  have hdet1 : A.val.det = 1 := A.property
  rcases hcls with h | h <;> rw [h] at hdet1 <;> norm_num [Matrix.det_fin_two] at hdet1

private lemma circle_exp_eq_iff_exists_int (x y : ℝ) :
    Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔ ∃ k : ℤ, x - y = k := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : 2 * Real.pi * (x - y) = 2 * Real.pi * k := congrArg (2 * Real.pi * ·) hk
    linarith

private lemma continuous_int_valued_const (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hint : ∀ p : ℝ × ℝ, ∃ k : ℤ, φ p = k) :
    ∀ p : ℝ × ℝ, φ p = φ (0, 0) := by
  obtain ⟨k0, hk0⟩ := hint (0, 0)
  have hclosed : IsClosed (φ ⁻¹' {(k0 : ℝ)}) := isClosed_singleton.preimage hφ
  have hopen : IsOpen (φ ⁻¹' {(k0 : ℝ)}) := by
    have heq : φ ⁻¹' {(k0 : ℝ)} = φ ⁻¹' Set.Ioo ((k0 : ℝ) - 1) ((k0 : ℝ) + 1) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := hint p
        rw [hk] at h1 h2 ⊢
        have h1' : k0 - 1 < k := by exact_mod_cast h1
        have h2' : k < k0 + 1 := by exact_mod_cast h2
        exact_mod_cast (by omega : k = k0)
    rw [heq]
    exact isOpen_Ioo.preimage hφ
  have hclopen : IsClopen (φ ⁻¹' {(k0 : ℝ)}) := ⟨hclosed, hopen⟩
  have hne : (φ ⁻¹' {(k0 : ℝ)}).Nonempty := ⟨(0, 0), by simp [hk0]⟩
  have huniv : φ ⁻¹' {(k0 : ℝ)} = Set.univ :=
    IsClopen.eq_univ hclopen hne
  intro p
  have hp : p ∈ φ ⁻¹' {(k0 : ℝ)} := by rw [huniv]; trivial
  simpa [hk0] using hp

private lemma torusProj_add_int (p : ℝ × ℝ) (m n : ℤ) :
    torusProj (p.1 + m, p.2 + n) = torusProj p := by
  ext1
  · exact (circle_exp_eq_iff_exists_int _ _).mpr ⟨m, by ring⟩
  · exact (circle_exp_eq_iff_exists_int _ _).mpr ⟨n, by ring⟩

private lemma torusProj_catMatrix (p : ℝ × ℝ) :
    torusLinearMap catMatrix (torusProj p) = torusProj (2 * p.1 + p.2, p.1 + p.2) := by
  ext1
  · simp only [torusLinearMap, torusProj, catMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 1
    push_cast
    ring
  · simp only [torusLinearMap, torusProj, catMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 1
    push_cast
    ring

private lemma lift_deck_matrix (g : T2 → T2) (G : ℝ × ℝ → ℝ × ℝ)
    (hG : Continuous G)
    (hlift : ∀ p : ℝ × ℝ, torusProj (G p) = g (torusProj p))
    (hsq : ∀ x : T2, g (g x) = torusLinearMap catMatrix x) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ (p : ℝ × ℝ) (m n : ℤ),
        G (p.1 + m, p.2 + n) =
          ((G p).1 + (A 0 0 : ℝ) * m + (A 0 1 : ℝ) * n,
           (G p).2 + (A 1 0 : ℝ) * m + (A 1 1 : ℝ) * n)) ∧
      (A = !![1, 1; 1, 0] ∨ A = !![-1, -1; -1, 0]) ∧
      A.det = -1 := by
  have hshift : ∀ (m n : ℤ), ∃ (k1 k2 : ℤ), ∀ p : ℝ × ℝ,
      G (p.1 + m, p.2 + n) = ((G p).1 + k1, (G p).2 + k2) := by
    intro m n
    have hproj : ∀ p : ℝ × ℝ, torusProj (G (p.1 + m, p.2 + n)) = torusProj (G p) := by
      intro p
      rw [hlift, torusProj_add_int, ← hlift]
    have hint1 : ∀ p : ℝ × ℝ, ∃ k : ℤ, (G (p.1 + m, p.2 + n)).1 - (G p).1 = k := fun p =>
      (circle_exp_eq_iff_exists_int _ _).mp (congrArg Prod.fst (hproj p))
    have hint2 : ∀ p : ℝ × ℝ, ∃ k : ℤ, (G (p.1 + m, p.2 + n)).2 - (G p).2 = k := fun p =>
      (circle_exp_eq_iff_exists_int _ _).mp (congrArg Prod.snd (hproj p))
    have hcont_shift : Continuous (fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2 + (n : ℝ))) :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
    have hc1 := continuous_int_valued_const (fun p => (G (p.1 + m, p.2 + n)).1 - (G p).1)
      ((continuous_fst.comp (hG.comp hcont_shift)).sub (continuous_fst.comp hG)) hint1
    have hc2 := continuous_int_valued_const (fun p => (G (p.1 + m, p.2 + n)).2 - (G p).2)
      ((continuous_snd.comp (hG.comp hcont_shift)).sub (continuous_snd.comp hG)) hint2
    obtain ⟨k1, hk1⟩ := hint1 (0, 0)
    obtain ⟨k2, hk2⟩ := hint2 (0, 0)
    refine ⟨k1, k2, fun p => ?_⟩
    have e1 : (G (p.1 + m, p.2 + n)).1 - (G p).1 = k1 := (hc1 p).trans hk1
    have e2 : (G (p.1 + m, p.2 + n)).2 - (G p).2 = k2 := (hc2 p).trans hk2
    ext <;> linarith
  obtain ⟨a00, a10, h10⟩ := hshift 1 0
  obtain ⟨a01, a11, h01⟩ := hshift 0 1
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a00, a01; a10, a11]
  have h10' : ∀ p : ℝ × ℝ, G (p.1 + 1, p.2) = ((G p).1 + a00, (G p).2 + a10) := by
    intro p; simpa using h10 p
  have h01' : ∀ p : ℝ × ℝ, G (p.1, p.2 + 1) = ((G p).1 + a01, (G p).2 + a11) := by
    intro p; simpa using h01 p
  have hm_step : ∀ (m : ℤ) (p : ℝ × ℝ),
      G (p.1 + m, p.2) = ((G p).1 + (a00 : ℝ) * m, (G p).2 + (a10 : ℝ) * m) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have : (p.1 + ((k + 1 : ℤ) : ℝ), p.2) = ((p.1 + (k : ℤ)) + 1, p.2) := by
        ext <;> push_cast <;> ring
      rw [this, h10' (p.1 + (k : ℤ), p.2), ih]
      ext <;> push_cast <;> ring
    | pred k ih =>
      intro p
      have hsub := h10' (p.1 + ((-k - 1 : ℤ) : ℝ), p.2)
      have heq : (p.1 + ((-k - 1 : ℤ) : ℝ) + 1, p.2) = (p.1 + (-k : ℤ), p.2) := by
        ext <;> push_cast <;> ring
      rw [heq, ih] at hsub
      have e1 := congrArg Prod.fst hsub
      have e2 := congrArg Prod.snd hsub
      ext <;> push_cast at e1 e2 ⊢ <;> linarith
  have hn_step : ∀ (n : ℤ) (p : ℝ × ℝ),
      G (p.1, p.2 + n) = ((G p).1 + (a01 : ℝ) * n, (G p).2 + (a11 : ℝ) * n) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have : (p.1, p.2 + ((k + 1 : ℤ) : ℝ)) = (p.1, (p.2 + (k : ℤ)) + 1) := by
        ext <;> push_cast <;> ring
      rw [this, h01' (p.1, p.2 + (k : ℤ)), ih]
      ext <;> push_cast <;> ring
    | pred k ih =>
      intro p
      have hsub := h01' (p.1, p.2 + ((-k - 1 : ℤ) : ℝ))
      have heq : (p.1, p.2 + ((-k - 1 : ℤ) : ℝ) + 1) = (p.1, p.2 + (-k : ℤ)) := by
        ext <;> push_cast <;> ring
      rw [heq, ih] at hsub
      have e1 := congrArg Prod.fst hsub
      have e2 := congrArg Prod.snd hsub
      ext <;> push_cast at e1 e2 ⊢ <;> linarith
  have hdeck : ∀ (p : ℝ × ℝ) (m n : ℤ),
      G (p.1 + m, p.2 + n) =
        ((G p).1 + (A 0 0 : ℝ) * m + (A 0 1 : ℝ) * n,
         (G p).2 + (A 1 0 : ℝ) * m + (A 1 1 : ℝ) * n) := by
    intro p m n
    have h1 := hn_step n (p.1 + m, p.2)
    rw [hm_step m p] at h1
    simpa [A, add_assoc] using h1
  have hGG_proj : ∀ p : ℝ × ℝ,
      torusProj (G (G p)) = torusProj (2 * p.1 + p.2, p.1 + p.2) := by
    intro p
    rw [hlift, hlift, hsq, torusProj_catMatrix]
  have hint_sq1 : ∀ p : ℝ × ℝ, ∃ k : ℤ, (G (G p)).1 - (2 * p.1 + p.2) = k := fun p =>
    (circle_exp_eq_iff_exists_int _ _).mp (congrArg Prod.fst (hGG_proj p))
  have hint_sq2 : ∀ p : ℝ × ℝ, ∃ k : ℤ, (G (G p)).2 - (p.1 + p.2) = k := fun p =>
    (circle_exp_eq_iff_exists_int _ _).mp (congrArg Prod.snd (hGG_proj p))
  have hc_sq1 := continuous_int_valued_const (fun p => (G (G p)).1 - (2 * p.1 + p.2))
    ((continuous_fst.comp (hG.comp hG)).sub
      ((continuous_const.mul continuous_fst).add continuous_snd)) hint_sq1
  have hc_sq2 := continuous_int_valued_const (fun p => (G (G p)).2 - (p.1 + p.2))
    ((continuous_snd.comp (hG.comp hG)).sub (continuous_fst.add continuous_snd)) hint_sq2
  have hGG_10 : G (G (1, 0)) =
      ((G (G (0, 0))).1 + (A 0 0 : ℝ) * A 0 0 + (A 0 1 : ℝ) * A 1 0,
       (G (G (0, 0))).2 + (A 1 0 : ℝ) * A 0 0 + (A 1 1 : ℝ) * A 1 0) := by
    have h1 := hdeck (0, 0) 1 0
    simp only [zero_add, Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero] at h1
    rw [h1]
    exact hdeck (G (0, 0)) (A 0 0) (A 1 0)
  have hGG_01 : G (G (0, 1)) =
      ((G (G (0, 0))).1 + (A 0 0 : ℝ) * A 0 1 + (A 0 1 : ℝ) * A 1 1,
       (G (G (0, 0))).2 + (A 1 0 : ℝ) * A 0 1 + (A 1 1 : ℝ) * A 1 1) := by
    have h1 := hdeck (0, 0) 0 1
    simp only [zero_add, Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at h1
    rw [h1]
    exact hdeck (G (0, 0)) (A 0 1) (A 1 1)
  have hA2 : A ^ 2 = catMatrix := by
    have e00 : ((A 0 0 * A 0 0 + A 0 1 * A 1 0 : ℤ) : ℝ) = (2 : ℤ) := by
      have h1 := hc_sq1 (1, 0)
      have h2 := congrArg Prod.fst hGG_10
      push_cast
      linarith
    have e10 : ((A 1 0 * A 0 0 + A 1 1 * A 1 0 : ℤ) : ℝ) = (1 : ℤ) := by
      have h1 := hc_sq2 (1, 0)
      have h2 := congrArg Prod.snd hGG_10
      push_cast
      linarith
    have e01 : ((A 0 0 * A 0 1 + A 0 1 * A 1 1 : ℤ) : ℝ) = (1 : ℤ) := by
      have h1 := hc_sq1 (0, 1)
      have h2 := congrArg Prod.fst hGG_01
      push_cast
      linarith
    have e11 : ((A 1 0 * A 0 1 + A 1 1 * A 1 1 : ℤ) : ℝ) = (1 : ℤ) := by
      have h1 := hc_sq2 (0, 1)
      have h2 := congrArg Prod.snd hGG_01
      push_cast
      linarith
    have i00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 2 := by exact_mod_cast e00
    have i10 : A 1 0 * A 0 0 + A 1 1 * A 1 0 = 1 := by exact_mod_cast e10
    have i01 : A 0 0 * A 0 1 + A 0 1 * A 1 1 = 1 := by exact_mod_cast e01
    have i11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 1 := by exact_mod_cast e11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, catMatrix, i00, i01, i10, i11]
  have hcls := (matrix_sqrt_classification A).mp hA2
  have hdet : A.det = -1 := by
    rcases hcls with h | h <;> rw [h] <;> decide
  exact ⟨A, hdeck, hcls, hdet⟩

end MO293498C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_293498_c2.main :=
  ⟨MO293498C2Proof.sl2z_not_divisible,
   MO293498C2Proof.exists_smooth_sqrt,
   ⟨MO293498C2Proof.matrix_sqrt_classification, MO293498C2Proof.no_sl2z_sqrt⟩,
   MO293498C2Proof.lift_deck_matrix⟩
