import OMAStatements.S_mo_456890_c2
import Mathlib

/-!
# Proof for mo-456890-c2

Contributed under `@pankajarm`.
Conjunct 1 adapts the proof of `mo-456890` by `@faddat` (PR #209510) and `@cenyejinxi`
(PR #439703, current shortest proof on main).
Conjuncts 2 to 4 prove Euclidean consistency of `lineAnglePair` (including the convex `n`-gon
interior angle-sum theorem), refute part (ii) on both a stabilizing 4-line square arrangement
and a non-stabilizing 5-line grid via a continuum of affine-stretch extensions, and prove
general (convex and non-convex) polygon angle-sum invariance under `T_λ(x, y) = (x, λ * y)`.
-/

namespace OMA.P_mo_456890_c2

open OMA.S_mo_456890_c2

/-! ## Section 1 - Conjunct 1 (Part (i) non-stabilizing 5-line grid) -/

/-- The line `a * x + b * y = c`. -/
private def ln (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- A lattice point `(i, j)`. -/
private def P (i j : ℕ) : ℝ × ℝ := (i, j)

private lemma isLine_ln (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : IsLine (ln a b c) :=
  ⟨a, b, c, h, rfl⟩

private lemma eq_lineThrough {l : Set (ℝ × ℝ)} (hl : IsLine l) {x y : ℝ × ℝ}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : l = lineThrough x y := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  change a * x.1 + b * x.2 = c at hx
  change a * y.1 + b * y.2 = c at hy
  rw [Ne, Prod.ext_iff, not_and_or] at hxy
  ext p
  change a * p.1 + b * p.2 = c ↔ (x.2 - y.2) * (p.1 - x.1) = (x.1 - y.1) * (p.2 - x.2)
  grind

private lemma lineThrough_eq_ln (x y : ℝ × ℝ) :
    lineThrough x y = ln (x.2 - y.2) (y.1 - x.1) (x.2 * y.1 - x.1 * y.2) := by
  ext p
  simp only [lineThrough, ln, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma isLine_lineThrough {x y : ℝ × ℝ} (hxy : x ≠ y) : IsLine (lineThrough x y) := by
  rw [lineThrough_eq_ln]
  apply isLine_ln
  by_contra h
  push Not at h
  apply hxy
  ext <;> linarith

private lemma finite_phi {L : Set (Set (ℝ × ℝ))} (h : L.Finite ∧ ∀ l ∈ L, IsLine l) :
    (phi L).Finite ∧ ∀ l ∈ phi L, IsLine l := by
  have hp : (pts L).Finite := by
    refine (h.1.offDiag.biUnion (t := fun q => q.1 ∩ q.2) fun q hq =>
      Set.Subsingleton.finite fun p hp r hr => by_contra fun e => hq.2.2 ?_).subset
      fun p ⟨l, hl, m, hm, ne, hp⟩ => Set.mem_biUnion (x := (l, m)) ⟨hl, hm, ne⟩ hp
    rw [eq_lineThrough (h.2 _ hq.1) hp.1 hr.1 e, eq_lineThrough (h.2 _ hq.2.1) hp.2 hr.2 e]
  exact ⟨(hp.image2 lineThrough hp).subset fun l ⟨hl, x, hx, y, hy, hxy, hxl, hyl⟩ =>
    ⟨x, hx, y, hy, (eq_lineThrough hl hxl hyl hxy).symm⟩, fun _ h => h.1⟩

private lemma ln_ne (b c v : ℝ) : ln 0 1 v ≠ ln 1 b c := fun h => by
  simpa [ln] using Set.ext_iff.1 h (c + 1 - b * v, v)

private lemma cross_grid {E : Set (ℝ × ℝ)} {z w : ℝ × ℝ} (u v : ℕ) (b c : ℝ)
    (h0 : P 0 v ∈ E) (h1 : P 1 v ∈ E) (hz : z ∈ E) (hw : w ∈ E)
    (h : z ≠ w ∧ z ∈ ln 1 b c ∧ w ∈ ln 1 b c ∧ P u v ∈ ln 1 b c) :
    P u v ∈ pts (lns E) :=
  ⟨ln 0 1 v, ⟨isLine_ln _ _ _ (.inr one_ne_zero), _, h0, _, h1, by simp [P, ln]⟩,
    ln 1 b c, ⟨isLine_ln _ _ _ (.inl one_ne_zero), _, hz, _, hw, h.1, h.2.1, h.2.2.1⟩,
    ln_ne _ _ _, by simp [P, ln], h.2.2.2⟩

private def Grid (k : ℕ) (E : Set (ℝ × ℝ)) : Prop :=
  ∀ i j : ℕ, i ≤ k → j ≤ 2 → P i j ∈ E

private lemma persist_grid {k : ℕ} {E : Set (ℝ × ℝ)} (hG : Grid k E) (hk : 1 ≤ k) :
    Grid k (pts (lns E)) :=
  fun i j hi hj => cross_grid i j 0 i (hG 0 j (by omega) hj) (hG 1 j hk hj)
    (hG i 0 hi (by omega)) (hG i 1 hi (by omega)) (by simp [P, ln])

private lemma step_grid (k : ℕ) (E : Set (ℝ × ℝ)) (hG : Grid (k + 1) E) :
    Grid (k + 2) (pts (lns (pts (lns E)))) := by
  have hG1 := persist_grid hG (by omega)
  intro i j hi hj
  rcases hi.lt_or_eq with hlt | rfl
  · exact persist_grid hG1 (by omega) i j (by omega) hj
  refine cross_grid (k + 2) j 0 (k + 2 : ℕ) (hG1 0 j (by omega) hj) (hG1 1 j (by omega) hj)
    (cross_grid (k + 2) 0 1 (k + 2) (hG 0 0 (by omega) (by omega)) (hG 1 0 (by omega) (by omega))
      (hG k 2 (by omega) le_rfl) (hG (k + 1) 1 le_rfl (by omega)) ?_)
    (cross_grid (k + 2) 2 (-1) k (hG 0 2 (by omega) le_rfl) (hG 1 2 (by omega) le_rfl)
      (hG k 0 (by omega) (by omega)) (hG (k + 1) 1 le_rfl (by omega)) ?_) ?_
  all_goals simp [P, ln] <;> ring

private def L0 : Set (Set (ℝ × ℝ)) := {ln 0 1 0, ln 0 1 1, ln 0 1 2, ln 1 0 0, ln 1 0 1}

private lemma L0_finite : L0.Finite := by simp [L0]

private lemma L0_isLine : ∀ l ∈ L0, IsLine l := by
  rintro l (rfl | rfl | rfl | rfl | rfl) <;> exact isLine_ln _ _ _ (by simp)

private lemma grid0 : Grid 1 (pts L0) := fun i j hi hj =>
  ⟨ln 0 1 j, by interval_cases j <;> simp [L0], ln 1 0 i, by interval_cases i <;> simp [L0],
    ln_ne _ _ _, by simp [P, ln]⟩

private lemma grid_iter : ∀ j, Grid (j + 1) (pts (phi^[2 * j] L0))
  | 0 => grid0
  | j + 1 => by
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_grid j _ (grid_iter j)

private lemma L0_not_eventually_const : ¬ ∃ K : ℕ, ∀ k ≥ K, phi^[k] L0 = phi^[K] L0 := by
  rintro ⟨K, hK⟩
  refine Set.infinite_of_injective_forall_mem (s := phi^[K] L0) (f := fun i : ℕ => ln 1 0 i)
    (fun a b h => by simpa [ln] using Set.ext_iff.1 h (a, 0)) (fun i => ?_)
    (Function.Iterate.rec (fun L => L.Finite ∧ ∀ l ∈ L, IsLine l) ⟨L0_finite, L0_isLine⟩
      (fun _ => finite_phi) K).1
  rw [← hK (2 * (i + K) + 1) (by omega), Function.iterate_succ_apply']
  exact ⟨isLine_ln _ _ _ (.inl one_ne_zero), _, grid_iter (i + K) i 0 (by omega) (by omega), _,
    grid_iter (i + K) i 1 (by omega) (by omega), by simp [P, ln]⟩

private lemma part1 :
    ∃ L : Set (Set (ℝ × ℝ)), L.Finite ∧ (∀ l ∈ L, IsLine l) ∧
      ¬ ∃ K : ℕ, ∀ k ≥ K, phi^[k] L = phi^[K] L :=
  ⟨L0, L0_finite, L0_isLine, L0_not_eventually_const⟩

/-! ## Section 2 - Planar angles, complex arguments, and line direction angles -/

/-- Embed `ℝ × ℝ` into `ℂ` as `v.1 + v.2 * I`. -/
private noncomputable def toC (v : ℝ × ℝ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I

private lemma toC_re (v : ℝ × ℝ) : (toC v).re = v.1 := by simp [toC]

private lemma toC_im (v : ℝ × ℝ) : (toC v).im = v.2 := by simp [toC]

private lemma toC_ne_zero_iff (v : ℝ × ℝ) : toC v ≠ 0 ↔ v ≠ (0, 0) := by
  constructor
  · intro h hv; apply h; rw [hv]; simp [toC]
  · intro h hz; apply h
    ext
    · simpa [toC_re] using congrArg Complex.re hz
    · simpa [toC_im] using congrArg Complex.im hz

private lemma toC_smul (t : ℝ) (v : ℝ × ℝ) : toC (t * v.1, t * v.2) = (t : ℂ) * toC v := by
  simp only [toC, Complex.ofReal_mul]
  ring

private lemma toC_neg (v : ℝ × ℝ) : toC (-v.1, -v.2) = -toC v := by
  simp only [toC, Complex.ofReal_neg]
  ring

private lemma toC_div_im (u v : ℝ × ℝ) :
    (toC v / toC u).im = cross2 u v / Complex.normSq (toC u) := by
  rw [Complex.div_im, toC_re, toC_im, toC_re, toC_im]
  simp only [cross2]
  ring

private lemma toC_div_re (u v : ℝ × ℝ) :
    (toC v / toC u).re = (u.1 * v.1 + u.2 * v.2) / Complex.normSq (toC u) := by
  rw [Complex.div_re, toC_re, toC_im, toC_re, toC_im]
  ring

private lemma toC_div_im_pos {u v : ℝ × ℝ} (h : 0 < cross2 u v) :
    0 < (toC v / toC u).im := by
  have hu : u ≠ (0, 0) := by
    intro h0; rw [h0] at h; simp [cross2] at h
  have hns : 0 < Complex.normSq (toC u) :=
    Complex.normSq_pos.mpr ((toC_ne_zero_iff u).mpr hu)
  rw [toC_div_im]
  exact div_pos h hns

private lemma arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  have hnonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr h.le
  have hne0 : z.arg ≠ 0 := by
    intro h0
    have hsin : Real.sin z.arg = 0 := by rw [h0, Real.sin_zero]
    rw [Complex.sin_arg] at hsin
    have hnorm : ‖z‖ ≠ 0 := by
      intro hn
      have hz0 : z = 0 := norm_eq_zero.mp hn
      rw [hz0] at h; simp at h
    have : z.im = 0 := (div_eq_zero_iff.mp hsin).resolve_right hnorm
    linarith
  have hnepi : z.arg ≠ Real.pi := by
    intro hpi
    have := Complex.arg_eq_pi_iff.mp hpi
    linarith
  exact ⟨lt_of_le_of_ne hnonneg hne0.symm, lt_of_le_of_ne (Complex.arg_le_pi z) hnepi⟩

private lemma canonDir_upper {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    0 < (canonDir v).2 ∨ ((canonDir v).2 = 0 ∧ 0 < (canonDir v).1) := by
  unfold canonDir
  split_ifs with h
  · exact h
  · push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · left; dsimp only; linarith
    · right
      have hv1 : v.1 ≠ 0 := by
        intro h1; apply hv; ext <;> assumption
      have hv1_lt : v.1 < 0 := lt_of_le_of_ne (h.2 heq) hv1
      exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩

private lemma canonDir_ne_zero {v : ℝ × ℝ} (hv : v ≠ (0, 0)) : canonDir v ≠ (0, 0) := by
  intro h0
  rcases canonDir_upper hv with h | ⟨_, h⟩ <;> rw [h0] at h <;> simp at h

private lemma canonDir_eq_pm (v : ℝ × ℝ) :
    canonDir v = v ∨ canonDir v = (-v.1, -v.2) := by
  unfold canonDir
  split_ifs <;> simp

private lemma canonDir_smul {t : ℝ} (ht : t ≠ 0) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    canonDir (t * v.1, t * v.2) = (|t| * (canonDir v).1, |t| * (canonDir v).2) := by
  have hupper := canonDir_upper hv
  have htv : (t * v.1, t * v.2) ≠ (0, 0) := by
    intro h0
    apply hv
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp only at h1 h2
    ext
    · exact (mul_eq_zero.mp h1).resolve_left ht
    · exact (mul_eq_zero.mp h2).resolve_left ht
  have h1 : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ canonDir v = (s * v.1, s * v.2) := by
    rcases canonDir_eq_pm v with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ext <;> simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ext <;> simp⟩
  have h2 : ∃ s' : ℝ, (s' = 1 ∨ s' = -1) ∧
      canonDir (t * v.1, t * v.2) = (s' * (t * v.1), s' * (t * v.2)) := by
    rcases canonDir_eq_pm (t * v.1, t * v.2) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ext <;> simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ext <;> simp⟩
  obtain ⟨s, hs, hcv⟩ := h1
  obtain ⟨s', hs', hctv⟩ := h2
  have hupper2 := canonDir_upper htv
  have hsame : s' * t = |t| * s := by
    have hsign_pos : 0 < s' * t * s := by
      rw [hcv] at hupper
      rw [hctv] at hupper2
      dsimp only at hupper hupper2
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rcases hupper with hu | ⟨hu0, hu1⟩
      · rcases hupper2 with hu2 | ⟨hu20, _⟩
        · have hprod : 0 < (s' * (t * v.2)) * (s * v.2) := mul_pos hu2 hu
          have hrew : (s' * (t * v.2)) * (s * v.2) = (s' * t * s) * (v.2 * v.2) := by ring
          rw [hrew] at hprod
          have hv2pos : 0 < v.2 * v.2 := by
            have hv2ne : v.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; linarith
            exact mul_self_pos.mpr hv2ne
          nlinarith
        · have hv2ne : v.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; linarith
          have hs'ne : s' ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
          have hne : s' * (t * v.2) ≠ 0 := mul_ne_zero hs'ne (mul_ne_zero ht hv2ne)
          exact False.elim (hne hu20)
      · have hv2 : v.2 = 0 := by
          have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
          exact (mul_eq_zero.mp hu0).resolve_left hsne
        rcases hupper2 with hu2 | ⟨_, hu21⟩
        · rw [hv2, mul_zero, mul_zero] at hu2; linarith
        · have hprod : 0 < (s' * (t * v.1)) * (s * v.1) := mul_pos hu21 hu1
          have hrew : (s' * (t * v.1)) * (s * v.1) = (s' * t * s) * (v.1 * v.1) := by ring
          rw [hrew] at hprod
          have hv1pos : 0 < v.1 * v.1 := by
            have hv1ne : v.1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hu1; linarith
            exact mul_self_pos.mpr hv1ne
          nlinarith
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases lt_or_gt_of_ne ht with ht' | ht'
    · exfalso; linarith
    · rw [abs_of_pos ht']; ring
    · rw [abs_of_neg ht']; ring
    · exfalso; linarith
    · rw [abs_of_neg ht']; ring
    · exfalso; linarith
    · exfalso; linarith
    · rw [abs_of_pos ht']; ring
  rw [hctv, hcv]
  ext
  · dsimp only; linear_combination v.1 * hsame
  · dsimp only; linear_combination v.2 * hsame

private lemma arg_canonDir_bounds {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    0 ≤ (toC (canonDir v)).arg ∧ (toC (canonDir v)).arg < Real.pi := by
  have hu := canonDir_upper hv
  have him : 0 ≤ (toC (canonDir v)).im := by
    rw [toC_im]
    rcases hu with h | ⟨h, _⟩ <;> linarith
  have hnonneg : 0 ≤ (toC (canonDir v)).arg := Complex.arg_nonneg_iff.mpr him
  have hnepi : (toC (canonDir v)).arg ≠ Real.pi := by
    intro hpi
    have hre := (Complex.arg_eq_pi_iff.mp hpi)
    rw [toC_re, toC_im] at hre
    rcases hu with h | ⟨_, h⟩ <;> linarith
  exact ⟨hnonneg, lt_of_le_of_ne (Complex.arg_le_pi _) hnepi⟩

private lemma ln_parallel_of_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (heq : ln a₁ b₁ c₁ = ln a₂ b₂ c₂) :
    a₁ * b₂ = a₂ * b₁ := by
  have hex : ∃ p0 : ℝ × ℝ, p0 ∈ ln a₁ b₁ c₁ := by
    rcases h1 with ha | hb
    · exact ⟨(c₁ / a₁, 0), by simp [ln, mul_div_cancel₀ _ ha]⟩
    · exact ⟨(0, c₁ / b₁), by simp [ln, mul_div_cancel₀ _ hb]⟩
  obtain ⟨p0, hp0⟩ := hex
  have hp1 : (p0.1 - b₁, p0.2 + a₁) ∈ ln a₁ b₁ c₁ := by
    simp only [ln, Set.mem_ofPred_eq] at hp0 ⊢
    linarith
  have hp0' : p0 ∈ ln a₂ b₂ c₂ := by rwa [← heq]
  have hp1' : (p0.1 - b₁, p0.2 + a₁) ∈ ln a₂ b₂ c₂ := by rwa [← heq]
  simp only [ln, Set.mem_ofPred_eq] at hp0' hp1'
  linarith

private lemma lineAngleDeg_eq {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    lineAngleDeg (ln a b c) =
      (180 / Real.pi) * (toC (canonDir (-b, a))).arg := by
  have his : IsLine (ln a b c) := isLine_ln a b c h
  unfold lineAngleDeg
  rw [dif_pos his]
  set a' := Classical.choose his
  set b' := Classical.choose (Classical.choose_spec his)
  obtain ⟨c', hab', heq⟩ := Classical.choose_spec (Classical.choose_spec his)
  have hpar : a * b' = a' * b := ln_parallel_of_eq h heq
  have hv_ne : (-b, a) ≠ (0, 0) := by
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp only at h1 h2
    rcases h with ha | hb
    · exact ha h2
    · exact hb (by linarith)
  have hex_t : ∃ t : ℝ, t ≠ 0 ∧ (-b', a') = (t * (-b), t * a) := by
    by_cases ha : a ≠ 0
    · refine ⟨a' / a, ?_, ?_⟩
      · intro h0
        have ha'0 : a' = 0 := (div_eq_zero_iff.mp h0).resolve_right ha
        have hb'0 : b' = 0 := by
          rw [ha'0, zero_mul] at hpar
          exact (mul_eq_zero.mp hpar).resolve_left ha
        rcases hab' with h' | h' <;> exact h' (by assumption)
      · ext
        · dsimp only
          have : a * (-b') = a' * (-b) := by linarith
          field_simp [ha]
          linarith
        · dsimp only
          field_simp [ha]
    · push Not at ha
      have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      refine ⟨b' / b, ?_, ?_⟩
      · intro h0
        have hb'0 : b' = 0 := (div_eq_zero_iff.mp h0).resolve_right hb
        have ha'0 : a' = 0 := by
          rw [ha, zero_mul] at hpar
          exact (mul_eq_zero.mp hpar.symm).resolve_right hb
        rcases hab' with h' | h' <;> exact h' (by assumption)
      · ext
        · dsimp only
          field_simp [hb]
        · dsimp only
          have ha'0 : a' = 0 := by
            rw [ha, zero_mul] at hpar
            exact (mul_eq_zero.mp hpar.symm).resolve_right hb
          rw [ha, ha'0]
          ring
  obtain ⟨t, ht, hdir⟩ := hex_t
  change (180 / Real.pi) * (toC (canonDir (-b', a'))).arg =
    (180 / Real.pi) * (toC (canonDir (-b, a))).arg
  rw [hdir, canonDir_smul ht hv_ne, toC_smul, Complex.arg_real_mul _ (abs_pos.mpr ht)]

private lemma lineAngleDeg_bounds (l : Set (ℝ × ℝ)) :
    0 ≤ lineAngleDeg l ∧ lineAngleDeg l < 180 := by
  by_cases hl : IsLine l
  · obtain ⟨a, b, c, hab, rfl⟩ := hl
    change 0 ≤ lineAngleDeg (ln a b c) ∧ lineAngleDeg (ln a b c) < 180
    rw [lineAngleDeg_eq hab]
    have hv : (-b, a) ≠ (0, 0) := by
      intro h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      dsimp only at h1 h2
      rcases hab with ha | hb
      · exact ha h2
      · exact hb (by linarith)
    obtain ⟨h0, hpi⟩ := arg_canonDir_bounds hv
    have hpipos : 0 < Real.pi := Real.pi_pos
    constructor
    · exact mul_nonneg (by positivity) h0
    · calc (180 / Real.pi) * (toC (canonDir (-b, a))).arg
          < (180 / Real.pi) * Real.pi := mul_lt_mul_of_pos_left hpi (by positivity)
        _ = 180 := div_mul_cancel₀ 180 hpipos.ne'
  · unfold lineAngleDeg
    rw [dif_neg hl]
    norm_num

private lemma lineAngleDeg_lineThrough {x y : ℝ × ℝ} (hxy : x ≠ y) :
    lineAngleDeg (lineThrough x y) =
      (180 / Real.pi) * (toC (canonDir (y - x))).arg := by
  rw [lineThrough_eq_ln]
  have hab : x.2 - y.2 ≠ 0 ∨ y.1 - x.1 ≠ 0 := by
    by_contra h; push Not at h; apply hxy; ext <;> linarith
  rw [lineAngleDeg_eq hab]
  have hvec : (-(y.1 - x.1), x.2 - y.2) = ((-1 : ℝ) * (y - x).1, (-1 : ℝ) * (y - x).2) := by
    ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  have hne : y - x ≠ (0, 0) := by
    intro h0; apply hxy
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    ext <;> linarith
  rw [hvec, canonDir_smul (by norm_num : (-1 : ℝ) ≠ 0) hne]
  simp

private lemma lineAnglePair_bounds (j : Fin 2) (l₁ l₂ : Set (ℝ × ℝ)) :
    0 ≤ lineAnglePair j l₁ l₂ ∧ lineAnglePair j l₁ l₂ ≤ 180 := by
  obtain ⟨h10, h1pi⟩ := lineAngleDeg_bounds l₁
  obtain ⟨h20, h2pi⟩ := lineAngleDeg_bounds l₂
  unfold lineAnglePair
  dsimp only
  by_cases hj : j = 0 <;> by_cases hle : lineAngleDeg l₁ ≤ lineAngleDeg l₂ <;>
    simp only [hj, hle, ↓reduceIte] <;> constructor <;> linarith

private lemma lineAnglePair_sum (l₁ l₂ : Set (ℝ × ℝ)) :
    lineAnglePair 0 l₁ l₂ + lineAnglePair 1 l₁ l₂ = 180 := by
  unfold lineAnglePair
  simp

private lemma lineAnglePair_zero_eq_signedTurnDeg {x₁ y₁ x₂ y₂ : ℝ × ℝ}
    (hcross : 0 < cross2 (y₁ - x₁) (y₂ - x₂)) :
    lineAnglePair 0 (lineThrough x₁ y₁) (lineThrough x₂ y₂) =
      signedTurnDeg (y₁ - x₁) (y₂ - x₂) := by
  set u := y₁ - x₁
  set v := y₂ - x₂
  have hu : u ≠ (0, 0) := by intro h; rw [h] at hcross; simp [cross2] at hcross
  have hv : v ≠ (0, 0) := by intro h; rw [h] at hcross; simp [cross2] at hcross
  have hx1 : x₁ ≠ y₁ := fun h => hu (by dsimp only [u]; rw [h, sub_self]; rfl)
  have hx2 : x₂ ≠ y₂ := fun h => hv (by dsimp only [v]; rw [h, sub_self]; rfl)
  have h1 := lineAngleDeg_lineThrough hx1
  have h2 := lineAngleDeg_lineThrough hx2
  set α := (toC (canonDir u)).arg
  set β := (toC (canonDir v)).arg
  set γ := (toC v / toC u).arg
  obtain ⟨hα0, hαpi⟩ := arg_canonDir_bounds hu
  obtain ⟨hβ0, hβpi⟩ := arg_canonDir_bounds hv
  obtain ⟨hγ0, hγpi⟩ := arg_pos_of_im_pos (toC_div_im_pos hcross)
  set d := if α ≤ β then β - α else β - α + Real.pi
  have hd_bounds : 0 ≤ d ∧ d < Real.pi := by
    dsimp only [d]; split_ifs with h <;> constructor <;> linarith
  have hpair : lineAnglePair 0 (lineThrough x₁ y₁) (lineThrough x₂ y₂) = (180 / Real.pi) * d := by
    unfold lineAnglePair
    simp only [↓reduceIte, h1, h2]
    have hpipos : 0 < Real.pi := Real.pi_pos
    have hle_iff : (180 / Real.pi) * α ≤ (180 / Real.pi) * β ↔ α ≤ β :=
      mul_le_mul_iff_right₀ (by positivity)
    dsimp only [d]
    by_cases h : α ≤ β
    · rw [if_pos (hle_iff.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hle_iff.mp h')), if_neg h]
      field_simp [hpipos.ne']
  rw [hpair]
  change (180 / Real.pi) * d = (180 / Real.pi) * γ
  congr 1
  -- Show exp(I * (2 * (d - γ))) = 1 so d - γ ∈ π * ℤ, then bounds force d = γ!
  have hnorm_unit : ∀ z : ℂ, z ≠ 0 →
      Complex.exp (↑z.arg * Complex.I) = z / (‖z‖ : ℂ) := by
    intro z hz
    have h := Complex.norm_mul_exp_arg_mul_I z
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact eq_div_of_mul_eq hn (by rw [mul_comm, h])
  have hcu_ne : toC (canonDir u) ≠ 0 := (toC_ne_zero_iff _).mpr (canonDir_ne_zero hu)
  have hcv_ne : toC (canonDir v) ≠ 0 := (toC_ne_zero_iff _).mpr (canonDir_ne_zero hv)
  have hu_ne : toC u ≠ 0 := (toC_ne_zero_iff u).mpr hu
  have hv_ne : toC v ≠ 0 := (toC_ne_zero_iff v).mpr hv
  have hvu_ne : toC v / toC u ≠ 0 := div_ne_zero hv_ne hu_ne
  have hsq_eq : ∀ w : ℝ × ℝ, (toC (canonDir w)) ^ 2 = (toC w) ^ 2 := by
    intro w
    rcases canonDir_eq_pm w with h | h
    · rw [h]
    · rw [h, toC_neg]; ring
  have hnorm_eq : ∀ w : ℝ × ℝ, ‖toC (canonDir w)‖ = ‖toC w‖ := by
    intro w
    rcases canonDir_eq_pm w with h | h
    · rw [h]
    · rw [h, toC_neg, norm_neg]
  have hexp_d : Complex.exp (↑(2 * d) * Complex.I) =
      Complex.exp (↑(2 * (β - α)) * Complex.I) := by
    dsimp only [d]
    split_ifs
    · rfl
    · have hrew : ↑(2 * (β - α + Real.pi)) * Complex.I =
          ↑(2 * (β - α)) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hrew, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_eq : Complex.exp (↑(2 * (d - γ)) * Complex.I) = 1 := by
    have hrew : ↑(2 * (d - γ)) * Complex.I =
        ↑(2 * d) * Complex.I - ↑(2 * γ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.exp_sub, hexp_d]
    have h2ba : Complex.exp (↑(2 * (β - α)) * Complex.I) =
        (Complex.exp (↑β * Complex.I)) ^ 2 / (Complex.exp (↑α * Complex.I)) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1; push_cast; ring
    have h2g : Complex.exp (↑(2 * γ) * Complex.I) = (Complex.exp (↑γ * Complex.I)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2ba, h2g, hnorm_unit _ hcv_ne, hnorm_unit _ hcu_ne, hnorm_unit _ hvu_ne]
    rw [div_pow, div_pow, div_pow, hsq_eq v, hsq_eq u, hnorm_eq v, hnorm_eq u, norm_div]
    have hnu : (‖toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
    have hnv : (‖toC v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)
    push_cast
    field_simp [hu_ne, hv_ne, hnu, hnv]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  have hk_real : 2 * (d - γ) = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_eq : (k : ℝ) * Real.pi = d - γ := by linarith
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk_eq
  linarith

/-! ## Section 3 - Conjunct 4 (General polygon turning-angle invariance) and Convex Polygon Angle Sum -/

private lemma prod_unit_cycle {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin n,
      Complex.exp (↑((z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ / z i).arg) * Complex.I)) = 1 := by
  have hterm : ∀ i : Fin n,
      Complex.exp (↑((z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ / z i).arg) * Complex.I) =
      (z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ / (‖z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩‖ : ℂ)) /
      (z i / (‖z i‖ : ℂ)) := by
    intro i
    set w := z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hw : w ≠ 0 := hz _
    have hzi : z i ≠ 0 := hz i
    have h1 := Complex.norm_mul_exp_arg_mul_I (w / z i)
    have hn_div : (‖w / z i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hw hzi))
    have h2 : Complex.exp (↑((w / z i).arg) * Complex.I) = (w / z i) / (‖w / z i‖ : ℂ) :=
      eq_div_of_mul_eq hn_div (by rw [mul_comm, h1])
    rw [h2, norm_div]
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hnz : (‖z i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzi)
    push_cast
    field_simp [hzi, hnw, hnz]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib]
  let g : Fin n → ℂ := fun i => z i / (‖z i‖ : ℂ)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        by_cases hlast : i.val + 1 = n
        · rw [hlast, Nat.mod_self, zero_add]
          have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]; omega
        · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : i.val + 1 + n - 1 = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, zero_add]
          have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        · have h1 : (i.val + n - 1) % n = i.val - 1 := by
            have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi] }
  have hprod_eq : (∏ i : Fin n, g (σ i)) = ∏ i : Fin n, g i :=
    Equiv.prod_comp σ g
  have hne0 : (∏ i : Fin n, g i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (hz i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz i)))
  change (∏ i : Fin n, g (σ i)) / (∏ i : Fin n, g i) = 1
  rw [hprod_eq, div_self hne0]

private lemma sum_arg_cycle_int {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ k : ℤ,
      (∑ i : Fin n, (z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ / z i).arg) =
        (k : ℝ) * (2 * Real.pi) := by
  have hexp : Complex.exp (↑(∑ i : Fin n,
      (z ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ / z i).arg) * Complex.I) = 1 := by
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    exact prod_unit_cycle hn z hz
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him

private lemma part4 :
    ∀ (lam : ℝ), 0 < lam →
      ∀ (n : ℕ) (v : Fin n → ℝ × ℝ) (hn : 3 ≤ n),
        let e : Fin n → ℝ × ℝ := fun i =>
          v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ - v i
        (∀ i : Fin n, e i ≠ (0, 0)) →
        (∀ i : Fin n, ¬ ∃ c : ℝ, c ≤ 0 ∧
          e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = (c * (e i).1, c * (e i).2)) →
        (∑ i : Fin n, (180 - signedTurnDeg
          ((e i).1, lam * (e i).2)
          ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
            lam * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2))) =
        (∑ i : Fin n, (180 - signedTurnDeg (e i)
          (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))) := by
  intro lam hlam n v hn e he_ne hno_opp
  let S : ℝ → ℝ := fun t =>
    (1 / (2 * Real.pi)) *
      ∑ i : Fin n,
        (toC ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
            t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) /
          toC ((e i).1, t * (e i).2)).arg
  have hS_cont : ContinuousOn S (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun i _ => ?_)
    intro t ht
    have htpos : 0 < t := ht
    let num : ℝ → ℂ := fun s =>
      toC ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
        s * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2)
    let den : ℝ → ℂ := fun s => toC ((e i).1, s * (e i).2)
    have hden_ne : den t ≠ 0 := by
      rw [toC_ne_zero_iff]
      intro h0
      apply he_ne i
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      dsimp only at h1 h2
      ext
      · exact h1
      · exact (mul_eq_zero.mp h2).resolve_left htpos.ne'
    have hslit : num t / den t ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hnot
      push Not at hnot
      obtain ⟨hre_le, him0⟩ := hnot
      have hns : 0 < Complex.normSq (den t) := Complex.normSq_pos.mpr hden_ne
      have him_eq := toC_div_im ((e i).1, t * (e i).2)
        ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
          t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2)
      have hre_eq := toC_div_re ((e i).1, t * (e i).2)
        ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
          t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2)
      change (num t / den t).im = _ at him_eq
      change (num t / den t).re = _ at hre_eq
      have hcross0 : cross2 ((e i).1, t * (e i).2)
          ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
            t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) = 0 := by
        rw [him0] at him_eq
        exact (div_eq_zero_iff.mp him_eq.symm).resolve_right hns.ne'
      have hdot_le : (e i).1 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 +
          (t * (e i).2) * (t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) ≤ 0 := by
        have h1 : ((e i).1 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 +
            (t * (e i).2) * (t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2)) /
            Complex.normSq (den t) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp h1).elim (fun h => by linarith) (fun h => h.1)
      have hcross_e : (e i).1 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2 =
          (e i).2 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 := by
        simp only [cross2] at hcross0
        have : t * ((e i).1 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2 -
            (e i).2 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left htpos.ne'
        linarith
      apply hno_opp i
      by_cases hx : (e i).1 ≠ 0
      · refine ⟨(e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 / (e i).1, ?_, ?_⟩
        · have hrew : (e i).1 * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 +
              (t * (e i).2) * (t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) =
              ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 / (e i).1) *
              ((e i).1 ^ 2 + (t * (e i).2) ^ 2) := by
            field_simp [hx]
            linear_combination t ^ 2 * (e i).2 * hcross_e
          have hpos : 0 < (e i).1 ^ 2 + (t * (e i).2) ^ 2 := by positivity
          nlinarith
        · ext
          · dsimp only; field_simp [hx]
          · dsimp only; field_simp [hx]; linarith
      · push Not at hx
        have hy : (e i).2 ≠ 0 := by
          intro h0; apply he_ne i; ext <;> assumption
        have hx' : (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 = 0 := by
          rw [hx, zero_mul] at hcross_e
          exact (mul_eq_zero.mp hcross_e.symm).resolve_left hy
        refine ⟨(e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2 / (e i).2, ?_, ?_⟩
        · rw [hx, zero_mul, zero_add] at hdot_le
          have hrew : (t * (e i).2) * (t * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) =
              ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2 / (e i).2) *
              (t * (e i).2) ^ 2 := by
            field_simp [hy]
          have hpos : 0 < (t * (e i).2) ^ 2 := by positivity
          nlinarith
        · ext
          · dsimp only; rw [hx, hx', mul_zero]
          · dsimp only; field_simp [hy]
    have hcont_num : ContinuousAt num t := by
      unfold num toC
      fun_prop
    have hcont_den : ContinuousAt den t := by
      unfold den toC
      fun_prop
    exact ((Complex.continuousAt_arg hslit).comp (f := fun s => num s / den s)
      (hcont_num.div hcont_den hden_ne)).continuousWithinAt
  have hS_int : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ k : ℤ, S t = (k : ℝ) := by
    intro t ht
    have htpos : 0 < t := ht
    have hz_ne : ∀ i : Fin n, toC ((e i).1, t * (e i).2) ≠ 0 := by
      intro i
      rw [toC_ne_zero_iff]
      intro h0
      apply he_ne i
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      dsimp only at h1 h2
      ext
      · exact h1
      · exact (mul_eq_zero.mp h2).resolve_left htpos.ne'
    obtain ⟨k, hk⟩ := sum_arg_cycle_int (by omega) (fun i => toC ((e i).1, t * (e i).2)) hz_ne
    refine ⟨k, ?_⟩
    dsimp only [S]
    rw [hk]
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]
  have hS_eq : S lam = S 1 := by
    obtain ⟨k1, hk1⟩ := hS_int 1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    have hpre : IsPreconnected (S '' Set.Ioi (0 : ℝ)) :=
      isPreconnected_Ioi.image S hS_cont
    have hsub : S '' Set.Ioi (0 : ℝ) ⊆ Set.Ioo ((k1 : ℝ) - 1) ((k1 : ℝ) + 1) := by
      -- Connected subset of integers containing k1 must equal {k1}!
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨y, hy_mem, hy_not⟩ := hnot
      obtain ⟨t, ht, rfl⟩ := hy_mem
      obtain ⟨k2, hk2⟩ := hS_int t ht
      have hkne : k2 ≠ k1 := by
        intro h; subst h; apply hy_not; rw [hk2]; constructor <;> linarith
      have h1mem : (k1 : ℝ) ∈ S '' Set.Ioi (0 : ℝ) := ⟨1, by norm_num, hk1⟩
      have h2mem : (k2 : ℝ) ∈ S '' Set.Ioi (0 : ℝ) := ⟨t, ht, hk2⟩
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hmid : (k2 : ℝ) + 1 / 2 ∈ Set.Icc (k2 : ℝ) (k1 : ℝ) := by
          have hk_le : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hlt
          constructor <;> linarith
        have hmid_mem : (k2 : ℝ) + 1 / 2 ∈ S '' Set.Ioi (0 : ℝ) :=
          hpre.Icc_subset h2mem h1mem hmid
        obtain ⟨t', ht', ht'eq⟩ := hmid_mem
        obtain ⟨k3, hk3⟩ := hS_int t' ht'
        have h1 : (k3 : ℝ) = (k2 : ℝ) + 1 / 2 := hk3.symm.trans ht'eq
        have h2 : (2 * k3 : ℤ) = 2 * k2 + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k3 = 2 * k2 + 1)
        omega
      · have hmid : (k1 : ℝ) + 1 / 2 ∈ Set.Icc (k1 : ℝ) (k2 : ℝ) := by
          have hk_le : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hgt
          constructor <;> linarith
        have hmid_mem : (k1 : ℝ) + 1 / 2 ∈ S '' Set.Ioi (0 : ℝ) :=
          hpre.Icc_subset h1mem h2mem hmid
        obtain ⟨t', ht', ht'eq⟩ := hmid_mem
        obtain ⟨k3, hk3⟩ := hS_int t' ht'
        have h1 : (k3 : ℝ) = (k1 : ℝ) + 1 / 2 := hk3.symm.trans ht'eq
        have h2 : (2 * k3 : ℤ) = 2 * k1 + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k3 = 2 * k1 + 1)
        omega
    obtain ⟨klam, hklam⟩ := hS_int lam hlam
    have hmem : S lam ∈ Set.Ioo ((k1 : ℝ) - 1) ((k1 : ℝ) + 1) := hsub ⟨lam, hlam, rfl⟩
    rw [hklam] at hmem
    have hlt1 : klam < k1 + 1 := by exact_mod_cast hmem.2
    have hgt1 : k1 - 1 < klam := by exact_mod_cast hmem.1
    have hkeq : klam = k1 := by omega
    rw [hklam, hk1, hkeq]
  have hsum_eq :
      (∑ i : Fin n,
        (toC ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
            lam * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) /
          toC ((e i).1, lam * (e i).2)).arg) =
      (∑ i : Fin n,
        (toC (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg) := by
    have hS1 : S 1 = (1 / (2 * Real.pi)) *
        ∑ i : Fin n, (toC (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg := by
      simp [S]
    rw [hS1] at hS_eq
    dsimp only [S] at hS_eq
    have h2pi : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi hS_eq
  simp only [Finset.sum_sub_distrib, signedTurnDeg, ← Finset.mul_sum]
  congr 1
  change (180 / Real.pi) * ∑ i : Fin n,
      (toC ((e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1,
          lam * (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2) /
        toC ((e i).1, lam * (e i).2)).arg =
    (180 / Real.pi) * ∑ i : Fin n,
      (toC (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg
  rw [hsum_eq]

/-- Convex polygon turning-angle sum equals `2 * π` for every strictly convex `n`-gon (`n ≥ 3`). -/
private lemma arg_mul_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hzw : 0 < (z * w).im) :
    (z * w).arg = z.arg + w.arg := by
  obtain ⟨hz0, hzpi⟩ := arg_pos_of_im_pos hz
  obtain ⟨hw0, hwpi⟩ := arg_pos_of_im_pos hw
  obtain ⟨hzw0, hzwpi⟩ := arg_pos_of_im_pos hzw
  have hunit : ∀ u : ℂ, 0 < u.im → Complex.exp (↑u.arg * Complex.I) = u / (‖u‖ : ℂ) := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
    have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu0)
    exact eq_div_of_mul_eq hn (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])
  have hexp : Complex.exp (↑(z.arg + w.arg - (z * w).arg) * Complex.I) = 1 := by
    have hrew : ↑(z.arg + w.arg - (z * w).arg) * Complex.I =
        (↑z.arg * Complex.I + ↑w.arg * Complex.I) - ↑(z * w).arg * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.exp_sub, Complex.exp_add, hunit z hz, hunit w hw, hunit (z * w) hzw, norm_mul]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
    have hw0' : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0')
    push_cast
    field_simp [hz0, hw0', hnz, hnw]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk_real : z.arg + w.arg - (z * w).arg = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have h1 : k < 1 := by exact_mod_cast hlt1
    have h2 : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk_real
  linarith

private lemma convex_turn_sum_two_pi {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ × ℝ)
    (hconv : ∀ i j : Fin n, j ≠ i → j.val ≠ (i.val + 1) % n →
      0 < cross2 (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ - v i) (v j - v i)) :
    (∑ i : Fin n,
      (toC (v ⟨(i.val + 2) % n, Nat.mod_lt _ (Fin.pos i)⟩ -
          v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) /
        toC (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ - v i)).arg) = 2 * Real.pi := by
  have hcross_shift : ∀ (a b c : ℝ × ℝ), cross2 (b - a) (c - b) = cross2 (b - a) (c - a) := by
    intro a b c; simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring
  have hcross_flip : ∀ (a b c : ℝ × ℝ), cross2 (a - c) (b - a) = cross2 (b - a) (c - a) := by
    intro a b c; simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring
  have hcross_diag : ∀ (a b c : ℝ × ℝ), cross2 (a - b) (a - c) = cross2 (c - b) (a - b) := by
    intro a b c; simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring
  have hloop : ∀ m : ℕ, (hm3 : 3 ≤ m) → (hm : m ≤ n) →
      (∑ i : Fin m,
        (toC (v ⟨(i.val + 2) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩ -
            v ⟨(i.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩) /
          toC (v ⟨(i.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩ -
            v ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)).arg) = 2 * Real.pi := by
    intro m hm3 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm3 with h3 | hgt3
      · have hm2 : m = 2 := by omega
        subst hm2
        let w : Fin 3 → ℝ × ℝ := fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        let e : Fin 3 → ℝ × ℝ := fun i =>
          w ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ - w i
        have hc02 : 0 < cross2 (w 1 - w 0) (w 2 - w 0) := by
          have h := hconv ⟨0, by omega⟩ ⟨2, by omega⟩
            (by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)
            (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
            ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
          simpa [w, hmod] using h
        have hc10 : 0 < cross2 (w 2 - w 1) (w 0 - w 1) := by
          have h := hconv ⟨1, by omega⟩ ⟨0, by omega⟩
            (by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)
            (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2, by omega⟩ := by
            ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
          simpa [w, hmod] using h
        have hcross : ∀ i : Fin 3,
            0 < cross2 (e i) (e ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
          intro i
          fin_cases i
          · dsimp only [e]; change 0 < cross2 (w 1 - w 0) (w 2 - w 1)
            rw [hcross_shift]; exact hc02
          · dsimp only [e]; change 0 < cross2 (w 2 - w 1) (w 0 - w 2)
            rw [hcross_shift]; exact hc10
          · dsimp only [e]; change 0 < cross2 (w 0 - w 2) (w 1 - w 0)
            rw [hcross_flip]; exact hc02
        have hz_ne : ∀ i : Fin 3, toC (e i) ≠ 0 := fun i =>
          (toC_ne_zero_iff _).mpr (fun h0 => by
            have hc := hcross i; rw [h0] at hc; simp [cross2] at hc)
        obtain ⟨k, hk⟩ := sum_arg_cycle_int (by omega) (fun i => toC (e i)) hz_ne
        have hterm_eq :
            (∑ i : Fin 3,
              (toC (v ⟨(i.val + 2) % 3, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ -
                  v ⟨(i.val + 1) % 3, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩) /
                toC (v ⟨(i.val + 1) % 3, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ -
                  v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)).arg) =
            (∑ i : Fin 3, (toC (e ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          fin_cases i <;> dsimp only [e, w]
        rw [hterm_eq, hk]
        have hpos : ∀ i : Fin 3,
            0 < (toC (e ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg ∧
            (toC (e ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg < Real.pi :=
          fun i => arg_pos_of_im_pos (toC_div_im_pos (hcross i))
        have h0 : 0 < (k : ℝ) * (2 * Real.pi) := by
          rw [← hk]; exact Finset.sum_pos (fun i _ => (hpos i).1) Finset.univ_nonempty
        have hlt : (k : ℝ) * (2 * Real.pi) < 3 * Real.pi := by
          rw [← hk]
          calc (∑ i : Fin 3, (toC (e ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) / toC (e i)).arg)
              < ∑ _i : Fin 3, Real.pi := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                (fun i _ => (hpos i).2)
            _ = 3 * Real.pi := by simp
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk1 : k = 1 := by
          have hg0 : (0 : ℝ) < (k : ℝ) := by nlinarith
          have hl2 : (k : ℝ) < 2 := by nlinarith
          have h1 : 0 < k := by exact_mod_cast hg0
          have h2 : k < 2 := by exact_mod_cast hl2
          omega
        rw [hk1, Int.cast_one, one_mul]
      · have hm_ge3 : 3 ≤ m := by omega
        have hprev := ih hm_ge3 (by omega)
        let vm2 : Fin n := ⟨m - 2, by omega⟩
        let vm1 : Fin n := ⟨m - 1, by omega⟩
        let vm : Fin n := ⟨m, by omega⟩
        let v0 : Fin n := ⟨0, by omega⟩
        let v1 : Fin n := ⟨1, by omega⟩
        let eLast : ℝ × ℝ := v vm1 - v vm2
        let wEdge : ℝ × ℝ := v vm - v vm1
        let eCloseM : ℝ × ℝ := v v0 - v vm1
        let eCloseMp1 : ℝ × ℝ := v v0 - v vm
        let eZero : ℝ × ℝ := v v1 - v v0
        have hc_last_w : 0 < cross2 eLast wEdge := by
          have h := hconv vm2 vm
            (by intro h0; have := congrArg Fin.val h0; dsimp [vm2, vm] at this; omega)
            (by dsimp [vm2, vm]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(vm2.val + 1) % n, Nat.mod_lt _ (Fin.pos vm2)⟩ : Fin n) = vm1 := by
            ext; dsimp [vm2, vm1]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod] at h
          change 0 < cross2 (v vm1 - v vm2) (v vm - v vm1)
          rw [hcross_shift]; exact h
        have hc_last_cm : 0 < cross2 eLast eCloseM := by
          have h := hconv vm2 v0
            (by intro h0; have := congrArg Fin.val h0; dsimp [vm2, v0] at this; omega)
            (by dsimp [vm2, v0]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(vm2.val + 1) % n, Nat.mod_lt _ (Fin.pos vm2)⟩ : Fin n) = vm1 := by
            ext; dsimp [vm2, vm1]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod] at h
          change 0 < cross2 (v vm1 - v vm2) (v v0 - v vm1)
          rw [hcross_shift]; exact h
        have hc_w_cm : 0 < cross2 wEdge eCloseM := by
          have h := hconv vm1 v0
            (by intro h0; have := congrArg Fin.val h0; dsimp [vm1, v0] at this; omega)
            (by dsimp [vm1, v0]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(vm1.val + 1) % n, Nat.mod_lt _ (Fin.pos vm1)⟩ : Fin n) = vm := by
            ext; dsimp [vm1, vm]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod] at h
          exact h
        have hc_w_cmp1 : 0 < cross2 wEdge eCloseMp1 := by
          change 0 < cross2 (v vm - v vm1) (v v0 - v vm)
          rw [hcross_shift]; exact hc_w_cm
        have hc_cm_cmp1 : 0 < cross2 eCloseM eCloseMp1 := by
          change 0 < cross2 (v v0 - v vm1) (v v0 - v vm)
          rw [hcross_diag]; exact hc_w_cm
        have hc_cm_e0 : 0 < cross2 eCloseM eZero := by
          have h := hconv v0 vm1
            (by intro h0; have := congrArg Fin.val h0; dsimp [v0, vm1] at this; omega)
            (by dsimp [v0, vm1]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(v0.val + 1) % n, Nat.mod_lt _ (Fin.pos v0)⟩ : Fin n) = v1 := by
            ext; dsimp [v0, v1]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h
          change 0 < cross2 (v v0 - v vm1) (v v1 - v v0)
          rw [hcross_flip]; exact h
        have hc_cmp1_e0 : 0 < cross2 eCloseMp1 eZero := by
          have h := hconv v0 vm
            (by intro h0; have := congrArg Fin.val h0; dsimp [v0, vm] at this; omega)
            (by dsimp [v0, vm]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have hmod : (⟨(v0.val + 1) % n, Nat.mod_lt _ (Fin.pos v0)⟩ : Fin n) = v1 := by
            ext; dsimp [v0, v1]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h
          change 0 < cross2 (v v0 - v vm) (v v1 - v v0)
          rw [hcross_flip]; exact h
        have hw_ne : toC wEdge ≠ 0 := (toC_ne_zero_iff _).mpr fun h0 => by
          rw [h0] at hc_w_cm; simp [cross2] at hc_w_cm
        have hcm_ne : toC eCloseM ≠ 0 := (toC_ne_zero_iff _).mpr fun h0 => by
          rw [h0] at hc_cm_e0; simp [cross2] at hc_cm_e0
        have hcmp1_ne : toC eCloseMp1 ≠ 0 := (toC_ne_zero_iff _).mpr fun h0 => by
          rw [h0] at hc_cmp1_e0; simp [cross2] at hc_cmp1_e0
        have hadd1 : (toC eCloseM / toC eLast).arg =
            (toC wEdge / toC eLast).arg + (toC eCloseM / toC wEdge).arg := by
          have hprod : (toC wEdge / toC eLast) * (toC eCloseM / toC wEdge) =
              toC eCloseM / toC eLast := by
            field_simp [hw_ne]
          rw [← hprod]
          exact arg_mul_of_im_pos (toC_div_im_pos hc_last_w) (toC_div_im_pos hc_w_cm)
            (by rw [hprod]; exact toC_div_im_pos hc_last_cm)
        have hadd2 : (toC eZero / toC eCloseM).arg =
            (toC eCloseMp1 / toC eCloseM).arg + (toC eZero / toC eCloseMp1).arg := by
          have hprod : (toC eCloseMp1 / toC eCloseM) * (toC eZero / toC eCloseMp1) =
              toC eZero / toC eCloseM := by
            field_simp [hcmp1_ne]
          rw [← hprod]
          exact arg_mul_of_im_pos (toC_div_im_pos hc_cm_cmp1) (toC_div_im_pos hc_cmp1_e0)
            (by rw [hprod]; exact toC_div_im_pos hc_cm_e0)
        have hadd3 : (toC eCloseMp1 / toC wEdge).arg =
            (toC eCloseM / toC wEdge).arg + (toC eCloseMp1 / toC eCloseM).arg := by
          have hprod : (toC eCloseM / toC wEdge) * (toC eCloseMp1 / toC eCloseM) =
              toC eCloseMp1 / toC wEdge := by
            field_simp [hcm_ne]
          rw [← hprod]
          exact arg_mul_of_im_pos (toC_div_im_pos hc_w_cm) (toC_div_im_pos hc_cm_cmp1)
            (by rw [hprod]; exact toC_div_im_pos hc_w_cmp1)
        let fM : Fin m → ℝ := fun i =>
          (toC (v ⟨(i.val + 2) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ -
              v ⟨(i.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) /
            toC (v ⟨(i.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ -
              v ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)).arg
        let fMp1 : Fin (m + 1) → ℝ := fun i =>
          (toC (v ⟨(i.val + 2) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ -
              v ⟨(i.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩) /
            toC (v ⟨(i.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ -
              v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)).arg
        change (∑ i : Fin m, fM i) = 2 * Real.pi at hprev
        change (∑ i : Fin (m + 1), fMp1 i) = 2 * Real.pi
        have hsplitM : (∑ i : Fin m, fM i) =
            (∑ i : Fin (m - 2), fM ⟨i.val, by omega⟩) +
              (toC eCloseM / toC eLast).arg + (toC eZero / toC eCloseM).arg := by
          have h1 : (∑ i : Fin m, fM i) =
              (∑ i : Fin (m - 1), fM ⟨i.val, by omega⟩) + fM ⟨m - 1, by omega⟩ := by
            have h := Fin.sum_univ_castSucc (fun i : Fin ((m - 1) + 1) => fM ⟨i.val, by omega⟩)
            have hcast : (∑ i : Fin m, fM i) = ∑ i : Fin ((m - 1) + 1), fM ⟨i.val, by omega⟩ := by
              refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun i _ => ?_)
              simp
            rw [hcast, h]
            simp
          have h2 : (∑ i : Fin (m - 1), fM ⟨i.val, by omega⟩) =
              (∑ i : Fin (m - 2), fM ⟨i.val, by omega⟩) + fM ⟨m - 2, by omega⟩ := by
            have h := Fin.sum_univ_castSucc (fun i : Fin ((m - 2) + 1) => fM ⟨i.val, by omega⟩)
            have hcast : (∑ i : Fin (m - 1), fM ⟨i.val, by omega⟩) =
                ∑ i : Fin ((m - 2) + 1), fM ⟨i.val, by omega⟩ := by
              refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun i _ => ?_)
              simp
            rw [hcast, h]
            simp
          have hfM_m2 : fM ⟨m - 2, by omega⟩ = (toC eCloseM / toC eLast).arg := by
            have ha : (⟨(m - 2 + 2) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 := by
              ext; dsimp [v0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self]
            have hb : (⟨(m - 2 + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = vm1 := by
              ext; dsimp [vm1]; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            dsimp only [fM, eCloseM, eLast]
            rw [ha, hb]
          have hfM_m1 : fM ⟨m - 1, by omega⟩ = (toC eZero / toC eCloseM).arg := by
            have ha : (⟨(m - 1 + 2) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v1 := by
              ext; dsimp [v1]; rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hb : (⟨(m - 1 + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin n) = v0 := by
              ext; dsimp [v0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            dsimp only [fM, eZero, eCloseM]
            rw [ha, hb]
          rw [h1, h2, hfM_m2, hfM_m1]
        have hsplitMp1 : (∑ i : Fin (m + 1), fMp1 i) =
            (∑ i : Fin (m - 2), fMp1 ⟨i.val, by omega⟩) +
              (toC wEdge / toC eLast).arg + (toC eCloseMp1 / toC wEdge).arg +
              (toC eZero / toC eCloseMp1).arg := by
          have h1 : (∑ i : Fin (m + 1), fMp1 i) =
              (∑ i : Fin m, fMp1 ⟨i.val, by omega⟩) + fMp1 ⟨m, by omega⟩ :=
            Fin.sum_univ_castSucc fMp1
          have h2 : (∑ i : Fin m, fMp1 ⟨i.val, by omega⟩) =
              (∑ i : Fin (m - 1), fMp1 ⟨i.val, by omega⟩) + fMp1 ⟨m - 1, by omega⟩ := by
            have h := Fin.sum_univ_castSucc (fun i : Fin ((m - 1) + 1) => fMp1 ⟨i.val, by omega⟩)
            have hcast : (∑ i : Fin m, fMp1 ⟨i.val, by omega⟩) =
                ∑ i : Fin ((m - 1) + 1), fMp1 ⟨i.val, by omega⟩ := by
              refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun i _ => ?_)
              simp
            rw [hcast, h]
            simp
          have h3 : (∑ i : Fin (m - 1), fMp1 ⟨i.val, by omega⟩) =
              (∑ i : Fin (m - 2), fMp1 ⟨i.val, by omega⟩) + fMp1 ⟨m - 2, by omega⟩ := by
            have h := Fin.sum_univ_castSucc (fun i : Fin ((m - 2) + 1) => fMp1 ⟨i.val, by omega⟩)
            have hcast : (∑ i : Fin (m - 1), fMp1 ⟨i.val, by omega⟩) =
                ∑ i : Fin ((m - 2) + 1), fMp1 ⟨i.val, by omega⟩ := by
              refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun i _ => ?_)
              simp
            rw [hcast, h]
            simp
          have hfMp1_m2 : fMp1 ⟨m - 2, by omega⟩ = (toC wEdge / toC eLast).arg := by
            have ha : (⟨(m - 2 + 2) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = vm := by
              ext; dsimp [vm]; rw [show m - 2 + 2 = m by omega, Nat.mod_eq_of_lt (by omega)]
            have hb : (⟨(m - 2 + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = vm1 := by
              ext; dsimp [vm1]; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            dsimp only [fMp1, wEdge, eLast]
            rw [ha, hb]
          have hfMp1_m1 : fMp1 ⟨m - 1, by omega⟩ = (toC eCloseMp1 / toC wEdge).arg := by
            have ha : (⟨(m - 1 + 2) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = v0 := by
              ext; dsimp [v0]; rw [show m - 1 + 2 = m + 1 by omega, Nat.mod_self]
            have hb : (⟨(m - 1 + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = vm := by
              ext; dsimp [vm]; rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
            dsimp only [fMp1, eCloseMp1, wEdge]
            rw [ha, hb]
          have hfMp1_m : fMp1 ⟨m, by omega⟩ = (toC eZero / toC eCloseMp1).arg := by
            have ha : (⟨(m + 2) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = v1 := by
              ext; dsimp [v1]; rw [show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hb : (⟨(m + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) = v0 := by
              ext; dsimp [v0]; exact Nat.mod_self (m + 1)
            dsimp only [fMp1, eZero, eCloseMp1]
            rw [ha, hb]
          rw [h1, h2, h3, hfMp1_m2, hfMp1_m1, hfMp1_m]
        have hhead : (∑ i : Fin (m - 2), fMp1 ⟨i.val, by omega⟩) =
            ∑ i : Fin (m - 2), fM ⟨i.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := i.isLt
          have ha : (⟨(i.val + 2) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) =
              ⟨(i.val + 2) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
            ext; dsimp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hb : (⟨(i.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmn⟩ : Fin n) =
              ⟨(i.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
            ext; dsimp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [fMp1, fM]
          rw [ha, hb]
        rw [hsplitMp1, hhead]
        rw [hsplitM] at hprev
        linarith
  exact hloop n hn le_rfl

private lemma convexPolygon_angle_sum {L : Set (Set (ℝ × ℝ))} {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hconv : IsConvexPolygonOn L n v) :
    (∑ i : Fin n,
      lineAnglePair 1
        (lineThrough (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩))
        (lineThrough (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩)
          (v ⟨(i.val + 2) % n, Nat.mod_lt _ (Fin.pos i)⟩))) =
      180 * (n : ℝ) - 360 := by
  have hn : 3 ≤ n := hconv.1
  have hterm : ∀ i : Fin n,
      lineAnglePair 1
        (lineThrough (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩))
        (lineThrough (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩)
          (v ⟨(i.val + 2) % n, Nat.mod_lt _ (Fin.pos i)⟩)) =
      180 - (180 / Real.pi) *
        (toC (v ⟨(i.val + 2) % n, Nat.mod_lt _ (Fin.pos i)⟩ -
            v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) /
          toC (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ - v i)).arg := by
    intro i
    let i1 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
    let i2 : Fin n := ⟨(i.val + 2) % n, Nat.mod_lt _ (Fin.pos i)⟩
    have hi2_ne_i : i2 ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [i2] at hv
      have hi := i.isLt
      by_cases hlt : i.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hmod : (i.val + 2) % n = i.val + 2 - n := by
          have hsum_n : i.val + 2 = (i.val + 2 - n) + n := by omega
          calc (i.val + 2) % n = ((i.val + 2 - n) + n) % n := congrArg (· % n) hsum_n
            _ = (i.val + 2 - n) % n := Nat.add_mod_right _ _
            _ = i.val + 2 - n := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hv; omega
    have hi2_ne_i1 : i2.val ≠ (i.val + 1) % n := by
      dsimp only [i2]
      intro hv
      have hi := i.isLt
      by_cases h1 : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv
        by_cases h2 : i.val + 2 < n
        · rw [Nat.mod_eq_of_lt h2] at hv; omega
        · have : i.val + 2 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      · have h1eq : i.val + 1 = n := by omega
        rw [h1eq, Nat.mod_self] at hv
        have h2 : (i.val + 2) % n = 1 := by
          have : i.val + 2 = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hv; omega
    have hc := hconv.2.2 i i2 hi2_ne_i hi2_ne_i1
    have hc' : 0 < cross2 (v i1 - v i) (v i2 - v i1) := by
      have hrew : cross2 (v i1 - v i) (v i2 - v i1) = cross2 (v i1 - v i) (v i2 - v i) := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hrew]; exact hc
    have hsum := lineAnglePair_sum (lineThrough (v i) (v i1)) (lineThrough (v i1) (v i2))
    have h0 := lineAnglePair_zero_eq_signedTurnDeg hc'
    change lineAnglePair 1 (lineThrough (v i) (v i1)) (lineThrough (v i1) (v i2)) =
      180 - signedTurnDeg (v i1 - v i) (v i2 - v i1)
    linarith
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, convex_turn_sum_two_pi hn v hconv.2.2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-! ## Section 4 - Conjunct 2 (Euclidean consistency) and Affine Stretch Family -/

private lemma lineAnglePair_add_of_lt {l₁ l₂ l₃ : Set (ℝ × ℝ)}
    (hlt : lineAnglePair 0 l₁ l₂ + lineAnglePair 0 l₂ l₃ < 180) :
    lineAnglePair 0 l₁ l₂ + lineAnglePair 0 l₂ l₃ = lineAnglePair 0 l₁ l₃ := by
  obtain ⟨h10, h1pi⟩ := lineAngleDeg_bounds l₁
  obtain ⟨h20, h2pi⟩ := lineAngleDeg_bounds l₂
  obtain ⟨h30, h3pi⟩ := lineAngleDeg_bounds l₃
  unfold lineAnglePair at hlt ⊢
  simp only [↓reduceIte] at hlt ⊢
  by_cases h12 : lineAngleDeg l₁ ≤ lineAngleDeg l₂ <;>
    by_cases h23 : lineAngleDeg l₂ ≤ lineAngleDeg l₃ <;>
    by_cases h13 : lineAngleDeg l₁ ≤ lineAngleDeg l₃ <;>
    simp only [h12, h23, h13, ↓reduceIte] at hlt ⊢ <;> linarith

private lemma part2 :
    ∀ L : Set (Set (ℝ × ℝ)), (∀ l ∈ L, IsLine l) → IsValidAngleExtension L lineAnglePair := by
  intro L _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j l₁ l₂ _ _
    obtain ⟨h0, h180⟩ := lineAnglePair_bounds j l₁ l₂
    exact ⟨h0, by linarith⟩
  · intro _ _ _ _ _; rfl
  · intro l₁ l₂ _ _; exact lineAnglePair_sum l₁ l₂
  · intro l₁ l₂ l₃ _ _ _ hlt; exact lineAnglePair_add_of_lt hlt
  · intro n v hconv; exact convexPolygon_angle_sum hconv

/-- Vertical scaling `(x, y) ↦ (x, λ * y)`. -/
private def stretchPt (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, lam * p.2)

/-- Image of a planar line under vertical scaling `stretchPt lam`. -/
private def stretchLine (lam : ℝ) (l : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := stretchPt lam '' l

/-- Stretched angle assignment `Qhat_λ(l₁, l₂) = lineAnglePair (T_λ l₁) (T_λ l₂)`. -/
private noncomputable def stretchExt (lam : ℝ) (j : Fin 2)
    (l₁ l₂ : Set (ℝ × ℝ)) : ℝ :=
  lineAnglePair j (stretchLine lam l₁) (stretchLine lam l₂)

private lemma stretchLine_ln {lam : ℝ} (hlam : 0 < lam) (a b c : ℝ) :
    stretchLine lam (ln a b c) = ln (lam * a) b (lam * c) := by
  ext p
  simp only [stretchLine, stretchPt, ln, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    dsimp only
    nlinarith
  · intro hp
    refine ⟨(p.1, p.2 / lam), ?_, ?_⟩
    · dsimp only
      have : lam * (a * p.1 + b * (p.2 / lam)) = lam * c := by
        have h1 : lam * (p.2 / lam) = p.2 := mul_div_cancel₀ p.2 hlam.ne'
        calc lam * (a * p.1 + b * (p.2 / lam))
            = lam * a * p.1 + b * (lam * (p.2 / lam)) := by ring
          _ = lam * a * p.1 + b * p.2 := by rw [h1]
          _ = lam * c := hp
      exact mul_left_cancel₀ hlam.ne' this
    · ext
      · rfl
      · exact mul_div_cancel₀ p.2 hlam.ne'

private lemma stretchLine_lineThrough {lam : ℝ} (hlam : 0 < lam) (x y : ℝ × ℝ) :
    stretchLine lam (lineThrough x y) = lineThrough (stretchPt lam x) (stretchPt lam y) := by
  rw [lineThrough_eq_ln, stretchLine_ln hlam, lineThrough_eq_ln]
  ext p
  simp only [ln, stretchPt, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma canonDir_stretchPt {lam : ℝ} (hlam : 0 < lam) (v : ℝ × ℝ) :
    canonDir (stretchPt lam v) = stretchPt lam (canonDir v) := by
  unfold canonDir stretchPt
  have hcond : (0 < lam * v.2 ∨ (lam * v.2 = 0 ∧ 0 < v.1)) ↔
      (0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)) := by
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · left; nlinarith
      · right; exact ⟨(mul_eq_zero.mp h1).resolve_left hlam.ne', h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · left; exact mul_pos hlam h
      · right; exact ⟨by rw [h1, mul_zero], h2⟩
  by_cases hc : 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)
  · rw [if_pos (hcond.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    ext
    · rfl
    · dsimp only; ring

private lemma arg_lt_iff_cross2_pos {u v : ℝ × ℝ}
    (hu : 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1)) (hv : 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)) :
    (toC u).arg < (toC v).arg ↔ 0 < cross2 u v := by
  have hu_ne : u ≠ (0, 0) := by
    intro h0; rcases hu with h | ⟨_, h⟩ <;> rw [h0] at h <;> simp at h
  have hv_ne : v ≠ (0, 0) := by
    intro h0; rcases hv with h | ⟨_, h⟩ <;> rw [h0] at h <;> simp at h
  have hcu : canonDir u = u := by unfold canonDir; exact if_pos hu
  have hcv : canonDir v = v := by unfold canonDir; exact if_pos hv
  obtain ⟨hα0, hαpi⟩ := arg_canonDir_bounds hu_ne
  obtain ⟨hβ0, hβpi⟩ := arg_canonDir_bounds hv_ne
  rw [hcu] at hα0 hαpi
  rw [hcv] at hβ0 hβpi
  set α := (toC u).arg
  set β := (toC v).arg
  have hnu : 0 < ‖toC u‖ := norm_pos_iff.mpr ((toC_ne_zero_iff u).mpr hu_ne)
  have hnv : 0 < ‖toC v‖ := norm_pos_iff.mpr ((toC_ne_zero_iff v).mpr hv_ne)
  have hsin : Real.sin (β - α) = cross2 u v / (‖toC u‖ * ‖toC v‖) := by
    have huC : toC u ≠ 0 := (toC_ne_zero_iff u).mpr hu_ne
    have hvC : toC v ≠ 0 := (toC_ne_zero_iff v).mpr hv_ne
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg huC, Complex.cos_arg hvC, Complex.sin_arg]
    rw [toC_re, toC_im, toC_re, toC_im]
    simp only [cross2]
    field_simp [hnu.ne', hnv.ne']
  constructor
  · intro hlt
    have hpos : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hsin] at hpos
    have hprod : 0 < ‖toC u‖ * ‖toC v‖ := mul_pos hnu hnv
    exact (div_pos_iff_of_pos_right hprod).mp hpos
  · intro hc
    have hprod : 0 < ‖toC u‖ * ‖toC v‖ := mul_pos hnu hnv
    have hpos : 0 < Real.sin (β - α) := by rw [hsin]; exact div_pos hc hprod
    by_contra hnot
    push Not at hnot
    have hnonneg : 0 ≤ Real.sin (α - β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hneg : Real.sin (β - α) = -Real.sin (α - β) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith

private lemma lineAngleDeg_stretch_lt_iff {lam : ℝ} (hlam : 0 < lam)
    {l₁ l₂ : Set (ℝ × ℝ)} (h₁ : IsLine l₁) (h₂ : IsLine l₂) :
    lineAngleDeg (stretchLine lam l₁) < lineAngleDeg (stretchLine lam l₂) ↔
      lineAngleDeg l₁ < lineAngleDeg l₂ := by
  obtain ⟨a₁, b₁, c₁, hab₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, c₂, hab₂, rfl⟩ := h₂
  have hab₁' : lam * a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    rcases hab₁ with ha | hb
    · exact Or.inl (mul_ne_zero hlam.ne' ha)
    · exact Or.inr hb
  have hab₂' : lam * a₂ ≠ 0 ∨ b₂ ≠ 0 := by
    rcases hab₂ with ha | hb
    · exact Or.inl (mul_ne_zero hlam.ne' ha)
    · exact Or.inr hb
  change lineAngleDeg (stretchLine lam (ln a₁ b₁ c₁)) <
      lineAngleDeg (stretchLine lam (ln a₂ b₂ c₂)) ↔
    lineAngleDeg (ln a₁ b₁ c₁) < lineAngleDeg (ln a₂ b₂ c₂)
  rw [stretchLine_ln hlam, stretchLine_ln hlam, lineAngleDeg_eq hab₁', lineAngleDeg_eq hab₂',
    lineAngleDeg_eq hab₁, lineAngleDeg_eq hab₂]
  have hc_pos : 0 < 180 / Real.pi := by positivity
  rw [mul_lt_mul_iff_right₀ hc_pos, mul_lt_mul_iff_right₀ hc_pos]
  have hv₁ : (-b₁, a₁) ≠ (0, 0) := by
    intro h0; rcases hab₁ with ha | hb
    · exact ha (congrArg Prod.snd h0)
    · exact hb (by linarith [congrArg Prod.fst h0])
  have hv₂ : (-b₂, a₂) ≠ (0, 0) := by
    intro h0; rcases hab₂ with ha | hb
    · exact ha (congrArg Prod.snd h0)
    · exact hb (by linarith [congrArg Prod.fst h0])
  have hs₁ : (-b₁, lam * a₁) = stretchPt lam (-b₁, a₁) := rfl
  have hs₂ : (-b₂, lam * a₂) = stretchPt lam (-b₂, a₂) := rfl
  rw [hs₁, hs₂, canonDir_stretchPt hlam, canonDir_stretchPt hlam]
  have hu₁ := canonDir_upper hv₁
  have hu₂ := canonDir_upper hv₂
  have hus₁ : 0 < (stretchPt lam (canonDir (-b₁, a₁))).2 ∨
      ((stretchPt lam (canonDir (-b₁, a₁))).2 = 0 ∧
        0 < (stretchPt lam (canonDir (-b₁, a₁))).1) := by
    dsimp only [stretchPt]
    rcases hu₁ with h | ⟨h1, h2⟩
    · exact Or.inl (mul_pos hlam h)
    · exact Or.inr ⟨by rw [h1, mul_zero], h2⟩
  have hus₂ : 0 < (stretchPt lam (canonDir (-b₂, a₂))).2 ∨
      ((stretchPt lam (canonDir (-b₂, a₂))).2 = 0 ∧
        0 < (stretchPt lam (canonDir (-b₂, a₂))).1) := by
    dsimp only [stretchPt]
    rcases hu₂ with h | ⟨h1, h2⟩
    · exact Or.inl (mul_pos hlam h)
    · exact Or.inr ⟨by rw [h1, mul_zero], h2⟩
  rw [arg_lt_iff_cross2_pos hus₁ hus₂, arg_lt_iff_cross2_pos hu₁ hu₂]
  have hcross : cross2 (stretchPt lam (canonDir (-b₁, a₁))) (stretchPt lam (canonDir (-b₂, a₂))) =
      lam * cross2 (canonDir (-b₁, a₁)) (canonDir (-b₂, a₂)) := by
    simp only [cross2, stretchPt]; ring
  rw [hcross]
  exact mul_pos_iff_of_pos_left hlam

private lemma lineAngleDeg_stretch_le_iff {lam : ℝ} (hlam : 0 < lam)
    {l₁ l₂ : Set (ℝ × ℝ)} (h₁ : IsLine l₁) (h₂ : IsLine l₂) :
    lineAngleDeg (stretchLine lam l₁) ≤ lineAngleDeg (stretchLine lam l₂) ↔
      lineAngleDeg l₁ ≤ lineAngleDeg l₂ := by
  rw [← not_lt, ← not_lt, lineAngleDeg_stretch_lt_iff hlam h₂ h₁]

private lemma lineAngleDeg_horiz (c : ℝ) : lineAngleDeg (ln 0 1 c) = 0 := by
  rw [lineAngleDeg_eq (Or.inr one_ne_zero)]
  have hc : canonDir (-1, 0) = (1, 0) := by
    unfold canonDir
    rw [if_neg (by norm_num)]
    norm_num
  rw [hc]
  have htoC : toC (1, 0) = 1 := by simp [toC]
  rw [htoC, Complex.arg_one, mul_zero]

private lemma lineAngleDeg_vert (c : ℝ) : lineAngleDeg (ln 1 0 c) = 90 := by
  rw [lineAngleDeg_eq (Or.inl one_ne_zero)]
  have hc : canonDir (-0, 1) = (0, 1) := by
    unfold canonDir
    rw [if_pos (by norm_num)]
    norm_num
  rw [hc]
  have htoC : toC (0, 1) = Complex.I := by simp [toC]
  rw [htoC, Complex.arg_I]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

private lemma lineAngleDeg_slope {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    lineAngleDeg (ln lam (-1) c) = (180 / Real.pi) * Real.arctan lam := by
  rw [lineAngleDeg_eq (Or.inl hlam.ne')]
  have hc : canonDir (-(-1), lam) = (1, lam) := by
    unfold canonDir
    rw [if_pos (Or.inl hlam)]
    norm_num
  rw [hc]
  congr 1
  set θ := Real.arctan lam
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr hlam
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two lam
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have htan : Real.tan θ = lam := Real.tan_arctan lam
  have hsin : Real.sin θ = lam * Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcos_pos.ne').mp htan
  have hrew : toC (1, lam) = ((1 / Real.cos θ : ℝ) : ℂ) *
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    simp only [toC, hsin, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]
    have hcos_c : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    field_simp [hcos_c]
  rw [hrew, Complex.arg_real_mul _ (by positivity), Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_cos_add_sin_mul_I]
  exact ⟨by linarith, by linarith⟩

private lemma stretchExt_isValid {L : Set (Set (ℝ × ℝ))}
    (hL : ∀ l ∈ L, (∃ c, l = ln 0 1 c) ∨ (∃ c, l = ln 1 0 c))
    {lam : ℝ} (hlam : 0 < lam) :
    IsValidAngleExtension L (stretchExt lam) := by
  have hdeg_L : ∀ l ∈ L, lineAngleDeg (stretchLine lam l) = lineAngleDeg l := by
    intro l hl
    rcases hL l hl with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [stretchLine_ln hlam, mul_zero, lineAngleDeg_horiz, lineAngleDeg_horiz]
    · rw [stretchLine_ln hlam, mul_one]
      have hln : ln lam 0 (lam * c) = ln 1 0 c := by
        ext p; simp only [ln, Set.mem_ofPred_eq, zero_mul, add_zero, one_mul]
        exact ⟨fun h => mul_left_cancel₀ hlam.ne' (by linarith), fun h => by nlinarith⟩
      rw [hln]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j l₁ l₂ _ _
    obtain ⟨h0, h180⟩ := lineAnglePair_bounds j (stretchLine lam l₁) (stretchLine lam l₂)
    unfold stretchExt
    exact ⟨h0, by linarith⟩
  · intro j l₁ l₂ hl₁ hl₂
    unfold stretchExt lineAnglePair
    rw [hdeg_L l₁ hl₁, hdeg_L l₂ hl₂]
  · intro l₁ l₂ _ _
    exact lineAnglePair_sum (stretchLine lam l₁) (stretchLine lam l₂)
  · intro l₁ l₂ l₃ hl₁ hl₂ hl₃ hlt
    have h12_iff := lineAngleDeg_stretch_le_iff hlam hl₁.1 hl₂.1
    have h23_iff := lineAngleDeg_stretch_le_iff hlam hl₂.1 hl₃.1
    have h13_iff := lineAngleDeg_stretch_le_iff hlam hl₁.1 hl₃.1
    obtain ⟨h10, h1pi⟩ := lineAngleDeg_bounds l₁
    obtain ⟨h20, h2pi⟩ := lineAngleDeg_bounds l₂
    obtain ⟨h30, h3pi⟩ := lineAngleDeg_bounds l₃
    unfold stretchExt
    unfold lineAnglePair at hlt ⊢
    simp only [↓reduceIte] at hlt ⊢
    by_cases h12 : lineAngleDeg l₁ ≤ lineAngleDeg l₂ <;>
      by_cases h23 : lineAngleDeg l₂ ≤ lineAngleDeg l₃ <;>
      by_cases h13 : lineAngleDeg l₁ ≤ lineAngleDeg l₃
    all_goals
      simp only [h12, h23, ↓reduceIte] at hlt
      try (rw [if_pos (h12_iff.mpr h12)])
      try (rw [if_neg (fun h => h12 (h12_iff.mp h))])
      try (rw [if_pos (h23_iff.mpr h23)])
      try (rw [if_neg (fun h => h23 (h23_iff.mp h))])
      try (rw [if_pos (h13_iff.mpr h13)])
      try (rw [if_neg (fun h => h13 (h13_iff.mp h))])
      linarith
  · intro n v hconv
    have hconv_s : IsConvexPolygonOn (stretchLine lam '' phi L) n (fun i => stretchPt lam (v i)) := by
      refine ⟨hconv.1, ?_, ?_⟩
      · intro i
        refine ⟨lineThrough (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩),
          hconv.2.1 i, stretchLine_lineThrough hlam _ _⟩
      · intro i j hji hjnext
        have hc := hconv.2.2 i j hji hjnext
        have hrew : cross2 (stretchPt lam (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) -
              stretchPt lam (v i))
            (stretchPt lam (v j) - stretchPt lam (v i)) =
            lam * cross2 (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ - v i) (v j - v i) := by
          simp only [cross2, stretchPt, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hrew]
        exact mul_pos hlam hc
    have hsum := convexPolygon_angle_sum hconv_s
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold stretchExt
    rw [stretchLine_lineThrough hlam, stretchLine_lineThrough hlam]

private lemma stretchExt_diag_val {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 90) :
    let lam := Real.tan (α * Real.pi / 180)
    0 < lam ∧ stretchExt lam 0 (ln 0 1 0) (ln 1 (-1) 0) = α := by
  intro lam
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_pos : 0 < α * Real.pi / 180 := by
    have h1 : 0 < α := hα.1
    positivity
  have hrad_lt : α * Real.pi / 180 < Real.pi / 2 := by
    have h2 : α < 90 := hα.2
    nlinarith
  have hlam : 0 < lam := Real.tan_pos_of_pos_of_lt_pi_div_two hrad_pos hrad_lt
  refine ⟨hlam, ?_⟩
  unfold stretchExt lineAnglePair
  simp only [↓reduceIte]
  rw [stretchLine_ln hlam, stretchLine_ln hlam, mul_zero, mul_one,
    lineAngleDeg_horiz, lineAngleDeg_slope hlam]
  have harctan : Real.arctan lam = α * Real.pi / 180 :=
    Real.arctan_tan (by linarith) hrad_lt
  rw [harctan]
  have hdeg : (180 / Real.pi) * (α * Real.pi / 180) = α := by
    field_simp [hpi.ne']
  rw [hdeg, if_pos hα.1.le, sub_zero]

private lemma true_diag_val : lineAnglePair 0 (ln 0 1 0) (ln 1 (-1) 0) = 45 := by
  unfold lineAnglePair
  simp only [↓reduceIte]
  rw [lineAngleDeg_horiz, lineAngleDeg_slope zero_lt_one, Real.arctan_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h45 : (180 / Real.pi) * (Real.pi / 4) = 45 := by
    field_simp [hpi]
    norm_num
  rw [h45, if_pos (by norm_num), sub_zero]

/-! ## Section 5 - Conjunct 3 (Stabilizing 4-line square and non-stabilizing 5-line grid) -/

private def Lsq : Set (Set (ℝ × ℝ)) := {ln 0 1 0, ln 0 1 1, ln 1 0 0, ln 1 0 1}

private def LsqPhi : Set (Set (ℝ × ℝ)) :=
  {ln 0 1 0, ln 0 1 1, ln 1 0 0, ln 1 0 1, ln 1 (-1) 0, ln 1 1 1}

private lemma Lsq_finite : Lsq.Finite := by simp [Lsq]

private lemma Lsq_hv : ∀ l ∈ Lsq, (∃ c, l = ln 0 1 c) ∨ (∃ c, l = ln 1 0 c) := by
  rintro l (rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private lemma Lsq_isLine : ∀ l ∈ Lsq, IsLine l := by
  intro l hl
  rcases Lsq_hv l hl with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
  · exact isLine_ln _ _ _ (Or.inl one_ne_zero)

private lemma pts_Lsq_eq : pts Lsq = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  ext p
  constructor
  · rintro ⟨l₁, hl₁, l₂, hl₂, hne, hp₁, hp₂⟩
    rcases hl₁ with rfl | rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals simp only [ln, Set.mem_ofPred_eq, zero_mul, one_mul, add_zero, zero_add] at hp₁ hp₂
    all_goals try (exfalso; linarith)
    all_goals (simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]; grind)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨ln 0 1 0, by simp [Lsq], ln 1 0 0, by simp [Lsq], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 0, by simp [Lsq], ln 1 0 1, by simp [Lsq], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 1, by simp [Lsq], ln 1 0 0, by simp [Lsq], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 1, by simp [Lsq], ln 1 0 1, by simp [Lsq], ln_ne _ _ _, by simp [ln], by simp [ln]⟩

private lemma phi_Lsq_eq : phi Lsq = LsqPhi := by
  ext l
  simp only [phi, lns, pts_Lsq_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, x, hx, y, hy, hxy, hxl, hyl⟩
    rw [eq_lineThrough hl hxl hyl hxy]
    have hlt_eq : ∀ u v : ℝ × ℝ, ∀ a b c : ℝ,
        (a ≠ 0 ∨ b ≠ 0) → u ≠ v → u ∈ ln a b c → v ∈ ln a b c → lineThrough u v = ln a b c :=
      fun u v a b c hab huv hu hv => (eq_lineThrough (isLine_ln a b c hab) hu hv huv).symm
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hxy rfl)
    · rw [hlt_eq _ _ 0 1 0 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 0 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 1 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 1 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), (0, 0), by simp, (1, 0), by simp, by simp, by simp [ln], by simp [ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), (0, 1), by simp, (1, 1), by simp, by simp, by simp [ln], by simp [ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), (0, 0), by simp, (0, 1), by simp, by simp, by simp [ln], by simp [ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), (1, 0), by simp, (1, 1), by simp, by simp, by simp [ln], by simp [ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), (0, 0), by simp, (1, 1), by simp, by simp, by simp [ln], by simp [ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), (1, 0), by simp, (0, 1), by simp, by simp, by simp [ln], by simp [ln]⟩

private lemma pts_LsqPhi_eq : pts LsqPhi = {(0, 0), (1, 0), (0, 1), (1, 1), ((1 / 2 : ℝ), 1 / 2)} := by
  ext p
  constructor
  · rintro ⟨l₁, hl₁, l₂, hl₂, hne, hp₁, hp₂⟩
    rcases hl₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hl₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals simp only [ln, Set.mem_ofPred_eq] at hp₁ hp₂
    all_goals try (exfalso; linarith)
    all_goals (simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]; grind)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨ln 0 1 0, by simp [LsqPhi], ln 1 0 0, by simp [LsqPhi], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 0, by simp [LsqPhi], ln 1 0 1, by simp [LsqPhi], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 1, by simp [LsqPhi], ln 1 0 0, by simp [LsqPhi], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · exact ⟨ln 0 1 1, by simp [LsqPhi], ln 1 0 1, by simp [LsqPhi], ln_ne _ _ _, by simp [ln], by simp [ln]⟩
    · refine ⟨ln 1 (-1) 0, by simp [LsqPhi], ln 1 1 1, by simp [LsqPhi], ?_, by simp [ln], by simp [ln]; norm_num⟩
      intro h; simpa [ln] using Set.ext_iff.1 h (0, 0)

private lemma phi_LsqPhi_eq : phi LsqPhi = LsqPhi := by
  ext l
  simp only [phi, lns, pts_LsqPhi_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, x, hx, y, hy, hxy, hxl, hyl⟩
    rw [eq_lineThrough hl hxl hyl hxy]
    have hlt_eq : ∀ u v : ℝ × ℝ, ∀ a b c : ℝ,
        (a ≠ 0 ∨ b ≠ 0) → u ≠ v → u ∈ ln a b c → v ∈ ln a b c → lineThrough u v = ln a b c :=
      fun u v a b c hab huv hu hv => (eq_lineThrough (isLine_ln a b c hab) hu hv huv).symm
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hxy rfl)
    · rw [hlt_eq _ _ 0 1 0 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 0 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln]; norm_num)]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 1 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln]; norm_num)]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 0 1 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 0 1 1 (Or.inr one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]; norm_num) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 1 1 (Or.inl one_ne_zero) hxy (by simp [ln]; norm_num) (by simp [ln])]; simp [LsqPhi]
    · rw [hlt_eq _ _ 1 (-1) 0 (Or.inl one_ne_zero) hxy (by simp [ln]) (by simp [ln])]; simp [LsqPhi]
  · intro hl
    have hmem : l ∈ phi Lsq := by rw [phi_Lsq_eq]; exact hl
    rcases hmem with ⟨hl', x, hx, y, hy, hxy, hxl, hyl⟩
    rw [pts_Lsq_eq] at hx hy
    refine ⟨hl', x, ?_, y, ?_, hxy, hxl, hyl⟩
    · rcases hx with rfl | rfl | rfl | rfl <;> simp
    · rcases hy with rfl | rfl | rfl | rfl <;> simp

private lemma Lsq_stabilizes : ∀ k ≥ 1, phi^[k] Lsq = phi Lsq := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih (by omega),
      phi_Lsq_eq, phi_LsqPhi_eq]

private lemma L0_hv : ∀ l ∈ L0, (∃ c, l = ln 0 1 c) ∨ (∃ c, l = ln 1 0 c) := by
  rintro l (rfl | rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private lemma part3 :
    (∃ L : Set (Set (ℝ × ℝ)), L.Finite ∧ (∀ l ∈ L, IsLine l) ∧
      (∀ k ≥ 1, phi^[k] L = phi L) ∧
      ∃ l₁ ∈ phi L, ∃ l₂ ∈ phi L, l₁ ≠ l₂ ∧ lineAnglePair 0 l₁ l₂ = 45 ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 90,
          ∃ Qhat : Fin 2 → Set (ℝ × ℝ) → Set (ℝ × ℝ) → ℝ,
            IsValidAngleExtension L Qhat ∧ Qhat 0 l₁ l₂ = α) ∧
    (∃ L : Set (Set (ℝ × ℝ)), L.Finite ∧ (∀ l ∈ L, IsLine l) ∧
      (¬ ∃ K : ℕ, ∀ k ≥ K, phi^[k] L = phi^[K] L) ∧
      ∃ l₁ ∈ phi L, ∃ l₂ ∈ phi L, l₁ ≠ l₂ ∧ lineAnglePair 0 l₁ l₂ = 45 ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 90,
          ∃ Qhat : Fin 2 → Set (ℝ × ℝ) → Set (ℝ × ℝ) → ℝ,
            IsValidAngleExtension L Qhat ∧ Qhat 0 l₁ l₂ = α) := by
  constructor
  · refine ⟨Lsq, Lsq_finite, Lsq_isLine, Lsq_stabilizes, ln 0 1 0, ?_, ln 1 (-1) 0, ?_,
      ln_ne _ _ _, true_diag_val, ?_⟩
    · rw [phi_Lsq_eq]; simp [LsqPhi]
    · rw [phi_Lsq_eq]; simp [LsqPhi]
    · intro α hα
      obtain ⟨hlam, hval⟩ := stretchExt_diag_val hα
      exact ⟨stretchExt (Real.tan (α * Real.pi / 180)), stretchExt_isValid Lsq_hv hlam, hval⟩
  · refine ⟨L0, L0_finite, L0_isLine, L0_not_eventually_const, ln 0 1 0, ?_, ln 1 (-1) 0, ?_,
      ln_ne _ _ _, true_diag_val, ?_⟩
    · exact ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), P 0 0, grid0 0 0 (by omega) (by omega),
        P 1 0, grid0 1 0 (by omega) (by omega), by simp [P], by simp [P, ln], by simp [P, ln]⟩
    · exact ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), P 0 0, grid0 0 0 (by omega) (by omega),
        P 1 1, grid0 1 1 (by omega) (by omega), by simp [P], by simp [P, ln], by simp [P, ln]⟩
    · intro α hα
      obtain ⟨hlam, hval⟩ := stretchExt_diag_val hα
      exact ⟨stretchExt (Real.tan (α * Real.pi / 180)), stretchExt_isValid L0_hv hlam, hval⟩

end OMA.P_mo_456890_c2

theorem OMA.solution : type_of% @OMA.S_mo_456890_c2.main :=
  ⟨OMA.P_mo_456890_c2.part1, OMA.P_mo_456890_c2.part2, OMA.P_mo_456890_c2.part3,
    OMA.P_mo_456890_c2.part4⟩
