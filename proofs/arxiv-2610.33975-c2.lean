import OMAStatements.S_arxiv_2610_33975_c2
import Mathlib

/-!
# Proof of arxiv-2610.33975-c2 (Theorem 8, Corollary 9, and Proposition 10)

Source: https://arxiv.org/abs/2610.33975 (Miguel Esteban Pérez Ibarra,
  A Pythagoras Tree Grown from a Dodecahedron), Section 7.
Parent statement on main: statements/arxiv-2610.33975.lean by @caa1982 (PR #82615, blob 21a2fb4e1fbf)
Parent proof on main: proofs/arxiv-2610.33975.lean by @caa1982 (PR #82792, blob 374e1db2f219; first and sole proof on main)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `theorem8Part`: Conjunct (1) preserving Theorem 8 (adapted from @caa1982, PR #82792).
2. Section `corollary9Part`: Conjunct (2) proving unit-vector identities, 2-fold edge-direction
   symmetry (`pi`-periodicity of `childInterior`), sound rational interval arithmetic `IV`, and
   a 9-box rational cover of the quarter-circle `c in [0, 1], s in [-1, 0], c^2 + s^2 = 1`
   certifying strictly negative half-space margins for all 24 inequalities on every box.
3. Section `proposition10Part`: Conjunct (3) proving Proposition 10 (`N * g^3 <= 1`) and
   `30 * gArt^3 > 1`.
-/

namespace OMA.P_arxiv_2610_33975_c2

open OMA.S_arxiv_2610_33975_c2 Finset

section theorem8Part

private def pj : Fin 12 → Fin 5 → Fin 12 :=
  ![![2, 5, 7, 3, 1], ![0, 3, 8, 4, 2], ![0, 5, 6, 4, 1], ![1, 0, 7, 11, 8], ![2, 1, 8, 9, 6],
    ![0, 2, 6, 10, 7], ![4, 9, 10, 5, 2], ![0, 3, 11, 10, 5], ![3, 11, 9, 4, 1],
    ![4, 6, 10, 11, 8], ![5, 7, 11, 9, 6], ![3, 8, 9, 10, 7]]

private def pk : Fin 12 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 1, 0], ![4, 0, 4, 1, 4], ![0, 1, 4, 0, 4], ![1, 3, 1, 0, 0], ![3, 3, 3, 0, 0],
    ![1, 1, 3, 0, 4], ![4, 1, 4, 2, 2], ![2, 2, 4, 1, 4], ![4, 1, 4, 2, 2], ![3, 1, 3, 2, 2],
    ![3, 3, 3, 2, 2], ![3, 1, 3, 2, 2]]

private def pt (p : Fin 12 × Fin 5) : Fin 12 × Fin 5 := (pj p.1 p.2, pk p.1 p.2)

private theorem pt_spec : ∀ p : Fin 12 × Fin 5,
    p ≠ pt p ∧ edge p.1 p.2 = edge (pt p).1 (pt p).2 ∧ pt (pt p) = p := by
  decide +kernel

private theorem flip (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) (p : Fin 12 × Fin 5) :
    o (pt p).1 (pt p).2 = !o p.1 p.2 := by
  obtain ⟨h1, h2, -⟩ := pt_spec p
  have := h p.1 p.2 (pt p).1 (pt p).2 h1 h2
  cases hx : o p.1 p.2 <;> cases hy : o (pt p).1 (pt p).2 <;> simp_all

private theorem card_true (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) :
    (univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = true).card = 30 := by
  have e : (univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = true).card =
      (univ.filter fun p : Fin 12 × Fin 5 => ¬ o p.1 p.2 = true).card := by
    apply Finset.card_nbij' pt pt
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [flip o h, hp]; decide
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [flip o h]; simpa using hp
    · intro p _; exact (pt_spec p).2.2
    · intro p _; exact (pt_spec p).2.2
  have s := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 12 × Fin 5))) (fun p : Fin 12 × Fin 5 => o p.1 p.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at s
  omega

private theorem card_prod (q : Fin 12 → Fin 5 → Prop) [∀ j k, Decidable (q j k)] :
    (univ.filter fun p : Fin 12 × Fin 5 => q p.1 p.2).card =
      ∑ j, (univ.filter fun k => q j k).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem face_lem : ∀ b : Fin 5 → Bool, (univ.filter fun k => b k = true).card ≤
    (univ.filter fun k => b k = true ∧ b (k + 1) = true).card + 2 := by
  decide

private theorem face_lem' : ∀ b : Fin 5 → Bool, (univ.filter fun k => ¬ b k = true).card ≤
    (univ.filter fun k => b k = false ∧ b (k + 1) = false).card + 2 := by
  decide

private theorem lower (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) :
    6 ≤ posPairs o ∧ 6 ≤ negPairs o := by
  have t := card_true o h
  have s := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 12 × Fin 5))) (fun p : Fin 12 × Fin 5 => o p.1 p.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at s
  have t' : (univ.filter fun p : Fin 12 × Fin 5 => ¬ o p.1 p.2 = true).card = 30 := by omega
  rw [card_prod (fun j k => o j k = true)] at t
  rw [card_prod (fun j k => ¬ o j k = true)] at t'
  unfold posPairs negPairs
  rw [card_prod (fun j k => o j k = true ∧ o j (k + 1) = true),
    card_prod (fun j k => o j k = false ∧ o j (k + 1) = false)]
  have a1 : ∑ j, (univ.filter fun k => o j k = true).card ≤
      ∑ j, ((univ.filter fun k => o j k = true ∧ o j (k + 1) = true).card + 2) :=
    Finset.sum_le_sum fun j _ => face_lem (o j)
  have a2 : ∑ j, (univ.filter fun k => ¬ o j k = true).card ≤
      ∑ j, ((univ.filter fun k => o j k = false ∧ o j (k + 1) = false).card + 2) :=
    Finset.sum_le_sum fun j _ => face_lem' (o j)
  rw [Finset.sum_add_distrib] at a1 a2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at a1 a2
  omega

private def own : Fin 12 → Fin 5 → Bool :=
  ![![false, true, true, false, true], ![false, true, false, false, true],
    ![true, false, true, true, false], ![false, true, false, true, true],
    ![false, true, true, false, true], ![false, true, false, true, false],
    ![false, true, false, true, false], ![false, true, true, false, true],
    ![false, false, true, false, true], ![true, false, false, true, false],
    ![false, true, false, true, true], ![false, true, false, true, false]]

private theorem own_ok : IsOwnership own := by
  unfold IsOwnership
  decide +kernel

theorem theorem8_main :
    (∀ o : Fin 12 → Fin 5 → Bool, IsOwnership o → 6 ≤ posPairs o ∧ 6 ≤ negPairs o) ∧
      ∃ o : Fin 12 → Fin 5 → Bool, IsOwnership o ∧ posPairs o = 6 ∧ negPairs o = 6 := by
  refine ⟨lower, own, own_ok, ?_, ?_⟩ <;> decide

end theorem8Part

section corollary9Part

private lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma crownMid0_unit : dot3 crownMid0 crownMid0 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  dsimp [dot3, crownMid0, crownV0, crownV1]
  ring_nf
  simp only [h5]
  ring

private lemma crownMid1_unit : dot3 crownMid1 crownMid1 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  dsimp [dot3, crownMid1, crownV1, crownV2]
  ring_nf
  simp only [h5]
  ring

private lemma crownDir0_unit : dot3 crownDir0 crownDir0 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h54 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [h5]
  dsimp [dot3, crownDir0, crownV0, crownV1]
  ring_nf
  simp only [h5, h53, h54]
  ring

private lemma crownDir1_unit : dot3 crownDir1 crownDir1 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h54 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [h5]
  dsimp [dot3, crownDir1, crownV1, crownV2]
  ring_nf
  simp only [h5, h53, h54]
  ring

private lemma rodrigues_smul (e : Fin 3 → ℝ) (θ c : ℝ) (x : Fin 3 → ℝ) :
    rodrigues e θ (c • x) = c • rodrigues e θ x := by
  ext i
  dsimp only [rodrigues, cross3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> dsimp <;> ring

private lemma rodrigues_inv {e : Fin 3 → ℝ} (he : dot3 e e = 1) (θ : ℝ) (x : Fin 3 → ℝ) :
    rodrigues e θ (rodrigues e (-θ) x) = x := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [dot3] at he
  have hdot : dot3 e (rodrigues e (-θ) x) = dot3 e x := by
    dsimp only [rodrigues, cross3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.cos_neg, Real.sin_neg]
    dsimp
    linear_combination (1 - Real.cos θ) * (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * he
  have hcross : ∀ i : Fin 3,
      cross3 e (rodrigues e (-θ) x) i =
        Real.cos θ * cross3 e x i + Real.sin θ * (x i - dot3 e x * e i) := by
    intro i
    dsimp only [rodrigues, cross3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.cos_neg, Real.sin_neg]
    fin_cases i <;> dsimp
    · linear_combination Real.sin θ * x 0 * he
    · linear_combination Real.sin θ * x 1 * he
    · linear_combination Real.sin θ * x 2 * he
  ext i
  change Real.cos θ * rodrigues e (-θ) x i + Real.sin θ * cross3 e (rodrigues e (-θ) x) i +
      (1 - Real.cos θ) * (dot3 e (rodrigues e (-θ) x) * e i) = x i
  rw [hdot, hcross i]
  dsimp only [rodrigues, cross3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.cos_neg, Real.sin_neg]
  fin_cases i <;> dsimp
  · linear_combination (x 0 - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 0) * hcs
  · linear_combination (x 1 - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 1) * hcs
  · linear_combination (x 2 - (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * e 2) * hcs

private def reflE (e x : Fin 3 → ℝ) : Fin 3 → ℝ := -x + (2 * dot3 e x) • e

private lemma dot3_reflE_symm (e u v : Fin 3 → ℝ) :
    dot3 (reflE e u) v = dot3 u (reflE e v) := by
  simp only [dot3, reflE, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot3_reflE_axis {e : Fin 3 → ℝ} (he : dot3 e e = 1) (x : Fin 3 → ℝ) :
    dot3 e (reflE e x) = dot3 e x := by
  simp only [dot3, reflE, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
  linear_combination 2 * (e 0 * x 0 + e 1 * x 1 + e 2 * x 2) * he

private lemma rodrigues_add_pi {e : Fin 3 → ℝ} (he : dot3 e e = 1) (θ : ℝ) (x : Fin 3 → ℝ) :
    rodrigues e (θ + Real.pi) x = rodrigues e θ (reflE e x) := by
  have hdot := dot3_reflE_axis he x
  have hcross : cross3 e (reflE e x) = -cross3 e x := by
    ext i
    dsimp only [cross3, reflE, dot3, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> ring
  ext i
  change Real.cos (θ + Real.pi) * x i + Real.sin (θ + Real.pi) * cross3 e x i +
      (1 - Real.cos (θ + Real.pi)) * (dot3 e x * e i) =
    Real.cos θ * reflE e x i + Real.sin θ * cross3 e (reflE e x) i +
      (1 - Real.cos θ) * (dot3 e (reflE e x) * e i)
  rw [hdot, hcross, Real.cos_add_pi, Real.sin_add_pi]
  dsimp only [reflE, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma reflE_invol {e : Fin 3 → ℝ} (he : dot3 e e = 1) (x : Fin 3 → ℝ) :
    reflE e (reflE e x) = x := by
  have hdot := dot3_reflE_axis he x
  ext i
  change -(reflE e x i) + (2 * dot3 e (reflE e x)) * e i = x i
  rw [hdot]
  dsimp only [reflE, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def permE0 : Fin 12 → Fin 12 := ![9, 3, 7, 1, 11, 8, 10, 2, 5, 0, 6, 4]
private def permE1 : Fin 12 → Fin 12 := ![9, 11, 10, 8, 7, 6, 5, 4, 3, 0, 2, 1]

private lemma reflE_crownDir0_normal (i : Fin 12) :
    reflE crownDir0 (faceNormal i) = faceNormal (permE0 i) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h54 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [h5]
  have h55 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by rw [pow_succ, h54]
  fin_cases i <;>
    (ext j; fin_cases j <;>
      dsimp [reflE, crownDir0, crownV0, crownV1, faceNormal, permE0, phi, dot3] <;>
      ring_nf <;>
      simp only [h5, h53, h54, h55] <;>
      ring)

private lemma reflE_crownDir1_normal (i : Fin 12) :
    reflE crownDir1 (faceNormal i) = faceNormal (permE1 i) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt5
  have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h54 : Real.sqrt 5 ^ 4 = 25 := by nlinarith [h5]
  have h55 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by rw [pow_succ, h54]
  fin_cases i <;>
    (ext j; fin_cases j <;>
      dsimp [reflE, crownDir1, crownV1, crownV2, faceNormal, permE1, phi, dot3] <;>
      ring_nf <;>
      simp only [h5, h53, h54, h55] <;>
      ring)

private lemma childInterior_add_pi {g d : ℝ} {m e : Fin 3 → ℝ} (he : dot3 e e = 1)
    (perm : Fin 12 → Fin 12) (hperm : ∀ i, reflE e (faceNormal i) = faceNormal (perm i))
    (θ : ℝ) :
    childInterior g d m e (θ + Real.pi) = childInterior g d m e θ := by
  have hrefl_mem : ∀ x, x ∈ dodecahedronInterior → reflE e x ∈ dodecahedronInterior := by
    intro x hx i
    rw [← dot3_reflE_symm, hperm i]
    exact hx (perm i)
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reflE e x, hrefl_mem x hx, ?_⟩
    dsimp only
    rw [rodrigues_add_pi he]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reflE e x, hrefl_mem x hx, ?_⟩
    dsimp only
    rw [rodrigues_add_pi he, reflE_invol he]

private lemma gArt_pos : 0 < gArt := by
  unfold gArt
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma mem_childInterior_iff {g d : ℝ} (hg : 0 < g) {m e : Fin 3 → ℝ}
    (he : dot3 e e = 1) (θ : ℝ) (p : Fin 3 → ℝ) :
    p ∈ childInterior g d m e θ ↔
      ∀ i : Fin 12, dot3 (faceNormal i) (rodrigues e (-θ) (p - d • m)) < g * phi := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hsub : (g • rodrigues e θ x + d • m) - d • m = g • rodrigues e θ x := by
      ext j; simp
    rw [hsub, rodrigues_smul]
    have hinv : rodrigues e (-θ) (rodrigues e θ x) = x := by
      have := rodrigues_inv he (-θ) x
      simpa using this
    rw [hinv]
    have hdot : dot3 (faceNormal i) (g • x) = g * dot3 (faceNormal i) x := by
      simp [dot3]; ring
    rw [hdot]
    exact mul_lt_mul_of_pos_left (hx i) hg
  · intro h
    let x : Fin 3 → ℝ := g⁻¹ • rodrigues e (-θ) (p - d • m)
    refine ⟨x, fun i => ?_, ?_⟩
    · have hdot : dot3 (faceNormal i) x = g⁻¹ * dot3 (faceNormal i) (rodrigues e (-θ) (p - d • m)) := by
        simp [x, dot3]; ring
      rw [hdot]
      calc g⁻¹ * dot3 (faceNormal i) (rodrigues e (-θ) (p - d • m))
          < g⁻¹ * (g * phi) := mul_lt_mul_of_pos_left (h i) (inv_pos.mpr hg)
        _ = phi := by field_simp
    · dsimp only [x]
      rw [rodrigues_smul, smul_smul, mul_inv_cancel₀ hg.ne', one_smul, rodrigues_inv he]
      ext j; simp

private lemma rodrigues_neg_decomp (e : Fin 3 → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodrigues e (-θ) v =
      Real.cos θ • (v - dot3 e v • e) + Real.sin θ • cross3 v e + dot3 e v • e := by
  ext i
  dsimp only [rodrigues, cross3, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.cos_neg, Real.sin_neg]
  fin_cases i <;> dsimp <;> ring

private structure IV where
  lo : ℚ
  hi : ℚ

private def IV.mem (x : ℝ) (I : IV) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

private def IV.pt (q : ℚ) : IV := ⟨q, q⟩

private def IV.add (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩

private def IV.neg (a : IV) : IV := ⟨-a.hi, -a.lo⟩

private def IV.sub (a b : IV) : IV := IV.add a (IV.neg b)

private def IV.mul (a b : IV) : IV :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

private lemma IV.mem_pt (q : ℚ) : IV.mem (q : ℝ) (IV.pt q) := ⟨le_rfl, le_rfl⟩

private lemma IV.mem_add {x y : ℝ} {a b : IV} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  refine ⟨?_, ?_⟩
  · push_cast [IV.add]; linarith [hx.1, hy.1]
  · push_cast [IV.add]; linarith [hx.2, hy.2]

private lemma IV.mem_neg {x : ℝ} {a : IV} (hx : a.mem x) : (a.neg).mem (-x) := by
  refine ⟨?_, ?_⟩
  · push_cast [IV.neg]; linarith [hx.2]
  · push_cast [IV.neg]; linarith [hx.1]

private lemma IV.mem_sub {x y : ℝ} {a b : IV} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact IV.mem_add hx (IV.mem_neg hy)

private lemma IV.mem_mul {x y : ℝ} {a b : IV} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have hlo : min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ x * y := by
    by_cases hxp : 0 ≤ x
    · have h1 : x * (b.lo : ℝ) ≤ x * y := mul_le_mul_of_nonneg_left hy1 hxp
      by_cases hbp : 0 ≤ (b.lo : ℝ)
      · have h2 : (a.lo : ℝ) * b.lo ≤ x * b.lo := mul_le_mul_of_nonneg_right hx1 hbp
        exact le_trans (min_le_of_left_le (min_le_left _ _)) (h2.trans h1)
      · have h2 : (a.hi : ℝ) * b.lo ≤ x * b.lo := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hbp)
        exact le_trans (min_le_of_right_le (min_le_left _ _)) (h2.trans h1)
    · have h1 : x * (b.hi : ℝ) ≤ x * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hxp)
      by_cases hbp : 0 ≤ (b.hi : ℝ)
      · have h2 : (a.lo : ℝ) * b.hi ≤ x * b.hi := mul_le_mul_of_nonneg_right hx1 hbp
        exact le_trans (min_le_of_left_le (min_le_right _ _)) (h2.trans h1)
      · have h2 : (a.hi : ℝ) * b.hi ≤ x * b.hi := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hbp)
        exact le_trans (min_le_of_right_le (min_le_right _ _)) (h2.trans h1)
  have hhi : x * y ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
    by_cases hxp : 0 ≤ x
    · have h1 : x * y ≤ x * (b.hi : ℝ) := mul_le_mul_of_nonneg_left hy2 hxp
      by_cases hbp : 0 ≤ (b.hi : ℝ)
      · have h2 : x * b.hi ≤ (a.hi : ℝ) * b.hi := mul_le_mul_of_nonneg_right hx2 hbp
        exact (h1.trans h2).trans (le_max_of_le_right (le_max_right _ _))
      · have h2 : x * b.hi ≤ (a.lo : ℝ) * b.hi := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hbp)
        exact (h1.trans h2).trans (le_max_of_le_left (le_max_right _ _))
    · have h1 : x * y ≤ x * (b.lo : ℝ) := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hxp)
      by_cases hbp : 0 ≤ (b.lo : ℝ)
      · have h2 : x * b.lo ≤ (a.hi : ℝ) * b.lo := mul_le_mul_of_nonneg_right hx2 hbp
        exact (h1.trans h2).trans (le_max_of_le_right (le_max_left _ _))
      · have h2 : x * b.lo ≤ (a.lo : ℝ) * b.lo := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hbp)
        exact (h1.trans h2).trans (le_max_of_le_left (le_max_left _ _))
  refine ⟨?_, ?_⟩
  · simpa [IV.mul] using hlo
  · simpa [IV.mul] using hhi

private abbrev IV3 := Fin 3 → IV

private def IV3.mem (v : Fin 3 → ℝ) (V : IV3) : Prop := ∀ j : Fin 3, (V j).mem (v j)

private def IV3.add (u v : IV3) : IV3 := fun j => (u j).add (v j)
private def IV3.sub (u v : IV3) : IV3 := fun j => (u j).sub (v j)
private def IV3.smul (c : IV) (u : IV3) : IV3 := fun j => c.mul (u j)
private def IV3.dot (u v : IV3) : IV :=
  ((u 0).mul (v 0)).add (((u 1).mul (v 1)).add ((u 2).mul (v 2)))
private def IV3.cross (u v : IV3) : IV3 :=
  ![((u 1).mul (v 2)).sub ((u 2).mul (v 1)),
    ((u 2).mul (v 0)).sub ((u 0).mul (v 2)),
    ((u 0).mul (v 1)).sub ((u 1).mul (v 0))]

private lemma IV3.mem_add {u v : Fin 3 → ℝ} {U V : IV3} (hu : U.mem u) (hv : V.mem v) :
    (U.add V).mem (u + v) := fun j => IV.mem_add (hu j) (hv j)

private lemma IV3.mem_sub {u v : Fin 3 → ℝ} {U V : IV3} (hu : U.mem u) (hv : V.mem v) :
    (U.sub V).mem (u - v) := fun j => IV.mem_sub (hu j) (hv j)

private lemma IV3.mem_smul {c : ℝ} {u : Fin 3 → ℝ} {C : IV} {U : IV3}
    (hc : C.mem c) (hu : U.mem u) :
    (IV3.smul C U).mem (c • u) := fun j => IV.mem_mul hc (hu j)

private lemma IV3.mem_dot {u v : Fin 3 → ℝ} {U V : IV3} (hu : U.mem u) (hv : V.mem v) :
    (U.dot V).mem (dot3 u v) := by
  have h : dot3 u v = u 0 * v 0 + (u 1 * v 1 + u 2 * v 2) := by simp [dot3]; ring
  rw [h]
  exact IV.mem_add (IV.mem_mul (hu 0) (hv 0))
    (IV.mem_add (IV.mem_mul (hu 1) (hv 1)) (IV.mem_mul (hu 2) (hv 2)))

private lemma IV3.mem_cross {u v : Fin 3 → ℝ} {U V : IV3} (hu : U.mem u) (hv : V.mem v) :
    (U.cross V).mem (cross3 u v) := by
  intro j
  fin_cases j
  · exact IV.mem_sub (IV.mem_mul (hu 1) (hv 2)) (IV.mem_mul (hu 2) (hv 1))
  · exact IV.mem_sub (IV.mem_mul (hu 2) (hv 0)) (IV.mem_mul (hu 0) (hv 2))
  · exact IV.mem_sub (IV.mem_mul (hu 0) (hv 1)) (IV.mem_mul (hu 1) (hv 0))

private def s2IV : IV := ⟨14142 / 10000, 14143 / 10000⟩
private def s5IV : IV := ⟨22360 / 10000, 22361 / 10000⟩

private lemma mem_s2IV : s2IV.mem (Real.sqrt 2) := by
  refine ⟨?_, ?_⟩
  · rw [show (s2IV.lo : ℝ) = 14142 / 10000 by norm_num [s2IV]]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [show (s2IV.hi : ℝ) = 14143 / 10000 by norm_num [s2IV]]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

private lemma mem_s5IV : s5IV.mem (Real.sqrt 5) := by
  refine ⟨?_, ?_⟩
  · rw [show (s5IV.lo : ℝ) = 22360 / 10000 by norm_num [s5IV]]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [show (s5IV.hi : ℝ) = 22361 / 10000 by norm_num [s5IV]]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

private def phiIV : IV := (IV.pt (1 / 2)).mul ((IV.pt 1).add s5IV)
private def invPhiIV : IV := (IV.pt (1 / 2)).mul (s5IV.sub (IV.pt 1))
private def invPhi2IV : IV := (IV.pt (1 / 2)).mul ((IV.pt 3).sub s5IV)
private def invEdgeIV : IV := (IV.pt (1 / 4)).mul ((IV.pt 3).add s5IV)
private def gArtIV : IV := (IV.pt (9 / 50)).mul ((IV.pt 1).add s2IV)
private def dArtIV : IV := (IV.pt (9 / 16)).mul ((IV.pt 1).add s2IV)

private lemma mem_phiIV : phiIV.mem phi := by
  have h : phi = ((1 / 2 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + Real.sqrt 5) := by
    simp [phi]; ring
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_add (IV.mem_pt _) mem_s5IV)

private lemma mem_invPhiIV : invPhiIV.mem ((Real.sqrt 5 - 1) / 2) := by
  have h : (Real.sqrt 5 - 1) / 2 = ((1 / 2 : ℚ) : ℝ) * (Real.sqrt 5 - ((1 : ℚ) : ℝ)) := by
    norm_num; ring
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_sub mem_s5IV (IV.mem_pt _))

private lemma mem_invPhi2IV : invPhi2IV.mem ((3 - Real.sqrt 5) / 2) := by
  have h : (3 - Real.sqrt 5) / 2 = ((1 / 2 : ℚ) : ℝ) * (((3 : ℚ) : ℝ) - Real.sqrt 5) := by
    norm_num; ring
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_sub (IV.mem_pt _) mem_s5IV)

private lemma mem_invEdgeIV : invEdgeIV.mem ((3 + Real.sqrt 5) / 4) := by
  have h : (3 + Real.sqrt 5) / 4 = ((1 / 4 : ℚ) : ℝ) * (((3 : ℚ) : ℝ) + Real.sqrt 5) := by
    norm_num; ring
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_add (IV.mem_pt _) mem_s5IV)

private lemma mem_gArtIV : gArtIV.mem gArt := by
  have h : gArt = ((9 / 50 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + Real.sqrt 2) := by
    simp [gArt]
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_add (IV.mem_pt _) mem_s2IV)

private lemma mem_dArtIV : dArtIV.mem dArt := by
  have h : dArt = ((9 / 16 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + Real.sqrt 2) := by
    simp [dArt]
  rw [h]
  exact IV.mem_mul (IV.mem_pt _) (IV.mem_add (IV.mem_pt _) mem_s2IV)

private def faceNormalIV : Fin 12 → IV3
  | 0 => ![IV.pt 0, IV.pt (-1), phiIV.neg]
  | 1 => ![phiIV.neg, IV.pt 0, IV.pt (-1)]
  | 2 => ![IV.pt (-1), phiIV.neg, IV.pt 0]
  | 3 => ![IV.pt 0, IV.pt (-1), phiIV]
  | 4 => ![phiIV, IV.pt 0, IV.pt (-1)]
  | 5 => ![IV.pt (-1), phiIV, IV.pt 0]
  | 6 => ![IV.pt 0, IV.pt 1, phiIV.neg]
  | 7 => ![phiIV.neg, IV.pt 0, IV.pt 1]
  | 8 => ![IV.pt 1, phiIV.neg, IV.pt 0]
  | 9 => ![IV.pt 0, IV.pt 1, phiIV]
  | 10 => ![phiIV, IV.pt 0, IV.pt 1]
  | 11 => ![IV.pt 1, phiIV, IV.pt 0]

private lemma mem_faceNormalIV (i : Fin 12) : (faceNormalIV i).mem (faceNormal i) := by
  fin_cases i <;> intro j <;> fin_cases j <;>
    dsimp [faceNormal, faceNormalIV] <;>
    first
    | exact by simpa using IV.mem_pt 0
    | exact by simpa using IV.mem_pt 1
    | exact by simpa using IV.mem_pt (-1)
    | exact mem_phiIV
    | exact IV.mem_neg mem_phiIV

private def crownV0IV : IV3 := ![IV.pt 0, IV.pt 1, invPhi2IV]
private def crownV1IV : IV3 := ![invPhiIV.neg, invPhiIV, invPhiIV]
private def crownV2IV : IV3 := ![invPhi2IV.neg, IV.pt 0, IV.pt 1]
private def crownMid0IV : IV3 := IV3.smul (IV.pt (1 / 2)) (crownV0IV.add crownV1IV)
private def crownMid1IV : IV3 := IV3.smul (IV.pt (1 / 2)) (crownV1IV.add crownV2IV)
private def crownDir0IV : IV3 := IV3.smul invEdgeIV (crownV1IV.sub crownV0IV)
private def crownDir1IV : IV3 := IV3.smul invEdgeIV (crownV2IV.sub crownV1IV)

private lemma mem_crownV0IV : crownV0IV.mem crownV0 := by
  intro j; fin_cases j <;> dsimp [crownV0, crownV0IV]
  · simpa using IV.mem_pt 0
  · simpa using IV.mem_pt 1
  · exact mem_invPhi2IV

private lemma mem_crownV1IV : crownV1IV.mem crownV1 := by
  intro j; fin_cases j <;> dsimp [crownV1, crownV1IV]
  · have h := IV.mem_neg mem_invPhiIV; convert h using 1; ring
  · exact mem_invPhiIV
  · exact mem_invPhiIV

private lemma mem_crownV2IV : crownV2IV.mem crownV2 := by
  intro j; fin_cases j <;> dsimp [crownV2, crownV2IV]
  · have h := IV.mem_neg mem_invPhi2IV; convert h using 1; ring
  · simpa using IV.mem_pt 0
  · simpa using IV.mem_pt 1

private lemma mem_crownMid0IV : crownMid0IV.mem crownMid0 := by
  have h12 : (IV.pt (1 / 2)).mem (1 / 2 : ℝ) := by simpa using IV.mem_pt (1 / 2)
  exact IV3.mem_smul h12 (IV3.mem_add mem_crownV0IV mem_crownV1IV)

private lemma mem_crownMid1IV : crownMid1IV.mem crownMid1 := by
  have h12 : (IV.pt (1 / 2)).mem (1 / 2 : ℝ) := by simpa using IV.mem_pt (1 / 2)
  exact IV3.mem_smul h12 (IV3.mem_add mem_crownV1IV mem_crownV2IV)

private lemma mem_crownDir0IV : crownDir0IV.mem crownDir0 :=
  IV3.mem_smul mem_invEdgeIV (IV3.mem_sub mem_crownV1IV mem_crownV0IV)

private lemma mem_crownDir1IV : crownDir1IV.mem crownDir1 :=
  IV3.mem_smul mem_invEdgeIV (IV3.mem_sub mem_crownV2IV mem_crownV1IV)

private def checkOneChild (eIV mIV pIV : IV3) (cIV sIV : IV) : Bool :=
  let vIV := pIV.sub (IV3.smul dArtIV mIV)
  let parIV := IV3.smul (eIV.dot vIV) eIV
  let perpIV := vIV.sub parIV
  let crsIV := vIV.cross eIV
  let gPhiIV := gArtIV.mul phiIV
  (List.finRange 12).all fun i =>
    let nIV := faceNormalIV i
    let val := (((nIV.dot perpIV).mul cIV).add ((nIV.dot crsIV).mul sIV)).add
      ((nIV.dot parIV).sub gPhiIV)
    decide (val.hi < 0)

private lemma checkOneChild_sound {e m p : Fin 3 → ℝ} {eIV mIV pIV : IV3}
    (he : eIV.mem e) (hm : mIV.mem m) (hp : pIV.mem p)
    {θ : ℝ} {cIV sIV : IV} (hc : cIV.mem (Real.cos θ)) (hs : sIV.mem (Real.sin θ))
    (hchk : checkOneChild eIV mIV pIV cIV sIV = true) :
    ∀ i : Fin 12, dot3 (faceNormal i) (rodrigues e (-θ) (p - dArt • m)) < gArt * phi := by
  intro i
  simp only [checkOneChild, List.all_eq_true, decide_eq_true_eq] at hchk
  have hi := hchk i (List.mem_finRange i)
  let v := p - dArt • m
  let par := dot3 e v • e
  let perp := v - par
  let crs := cross3 v e
  have hv : (pIV.sub (IV3.smul dArtIV mIV)).mem v :=
    IV3.mem_sub hp (IV3.mem_smul mem_dArtIV hm)
  have hpar : (IV3.smul (eIV.dot (pIV.sub (IV3.smul dArtIV mIV))) eIV).mem par :=
    IV3.mem_smul (IV3.mem_dot he hv) he
  have hperp : ((pIV.sub (IV3.smul dArtIV mIV)).sub
      (IV3.smul (eIV.dot (pIV.sub (IV3.smul dArtIV mIV))) eIV)).mem perp :=
    IV3.mem_sub hv hpar
  have hcrs : ((pIV.sub (IV3.smul dArtIV mIV)).cross eIV).mem crs :=
    IV3.mem_cross hv he
  have hval := IV.mem_add
    (IV.mem_add (IV.mem_mul (IV3.mem_dot (mem_faceNormalIV i) hperp) hc)
      (IV.mem_mul (IV3.mem_dot (mem_faceNormalIV i) hcrs) hs))
    (IV.mem_sub (IV3.mem_dot (mem_faceNormalIV i) hpar) (IV.mem_mul mem_gArtIV mem_phiIV))
  have hneg : dot3 (faceNormal i) perp * Real.cos θ + dot3 (faceNormal i) crs * Real.sin θ +
      (dot3 (faceNormal i) par - gArt * phi) < 0 :=
    lt_of_le_of_lt hval.2 (by exact_mod_cast hi)
  have hdecomp : dot3 (faceNormal i) (rodrigues e (-θ) v) =
      dot3 (faceNormal i) perp * Real.cos θ + dot3 (faceNormal i) crs * Real.sin θ +
        dot3 (faceNormal i) par := by
    rw [rodrigues_neg_decomp]
    simp only [dot3, perp, crs, par, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  linarith

private structure Box where
  cmin : ℚ
  cmax : ℚ
  smin : ℚ
  smax : ℚ
  px : ℚ
  py : ℚ
  pz : ℚ

private def boxAt : Fin 9 → Box :=
  ![ ⟨0, 1/10, -1, -99/100, -41/100, 69/100, 43/50⟩,
     ⟨1/10, 1/5, -1, -97/100, -41/100, 71/100, 89/100⟩,
     ⟨1/5, 3/10, -49/50, -19/20, -41/100, 73/100, 93/100⟩,
     ⟨3/10, 2/5, -24/25, -91/100, -21/50, 3/4, 24/25⟩,
     ⟨2/5, 1/2, -23/25, -43/50, -17/25, 3/4, 4/5⟩,
     ⟨1/2, 13/20, -87/100, -3/4, -67/100, 19/25, 41/50⟩,
     ⟨13/20, 4/5, -19/25, -59/100, -33/50, 39/50, 21/25⟩,
     ⟨4/5, 23/25, -3/5, -39/100, -33/50, 79/100, 87/100⟩,
     ⟨23/25, 1, -2/5, 0, -33/50, 41/50, 23/25⟩ ]

private def checkBox (b : Box) : Bool :=
  let pIV : IV3 := ![IV.pt b.px, IV.pt b.py, IV.pt b.pz]
  let cIV : IV := ⟨b.cmin, b.cmax⟩
  let sIV : IV := ⟨b.smin, b.smax⟩
  decide (0 ≤ b.cmin) && decide (b.smin ≤ 0) && decide (b.smax ≤ 0) &&
    decide (1 - b.cmin * b.cmin ≤ b.smin * b.smin) &&
    decide (b.smax * b.smax ≤ 1 - b.cmax * b.cmax) &&
    checkOneChild crownDir0IV crownMid0IV pIV cIV sIV &&
    checkOneChild crownDir1IV crownMid1IV pIV cIV sIV

private theorem all_boxes_ok : ∀ k : Fin 9, checkBox (boxAt k) = true := by
  decide +kernel

private lemma clash_of_box {b : Box} (hb : checkBox b = true) {θ : ℝ}
    (hc1 : (b.cmin : ℝ) ≤ Real.cos θ) (hc2 : Real.cos θ ≤ (b.cmax : ℝ))
    (hs0 : Real.sin θ ≤ 0) (hc0 : 0 ≤ Real.cos θ) :
    (childInterior gArt dArt crownMid0 crownDir0 θ ∩
      childInterior gArt dArt crownMid1 crownDir1 θ).Nonempty := by
  simp only [checkBox, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨hcmin0, hsmin0⟩, hsmax0⟩, hlo_sq⟩, hhi_sq⟩, hchk0⟩, hchk1⟩
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcmin0' : (0 : ℝ) ≤ (b.cmin : ℝ) := by exact_mod_cast hcmin0
  have hsmin0' : (b.smin : ℝ) ≤ 0 := by exact_mod_cast hsmin0
  have hsmax0' : (b.smax : ℝ) ≤ 0 := by exact_mod_cast hsmax0
  have hlo_sq' : 1 - (b.cmin : ℝ) * b.cmin ≤ (b.smin : ℝ) * b.smin := by exact_mod_cast hlo_sq
  have hhi_sq' : (b.smax : ℝ) * b.smax ≤ 1 - (b.cmax : ℝ) * b.cmax := by exact_mod_cast hhi_sq
  have hs1 : (b.smin : ℝ) ≤ Real.sin θ := by nlinarith
  have hs2 : Real.sin θ ≤ (b.smax : ℝ) := by nlinarith
  let p : Fin 3 → ℝ := ![(b.px : ℝ), (b.py : ℝ), (b.pz : ℝ)]
  have hp : IV3.mem p ![IV.pt b.px, IV.pt b.py, IV.pt b.pz] := by
    intro j; fin_cases j <;> exact IV.mem_pt _
  refine ⟨p, ?_, ?_⟩
  · rw [mem_childInterior_iff gArt_pos crownDir0_unit]
    exact checkOneChild_sound mem_crownDir0IV mem_crownMid0IV hp ⟨hc1, hc2⟩ ⟨hs1, hs2⟩ hchk0
  · rw [mem_childInterior_iff gArt_pos crownDir1_unit]
    exact checkOneChild_sound mem_crownDir1IV mem_crownMid1IV hp ⟨hc1, hc2⟩ ⟨hs1, hs2⟩ hchk1

private lemma clash_quadrant4 {θ : ℝ} (hc0 : 0 ≤ Real.cos θ) (hs0 : Real.sin θ ≤ 0) :
    (childInterior gArt dArt crownMid0 crownDir0 θ ∩
      childInterior gArt dArt crownMid1 crownDir1 θ).Nonempty := by
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  by_cases h1 : Real.cos θ ≤ ((1 / 10 : ℚ) : ℝ)
  · exact clash_of_box (all_boxes_ok 0) (by simpa [boxAt] using hc0) h1 hs0 hc0
  · by_cases h2 : Real.cos θ ≤ ((1 / 5 : ℚ) : ℝ)
    · exact clash_of_box (all_boxes_ok 1) (le_of_not_ge h1) h2 hs0 hc0
    · by_cases h3 : Real.cos θ ≤ ((3 / 10 : ℚ) : ℝ)
      · exact clash_of_box (all_boxes_ok 2) (le_of_not_ge h2) h3 hs0 hc0
      · by_cases h4 : Real.cos θ ≤ ((2 / 5 : ℚ) : ℝ)
        · exact clash_of_box (all_boxes_ok 3) (le_of_not_ge h3) h4 hs0 hc0
        · by_cases h5 : Real.cos θ ≤ ((1 / 2 : ℚ) : ℝ)
          · exact clash_of_box (all_boxes_ok 4) (le_of_not_ge h4) h5 hs0 hc0
          · by_cases h6 : Real.cos θ ≤ ((13 / 20 : ℚ) : ℝ)
            · exact clash_of_box (all_boxes_ok 5) (le_of_not_ge h5) h6 hs0 hc0
            · by_cases h7 : Real.cos θ ≤ ((4 / 5 : ℚ) : ℝ)
              · exact clash_of_box (all_boxes_ok 6) (le_of_not_ge h6) h7 hs0 hc0
              · by_cases h8 : Real.cos θ ≤ ((23 / 25 : ℚ) : ℝ)
                · exact clash_of_box (all_boxes_ok 7) (le_of_not_ge h7) h8 hs0 hc0
                · exact clash_of_box (all_boxes_ok 8) (le_of_not_ge h8) (by simpa [boxAt] using hc1) hs0 hc0

theorem corollary9_main :
    dot3 crownMid0 crownMid0 = 1 ∧ dot3 crownMid1 crownMid1 = 1 ∧
    dot3 crownDir0 crownDir0 = 1 ∧ dot3 crownDir1 crownDir1 = 1 ∧
    (∀ θ : ℝ,
      childInterior gArt dArt crownMid0 crownDir0 (θ + Real.pi) =
        childInterior gArt dArt crownMid0 crownDir0 θ) ∧
    (∀ θ : ℝ,
      childInterior gArt dArt crownMid1 crownDir1 (θ + Real.pi) =
        childInterior gArt dArt crownMid1 crownDir1 θ) ∧
    (∀ θ : ℝ,
      (childInterior gArt dArt crownMid0 crownDir0 θ ∩
        childInterior gArt dArt crownMid1 crownDir1 θ).Nonempty ∨
      (childInterior gArt dArt crownMid0 crownDir0 (-θ) ∩
        childInterior gArt dArt crownMid1 crownDir1 (-θ)).Nonempty) := by
  have hpi0 : ∀ θ : ℝ,
      childInterior gArt dArt crownMid0 crownDir0 (θ + Real.pi) =
        childInterior gArt dArt crownMid0 crownDir0 θ :=
    fun θ => childInterior_add_pi crownDir0_unit permE0 reflE_crownDir0_normal θ
  have hpi1 : ∀ θ : ℝ,
      childInterior gArt dArt crownMid1 crownDir1 (θ + Real.pi) =
        childInterior gArt dArt crownMid1 crownDir1 θ :=
    fun θ => childInterior_add_pi crownDir1_unit permE1 reflE_crownDir1_normal θ
  refine ⟨crownMid0_unit, crownMid1_unit, crownDir0_unit, crownDir1_unit, hpi0, hpi1, fun θ => ?_⟩
  by_cases hc : 0 ≤ Real.cos θ
  · by_cases hs : Real.sin θ ≤ 0
    · exact Or.inl (clash_quadrant4 hc hs)
    · refine Or.inr (clash_quadrant4 ?_ ?_)
      · rwa [Real.cos_neg]
      · rw [Real.sin_neg]; linarith
  · by_cases hs : 0 ≤ Real.sin θ
    · left
      rw [← hpi0 θ, ← hpi1 θ]
      refine clash_quadrant4 ?_ ?_
      · rw [Real.cos_add_pi]; linarith
      · rw [Real.sin_add_pi]; linarith
    · right
      rw [← hpi0 (-θ), ← hpi1 (-θ)]
      refine clash_quadrant4 ?_ ?_
      · rw [Real.cos_add_pi, Real.cos_neg]; linarith
      · rw [Real.sin_add_pi, Real.sin_neg]; linarith

end corollary9Part

section proposition10Part

theorem proposition10_main :
    (∀ (N : ℕ) (g V₀ V_Q : ℝ), 0 < g → 0 < V₀ → 0 < V_Q →
      (∀ n : ℕ, (N : ℝ) ^ n * g ^ (3 * n) * V₀ ≤ V_Q) → (N : ℝ) * g ^ 3 ≤ 1) ∧
    1 < (30 : ℝ) * gArt ^ 3 := by
  constructor
  · intro N g V₀ V_Q _ hV₀ _ hbound
    by_contra hgt
    push Not at hgt
    let r : ℝ := (N : ℝ) * g ^ 3
    have hr1 : 1 < r := hgt
    have hpow : ∀ n : ℕ, r ^ n ≤ V_Q / V₀ := by
      intro n
      rw [le_div_iff₀ hV₀]
      have h1 : r ^ n = (N : ℝ) ^ n * g ^ (3 * n) := by
        dsimp only [r]
        rw [mul_pow, ← pow_mul]
      rw [h1]
      exact hbound n
    have hpos : 0 < r - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((V_Q / V₀) / (r - 1))
    have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) n
      simpa using h1
    have hgt2 : V_Q / V₀ < (n : ℝ) * (r - 1) := (div_lt_iff₀ hpos).mp hn
    linarith [hpow n]
  · unfold gArt
    have hs2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h1 : (43 / 100 : ℝ) < (9 / 50 : ℝ) * (1 + Real.sqrt 2) := by linarith
    have h2 : (43 / 100 : ℝ) ^ 3 < ((9 / 50 : ℝ) * (1 + Real.sqrt 2)) ^ 3 := by
      gcongr
    norm_num at h2
    linarith

end proposition10Part

end OMA.P_arxiv_2610_33975_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33975_c2.main :=
  ⟨OMA.P_arxiv_2610_33975_c2.theorem8_main,
   OMA.P_arxiv_2610_33975_c2.corollary9_main,
   OMA.P_arxiv_2610_33975_c2.proposition10_main⟩
