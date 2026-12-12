import OMAStatements.S_mo_155086
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_155086

namespace OMA.X169w5B

/-- bilinear form as linear map -/
noncomputable def toLin {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsBilinear B) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ B h.1 (fun c x y => by rw [h.2.1]; rfl) h.2.2.1
    (fun c x y => by rw [h.2.2.2]; rfl)

theorem toLin_apply {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsBilinear B) (x y : V) : toLin h x y = B x y := rfl

theorem bil_zero_left {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsBilinear B) (y : V) : B 0 y = 0 := by
  rw [← toLin_apply h]; simp

theorem bil_zero_right {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsBilinear B) (y : V) : B y 0 = 0 := by
  rw [← toLin_apply h]; simp

theorem bil_skew {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsBilinear B) (ha : ∀ x, B x x = 0) (x y : V) : B y x = - B x y := by
  have := ha (x + y)
  rw [← toLin_apply h] at this
  simp only [map_add, LinearMap.add_apply, toLin_apply, ha] at this
  linarith

/-- bracket as bilinear map -/
noncomputable def brLin {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (h : IsLieBracket br) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ br h.1 h.2.1 h.2.2.1 h.2.2.2.1

theorem brLin_apply {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (h : IsLieBracket br) (x y : V) : brLin h x y = br x y := rfl

theorem br_skew {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (h : IsLieBracket br) (x y : V) : br y x = - br x y := by
  have := h.2.2.2.2.1 (x + y)
  rw [← brLin_apply h] at this
  simp only [map_add, LinearMap.add_apply, brLin_apply, h.2.2.2.2.1] at this
  rw [zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem br_zero_right {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (h : IsLieBracket br) (y : V) : br y 0 = 0 := by
  rw [← brLin_apply h]; simp

theorem br_zero_left {V : Type} [AddCommGroup V] [Module ℝ V] {br : V → V → V}
    (h : IsLieBracket br) (y : V) : br 0 y = 0 := by
  rw [← brLin_apply h]; simp

/-! Part 2 -/

theorem kks_cocycle {S : Type} [AddCommGroup S] [Module ℝ S]
    (br : S → S → S) (g : S → S → ℝ) (hb : IsLieBracket br) (hg : IsAdInvariantInner br g)
    (w : S) : IsCE2Cocycle br (kksForm br g w) := by
  have hgb := hg.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x₁ x₂ y
    simp only [kksForm, hb.1, hgb.2.2.1]
  · intro c x y
    simp only [kksForm, hb.2.1, hgb.2.2.2]
  · intro x y₁ y₂
    simp only [kksForm, hb.2.2.1, hgb.2.2.1]
  · intro c x y
    simp only [kksForm, hb.2.2.2.1, hgb.2.2.2]
  · intro x
    simp only [kksForm, hb.2.2.2.2.1, bil_zero_right hgb]
  · intro x y z
    simp only [kksForm]
    rw [← hgb.2.2.1, ← hgb.2.2.1]
    have hj := hb.2.2.2.2.2 x y z
    rw [br_skew hb z (br x y), br_skew hb x (br y z), br_skew hb y (br z x)]
    have e : -br z (br x y) + -br x (br y z) + -br y (br z x) = 0 := by
      rw [← neg_add, ← neg_add, add_comm (br z _), add_assoc, add_comm (br z _), ← add_assoc,
        hj, neg_zero]
    rw [e, bil_zero_right hgb]

theorem kks_ker {S : Type} [AddCommGroup S] [Module ℝ S]
    (br : S → S → S) (g : S → S → ℝ) (hb : IsLieBracket br) (hg : IsAdInvariantInner br g)
    (w x : S) : x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
  simp only [sympKernel, kksForm, Set.mem_setOf_eq]
  constructor
  · intro h
    apply hg.2.2.1
    intro y
    rw [hg.2.2.2]
    exact h y
  · intro h y
    rw [← hg.2.2.2, h, bil_zero_left hg.1]

theorem part2 : ∀ (S : Type) [AddCommGroup S] [Module ℝ S]
      (br : S → S → S) (g : S → S → ℝ),
      IsLieBracket br → IsAdInvariantInner br g →
      (∀ w : S, IsCE2Cocycle br (kksForm br g w)) ∧
      (∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0) ∧
      (∀ w h x y : S, br w h = 0 →
        kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0) ∧
      ((∃ s : S, s ≠ 0) → ∀ w : S, ∃ x : S, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w)) := by
  intro S _ _ br g hb hg
  refine ⟨kks_cocycle br g hb hg, kks_ker br g hb hg, ?_, ?_⟩
  · intro w h x y hwh
    simp only [kksForm]
    rw [← hg.1.2.2.1]
    have hj := hb.2.2.2.2.2 h x y
    have e : br (br h x) y + br x (br h y) = br h (br x y) := by
      rw [br_skew hb y (br h x), br_skew hb y h, ← brLin_apply hb x (-br y h), map_neg,
        brLin_apply]
      rw [eq_comm, ← sub_eq_zero]
      rw [show br h (br x y) - (-br y (br h x) + -br x (br y h)) =
        br h (br x y) + br x (br y h) + br y (br h x) by abel]
      exact hj
    rw [e, ← hg.2.2.2, hwh, bil_zero_left hg.1]
  · rintro ⟨s, hs⟩ w
    by_cases hw : w = 0
    · refine ⟨s, hs, ?_⟩
      rw [kks_ker br g hb hg, hw, br_zero_left hb]
    · refine ⟨w, hw, ?_⟩
      rw [kks_ker br g hb hg]
      exact hb.2.2.2.2.1 w


/-! Part 1 -/

theorem part1 : ∀ (Z S : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup S] [Module ℝ S]
      (brS : S → S → S),
      IsLieBracket brS → IsPerfectLie brS →
      ∀ (ω : (Z × S) → (Z × S) → ℝ),
        IsCE2Cocycle (fun a b : Z × S => ((0 : Z), brS a.2 b.2)) ω →
        (∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0) ∧
        (∀ (z₁ z₂ : Z) (s₁ s₂ : S),
          ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂)) ∧
        (∀ (z : Z) (s : S),
          (z, s) ∈ sympKernel ω ↔
            z ∈ sympKernel (fun a b => ω (a, 0) (b, 0)) ∧
            s ∈ sympKernel (fun a b => ω (0, a) (0, b))) := by
  intro Z S _ _ _ _ brS hL hP ω hω
  have hB := hω.1
  have cross : ∀ (z : Z) (s : S), ω (0, s) (z, 0) = 0 := by
    intro z s
    obtain ⟨k, x, y, rfl⟩ := hP s
    have e : ((0 : Z), ∑ i : Fin k, brS (x i) (y i)) =
        ∑ i : Fin k, ((0 : Z), brS (x i) (y i)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [e, ← toLin_apply hB, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h3 := hω.2.2 ((0 : Z), x i) ((0 : Z), y i) (z, (0 : S))
    simp only [br_zero_right hL, br_zero_left hL, Prod.mk_zero_zero, bil_zero_left hB,
      add_zero] at h3
    rw [toLin_apply]
    exact h3
  have cross' : ∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 := by
    intro z s
    rw [bil_skew hB hω.2.1, cross, neg_zero]
  have decomp : ∀ (z₁ z₂ : Z) (s₁ s₂ : S),
      ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂) := by
    intro z₁ z₂ s₁ s₂
    have e1 : ((z₁, s₁) : Z × S) = (z₁, 0) + (0, s₁) := by ext <;> simp
    have e2 : ((z₂, s₂) : Z × S) = (z₂, 0) + (0, s₂) := by ext <;> simp
    rw [e1, e2, ← toLin_apply hB]
    simp only [map_add, LinearMap.add_apply, toLin_apply, cross, cross']
    ring
  refine ⟨fun z s => ⟨cross' z s, cross z s⟩, decomp, ?_⟩
  intro z s
  simp only [sympKernel, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have := h (a, 0)
      rw [decomp, Prod.mk_zero_zero, bil_zero_right hB, add_zero] at this
      exact this
    · have := h (0, b)
      rw [decomp, Prod.mk_zero_zero, bil_zero_right hB, zero_add] at this
      exact this
  · rintro ⟨h1, h2⟩ ⟨a, b⟩
    rw [decomp, h1, h2, add_zero]


/-! Part 4 -/

theorem torus_bil (k : ℕ) : IsBilinear (torusStdForm k) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [torusStdForm, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl (fun _ _ => ?_) <;> simp only [Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> ring

theorem torus_alt (k : ℕ) (u : Fin (2 * k) → ℝ) : torusStdForm k u u = 0 := by
  simp only [torusStdForm]
  apply Finset.sum_eq_zero
  intro i _
  ring

theorem torus_nondeg (k : ℕ) (u : Fin (2 * k) → ℝ) (hu : u ∈ sympKernel (torusStdForm k)) :
    u = 0 := by
  simp only [sympKernel, Set.mem_setOf_eq] at hu
  have key : ∀ i : Fin k, u ⟨2 * i.1, by omega⟩ = 0 ∧ u ⟨2 * i.1 + 1, by omega⟩ = 0 := by
    intro i
    constructor
    · have h := hu (fun m => if m.1 = 2 * i.1 + 1 then 1 else 0)
      simp only [torusStdForm] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro b _ hb
        have : b.1 ≠ i.1 := fun e => hb (Fin.ext e)
        rw [if_neg (by omega), if_neg (by omega)]
        ring
      · simp
    · have h := hu (fun m => if m.1 = 2 * i.1 then 1 else 0)
      simp only [torusStdForm] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro b _ hb
        have : b.1 ≠ i.1 := fun e => hb (Fin.ext e)
        rw [if_neg (by omega), if_neg (by omega)]
        ring
      · simp
  funext j
  rcases j with ⟨j, hj⟩
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact (key ⟨i, by omega⟩).1
  · exact (key ⟨i, by omega⟩).2

theorem odd_degen (k : ℕ) (ω : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ)
    (hω : IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω) :
    ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧ u ∈ sympKernel ω := by
  have hB := hω.1
  let A := LinearMap.toMatrix₂' ℝ (toLin hB)
  have hT : A.transpose = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, LinearMap.toMatrix₂'_apply, Matrix.neg_apply,
      toLin_apply]
    exact bil_skew hB hω.2.1 _ _
  have hdet : A.det = 0 := by
    have h1 := Matrix.det_transpose A
    rw [hT, Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul] at h1
    norm_num at h1
    linarith
  obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  intro y
  have e : toLin hB = Matrix.toLinearMap₂' ℝ A := (Matrix.toLinearMap₂'_toMatrix' _).symm
  rw [← toLin_apply hB, e, Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec, hvA, zero_dotProduct]

theorem part4 : ((∀ k : ℕ,
        IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) ∧
        ∀ u : Fin (2 * k) → ℝ, u ∈ sympKernel (torusStdForm k) → u = 0) ∧
      (∀ (k : ℕ) (ω : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ),
        IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω →
        ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧ u ∈ sympKernel ω)) := by
  refine ⟨fun k => ⟨⟨torus_bil k, torus_alt k, ?_⟩, torus_nondeg k⟩, odd_degen⟩
  intro x y z
  simp only [bil_zero_left (torus_bil k), add_zero]


/-! Part 3 -/

theorem so3_lie : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [so3Bracket, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;>
    refine ⟨by ring, by ring, by ring⟩

theorem so3_perfect : IsPerfectLie so3Bracket := by
  intro s
  refine ⟨3, ![(0, s.1, 0), (0, 0, s.2.1), (s.2.2, 0, 0)],
    ![(0, 0, 1), (1, 0, 0), (0, 1, 0)], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, so3Bracket, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add]
  refine ⟨by ring, by ring, by ring⟩

theorem so3_inner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intros; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intros; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intros; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intros; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intros; simp only [so3Dot]; ring
  · intro x h
    have := h x
    simp only [so3Dot] at this
    obtain ⟨a, b, c⟩ := x
    simp only at this
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc
    rfl
  · intros; simp only [so3Dot, so3Bracket]; ring

theorem so3_class (ω : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ) :
    IsCE2Cocycle so3Bracket ω ↔
      ∃! w : ℝ × ℝ × ℝ, ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y := by
  constructor
  · intro hω
    have hB := hω.1
    have ha := hω.2.1
    let e1 : ℝ × ℝ × ℝ := (1, 0, 0)
    let e2 : ℝ × ℝ × ℝ := (0, 1, 0)
    let e3 : ℝ × ℝ × ℝ := (0, 0, 1)
    have dec : ∀ x : ℝ × ℝ × ℝ, x = x.1 • e1 + x.2.1 • e2 + x.2.2 • e3 := by
      intro x
      simp only [e1, e2, e3, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      refine ⟨by ring, by ring, by ring⟩
    refine ⟨(ω e2 e3, ω e3 e1, ω e1 e2), ?_, ?_⟩
    · intro x y
      rw [dec x, dec y, ← toLin_apply hB]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toLin_apply,
        smul_eq_mul, ha, bil_skew hB ha e1 e2, bil_skew hB ha e1 e3, bil_skew hB ha e2 e3,
        kksForm, so3Dot, so3Bracket, e1, e2, e3, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      ring
    · intro w' hw'
      have h1 := hw' e2 e3
      have h2 := hw' e3 e1
      have h3 := hw' e1 e2
      simp only [kksForm, so3Dot, so3Bracket, e1, e2, e3] at h1 h2 h3
      obtain ⟨a, b, c⟩ := w'
      simp only at h1 h2 h3
      simp only [e1, e2, e3, Prod.ext_iff]
      refine ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring⟩
  · rintro ⟨w, hw, _⟩
    have : ω = kksForm so3Bracket so3Dot w := funext fun x => funext fun y => hw x y
    rw [this]
    exact kks_cocycle _ _ so3_lie so3_inner w

theorem cross_zero (w x : ℝ × ℝ × ℝ) (hw : w ≠ 0) (h : so3Bracket w x = 0) :
    ∃ c : ℝ, x = c • w := by
  obtain ⟨a, b, c⟩ := w
  obtain ⟨p, q, r⟩ := x
  simp only [so3Bracket, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases ha : a ≠ 0
  · refine ⟨p / a, ?_⟩
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by field_simp, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
  by_cases hb : b ≠ 0
  · refine ⟨q / b, ?_⟩
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, by field_simp, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
  by_cases hc : c ≠ 0
  · refine ⟨r / c, ?_⟩
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, by field_simp⟩
    · field_simp; linarith
    · field_simp; linarith
  push Not at ha hb hc
  subst ha hb hc
  exact absurd rfl hw

theorem so3_ker (w : ℝ × ℝ × ℝ) (hw : w ≠ 0) (x : ℝ × ℝ × ℝ) :
    x ∈ sympKernel (kksForm so3Bracket so3Dot w) ↔ ∃ c : ℝ, x = c • w := by
  rw [kks_ker _ _ so3_lie so3_inner]
  constructor
  · exact cross_zero w x hw
  · rintro ⟨c, rfl⟩
    rw [← brLin_apply so3_lie, map_smul, brLin_apply, so3_lie.2.2.2.2.1, smul_zero]

theorem part3 : ((IsLieBracket so3Bracket ∧ IsPerfectLie so3Bracket ∧
        IsAdInvariantInner so3Bracket so3Dot) ∧
      (∀ ω : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ,
        IsCE2Cocycle so3Bracket ω ↔
          ∃! w : ℝ × ℝ × ℝ, ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y) ∧
      (∀ w : ℝ × ℝ × ℝ,
        (w = 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w)) ∧
        (w ≠ 0 → ∀ x, x ∈ sympKernel (kksForm so3Bracket so3Dot w) ↔ ∃ c : ℝ, x = c • w) ∧
        (∃ x, x ≠ 0 ∧ x ∈ sympKernel (kksForm so3Bracket so3Dot w))) ∧
      (∀ (k : ℕ) (w : ℝ × ℝ × ℝ), w ≠ 0 →
        let ωP : ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) →
            ((Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ)) → ℝ :=
          fun a b => torusStdForm k a.1 b.1 + kksForm so3Bracket so3Dot w a.2 b.2
        IsCE2Cocycle (fun a b : (Fin (2 * k) → ℝ) × (ℝ × ℝ × ℝ) =>
            (0, so3Bracket a.2 b.2)) ωP ∧
        ∀ (z : Fin (2 * k) → ℝ) (s : ℝ × ℝ × ℝ),
          (z, s) ∈ sympKernel ωP ↔ z = 0 ∧ ∃ c : ℝ, s = c • w)) := by
  have P2 := part2 _ so3Bracket so3Dot so3_lie so3_inner
  refine ⟨⟨so3_lie, so3_perfect, so3_inner⟩, so3_class, ?_, ?_⟩
  · intro w
    refine ⟨?_, fun hw x => so3_ker w hw x, P2.2.2.2 ⟨(1, 0, 0), by simp⟩ w⟩
    rintro rfl x y
    simp [kksForm, so3Dot]
  · intro k w hw
    have hK := (P2.1 w)
    have hKB := hK.1
    have hT := torus_bil k
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro x₁ x₂ y
      simp only [Prod.fst_add, Prod.snd_add, hT.1, hKB.1]; ring
    · intro c x y
      simp only [Prod.smul_fst, Prod.smul_snd, hT.2.1, hKB.2.1]; ring
    · intro x y₁ y₂
      simp only [Prod.fst_add, Prod.snd_add, hT.2.2.1, hKB.2.2.1]; ring
    · intro c x y
      simp only [Prod.smul_fst, Prod.smul_snd, hT.2.2.2, hKB.2.2.2]; ring
    · intro x
      simp only [torus_alt, hK.2.1, add_zero]
    · intro x y z
      simp only [bil_zero_left hT, zero_add]
      exact hK.2.2 x.2 y.2 z.2
    · intro z s
      simp only [sympKernel, Set.mem_setOf_eq]
      constructor
      · intro h
        refine ⟨torus_nondeg k z (fun a => ?_), ?_⟩
        · have := h (a, 0)
          simp only [bil_zero_right hKB, add_zero] at this
          exact this
        · rw [← so3_ker w hw]
          intro b
          have := h (0, b)
          simp only [bil_zero_right hT, zero_add] at this
          exact this
      · rintro ⟨rfl, hs⟩ ⟨a, b⟩
        have := (so3_ker w hw s).2 hs b
        simp only [bil_zero_left hT, zero_add]
        exact this

theorem fullThm : type_of% @OMA.S_mo_155086.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.X169w5B

theorem OMA.solution : type_of% @OMA.S_mo_155086.main := OMA.X169w5B.fullThm

