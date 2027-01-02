import OMAStatements.S_mo_430992_c2
import Mathlib

namespace Sol430992
open OMA.S_mo_430992_c2

theorem q1 : (1 : Quaternion ℝ).re = 1 := rfl
theorem q2 : (1 : Quaternion ℝ).imI = 0 := rfl
theorem q3 : (1 : Quaternion ℝ).imJ = 0 := rfl
theorem q4 : (1 : Quaternion ℝ).imK = 0 := rfl
theorem q5 : (0 : Quaternion ℝ).re = 0 := rfl

noncomputable def cj (x : CD) : CD := (star x.1, - x.2)
noncomputable def nm (ε : ℝ) (x : CD) : ℝ :=
  (x.1.re ^ 2 + x.1.imI ^ 2 + x.1.imJ ^ 2 + x.1.imK ^ 2) -
    ε * (x.2.re ^ 2 + x.2.imI ^ 2 + x.2.imJ ^ 2 + x.2.imK ^ 2)

theorem right_cancel (ε : ℝ) (x z : CD) : cdMul ε (cdMul ε z (cj x)) x = nm ε x • z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul, cj, nm] <;> ring

theorem right_cancel' (ε : ℝ) (x z : CD) : cdMul ε (cdMul ε z x) (cj x) = nm ε x • z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul, cj, nm] <;> ring

theorem left_cancel (ε : ℝ) (x z : CD) : cdMul ε x (cdMul ε (cj x) z) = nm ε x • z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul, cj, nm] <;> ring

theorem left_cancel' (ε : ℝ) (x z : CD) : cdMul ε (cj x) (cdMul ε x z) = nm ε x • z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul, cj, nm] <;> ring

theorem sub_mul' (ε : ℝ) (x y z : CD) : cdMul ε (x - y) z = cdMul ε x z - cdMul ε y z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul] <;> ring

theorem mul_sub' (ε : ℝ) (x y z : CD) : cdMul ε x (y - z) = cdMul ε x y - cdMul ε x z := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul] <;> ring

theorem smul_mul' (ε r : ℝ) (x y : CD) : cdMul ε (r • x) y = r • cdMul ε x y := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul] <;> ring

theorem mul_smul' (ε r : ℝ) (x y : CD) : cdMul ε x (r • y) = r • cdMul ε x y := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [cdMul] <;> ring

theorem mul_zero' (ε : ℝ) (x : CD) : cdMul ε x 0 = 0 := by simp [cdMul]
theorem zero_mul' (ε : ℝ) (x : CD) : cdMul ε 0 x = 0 := by simp [cdMul]

theorem nm_ne {ε : ℝ} (h : ε < 0) {x : CD} (hx : x ≠ 0) : nm ε x ≠ 0 := by
  intro h0
  apply hx
  unfold nm at h0
  have a1 := sq_nonneg x.1.re
  have a2 := sq_nonneg x.1.imI
  have a3 := sq_nonneg x.1.imJ
  have a4 := sq_nonneg x.1.imK
  have b1 := sq_nonneg x.2.re
  have b2 := sq_nonneg x.2.imI
  have b3 := sq_nonneg x.2.imJ
  have b4 := sq_nonneg x.2.imK
  have hB : 0 ≤ (x.2.re ^ 2 + x.2.imI ^ 2 + x.2.imJ ^ 2 + x.2.imK ^ 2) := by positivity
  have hB' : (x.2.re ^ 2 + x.2.imI ^ 2 + x.2.imJ ^ 2 + x.2.imK ^ 2) = 0 := by nlinarith
  rw [hB'] at h0
  refine Prod.ext ?_ ?_ <;> ext <;> simp <;> exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)

theorem div_right {ε : ℝ} (h : ε < 0) {x : CD} (hx : x ≠ 0) (z : CD) :
    ∃ m, cdMul ε m x = z ∧ ∀ m', cdMul ε m' x = z → m' = m := by
  refine ⟨(nm ε x)⁻¹ • cdMul ε z (cj x), ?_, ?_⟩
  · rw [smul_mul', right_cancel, smul_smul, inv_mul_cancel₀ (nm_ne h hx), one_smul]
  · rintro m' rfl
    rw [right_cancel', smul_smul, inv_mul_cancel₀ (nm_ne h hx), one_smul]

theorem div_left {ε : ℝ} (h : ε < 0) {x : CD} (hx : x ≠ 0) (z : CD) :
    ∃ m, cdMul ε x m = z := by
  refine ⟨(nm ε x)⁻¹ • cdMul ε (cj x) z, ?_⟩
  rw [mul_smul', left_cancel, smul_smul, inv_mul_cancel₀ (nm_ne h hx), one_smul]

theorem plane {ε : ℝ} (h : ε < 0) : IsAffinePlane ε := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · subst hx
      refine ⟨.vertical x, ⟨rfl, rfl⟩, ?_⟩
      rintro (⟨m, b⟩ | c) ⟨h1, h2⟩
      · exact absurd (by simp only [On] at h1 h2; rw [h1, h2]) hne
      · simp only [On] at h1; rw [h1]
    · obtain ⟨m, hm, hu⟩ := div_right h (sub_ne_zero.2 hx) (y - y')
      rw [mul_sub'] at hm
      refine ⟨.slope m (y - cdMul ε m x), ⟨by simp [On], ?_⟩, ?_⟩
      · simp only [On]
        have : cdMul ε m x = y - y' + cdMul ε m x' := by rw [← hm]; abel
        rw [this]; abel
      · rintro (⟨m', b⟩ | c) ⟨h1, h2⟩
        · simp only [On] at h1 h2
          have e : m' = m := hu m' (by rw [mul_sub', h1, h2]; abel)
          subst e
          rw [h1]; simp
        · simp only [On] at h1 h2
          exact absurd (h1.trans h2.symm) hx
  · rintro (⟨m, b⟩ | c) ⟨x, y⟩ hP
    · refine ⟨.slope m (y - cdMul ε m x), ⟨by simp [On], ?_⟩, ?_⟩
      · rintro ⟨u, v⟩ ⟨h1, h2⟩
        simp only [On] at h1 h2 hP
        rw [h1] at h2
        have := add_left_cancel h2
        exact hP (by rw [this]; abel)
      · rintro (⟨m', b'⟩ | c) ⟨h1, h2⟩
        · simp only [On] at h1
          have e : m' = m := by
            by_contra hm
            obtain ⟨u, hu⟩ := div_left h (sub_ne_zero.2 hm) (b - b')
            rw [sub_mul'] at hu
            refine h2 (u, cdMul ε m u + b) ⟨rfl, ?_⟩
            simp only [On]
            have : cdMul ε m' u = b - b' + cdMul ε m u := by rw [← hu]; abel
            rw [this]; abel
          subst e
          rw [h1]; simp
        · exact absurd ⟨rfl, rfl⟩ (h2 (c, cdMul ε m c + b))
    · refine ⟨.vertical x, ⟨rfl, ?_⟩, ?_⟩
      · rintro ⟨u, v⟩ ⟨h1, h2⟩
        simp only [On] at h1 h2 hP
        exact hP (h2.symm.trans h1)
      · rintro (⟨m', b'⟩ | c') ⟨h1, h2⟩
        · exact absurd ⟨rfl, rfl⟩ (h2 (c, cdMul ε m' c + b'))
        · simp only [On] at h1; rw [h1]
  · refine ⟨(0, 0), (0, (1, 0)), ((1, 0), 0), ?_⟩
    rintro (⟨m, b⟩ | c) ⟨h1, h2, h3⟩
    · simp only [On, mul_zero', zero_add] at h1 h2
      rw [← h1] at h2
      have := congrArg (fun z : CD => z.1.re) h2
      simp [q1, q5] at this
    · simp only [On] at h1 h3
      rw [← h1] at h3
      have := congrArg (fun z : CD => z.1.re) h3
      simp [q1, q5] at this

noncomputable def pp (ε : ℝ) : CD := (((Real.sqrt ε : ℝ) : Quaternion ℝ), 1)

theorem nm_pp {ε : ℝ} (h : 0 ≤ ε) : nm ε (pp ε) = 0 := by
  simp [nm, pp, Real.sq_sqrt h, q1, q2, q3, q4]

theorem pp_ne (ε : ℝ) : pp ε ≠ 0 := by
  intro h
  have := congrArg (fun z : CD => z.2.re) h
  simp [pp, q1, q5] at this

theorem cj_ne (ε : ℝ) : cj (pp ε) ≠ 0 := by
  intro h
  have := congrArg (fun z : CD => z.2.re) h
  simp [pp, cj, q1, q5] at this

theorem one_mul' (ε : ℝ) (x : CD) : cdMul ε (1, 0) x = x := by simp [cdMul]

theorem cj_mul {ε : ℝ} (h : 0 ≤ ε) : cdMul ε (cj (pp ε)) (pp ε) = 0 := by
  have := right_cancel ε (pp ε) (1, 0)
  rwa [one_mul', nm_pp h, zero_smul] at this

theorem bad {ε : ℝ} (h : 0 ≤ ε) :
    (∃ P Q : Point, P ≠ Q ∧ ∀ L : Line, ¬ (On ε P L ∧ On ε Q L)) ∧
      (∃ P Q : Point, P ≠ Q ∧ ∃ L L' : Line, L ≠ L' ∧
        On ε P L ∧ On ε Q L ∧ On ε P L' ∧ On ε Q L') := by
  constructor
  · refine ⟨(0, 0), (pp ε, (1, 0)), fun e => pp_ne ε (congrArg Prod.fst e).symm, ?_⟩
    rintro (⟨m, b⟩ | c) ⟨h1, h2⟩
    · simp only [On, mul_zero', zero_add] at h1 h2
      rw [← h1, add_zero] at h2
      have := right_cancel' ε (pp ε) m
      rw [← h2, one_mul', nm_pp h, zero_smul] at this
      exact cj_ne ε this
    · simp only [On] at h1 h2
      exact pp_ne ε (h2.trans h1.symm)
  · refine ⟨(0, 0), (pp ε, 0), fun e => pp_ne ε (congrArg Prod.fst e).symm,
      .slope 0 0, .slope (cj (pp ε)) 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      injection e with e1
      exact cj_ne ε e1.symm
    · simp [On, mul_zero']
    · simp [On, zero_mul']
    · simp [On, mul_zero']
    · simp [On, cj_mul h]

end Sol430992

theorem OMA.solution : type_of% @OMA.S_mo_430992_c2.main := by
  refine ⟨?_, fun ε => ⟨fun hA => ?_, Sol430992.plane⟩, fun ε h => Sol430992.bad h⟩
  · simp [Module.finrank_prod, Quaternion.finrank_eq_four]
  · by_contra hn
    obtain ⟨⟨P, Q, hne, hno⟩, _⟩ := Sol430992.bad (not_lt.1 hn)
    obtain ⟨L, hL, _⟩ := hA.1 P Q hne
    exact hno L hL
