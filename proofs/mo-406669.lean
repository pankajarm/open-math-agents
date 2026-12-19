import OMAStatements.S_mo_406669
import Mathlib

namespace OMA.W3010.mo406669

open OMA.S_mo_406669 Matrix

/-- The conic `x0^2 + x2^2`. -/
def cA : Conic := diagonal ![1, 0, 1]

/-- The conic `x1^2 + x2^2`. -/
def cB : Conic := diagonal ![0, 1, 1]

lemma memb (p : Fin 2 → ℂ) : member cA cB p = diagonal ![p 0, p 1, p 0 + p 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [member, cA, cB, diagonal]

lemma mv_zero_iff (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) :
    (member cA cB p).mulVec x = 0 ↔
      p 0 * x 0 = 0 ∧ p 1 * x 1 = 0 ∧ (p 0 + p 1) * x 2 = 0 := by
  rw [memb]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun h 0
      simpa [mulVec_diagonal] using this
    · have := congrFun h 1
      simpa [mulVec_diagonal] using this
    · have := congrFun h 2
      simpa [mulVec_diagonal] using this
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [mulVec_diagonal, h0, h1, h2]

lemma vec2_ne_zero (p : Fin 2 → ℂ) : p ≠ 0 ↔ p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  constructor
  · intro hp
    by_contra h
    push Not at h
    apply hp
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  · rintro (h | h) hp <;> simp [hp] at h

lemma vec3_eq_zero (x : Fin 3 → ℂ) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

lemma quadA (x : Fin 3 → ℂ) : dotProduct x (cA.mulVec x) = x 0 * x 0 + x 2 * x 2 := by
  simp [cA, dotProduct, Fin.sum_univ_three, mulVec_diagonal]

lemma quadB (x : Fin 3 → ℂ) : dotProduct x (cB.mulVec x) = x 1 * x 1 + x 2 * x 2 := by
  simp [cB, dotProduct, Fin.sum_univ_three, mulVec_diagonal]

/-- The three singular parameters. -/
def v0 : Fin 2 → ℂ := ![0, 1]
def v1 : Fin 2 → ℂ := ![1, 0]
def v2 : Fin 2 → ℂ := ![1, -1]

lemma v0_ne : v0 ≠ 0 := by
  rw [vec2_ne_zero]; right; simp [v0]
lemma v1_ne : v1 ≠ 0 := by
  rw [vec2_ne_zero]; left; simp [v1]
lemma v2_ne : v2 ≠ 0 := by
  rw [vec2_ne_zero]; left; simp [v2]

lemma sing_iff (p : Fin 2 → ℂ) :
    (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (member cA cB p).mulVec x = 0) ↔
      p 0 = 0 ∨ p 1 = 0 ∨ p 0 + p 1 = 0 := by
  constructor
  · rintro ⟨x, hx, hm⟩
    rw [mv_zero_iff] at hm
    obtain ⟨h0, h1, h2⟩ := hm
    by_contra hc
    push Not at hc
    apply hx
    rw [vec3_eq_zero]
    exact ⟨(mul_eq_zero.mp h0).resolve_left hc.1, (mul_eq_zero.mp h1).resolve_left hc.2.1,
      (mul_eq_zero.mp h2).resolve_left hc.2.2⟩
  · rintro (h | h | h)
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro e; have := congrFun e 0; simp at this
      · rw [mv_zero_iff]; simp [h]
    · refine ⟨![0, 1, 0], ?_, ?_⟩
      · intro e; have := congrFun e 1; simp at this
      · rw [mv_zero_iff]; simp [h]
    · refine ⟨![0, 0, 1], ?_, ?_⟩
      · intro e; have := congrFun e 2; simp at this
      · rw [mv_zero_iff]; simp [h]

lemma mk_eq_of_smul (p w : Fin 2 → ℂ) (hp : p ≠ 0) (hw : w ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (h : p = a • w) :
    Projectivization.mk ℂ p hp = Projectivization.mk ℂ w hw := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 a ha, h.symm⟩

lemma sing_set : singularParameters cA cB =
    {Projectivization.mk ℂ v0 v0_ne, Projectivization.mk ℂ v1 v1_ne,
      Projectivization.mk ℂ v2 v2_ne} := by
  ext q
  simp only [singularParameters, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl, hs⟩
    rw [sing_iff] at hs
    rcases hs with h | h | h
    · left
      have h1 : p 1 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact absurd h h'
        · exact h'
      apply mk_eq_of_smul _ _ _ _ (p 1) h1
      funext i; fin_cases i <;> simp [v0, h]
    · right; left
      have h0 : p 0 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact h'
        · exact absurd h h'
      apply mk_eq_of_smul _ _ _ _ (p 0) h0
      funext i; fin_cases i <;> simp [v1, h]
    · right; right
      have h0 : p 0 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact h'
        · intro e; apply h'; linear_combination h - e
      apply mk_eq_of_smul _ _ _ _ (p 0) h0
      funext i; fin_cases i
      · simp [v2]
      · simp [v2]; linear_combination h
  · rintro (rfl | rfl | rfl)
    · exact ⟨v0, v0_ne, rfl, (sing_iff _).mpr (Or.inl (by simp [v0]))⟩
    · exact ⟨v1, v1_ne, rfl, (sing_iff _).mpr (Or.inr (Or.inl (by simp [v1])))⟩
    · exact ⟨v2, v2_ne, rfl, (sing_iff _).mpr (Or.inr (Or.inr (by simp [v2])))⟩

lemma mk_ne (p w : Fin 2 → ℂ) (hp : p ≠ 0) (hw : w ≠ 0) (i : Fin 2) (h1 : p i = 0)
    (h2 : w i ≠ 0) : Projectivization.mk ℂ p hp ≠ Projectivization.mk ℂ w hw := by
  rw [Ne, Projectivization.mk_eq_mk_iff]
  rintro ⟨a, ha⟩
  have := congrFun ha i
  simp only [Pi.smul_apply, h1] at this
  rw [Units.smul_def, smul_eq_mul] at this
  rcases mul_eq_zero.mp this with h | h
  · exact a.ne_zero h
  · exact h2 h

lemma ncard_three : (singularParameters cA cB).ncard = 3 := by
  rw [sing_set, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact mk_ne _ _ _ _ 0 (by simp [v0]) (by simp [v1])
  · exact mk_ne _ _ _ _ 0 (by simp [v0]) (by simp [v2])
  · exact mk_ne _ _ _ _ 1 (by simp [v1]) (by simp [v2])

lemma lefschetz : IsLefschetz cA cB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSymm_diagonal _
  · exact isSymm_diagonal _
  · intro p hp hm
    rcases (vec2_ne_zero p).mp hp with h | h
    · apply h
      have := congrFun (congrFun hm 0) 0
      simpa [memb, diagonal] using this
    · apply h
      have := congrFun (congrFun hm 1) 1
      simpa [memb, diagonal] using this
  · intro x hx hA hB p hp hm
    rw [quadA] at hA
    rw [quadB] at hB
    rw [mv_zero_iff] at hm
    obtain ⟨h0, h1, h2⟩ := hm
    apply hx
    rw [vec3_eq_zero]
    rcases (vec2_ne_zero p).mp hp with hp0 | hp1
    · have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left hp0
      have hx2 : x 2 = 0 := by
        have : x 2 * x 2 = 0 := by rw [hx0] at hA; simpa using hA
        exact mul_self_eq_zero.mp this
      have hx1 : x 1 = 0 := by
        have : x 1 * x 1 = 0 := by rw [hx2] at hB; simpa using hB
        exact mul_self_eq_zero.mp this
      exact ⟨hx0, hx1, hx2⟩
    · have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left hp1
      have hx2 : x 2 = 0 := by
        have : x 2 * x 2 = 0 := by rw [hx1] at hB; simpa using hB
        exact mul_self_eq_zero.mp this
      have hx0 : x 0 = 0 := by
        have : x 0 * x 0 = 0 := by rw [hx2] at hA; simpa using hA
        exact mul_self_eq_zero.mp this
      exact ⟨hx0, hx1, hx2⟩
  · intro p hp hs
    rw [sing_iff] at hs
    rcases hs with h | h | h
    · have h1 : p 1 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact absurd h h'
        · exact h'
      refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro e; have := congrFun e 0; simp at this
      · intro x
        rw [mv_zero_iff]
        constructor
        · rintro ⟨-, e1, e2⟩
          refine ⟨x 0, ?_⟩
          have hx1 : x 1 = 0 := (mul_eq_zero.mp e1).resolve_left h1
          have hx2 : x 2 = 0 := (mul_eq_zero.mp e2).resolve_left (by rw [h, zero_add]; exact h1)
          funext i; fin_cases i <;> simp [hx1, hx2]
        · rintro ⟨c, rfl⟩
          simp [h]
    · have h0 : p 0 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact h'
        · exact absurd h h'
      refine ⟨![0, 1, 0], ?_, ?_⟩
      · intro e; have := congrFun e 1; simp at this
      · intro x
        rw [mv_zero_iff]
        constructor
        · rintro ⟨e0, -, e2⟩
          refine ⟨x 1, ?_⟩
          have hx0 : x 0 = 0 := (mul_eq_zero.mp e0).resolve_left h0
          have hx2 : x 2 = 0 := (mul_eq_zero.mp e2).resolve_left (by rw [h, add_zero]; exact h0)
          funext i; fin_cases i <;> simp [hx0, hx2]
        · rintro ⟨c, rfl⟩
          simp [h]
    · have h0 : p 0 ≠ 0 := by
        rcases (vec2_ne_zero p).mp hp with h' | h'
        · exact h'
        · intro e; apply h'; linear_combination h - e
      have h1 : p 1 ≠ 0 := by
        intro e; apply h0; linear_combination h - e
      refine ⟨![0, 0, 1], ?_, ?_⟩
      · intro e; have := congrFun e 2; simp at this
      · intro x
        rw [mv_zero_iff]
        constructor
        · rintro ⟨e0, e1, -⟩
          refine ⟨x 2, ?_⟩
          have hx0 : x 0 = 0 := (mul_eq_zero.mp e0).resolve_left h0
          have hx1 : x 1 = 0 := (mul_eq_zero.mp e1).resolve_left h1
          funext i; fin_cases i <;> simp [hx0, hx1]
        · rintro ⟨c, rfl⟩
          simp [h]
  · rw [sing_set]
    exact Set.toFinite _

theorem aux : ¬ (∀ A B : Conic, IsLefschetz A B → Even (singularParameters A B).ncard) := by
  intro h
  have := h cA cB lefschetz
  rw [ncard_three] at this
  exact absurd this (by decide)

end OMA.W3010.mo406669

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := OMA.W3010.mo406669.aux
