import OMAStatements.S_mo_338103
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_338103

open Module

theorem x2_pathProj : PathProjective := by
  refine ⟨by simp [A, a], by simp [B, b], by simp [A, B, a, b], by simp [A, b], ?_⟩
  intro V W _ _ _ _ f g u v hu hv hfg
  refine ⟨((LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v,
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [a]
  · simp [b]
  · intro x; simp [A, hu]
  · intro x; simp [B, hv, hfg]
  · rintro ⟨h1, h2⟩ ⟨ha, hb, hf, hg⟩
    have e1 : h1 = (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      have : ((x, y) : ℂ × ℂ) = x • a + y • b := by simp [a, b]
      rw [this, map_add, map_smul, map_smul, ha, hb]; simp [a, b]
    have e2 : h2 = (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v) := by
      apply LinearMap.ext; intro z
      have := hf (0, z)
      simp only [A, LinearMap.snd_apply] at this
      rw [← this, e1]; simp
    rw [e1, e2]

theorem x2_cover (t : ℂ) : Cover t := by
  refine ⟨by simp [row, A, B, a], by simp [row, A, B, b], ?_, ?_, ?_, ?_⟩
  · intro z; exact ⟨(z, 0), by simp [row, A, B]⟩
  · intro z1 z2 h; simpa [col] using congrArg Prod.snd h
  · rintro ⟨x, y⟩
    constructor
    · intro h
      simp [row, A, B] at h
      refine ⟨y, ?_⟩
      simp [col]
      try linear_combination -h
    · rintro ⟨z, hz⟩
      simp [col] at hz
      obtain ⟨h1, h2⟩ := hz
      simp [row, A, B, ← h1, ← h2]
  · intro z; simp [col, A, B]

theorem x2_thin (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ) (hh : ThinHom s t h j) :
    (h = 0 ∧ j = 0) ∨ (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x*c ∧ j x = x*c) := by
  obtain ⟨hj, hst⟩ := hh
  have hx : ∀ x, h x = x * h 1 := by
    intro x
    have := h.map_smul x 1
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
  by_cases hc : h 1 = 0
  · left
    constructor
    · apply LinearMap.ext; intro x; rw [hx x, hc]; simp
    · apply LinearMap.ext; intro x; rw [hj x, hx x, hc]; simp
  · right
    have := hst 1
    rw [hj, hx (s * 1), hx 1] at this
    refine ⟨?_, h 1, hc, fun x => ⟨hx x, by rw [hj x, hx x]⟩⟩
    have : (s - t) * h 1 = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h0 | h0
    · linear_combination h0
    · exact absurd h0 hc

section steps

variable {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

instance x2_instP (S : Step X Y) (i : ℕ) : AddCommGroup (S.P i) := S.addP i

theorem x2_P0 (S : Step X Y) (hX : Subsingleton (X 0)) : ∀ p : S.P 0, p = 0 :=
  fun p => S.first p (Subsingleton.elim _ _)

theorem x2_Psucc (S : Step X Y) (i : ℕ) (hP : ∀ p : S.P i, p = 0) (hX : Subsingleton (X (i+1))) :
    ∀ p : S.P (i+1), p = 0 := by
  intro p
  obtain ⟨u, v, huv⟩ := S.radical i p (Subsingleton.elim _ _)
  rw [huv, hP u, hP v, map_zero, map_zero, add_zero]

theorem x2_Y_of_P (S : Step X Y) (i : ℕ) (hP : ∀ p : S.P i, p = 0) : Subsingleton (Y i) :=
  ⟨fun y1 y2 => S.inj i (by rw [hP (S.inc i y1), hP (S.inc i y2)])⟩

theorem x2_Y0 (S : Step X Y) : Subsingleton (Y 0) :=
  ⟨fun y1 y2 => S.inj 0 (by rw [S.first _ (S.zero 0 y1), S.first _ (S.zero 0 y2)])⟩

theorem x2_Ysucc (S : Step X Y) (i : ℕ) (hP : ∀ p : S.P i, p = 0) : Subsingleton (Y (i+1)) := by
  refine ⟨fun y1 y2 => S.inj (i+1) ?_⟩
  have k : ∀ y, S.inc (i+1) y = 0 := by
    intro y
    obtain ⟨u, v, huv⟩ := S.radical i _ (S.zero (i+1) y)
    rw [huv, hP u, hP v, map_zero, map_zero, add_zero]
  rw [k y1, k y2]

end steps

theorem x2_part4 (X Y Z W : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
    [Module ℂ (W 3)] [FiniteDimensional ℂ (W 3)]
    (S1 : Step X Y) (S2 : Step Y Z) (S3 : Step Z W) :
    Starts W 3 ∧ Nonempty (W 3 ≃ₗ[ℂ] (Fin (finrank ℂ (W 3)) → ℂ)) := by
  refine ⟨?_, ⟨(Module.finBasis ℂ (W 3)).equivFun⟩⟩
  have y0 := x2_Y0 S1
  have p20 := x2_P0 S2 y0
  have z0 := x2_Y0 S2
  have z1 := x2_Ysucc S2 0 p20
  have p30 := x2_P0 S3 z0
  have p31 := x2_Psucc S3 0 p30 z1
  intro i hi
  interval_cases i
  · exact x2_Y0 S3
  · exact x2_Y_of_P S3 1 p31
  · exact x2_Ysucc S3 1 p31

theorem x2_all :
    PathProjective ∧
    (∀ t : ℂ, Cover t ∧ Cover (-t) ∧ -(-t) = t) ∧
    (∀ (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ), ThinHom s t h j →
      (h = 0 ∧ j = 0) ∨
      (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x*c ∧ j x = x*c)) ∧
    (∀ (X Y Z W : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
      [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
      [Module ℂ (W 3)] [FiniteDimensional ℂ (W 3)],
      Step X Y → Step Y Z → Step Z W →
      Starts W 3 ∧ Nonempty (W 3 ≃ₗ[ℂ] (Fin (finrank ℂ (W 3)) → ℂ))) :=
  ⟨x2_pathProj, fun t => ⟨x2_cover t, x2_cover (-t), neg_neg t⟩, x2_thin,
    fun X Y Z W _ _ _ _ _ _ S1 S2 S3 => x2_part4 X Y Z W S1 S2 S3⟩

end OMA.S_mo_338103

theorem OMA.solution : type_of% @OMA.S_mo_338103.main := OMA.S_mo_338103.x2_all
