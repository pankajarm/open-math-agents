import OMAStatements.S_mo_323327
import Mathlib
-- Credit: @pankajarm

namespace X232w1A
open OMA.S_mo_323327

theorem part1 (T : Diag →ₗ[ℂ] Diag) : (∀ a v, T (act a v) = act a (T v)) ↔
      ∃ b, ∀ v, T v = act b v := by
  constructor
  · intro h
    refine ⟨T 1, fun v => ?_⟩
    have := h v 1
    simp only [act, mul_one] at this
    rw [this, mul_comm]; rfl
  · rintro ⟨b, hb⟩ a v
    simp only [hb, act]
    ring

theorem part2 : Superfactor (id : ℂ → ℂ) := by
  intro z
  constructor
  · intro _
    exact ⟨z, by simp⟩
  · rintro ⟨c, rfl⟩ a
    simp [mul_comm]

theorem part3 : Superfactor (Prod.swap : Diag → Diag) := by
  intro z
  constructor
  · intro h
    have h1 := (h (1, 0)).2
    have e : z.1 = z.2 := by
      have := congrArg Prod.fst h1
      simp at this
      linear_combination this
    refine ⟨z.1, ?_⟩
    ext
    · simp
    · simp [e]
  · rintro ⟨c, rfl⟩ a
    refine ⟨by ring, ?_⟩
    ext <;> simp

theorem part4 (D : Type) [Ring D] [Algebra ℂ D] (L : Diag →ₐ[ℂ] D) (R : ℂ →ₐ[ℂ] D)
      (hinj : Function.Injective L)
      (hc : ∀ t : D, (∀ c, t * R c = R c * t) → ∃ b, L b = t) :
      ¬ ∃ P : D, P * P = 1 ∧ ∀ a, P * L a = L a.swap * P := by
  rintro ⟨P, hP, hs⟩
  have hR : ∀ t : D, ∀ c, t * R c = R c * t := by
    intro t c
    have : R c = algebraMap ℂ D c := by
      simpa using R.commutes c
    rw [this]
    exact (Algebra.commutes c t).symm
  obtain ⟨b, rfl⟩ := hc P (hR P)
  have h := hs (1, 0)
  rw [← map_mul, ← map_mul] at h
  have h2 := hinj h
  have hb1 : b.1 = 0 := by
    have := congrArg Prod.fst h2
    simpa using this
  have hb2 : b.2 = 0 := by
    have := congrArg Prod.snd h2
    simpa using this.symm
  have hb : b = 0 := Prod.ext hb1 hb2
  rw [hb, map_zero, zero_mul] at hP
  have : L 0 = L 1 := by rw [map_zero, map_one]; exact hP
  have := congrArg Prod.fst (hinj this)
  simp at this

end X232w1A

theorem OMA.solution : type_of% @OMA.S_mo_323327.main :=
  ⟨X232w1A.part1, X232w1A.part2, X232w1A.part3, X232w1A.part4⟩
