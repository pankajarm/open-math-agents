import OMAStatements.S_mo_231065
import Mathlib.Tactic

open OMA.S_mo_231065

namespace OMA_mo_231065

private lemma linDep2_iff {K I : Type} [Field K] (u v : I → K) :
    LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a, b, hab, h⟩ i j
    unfold plucker2
    by_cases ha : a ≠ 0
    · have hi : u i = -(b / a) * v i := by
        have := h i; field_simp; linear_combination this
      have hj : u j = -(b / a) * v j := by
        have := h j; field_simp; linear_combination this
      rw [hi, hj]; ring
    · push Not at ha
      have hb : b ≠ 0 := fun hb => hab (Prod.ext ha hb)
      have hi : v i = 0 := by
        have := h i; rw [ha, zero_mul, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_left hb
      have hj : v j = 0 := by
        have := h j; rw [ha, zero_mul, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_left hb
      rw [hi, hj]; ring
  · intro h
    by_cases hu : ∃ i₀ : I, u i₀ ≠ 0
    · rcases hu with ⟨i₀, hi₀⟩
      refine ⟨v i₀, -u i₀, fun hab => hi₀ (neg_eq_zero.mp (congrArg Prod.snd hab)), fun j => ?_⟩
      have h0 := h i₀ j
      unfold plucker2 at h0
      linear_combination -h0
    · push Not at hu
      exact ⟨1, 0, by simp, fun i => by simp [hu i]⟩

private lemma linDep3_iff {K I : Type} [Field K] (u v w : I → K) :
    LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a, b, c, habc, h⟩ i j k
    unfold plucker3
    by_cases ha : a ≠ 0
    · have hi : u i = -(b * v i + c * w i) / a := by
        have := h i; field_simp; linear_combination this
      have hj : u j = -(b * v j + c * w j) / a := by
        have := h j; field_simp; linear_combination this
      have hk : u k = -(b * v k + c * w k) / a := by
        have := h k; field_simp; linear_combination this
      rw [hi, hj, hk]; field_simp; ring
    · push Not at ha
      by_cases hb : b ≠ 0
      · have hi : v i = -(c * w i) / b := by
          have := h i; rw [ha, zero_mul, zero_add] at this; field_simp; linear_combination this
        have hj : v j = -(c * w j) / b := by
          have := h j; rw [ha, zero_mul, zero_add] at this; field_simp; linear_combination this
        have hk : v k = -(c * w k) / b := by
          have := h k; rw [ha, zero_mul, zero_add] at this; field_simp; linear_combination this
        rw [hi, hj, hk]; field_simp; ring
      · push Not at hb
        have hc : c ≠ 0 := fun hc => habc (by simp [ha, hb, hc])
        have hi : w i = 0 := by
          have := h i; simp [ha, hb] at this; exact this.resolve_left hc
        have hj : w j = 0 := by
          have := h j; simp [ha, hb] at this; exact this.resolve_left hc
        have hk : w k = 0 := by
          have := h k; simp [ha, hb] at this; exact this.resolve_left hc
        rw [hi, hj, hk]; ring
  · intro h
    by_cases huv : ∀ i j : I, plucker2 u v i j = 0
    · rcases (linDep2_iff u v).mpr huv with ⟨a, b, hab, hlin⟩
      refine ⟨a, b, 0, ?_, fun i => by simp [hlin i]⟩
      intro h0
      simp only [Prod.mk.injEq] at h0
      exact hab (Prod.ext h0.1 h0.2.1)
    · push Not at huv
      rcases huv with ⟨i₀, j₀, hne⟩
      refine ⟨v i₀ * w j₀ - v j₀ * w i₀, -(u i₀ * w j₀ - u j₀ * w i₀),
        plucker2 u v i₀ j₀, fun h0 => hne (congrArg (fun p => p.2.2) h0), fun k => ?_⟩
      have h0 := h i₀ j₀ k
      unfold plucker3 at h0
      unfold plucker2
      linear_combination h0

end OMA_mo_231065

theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I _ u v w
    refine ⟨OMA_mo_231065.linDep2_iff u v, OMA_mo_231065.linDep3_iff u v w, fun hnd => ?_⟩
    refine ⟨?_, ?_, fun i j k => by simp only [plucker3]; ring⟩
    · rintro ⟨a, b, hab, h⟩
      apply hnd
      refine ⟨a + b, b, ?_, fun i => by linear_combination h i⟩
      intro h0
      have hb : b = 0 := congrArg Prod.snd h0
      have ha : a = 0 := by have := congrArg Prod.fst h0; rw [hb, add_zero] at this; exact this
      exact hab (Prod.ext ha hb)
    · rintro ⟨a, b, hab, h⟩
      apply hnd
      refine ⟨b, a + b, ?_, fun i => by linear_combination h i⟩
      intro h0
      have hb : b = 0 := congrArg Prod.fst h0
      have ha : a = 0 := by have := congrArg Prod.snd h0; rw [hb, add_zero] at this; exact this
      exact hab (Prod.ext ha hb)
  · intro K I _ u0 w v3 t i j k
    simp only [plucker3]; ring
  · intro K I _ p0 w1 w2 q1 q2 ε lam i j k
    exact ⟨by simp only [plucker3]; ring, by simp only [plucker3]; ring⟩
  · intro K I _ p0 w q t1 t2 t3 i j k
    simp only [plucker3]; ring
