import OMAStatements.S_mo_1265_c2
import Mathlib

namespace K3Lat
open OMA.S_mo_1265_c2

/-- The form with basis `F, L`, `F² = 0`, `F·L = 1`, `L² = -2`. -/
private def form : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1 - 2 * x.2 * y.2)
    (by intro a b; simp; ring)) (by intro a b; ext <;> simp <;> ring)

private lemma form_apply (x y : ℤ × ℤ) : form x y = x.1 * y.2 + x.2 * y.1 - 2 * x.2 * y.2 := rfl

private lemma quartic_form : QuarticWithLine form (3, 1) (0, 1) := by
  refine ⟨fun x y => ?_, ?_, ?_, ?_⟩ <;> simp only [form_apply] <;> ring

private lemma sq {Λ : Type} [AddCommGroup Λ] (B : Λ →+ Λ →+ ℤ) (H L : Λ) (h : QuarticWithLine B H L) (k : ℕ) :
    B (k • H + (H - L)) (k • H + (H - L)) = 2 * k * (2 * k + 3) := by
  obtain ⟨hs, h1, h2, h3⟩ := h
  have h4 : B L H = 1 := by rw [hs, h2]
  simp [h1, h2, h3, h4]; ring

private lemma prim {Λ : Type} [AddCommGroup Λ] (B : Λ →+ Λ →+ ℤ) (H L : Λ) (h : QuarticWithLine B H L) (k : ℕ)
    (hk : ¬ 3 ∣ k) : Primitive (k • H + (H - L)) := by
  obtain ⟨hs, h1, h2, h3⟩ := h
  have h4 : B L H = 1 := by rw [hs, h2]
  intro m F e
  have a1 : (4 * k + 3 : ℤ) = m * B F H := by
    have := congrArg (fun x => B x H) e
    simp [h1, h4] at this; linarith
  have a2 : (k + 3 : ℤ) = m * B F L := by
    have := congrArg (fun x => B x L) e
    simp [h2, h3] at this; linarith
  have d1 : m ∣ 4 * k + 3 := ⟨_, a1⟩
  have d2 : m ∣ k + 3 := ⟨_, a2⟩
  have d9 : m ∣ 9 := by
    have := (d2.mul_left 4).sub d1
    rwa [show (4 * (k + 3) - (4 * k + 3) : ℤ) = 9 by ring] at this
  have h3m : ¬ (3 : ℤ) ∣ m := by
    intro h; have := h.trans d2; omega
  have hb : m.natAbs ∣ 9 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr d9
  have hle := Nat.le_of_dvd (by norm_num) hb
  have h3' : ¬ 3 ∣ m.natAbs := by omega
  have : m.natAbs = 1 := by interval_cases h : m.natAbs <;> simp_all
  omega

end K3Lat

open OMA.S_mo_1265_c2 K3Lat in
theorem OMA.solution : type_of% @OMA.S_mo_1265_c2.main := by
  refine ⟨fun Λ _ B H L h k => sq B H L h k, fun k => ⟨fun h hk => ?_, fun hk Λ _ B H L h => prim B H L h k hk⟩,
    ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hk
    have := h (ℤ × ℤ) form (3, 1) (0, 1) quartic_form 3 (3 * j + 1, j) (by
      ext <;> simp <;> ring)
    omega
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 6 * n + 2) ?_ ?_
    · intro a b h; simpa using h
    · intro n
      refine ⟨by omega, fun h => ?_⟩
      have := h 2 ⟨(3 * n + 1) * (2 * (6 * n + 2) + 3), by ring⟩
      simp at this
  · intro a b h
    have h : 2 * a * (2 * a + 3) = 2 * b * (2 * b + 3) := h
    rcases lt_trichotomy a b with hl | hl | hl
    · nlinarith
    · exact hl
    · nlinarith
