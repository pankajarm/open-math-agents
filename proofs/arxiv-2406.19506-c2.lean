import OMAStatements.S_arxiv_2406_19506_c2
import Mathlib

namespace SymNull
open OMA.S_arxiv_2406_19506_c2 PowerSeries

variable {K G : Type} [CommRing K] [CommRing G]

noncomputable def A (S : ℕ → K → K) (φ : K →+* G) (x : K) : PowerSeries G := mk fun n => φ (S n x)

variable {S : ℕ → K → K} (φ : K →+* G) (hS : IsSym S)
include hS

lemma A_add (x y : K) : A S φ (x + y) = A S φ x * A S φ y := by
  ext n
  simp [A, coeff_mul, hS.add]

lemma A_unit (x : K) : IsUnit (A S φ x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [A, hS.zero, ← coeff_zero_eq_constantCoeff_apply]

lemma A_zero : A S φ 0 = 1 := by
  have h := A_add φ hS 0 0
  rw [add_zero] at h
  exact (A_unit φ hS 0).mul_left_cancel (by rw [← h, mul_one])

lemma A_null (x : K) (h : ∀ n, 1 ≤ n → φ (S n x) = 0) : A S φ x = 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A, hS.zero]
  · simp [A, h n hn, coeff_one, hn.ne']

end SymNull

open SymNull OMA.S_arxiv_2406_19506_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_19506_c2.main := by
  intro K G _ _ S E L φ hS hE
  have co : ∀ n x, coeff n (A S φ x) = φ (S n x) := fun n x => by simp [A]
  tfae_have 1 → 2 := by
    intro h x hx y hy hxy n
    have hW : (L - 2) + L * (L - 1) ∈ E := E.add_mem hE.minus_two (E.mul_mem hE.line hE.minus_one)
    have fW : φ ((L - 2) + L * (L - 1)) = -1 := by
      have h2 : φ 2 = 2 := map_ofNat φ 2
      simp only [map_add, map_sub, map_mul, map_one, h2]
      linear_combination hE.sq
    generalize (L - 2) + L * (L - 1) = W at hW fW
    have hz := E.mul_mem hy hW
    have e1 := A_null φ hS _ (h _ (E.add_mem hx hz) (by rw [map_add, map_mul, fW, hxy]; ring))
    have e2 := A_null φ hS _ (h _ (E.add_mem hy hz) (by rw [map_add, map_mul, fW]; ring))
    rw [A_add φ hS] at e1 e2
    have := (A_unit φ hS (y * W)).mul_right_cancel (e1.trans e2.symm)
    rw [← co, ← co, this]
  tfae_have 2 → 3 := by
    intro h
    have key : ∀ x y, φ x = φ y → A S φ x = A S φ y := by
      intro x y hxy
      obtain ⟨a, ha, b, hb, rfl⟩ := hE.diff x
      obtain ⟨c, hc, d, hd, rfl⟩ := hE.diff y
      have e : A S φ (a + d) = A S φ (c + b) := by
        ext n
        rw [co, co]
        refine h _ (E.add_mem ha hd) _ (E.add_mem hc hb) ?_ n
        simp only [map_sub, map_add] at hxy ⊢
        linear_combination hxy
      refine (A_unit φ hS (b + d)).mul_right_cancel ?_
      rw [← A_add φ hS, ← A_add φ hS, show a - b + (b + d) = a + d by ring, e,
        show c - d + (b + d) = c + b by ring]
    have fs : ∀ g, φ (Function.surjInv hE.surj g) = g := Function.surjInv_eq hE.surj
    have int : ∀ n x, φ (S n x) = φ (S n (Function.surjInv hE.surj (φ x))) := fun n x => by
      rw [← co, ← co, key _ _ (fs (φ x)).symm]
    refine ⟨fun n g => φ (S n (Function.surjInv hE.surj g)), ⟨⟨?_, ?_, ?_⟩, int⟩, ?_⟩
    · intro g; simp [hS.zero]
    · intro g; simp [hS.one, fs]
    · intro n g g'
      have : A S φ (Function.surjInv hE.surj (g + g')) =
          A S φ (Function.surjInv hE.surj g + Function.surjInv hE.surj g') :=
        key _ _ (by rw [map_add, fs, fs, fs])
      simp only [← co]
      rw [this, A_add φ hS, coeff_mul]
    · rintro s ⟨_, hs⟩
      funext n g
      exact ((hs n _).trans (by rw [fs])).symm
  tfae_have 3 → 1 := by
    rintro ⟨s, ⟨_, hs⟩, _⟩ x _ hx n hn
    have h0 := hs n 0
    rw [map_zero] at h0
    rw [hs, hx, ← h0, ← co, A_zero φ hS, coeff_one, if_neg (by omega)]
  tfae_finish
