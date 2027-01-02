import OMAStatements.S_mo_462444_c2
import Mathlib

namespace P3b
open Module

theorem z2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide

theorem core (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (v : V), finrank (ZMod 2) V = n →
    (∀ x y, B x y = B y x) → (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ x, B x x = B v x) →
    (n : ZMod 2) = B v v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ B v hn hs hnd hv
  by_cases hx : ∃ x, B x x ≠ 0
  · obtain ⟨x, hx⟩ := hx
    have hx1 := z2 _ hx
    have hvx : B v x = 1 := by rw [← hv, hx1]
    let W := LinearMap.ker (B x)
    have hr : finrank (ZMod 2) W + 1 = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (B x)
      have h2 : LinearMap.range (B x) = ⊤ :=
        LinearMap.range_eq_top.2 (LinearMap.surjective_of_ne_zero (fun h => hx (by rw [h]; rfl)))
      rw [h2, finrank_top, finrank_self, hn] at h1
      change 1 + finrank (ZMod 2) W = n at h1
      omega
    have hw : v + x ∈ W := by
      change B x (v + x) = 0
      rw [map_add, hs x v, hvx, hx1]; decide
    have := ih (n - 1) (by omega) W ((B.domRestrict₁₂ W W)) ⟨v + x, hw⟩ (by omega)
      (fun a b => hs a b)
      (fun a ha => by
        apply Subtype.ext
        apply hnd
        intro y
        have hax : B a x = 0 := by rw [hs]; exact a.2
        have hm : y - B x y • x ∈ W := by
          change B x (y - B x y • x) = 0
          simp [hx1]
        have h3 : B a (y - B x y • x) = 0 := ha ⟨_, hm⟩
        simpa [hax] using h3)
      (fun a => by
        have hax : B x a = 0 := a.2
        change B a a = B (v + x) a
        rw [map_add, LinearMap.add_apply, hax, hv, add_zero])
    have h4 : ((n - 1 : ℕ) : ZMod 2) = B (v + x) (v + x) := this
    have h5 : B (v + x) (v + x) = B v v + 1 := by
      simp only [map_add, LinearMap.add_apply, hs x v, hvx, hx1]
      generalize B v v = a
      revert a; decide
    have h6 : (n : ZMod 2) = ((n - 1 : ℕ) : ZMod 2) + 1 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    rw [h6, h4, h5]
    generalize B v v = a
    revert a; decide
  · push Not at hx
    have hv0 : v = 0 := hnd v (fun y => by rw [← hv, hx])
    subst hv0
    by_cases h0 : ∃ x : V, x ≠ 0
    · obtain ⟨x, hx0⟩ := h0
      have : ∃ y, B x y ≠ 0 := by
        by_contra h; push Not at h; exact hx0 (hnd x h)
      obtain ⟨y, hy⟩ := this
      have hxy := z2 _ hy
      have hyx : B y x = 1 := by rw [hs, hxy]
      let f := (B x).prod (B y)
      let W := LinearMap.ker f
      have hsur : Function.Surjective f := by
        rintro ⟨a, b⟩
        refine ⟨a • y + b • x, ?_⟩
        simp [f, hx, hxy, hyx]
      have hr : finrank (ZMod 2) W + 2 = n := by
        have h1 := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.2 hsur, finrank_top, finrank_prod, finrank_self, hn] at h1
        change 1 + 1 + finrank (ZMod 2) W = n at h1
        omega
      have hW : ∀ a : V, a ∈ W ↔ B x a = 0 ∧ B y a = 0 := by
        intro a; simp [W, f]
      have := ih (n - 2) (by omega) W ((B.domRestrict₁₂ W W)) 0 (by omega)
        (fun a b => hs a b)
        (fun a ha => by
          apply Subtype.ext
          apply hnd
          intro z
          have hax : B a x = 0 := by rw [hs]; exact ((hW _).1 a.2).1
          have hay : B a y = 0 := by rw [hs]; exact ((hW _).1 a.2).2
          have hm : z - B y z • x - B x z • y ∈ W := by
            rw [hW]; constructor <;> simp [hx, hxy, hyx]
          have h3 : B a (z - B y z • x - B x z • y) = 0 := ha ⟨_, hm⟩
          simpa [hax, hay] using h3)
        (fun a => by
          change B a a = _
          simp [hx])
      have h6 : (n : ZMod 2) = ((n - 2 : ℕ) : ZMod 2) := by
        have : n = (n - 2) + 2 := by omega
        conv_lhs => rw [this]
        push_cast
        generalize ((n - 2 : ℕ) : ZMod 2) = a
        revert a; decide
      rw [h6, this]; simp
    · push Not at h0
      have : Subsingleton V := ⟨fun a b => by rw [h0 a, h0 b]⟩
      have : n = 0 := by rw [← hn]; exact finrank_zero_of_subsingleton
      subst this; simp

theorem neg1 (i : ℕ) (d : ℕ) : (((-1 : ℤ) ^ i * (d : ℤ) : ℤ) : ZMod 2) = (d : ZMod 2) := by
  have : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  rw [Int.cast_mul, Int.cast_pow, this]; simp

theorem pairsum (k : ℕ) (d : ℕ → ZMod 2) (h : ∀ i ≤ 2 * k, d i = d (2 * k - i)) :
    ∑ i ∈ Finset.range (2 * k + 1), d i = d k := by
  have hk : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hk]
  have : ∑ i ∈ (Finset.range (2 * k + 1)).erase k, d i = 0 := by
    apply Finset.sum_involution (fun i _ => 2 * k - i)
    · intro i hi
      simp at hi
      rw [← h i (by omega)]
      generalize d i = a
      revert a; decide
    · intro i hi _; simp only [Finset.mem_erase, Finset.mem_range] at hi; omega
    · intro i hi; simp only [Finset.mem_erase, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_erase, Finset.mem_range] at hi; omega
  rw [this, add_zero]

end P3b

theorem OMA.solution : type_of% @OMA.S_mo_462444_c2.main := by
  intro k H _ _ _ B v hd hs hnd hv
  have h1 := P3b.core _ _ B v rfl hs hnd hv
  have h2 : (((∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * (Module.finrank (ZMod 2) (H i) : ℤ) : ℤ) : ZMod 2)
        = B v v) := by
    rw [Int.cast_sum]
    simp only [P3b.neg1]
    rw [← h1]
    let d : ℕ → ZMod 2 := fun i => if h : i < 2 * k + 1 then
      (Module.finrank (ZMod 2) (H ⟨i, h⟩) : ZMod 2) else 0
    have e := P3b.pairsum k d (fun i hi => by
      have a1 : i < 2 * k + 1 := by omega
      have a2 : 2 * k - i < 2 * k + 1 := by omega
      simp only [d, a1, a2, dite_true]
      rw [hd ⟨i, a1⟩])
    rw [Finset.sum_range] at e
    have a3 : k < 2 * k + 1 := by omega
    simpa only [d, a3, Fin.is_lt, dite_true, Fin.eta] using e
  refine ⟨h1, h2, ?_⟩
  rw [← h2, ZMod.intCast_eq_one_iff_odd]
