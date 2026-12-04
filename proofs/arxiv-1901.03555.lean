import OMAStatements.S_arxiv_1901_03555
import Mathlib

theorem OMA.W221.aux1901 : ∀ (F R V : Type*) [DivisionRing F] [StarRing F] [Ring R] [StarRing R]
      [AddCommGroup V] [Module F V] (B : OMA.S_arxiv_1901_03555.Form F V)
      (ρ : R →+* Module.End F V),
      Function.Injective ρ →
      (∀ r : R, ∃ s, r * s * r = r) →
      (∀ r : R, r * star r = 0 → r = 0) →
      (∀ (r : R) (x y : V), B.pair (ρ r x) y = B.pair x (ρ (star r) y)) →
      ∀ r : R, OMA.S_arxiv_1901_03555.LocallyInvertible B ρ r → IsUnit r := by
  intro F R V _ _ _ _ _ _ B ρ hinj hreg _ _ r hloc
  have pair_zero : ∀ x : V, B.pair x 0 = 0 := by
    intro x
    have h := B.add_right x 0 0
    simp only [add_zero] at h
    exact (add_eq_left.mp h.symm)
  have inj1 : ∀ v : V, ρ r v = 0 → v = 0 := by
    intro v hv
    have hfin : Module.Finite F (Submodule.span F ({v} : Set V)) :=
      Module.Finite.span_of_finite F (Set.toFinite _)
    obtain ⟨W, hUW, _, α, αadj, _, hag⟩ := hloc (Submodule.span F {v}) hfin
    have h1 := (hag ⟨v, Submodule.mem_span_singleton_self v⟩).1
    rw [hv] at h1
    have h2 : α ⟨v, hUW (Submodule.mem_span_singleton_self v)⟩ = 0 := Subtype.ext h1
    rw [LinearEquiv.map_eq_zero_iff] at h2
    exact congrArg Subtype.val h2
  have inj2 : ∀ y : V, ρ (star r) y = 0 → y = 0 := by
    intro y hy
    apply B.nondegenerate y
    intro x
    have hfin : Module.Finite F (Submodule.span F ({x, y} : Set V)) :=
      Module.Finite.span_of_finite F (Set.toFinite _)
    obtain ⟨W, hUW, _, α, αadj, hadj, hag⟩ := hloc (Submodule.span F {x, y}) hfin
    have hyU : y ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
    have hxU : x ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
    have h1 := (hag ⟨y, hyU⟩).2
    rw [hy] at h1
    have h2 : αadj ⟨y, hUW hyU⟩ = 0 := Subtype.ext h1
    have h3 := hadj (α.symm ⟨x, hUW hxU⟩) ⟨y, hUW hyU⟩
    rw [h2, LinearEquiv.apply_symm_apply] at h3
    simpa [pair_zero] using h3
  have ann : ∀ a : R, (∀ v : V, ρ a v = 0 → v = 0) → ∀ t : R, a * t = 0 → t = 0 := by
    intro a ha t ht
    apply hinj
    rw [map_zero]
    ext v
    apply ha
    have := congrArg (fun f => f v) (congrArg ρ ht)
    simpa [map_mul] using this
  obtain ⟨s, hs⟩ := hreg r
  have h1 : s * r = 1 := by
    have : r * (s * r - 1) = 0 := by rw [mul_sub, ← mul_assoc, hs, mul_one, sub_self]
    exact sub_eq_zero.mp (ann r inj1 _ this)
  have h2 : r * s = 1 := by
    have : star r * star (r * s - 1) = 0 := by
      rw [← star_mul, sub_mul, hs, one_mul, sub_self, star_zero]
    have := ann (star r) inj2 _ this
    rw [star_eq_zero] at this
    exact sub_eq_zero.mp this
  exact ⟨⟨r, s, h2, h1⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := OMA.W221.aux1901
