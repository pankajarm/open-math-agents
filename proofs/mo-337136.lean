import OMAStatements.S_mo_337136
import Mathlib
namespace OMA.P337136

open OMA.S_mo_337136

theorem memT {R : Type*} [CommRing R] (a b : R) :
    b ∈ torsionIdeal a ↔ ∃ s : R, s * a = a ∧ s * b = 0 := Iff.rfl

theorem memAnn {R : Type*} [CommRing R] (a b : R) :
    b ∈ ann a ↔ b * a = 0 := Iff.rfl

theorem T_cap {R : Type*} [CommRing R] (a t : R) (h : t * a ∈ torsionIdeal a) : t * a = 0 := by
  obtain ⟨s, hs, hst⟩ := (memT a _).1 h
  calc t * a = t * (s * a) := by rw [hs]
    _ = s * (t * a) := by ring
    _ = 0 := hst

theorem top_of_memT {R : Type*} [CommRing R] (a b : R) (h : b ∈ torsionIdeal a) :
    ann a ⊔ ann b = ⊤ := by
  obtain ⟨s, hs, hsb⟩ := (memT a b).1 h
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨1 - s, (memAnn a _).2 (by rw [sub_mul, hs, one_mul, sub_self]), s, (memAnn b _).2 hsb, by ring⟩

end OMA.P337136

open OMA.P337136 OMA.S_mo_337136 in
theorem OMA.solution : type_of% @OMA.S_mo_337136.main := by
  intro R _ a
  constructor
  · intro H J hJ hdisj
    obtain ⟨x, hxJ, hx0⟩ := Submodule.ne_bot_iff J |>.1 hJ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hd : Disjoint (Ideal.span {a}) (Ideal.span {b}) := by
      rw [Submodule.disjoint_def]
      intro y hya hyb
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hya
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hyb
      apply T_cap
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [Submodule.disjoint_def] at hdisj
      apply hdisj
      · rw [← hr, map_mul]; exact J.mul_mem_left _ hxJ
      · rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have h1 := H b hd
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h1
    obtain ⟨u, hu, v, hv, huv⟩ := h1
    apply hx0
    rw [Ideal.Quotient.eq_zero_iff_mem, memT]
    refine ⟨v, ?_, (memAnn b v).1 hv⟩
    have := (memAnn a u).1 hu
    calc v * a = (u + v) * a - u * a := by ring
      _ = a := by rw [huv, this]; ring
  · intro H b hd
    apply top_of_memT
    by_contra hbT
    apply H (Ideal.span {Ideal.Quotient.mk (torsionIdeal a) b})
    · rw [Ne, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hbT
    · rw [Submodule.disjoint_def]
      intro x hxb hxa
      obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.1 hxb
      obtain ⟨t', ht⟩ := Ideal.mem_span_singleton'.1 hxa
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
      have ht2 := ht
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, memT] at ht
      obtain ⟨s, hs, hst⟩ := ht
      have key : t * a = (s * r) * b := by
        calc t * a = t * (s * a) := by rw [hs]
          _ = s * (t * a - r * b) + (s * r) * b := by ring
          _ = (s * r) * b := by rw [hst, zero_add]
      have h0 : t * a = 0 := by
        rw [Submodule.disjoint_def] at hd
        exact hd _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
          (by rw [key]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [← ht2, ← map_mul, h0, map_zero]

