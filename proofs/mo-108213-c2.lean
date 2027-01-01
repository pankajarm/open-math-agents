import OMAStatements.S_mo_108213_c2
import Mathlib

namespace W4fMo108213

open OMA.S_mo_108213_c2

variable {M : Type} [CommMonoid M] [Preorder M] [IsOrderedMonoid M] {S : Submonoid M}
  {W : M → M → Prop}

theorem zig_mul (hW : ∀ x y z, W x y → W (z * x) (z * y)) (z : M) {x y : M} (h : Zig W x y) :
    Zig W (z * x) (z * y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    exact Relation.ReflTransGen.tail ih
      (h.imp (fun h => mul_le_mul_right h z) (fun h => hW _ _ z h))

theorem le_mk (hW : ∀ x y z, W x y → W (z * x) (z * y)) (a b : M) (s t : S) :
    Le S W (Localization.mk a s) (Localization.mk b t) ↔
      ∃ u : S, Zig W (u * (t * a)) (u * (s * b)) := by
  refine ⟨?_, fun h => ⟨a, b, s, t, rfl, rfl, h⟩⟩
  rintro ⟨a', b', s', t', h1, h2, u, hu⟩
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  refine ⟨u * c * d * s' * t', ?_⟩
  have h := zig_mul hW ((c : M) * d * s * t) hu
  have e1 : (c : M) * d * s * t * (u * (t' * a')) = (u * c * d * s' * t' : S) * (t * a) := by
    push_cast
    calc (c : M) * d * s * t * (u * (t' * a')) = (d * t * u * t') * (c * (s * a')) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = (d * t * u * t') * (c * (s' * a)) := by rw [← hc]
      _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]
  have e2 : (c : M) * d * s * t * (u * (s' * b')) = (u * c * d * s' * t' : S) * (s * b) := by
    push_cast
    calc (c : M) * d * s * t * (u * (s' * b')) = (c * s * u * s') * (d * (t * b')) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = (c * s * u * s') * (d * (t' * b)) := by rw [← hd]
      _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]
  rwa [e1, e2] at h

theorem trans' (hW : ∀ x y z, W x y → W (z * x) (z * y)) (p q r : Localization S)
    (h1 : Le S W p q) (h2 : Le S W q r) : Le S W p r := by
  induction p using Localization.induction_on with | _ p
  induction q using Localization.induction_on with | _ q
  induction r using Localization.induction_on with | _ r
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  obtain ⟨c, w⟩ := r
  rw [le_mk hW] at *
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨u * v * t, ?_⟩
  have h3 := zig_mul hW ((v : M) * w) hu
  have h4 := zig_mul hW ((u : M) * s) hv
  have e1 : (v : M) * w * (u * (t * a)) = (u * v * t : S) * (w * a) := by
    push_cast; simp only [mul_assoc, mul_comm, mul_left_comm]
  have e2 : (v : M) * w * (u * (s * b)) = (u : M) * s * (v * (w * b)) := by
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have e3 : (u : M) * s * (v * (t * c)) = (u * v * t : S) * (s * c) := by
    push_cast; simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [e1, e2] at h3
  rw [e3] at h4
  exact Relation.ReflTransGen.trans h3 h4

theorem zig_le {N : Type} [CommMonoid N] [PartialOrder N] (f : M →* N)
    (hf : Monotone f) (hfW : ∀ x y, W x y → f x = f y) {x y : M} (h : Zig W x y) : f x ≤ f y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (h.elim (fun h => hf h) fun h => (hfW _ _ h).ge)

theorem unit_le {N : Type} [CommMonoid N] [PartialOrder N] [IsOrderedMonoid N] {c x y : N}
    (hc : IsUnit c) (h : c * x ≤ c * y) : x ≤ y := by
  obtain ⟨c, rfl⟩ := hc
  simpa using mul_le_mul_right h (↑c⁻¹ : N)

end W4fMo108213

open W4fMo108213 OMA.S_mo_108213_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108213_c2.main := by
  intro M _ _ _ S W _ hW
  refine ⟨le_mk hW, ?_, trans' hW, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    induction p using Localization.induction_on with | _ p
    exact (le_mk hW _ _ _ _).mpr ⟨1, Relation.ReflTransGen.refl⟩
  · intro p q r h
    induction p using Localization.induction_on with | _ p
    induction q using Localization.induction_on with | _ q
    induction r using Localization.induction_on with | _ r
    rw [Localization.mk_mul, Localization.mk_mul, le_mk hW]
    obtain ⟨u, hu⟩ := (le_mk hW _ _ _ _).mp h
    refine ⟨u, ?_⟩
    have h := zig_mul hW ((r.2 : M) * r.1) hu
    have e1 : (r.2 : M) * r.1 * (u * (q.2 * p.1)) = u * ((r.2 * q.2 : S) * (r.1 * p.1)) := by
      push_cast; simp only [mul_assoc, mul_comm, mul_left_comm]
    have e2 : (r.2 : M) * r.1 * (u * (p.2 * q.1)) = u * ((r.2 * p.2 : S) * (r.1 * q.1)) := by
      push_cast; simp only [mul_assoc, mul_comm, mul_left_comm]
    rwa [e1, e2] at h
  · intro x y h
    refine (le_mk hW _ _ _ _).mpr ⟨1, Relation.ReflTransGen.single (Or.inl ?_)⟩
    simpa using h
  · intro x y h
    refine (le_mk hW _ _ _ _).mpr ⟨1, Relation.ReflTransGen.single (Or.inr ?_)⟩
    simpa using h
  · intro s hs
    refine IsUnit.of_mul_eq_one (Localization.mk 1 ⟨s, hs⟩) ?_
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self (⟨s, hs⟩ : S)
  · intro N _ _ _ f hf hfS hfW
    let g : Localization S →* N := (Localization.monoidOf S).lift (fun s : S => hfS s s.2)
    have hg : ∀ x, g (Localization.mk x 1) = f x := fun x =>
      (Localization.monoidOf S).lift_eq (fun s : S => hfS s s.2) x
    have hspec : ∀ (a : M) (s : S), f s * g (Localization.mk a s) = f a := by
      intro a s
      rw [← hg, ← hg, ← map_mul, Localization.mk_mul, one_mul]
      congr 1
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · rintro p q ⟨a, b, s, t, rfl, rfl, u, hu⟩
      have h := zig_le f hf hfW hu
      simp only [map_mul] at h
      have h := unit_le (hfS u u.2) h
      refine unit_le ((hfS s s.2).mul (hfS t t.2)) ?_
      calc f s * f t * g (Localization.mk a s) = f t * (f s * g (Localization.mk a s)) := by
            simp only [mul_assoc, mul_left_comm]
        _ ≤ f s * (f t * g (Localization.mk b t)) := by rw [hspec, hspec]; exact h
        _ = _ := by rw [mul_assoc]
    · rintro g' ⟨hg', -⟩
      refine MonoidHom.ext fun p => ?_
      induction p using Localization.induction_on with | _ p
      refine (hfS p.2 p.2.2).mul_left_cancel ?_
      rw [hspec, ← hg', ← hg', ← map_mul, Localization.mk_mul, one_mul]
      congr 1
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
