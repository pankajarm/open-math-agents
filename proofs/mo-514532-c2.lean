import OMAStatements.S_mo_514532_c2
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_mo_514532_c2

private theorem scalarTest {K I : Type} [Field K] [Nonempty I]
    (ι : Rat →+* K) (σ : I ≃ I) (c : K) (hc : c ≠ 0) :
    preserves ι σ c ↔ ∃ q : Rat, ι q = c := by
  constructor
  · intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact (h (fun _ => c)).mpr ⟨fun _ => 1, fun _ => ⟨1, map_one ι⟩, fun _ => mul_one c⟩ i
  · rintro ⟨q,rfl⟩ x
    have hq : q ≠ 0 := by
      intro h
      apply hc
      rw [h, map_zero]
    constructor
    · intro hx
      refine ⟨fun j => ι (q⁻¹) * x (σ.symm j), ?_, ?_⟩
      · intro j
        obtain ⟨r,hr⟩ := hx (σ.symm j)
        exact ⟨q⁻¹ * r, by rw [map_mul, hr]⟩
      · intro i
        change ι q * (ι (q⁻¹) * x (σ.symm (σ i))) = x i
        rw [σ.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
    · rintro ⟨y,hy,eq⟩ i
      obtain ⟨r,hr⟩ := hy (σ i)
      exact ⟨q*r, by rw [map_mul, hr, eq]⟩

theorem OMA.solution : type_of% @OMA.S_mo_514532_c2.main := by
  intro K I _ _ ι σ c hc
  refine ⟨scalarTest ι σ c hc, ?_⟩
  constructor
  · intro h
    simpa using h 1
  · intro h d
    obtain ⟨q,hq⟩ := (scalarTest ι σ c hc).mp h
    apply (scalarTest ι σ _ (pow_ne_zero d hc)).mpr
    exact ⟨q ^ d, by rw [map_pow, hq]⟩
