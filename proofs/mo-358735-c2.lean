import OMAStatements.S_mo_358735_c2
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Operations

open OMA.S_mo_358735_c2

namespace ProjectiveDivisor

private theorem generator {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (J : Ideal A) (h : divisorChart J) : ∃ x : A, x ≠ 0 ∧ Ideal.span {x} = J := by
  rcases h with rfl | ⟨hp, hn, hmin⟩
  · exact ⟨1, one_ne_zero, Ideal.span_singleton_one⟩
  obtain ⟨x, hx, hx'⟩ := hp.exists_mem_prime_of_ne_bot hn
  exact ⟨x, hx'.ne_zero, hmin _ ((Ideal.span_singleton_prime hx'.ne_zero).mpr hx')
    (fun he => hx'.ne_zero (Ideal.span_singleton_eq_bot.mp he))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {z : Fin (n+1) → Kˣ} {J : ∀ i : Fin (n+1), Ideal (Chart k i)}
    {f : ∀ i : Fin (n+1), Chart k i}

private theorem transition
    (hgen : ∀ i, f i ≠ 0 ∧ Ideal.span {f i} = J i)
    (i j : Fin (n+1))
    (he : Ideal.map (fromLeft k z i j) (J i) = Ideal.map (fromRight k z i j) (J j)) :
    ∃ w : K, w ∈ overlap k z i j ∧ coord k z i (f i) = w * coord k z j (f j) := by
  rw [← (hgen i).2, ← (hgen j).2, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton] at he
  have hm := Ideal.mem_span_singleton_self (fromLeft k z i j (f i))
  rw [he, Ideal.mem_span_singleton] at hm
  obtain ⟨w, hw⟩ := hm
  refine ⟨w.val, w.property, ?_⟩
  rw [mul_comm]
  exact congrArg Subtype.val hw

private theorem kernel {A : Type} [CommRing A] (I : Ideal A) (x : A)
    (he : Ideal.span {x} = I) (y : A) :
    Ideal.Quotient.mk I y = 0 ↔ ∃ b, x * b = y := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← he, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

end ProjectiveDivisor

open ProjectiveDivisor

theorem OMA.solution : type_of% @OMA.S_mo_358735_c2.main := by
  intro k K _ _ _ n z J hinj hdiv hover
  choose f hf using fun i => generator (J i) (hdiv i)
  choose u hu using fun i j => transition hf i j (hover i j)
  have hn (i) : coord k z i (f i) ≠ 0 := fun h =>
    (hf i).1 (hinj i (h.trans (map_zero (coord k z i)).symm))
  have sectionEq (i j) := (hu i j).2
  have diag (i) : u i i = 1 := by
    apply mul_right_cancel₀ (hn i)
    rw [one_mul]
    exact (sectionEq i i).symm
  have cocycle (i j l) : u i j * u j l = u i l := by
    apply mul_right_cancel₀ (hn l)
    rw [mul_assoc, ← sectionEq j l, ← sectionEq i j, ← sectionEq i l]
  refine ⟨u, f, ?_, diag, cocycle, sectionEq, ?_, ?_⟩
  · intro i j
    refine ⟨(hu i j).1, ?_, (cocycle i j i).trans (diag i)⟩
    unfold overlap
    rw [sup_comm]
    exact (hu j i).1
  · intro i
    exact ⟨(hf i).1, (hf i).2, fun _ _ => mul_left_cancel₀ (hf i).1,
      kernel _ _ (hf i).2, Ideal.Quotient.mk_surjective⟩
  · intro D p a ha
    constructor
    · intro h
      choose b hb using fun t => (kernel _ _ (hf (p t)).2 (a t)).mp (h t)
      refine ⟨b, ⟨?_, hb⟩, ?_⟩
      · intro s t
        apply mul_left_cancel₀ (hn (p t))
        rw [← mul_assoc, mul_comm _ (u (p s) (p t)), ← sectionEq (p s) (p t),
          ← map_mul, ← map_mul, hb, hb]
        exact ha s t
      · intro c hc
        funext t
        exact mul_left_cancel₀ (hf (p t)).1 ((hc.2 t).trans (hb t).symm)
    · rintro ⟨b, hb, _⟩ t
      exact (kernel _ _ (hf (p t)).2 _).mpr ⟨b t, hb.2 t⟩
