import OMAStatements.S_mo_385603_c2
import Mathlib

namespace P385603
open OMA.S_mo_385603_c2

variable {R C : Type} [CommRing R] [AddCommGroup C] [Module R C] {d : C →ₗ[R] C} {F : ℤ → Submodule R C}

def clsL (h : FilteredComplex d F) (r : ℕ) (n : ℤ) : Z d F r n →ₗ[R] Homology (thickD h r n) where
  toFun := cls h r n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cls_eq_zero (h : FilteredComplex d F) (r : ℕ) (n : ℤ) (x : Z d F r n) :
    cls h r n x = 0 ↔ ∃ y ∈ F n, d y - x.1 ∈ F (n - r) := by
  unfold cls
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact ⟨y.1, y.2, (Submodule.Quotient.eq ((F (n - r)).submoduleOf (F n))).1 hy⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, (Submodule.Quotient.eq _).2 hxy⟩

lemma tcls_eq_zero (h : FilteredComplex d F) (r s : ℕ) (n : ℤ) (x : Z d F r n) :
    tPowHomology h r s n (cls h r n x) = 0 ↔ ∃ y ∈ F (n + s), d y - x.1 ∈ F (n + s - r) := by
  have : tPowHomology h r s n (cls h r n x) =
      cls h r (n + s) ⟨x.1, h.mono (by omega) x.2.1, h.mono (show n - r ≤ n + s - r by omega) x.2.2⟩ := rfl
  rw [this, cls_eq_zero]

lemma cls_surj (h : FilteredComplex d F) (r : ℕ) (n : ℤ) : Function.Surjective (clsL h r n) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ q =>
    obtain ⟨q, hq⟩ := q
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact ⟨⟨x.1, x.2, (Submodule.Quotient.mk_eq_zero ((F (n - r)).submoduleOf (F n))).1 hq⟩, rfl⟩

lemma mem_den (h : FilteredComplex d F) (r : ℕ) (n : ℤ) (x : C) (hx : x ∈ Z d F (r + 1) n) :
    x ∈ Z d F r (n - 1) ⊔ (Z d F r (n + r)).map d ↔ ∃ y ∈ F (n + r), d y - x ∈ F (n - 1) := by
  have hx2 : d x ∈ F (n - ((r + 1 : ℕ) : ℤ)) := hx.2
  constructor
  · intro hm
    obtain ⟨b, hb, c, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hm
    refine ⟨y, hy.1, ?_⟩
    have : d y - (b + d y) = -b := by abel
    rw [this]; exact neg_mem hb.1
  · rintro ⟨y, hy, hxy⟩
    have hdy : d y ∈ F n := by
      have := add_mem (h.mono (show n - 1 ≤ n by omega) hxy) hx.1
      simpa using this
    refine Submodule.mem_sup.2 ⟨x - d y, ⟨?_, ?_⟩, d y, ⟨y, ⟨hy, ?_⟩, rfl⟩, by abel⟩
    · have := neg_mem hxy; simpa using this
    · show d (x - d y) ∈ F (n - 1 - r)
      rw [map_sub, h.dd, sub_zero]
      exact h.mono (by push_cast; omega) hx2
    · show d y ∈ F (n + r - r)
      exact h.mono (by omega) hdy

noncomputable def quotEquiv {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (K : Submodule R M) (hK : K = LinearMap.ker f) (hf : Function.Surjective f) :
    (M ⧸ K) ≃ₗ[R] N :=
  (Submodule.quotEquivOfEq _ _ hK).trans (f.quotKerEquivOfSurjective hf)

lemma part1 (h : FilteredComplex d F) (r : ℕ) (n : ℤ) :
    ∃ e : Page d F r n ≃ₗ[R] LinearMap.range (tPowHomology h (r + 1) r n),
      ∀ x : Z d F (r + 1) n,
        (e (Submodule.Quotient.mk x) : Homology (thickD h (r + 1) (n + r))) =
          tPowHomology h (r + 1) r n (cls h (r + 1) n x) := by
  refine ⟨quotEquiv ((tPowHomology h (r + 1) r n).rangeRestrict ∘ₗ clsL h (r + 1) n) _ ?_ ?_,
    fun x => rfl⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← Subtype.coe_inj]
    refine (mem_den h r n x.1 x.2).trans (Iff.trans ?_ (tcls_eq_zero h (r + 1) r n x).symm)
    rw [show n + (r : ℤ) - ((r + 1 : ℕ) : ℤ) = n - 1 by push_cast; omega]
  · exact (LinearMap.surjective_rangeRestrict _).comp (cls_surj h _ n)

lemma mem_homFil (n : ℤ) (x : LinearMap.ker d) :
    (Submodule.Quotient.mk x : Homology d) ∈ homFil d F n ↔ ∃ y, x.1 - d y ∈ F n ∧ d (d y) = 0 := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).1 hzx
    have hy' : d y = z.1 - x.1 := hy
    refine ⟨-y, ?_, by rw [map_neg, hy', map_neg, map_sub, z.2, x.2]; simp⟩
    rw [map_neg, hy']
    have : x.1 - -(z.1 - x.1) = z.1 := by abel
    rw [this]; exact hz
  · rintro ⟨y, hy, hdd⟩
    refine ⟨x - ⟨d y, hdd⟩, hy, (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩⟩
    show d (-y) = (x.1 - d y) - x.1
    rw [map_neg]; abel

lemma part2 (h : FilteredComplex d F) (r : ℕ) (n : ℤ) (h0 : F (n - (r + 1)) = ⊥) (h1 : F (n + r) = ⊤) :
    Nonempty (Page d F r n ≃ₗ[R] homFil d F n ⧸ (homFil d F (n - 1)).submoduleOf (homFil d F n)) := by
  have hker : ∀ x : Z d F (r + 1) n, d x.1 = 0 := fun x => by
    have : d x.1 ∈ F (n - ((r + 1 : ℕ) : ℤ)) := x.2.2
    push_cast at this
    rw [h0] at this; simpa using this
  let f : Z d F (r + 1) n →ₗ[R] homFil d F n :=
    { toFun := fun x => ⟨Submodule.Quotient.mk ⟨x.1, hker x⟩, ⟨⟨x.1, hker x⟩, x.2.1, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨quotEquiv ((Submodule.mkQ _) ∘ₗ f) _ ?_ ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine (mem_den h r n x.1 x.2).trans (Iff.trans ?_ (mem_homFil (n - 1) ⟨x.1, hker x⟩).symm)
    rw [h1]
    constructor
    · rintro ⟨y, -, hy⟩
      exact ⟨y, by have := neg_mem hy; simpa using this, h.dd y⟩
    · rintro ⟨y, hy, -⟩
      exact ⟨y, trivial, by have := neg_mem hy; simpa using this⟩
  · refine (Submodule.mkQ_surjective _).comp ?_
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    refine ⟨⟨z.1, hz, ?_⟩, rfl⟩
    show d z.1 ∈ F (n - ((r + 1 : ℕ) : ℤ))
    rw [LinearMap.mem_ker.1 z.2]; exact zero_mem _

end P385603

theorem OMA.solution : type_of% @OMA.S_mo_385603_c2.main := by
  intro R C _ _ _ d F h r n
  exact ⟨P385603.part1 h r n, P385603.part2 h r n⟩
