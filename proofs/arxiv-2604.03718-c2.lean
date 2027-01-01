import OMAStatements.S_arxiv_2604_03718_c2
import Mathlib

/-
Route (Hepworth and Willerton's low-degree analysis). A generator of `MC_{k,ℓ}` has `k` steps of length at
least one, so `MC_{k,ℓ} = 0` for `ℓ < k`; this gives `MH_{k,ℓ} = 0` there and `MC_{k+1,ℓ} = 0` for `ℓ ≤ k`,
so that the boundaries in `MC_{k,ℓ}` vanish. For `k = 0` the differential out of `MC_{1,ℓ}` is the empty
sum. For `k = 1` the differential sends each generator to `0` or to minus a generator, so its range is
the span of a set of basis vectors, which is saturated. Torsion-freeness of `MH` follows from saturation
of the boundaries in the free module `MC`.
-/

namespace K1_arxiv_2604_03718

open OMA.S_arxiv_2604_03718_c2
open Classical

variable {V : Type} (G : SimpleGraph V)

theorem valid_ge {k ℓ : ℕ} {t : Fin (k + 1) → V} (h : Valid G k ℓ t) : k ≤ ℓ := by
  obtain ⟨h1, h2⟩ := h
  have : ∀ i : Fin k, 1 ≤ G.dist (t i.castSucc) (t i.succ) :=
    fun i => (h1 i).2.pos_dist_of_ne (h1 i).1
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, G.dist (t i.castSucc) (t i.succ) := Finset.sum_le_sum fun i _ => this i
    _ = ℓ := h2

theorem mc_subsingleton {k ℓ : ℕ} (h : ℓ < k) : Subsingleton (MC G k ℓ) := by
  haveI : IsEmpty {t // Valid G k ℓ t} := ⟨fun t => absurd (valid_ge G t.2) (by omega)⟩
  haveI := Finsupp.uniqueOfLeft (α := {t // Valid G k ℓ t}) (R := ℤ)
  infer_instance

theorem torsionfree_of_sat {k ℓ : ℕ}
    (hB : ∀ (n : ℤ) (v : MC G k ℓ), n ≠ 0 → n • v ∈ boundaries G k ℓ → v ∈ boundaries G k ℓ) :
    ∀ (n : ℤ) (h : MH G k ℓ), n ≠ 0 → n • h = 0 → h = 0 := by
  intro n h hn hh
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hh
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact hB n _ hn (by simpa using hh)

theorem sat_of_zero {k ℓ : ℕ} (h0 : ∀ x, bdry G k ℓ x = 0) :
    ∀ (n : ℤ) (v : MC G k ℓ), n ≠ 0 → n • v ∈ boundaries G k ℓ → v ∈ boundaries G k ℓ := by
  intro n v hn hv
  obtain ⟨x, hx⟩ := hv
  rw [h0] at hx
  have : v = 0 := by
    rcases smul_eq_zero.1 hx.symm with h | h
    · exact absurd h hn
    · exact h
  subst this
  exact Submodule.zero_mem _

/-- A linear map sending each basis vector to `0` or to minus a basis vector has saturated range. -/
theorem sat_of_basis {α β : Type} (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (hf : ∀ a, f (Finsupp.single a 1) = 0 ∨ ∃ b, f (Finsupp.single a 1) = -Finsupp.single b 1) :
    ∀ (n : ℤ) (v : β →₀ ℤ), n ≠ 0 → n • v ∈ LinearMap.range f → v ∈ LinearMap.range f := by
  set S : Set β := {b | ∃ a, f (Finsupp.single a 1) = -Finsupp.single b 1}
  have h1 : ∀ x, f x ∈ Finsupp.supported ℤ ℤ S := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single a c =>
      rw [← Finsupp.smul_single_one, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases hf a with h | ⟨b, hb⟩
      · rw [h]; exact Submodule.zero_mem _
      · rw [hb]; exact Submodule.neg_mem _ (Finsupp.single_mem_supported ℤ 1 ⟨a, hb⟩)
  have h2 : Finsupp.supported ℤ ℤ S ≤ LinearMap.range f := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨b, ⟨a, ha⟩, rfl⟩
    exact ⟨-Finsupp.single a 1, by rw [map_neg, ha, neg_neg]⟩
  intro n v hn hv
  obtain ⟨x, hx⟩ := hv
  have hs := h1 x
  rw [hx, Finsupp.mem_supported, Finsupp.support_smul_eq hn] at hs
  exact h2 ((Finsupp.mem_supported ℤ v).2 hs)

theorem filter_one :
    (Finset.univ.filter fun j : Fin (1 + 2) => 0 < j.val ∧ j.val < 1 + 1) = {1} := by decide

theorem filter_zero :
    (Finset.univ.filter fun j : Fin (0 + 2) => 0 < j.val ∧ j.val < 0 + 1) = ∅ := by decide

theorem torsionfree (k ℓ : ℕ) (h : ℓ ≤ k ∨ k ≤ 1) :
    ∀ (n : ℤ) (x : MH G k ℓ), n ≠ 0 → n • x = 0 → x = 0 := by
  apply torsionfree_of_sat
  rcases h with h | h
  · apply sat_of_zero
    intro x
    haveI := mc_subsingleton G (k := k + 1) (ℓ := ℓ) (by omega)
    rw [Subsingleton.elim x 0, map_zero]
  · interval_cases k
    · apply sat_of_zero
      intro x
      have : (fun t => ∑ j ∈ Finset.univ.filter (fun j : Fin (0 + 2) => 0 < j.val ∧ j.val < 0 + 1),
          ((-1 : ℤ) ^ j.val) • face G 0 ℓ j t) = 0 := by
        funext t; rw [filter_zero, Finset.sum_empty]; rfl
      unfold bdry
      rw [this]
      simp
    · apply sat_of_basis
      intro a
      unfold bdry
      rw [Finsupp.linearCombination_single, one_smul, filter_one, Finset.sum_singleton]
      unfold face
      split_ifs with hv
      · right; exact ⟨⟨_, hv⟩, by simp⟩
      · left; simp

end K1_arxiv_2604_03718

open K1_arxiv_2604_03718 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_03718_c2.main := by
  intro d m A k ℓ
  refine ⟨fun h => ?_, fun h => torsionfree _ k ℓ h⟩
  haveI := mc_subsingleton (OMA.S_arxiv_2604_03718_c2.topeGraph A) h
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a b]
