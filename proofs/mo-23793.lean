import OMAStatements.S_mo_23793
import Mathlib
-- Credit: @pankajarm

namespace X199w6B

open OMA.S_mo_23793

theorem iterZ_succ {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (n : ℤ) (x : X) :
    iterZ D (n + 1) x = D (iterZ D n x) := by
  rcases n with n | n
  · show D^[n+1] x = D (D^[n] x)
    exact Function.iterate_succ_apply' _ _ _
  · rcases n with _ | k
    · show iterZ D 0 x = D (D.symm^[1] x)
      simp [iterZ]
    · have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h]
      show D.symm^[k+1] x = D (D.symm^[k + 1 + 1] x)
      rw [Function.iterate_succ_apply' _ (k+1)]
      simp

theorem image_orbit {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (x : X) :
    D '' orbit D x = orbit D x := by
  ext y
  constructor
  · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, iterZ_succ D n x⟩
  · rintro ⟨n, rfl⟩
    refine ⟨iterZ D (n - 1) x, ⟨n - 1, rfl⟩, ?_⟩
    have := iterZ_succ D (n - 1) x
    simp only [sub_add_cancel] at this
    exact this.symm

theorem orbit_sub {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (F : Set X)
    (hF : D '' F = F) (x : X) (hx : x ∈ F) : orbit D x ⊆ F := by
  have h1 : ∀ y ∈ F, D y ∈ F := fun y hy => hF ▸ ⟨y, hy, rfl⟩
  have h2 : ∀ y ∈ F, D.symm y ∈ F := by
    intro y hy
    rw [← hF] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  rintro _ ⟨n, rfl⟩
  show iterZ D n x ∈ F
  induction n using Int.induction_on with
  | zero => simpa [iterZ] using hx
  | succ k ih =>
    rw [iterZ_succ]; exact h1 _ ih
  | pred k ih =>
    have := iterZ_succ D (-(k:ℤ) - 1) x
    simp only [sub_add_cancel] at this
    have e : iterZ D (-(k:ℤ) - 1) x = D.symm (iterZ D (-(k:ℤ)) x) := by
      rw [this]; simp
    rw [e]; exact h2 _ ih

end X199w6B

theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  have part1 : ((∀ F : Set X, IsClosed F → D '' F = F → F = ∅ ∨ F = Set.univ) ↔
        ∀ x : X, Dense (OMA.S_mo_23793.orbit D x)) := by
    constructor
    · intro hmin x
      have hc := hmin (closure (OMA.S_mo_23793.orbit D x)) isClosed_closure
        (by rw [Homeomorph.image_closure, X199w6B.image_orbit])
      rcases hc with h | h
      · exfalso
        have : x ∈ closure (OMA.S_mo_23793.orbit D x) :=
          subset_closure ⟨0, by simp [OMA.S_mo_23793.iterZ]⟩
        rw [h] at this; exact this
      · exact dense_iff_closure_eq.mpr h
    · intro hd F hF hinv
      rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Or.inl h
      · right
        have := (hd x).closure_eq
        have hs := closure_minimal (X199w6B.orbit_sub D F hinv x hx) hF
        rw [this] at hs
        exact Set.eq_univ_of_univ_subset hs
  refine ⟨part1, ?_⟩
  intro hmin Y _ _ f hf hinv x y
  have hc := hmin (f ⁻¹' {f x}) (isClosed_singleton.preimage hf) (by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
      rw [hinv, hw]
    · intro hz
      refine ⟨D.symm z, ?_, by simp⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      rw [← hz, ← hinv (D.symm z)]; simp)
  rcases hc with h | h
  · exfalso
    have : x ∈ f ⁻¹' {f x} := rfl
    rw [h] at this; exact this
  · have : y ∈ f ⁻¹' {f x} := by rw [h]; trivial
    exact this.symm
