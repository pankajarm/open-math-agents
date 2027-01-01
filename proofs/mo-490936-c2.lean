import OMAStatements.S_mo_490936_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_mo_490936_c2

theorem OMA.solution : type_of% @OMA.S_mo_490936_c2.main := by
  intro X U K G _ _ _ R χ s V _ d mul deriv a k hk ha hk₀ hk₁
  have product {i j} {f g : U → K} (hf : f ∈ weight R χ i) (hg : g ∈ weight R χ j) :
      f * g ∈ weight R χ (i+j) := by
    refine ⟨mul f hf.1 g hg.1, fun b u => ?_⟩
    simp only [Pi.mul_apply, hf.2, hg.2, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  have step {i j} (hi : separates s d (weight R χ i)) (hj : generated s (weight R χ j)) :
      separates s d (weight R χ (i+j)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨f, hf, hf'⟩ := hi.1 x
      obtain ⟨g, hg, hg'⟩ := hj x
      exact ⟨f*g, product hf hg, mul_ne_zero hf' hg'⟩
    · intro x y hxy
      obtain ⟨f, hf, hfx, hfy⟩ := hi.2.1 x y hxy
      obtain ⟨g, hg, hgy⟩ := hj y
      exact ⟨f*g, product hf hg, by simp [hfx], mul_ne_zero hfy hgy⟩
    · intro x v hv
      obtain ⟨f, hf, hfx, hdf⟩ := hi.2.2 x v hv
      obtain ⟨g, hg, hgx⟩ := hj x
      refine ⟨f*g, product hf hg, by simp [hfx], ?_⟩
      rw [deriv x v f hf.1 g hg.1, hfx, zero_mul, add_zero]
      exact mul_ne_zero hdf hgx
  have build (q r : ℕ) (h : r ≤ q) : separates s d (weight R χ (a + q*k + r)) := by
    induction q generalizing r with
    | zero =>
      have : r = 0 := by omega
      simpa [this] using ha
    | succ q ih =>
      rw [Nat.succ_mul]
      cases r with
      | zero =>
        rw [show a + (q*k + k) + 0 = (a + q*k + 0) + k by omega]
        exact step (ih 0 (Nat.zero_le q)) hk₀
      | succ r =>
        rw [show a + (q*k + k) + (r+1) = (a + q*k + r) + (k+1) by omega]
        exact step (ih r (by omega)) hk₁
  intro m hm
  have hq : k - 1 ≤ (m-a)/k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  have hr := Nat.mod_lt (m-a) hk
  have eq := Nat.div_add_mod (m-a) k
  rw [Nat.mul_comm] at eq
  have e : a + (m-a)/k*k + (m-a)%k = m := by omega
  exact e ▸ build ((m-a)/k) ((m-a)%k) (by omega)
