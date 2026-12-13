import OMAStatements.S_mo_153729
import Mathlib
-- Credit: @pankajarm
namespace X198w2B

theorem part1 (R : Type*) [Ring R] (ι : Type*)
      (A B C : Type*)
      [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
      (Function.Injective f → Function.Injective (Finsupp.mapRange.linearMap (α := ι) f)) ∧
      (Function.Surjective g → Function.Surjective (Finsupp.mapRange.linearMap (α := ι) g)) ∧
      (LinearMap.ker g = LinearMap.range f →
        LinearMap.ker (Finsupp.mapRange.linearMap (α := ι) g) =
          LinearMap.range (Finsupp.mapRange.linearMap (α := ι) f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hf x y hxy
    ext i
    apply hf
    have := DFunLike.congr_fun hxy i
    simpa using this
  · intro hg y
    have : y ∈ LinearMap.range (Finsupp.mapRange.linearMap (α := ι) g) := by
      induction y using Finsupp.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add p q hp hq => exact Submodule.add_mem _ hp hq
      | single i c =>
        obtain ⟨b, rfl⟩ := hg c
        exact ⟨Finsupp.single i b, by simp⟩
    exact this
  · intro hex
    apply le_antisymm
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      rw [← Finsupp.sum_single y]
      apply Submodule.finsuppSum_mem
      intro i _
      have hyi : y i ∈ LinearMap.ker g := by
        have := DFunLike.congr_fun hy i
        simpa using this
      rw [hex] at hyi
      obtain ⟨a, ha⟩ := hyi
      exact ⟨Finsupp.single i a, by simp [ha]⟩
    · rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      ext i
      have h0 : g (f (x i)) = 0 := by
        have : f (x i) ∈ LinearMap.ker g := by rw [hex]; exact ⟨x i, rfl⟩
        exact this
      simp [h0]

theorem telescope (r : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * ((r j : ℤ) + r (j + 1)) =
      r 0 - (-1 : ℤ) ^ m * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem part2 (k : Type*) [Field k] (n : ℕ)
      (V : Fin (n + 1) → Type*)
      [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, FiniteDimensional k (V j)]
      (M : Type*) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      (d : ∀ j : Fin n, V j.succ →ₗ[k] V j.castSucc)
      (ε : V 0 →ₗ[k] M)
      (hε : Function.Surjective ε)
      (h0 : ∀ _ : n = 0, Function.Injective ε)
      (hlast : ∀ (j : Fin n), j.1 + 1 = n → Function.Injective (d j))
      (hfirst : ∀ (hpos : 0 < n), LinearMap.ker ε = LinearMap.range (d ⟨0, hpos⟩))
      (hmid : ∀ (j : Fin n) (hj : j.1 + 1 < n),
        LinearMap.ker (d j) = LinearMap.range (d ⟨j.1 + 1, hj⟩)) :
      (Module.finrank k M : ℤ) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * (Module.finrank k (V j) : ℤ) := by
  let r : ℕ → ℕ := fun j => match j with
    | 0 => Module.finrank k M
    | j + 1 => if h : j < n then Module.finrank k (LinearMap.range (d ⟨j, h⟩)) else 0
  have hr0 : r 0 = Module.finrank k M := rfl
  have hrs : ∀ i : Fin n, r (i.1 + 1) = Module.finrank k (LinearMap.range (d i)) := by
    intro i
    show (if h : i.1 < n then Module.finrank k (LinearMap.range (d ⟨i.1, h⟩)) else 0) = _
    rw [dif_pos i.2]
  have hrn : r (n + 1) = 0 := by
    show (if h : n < n then Module.finrank k (LinearMap.range (d ⟨n, h⟩)) else 0) = 0
    rw [dif_neg (lt_irrefl n)]
  have hV0 : Module.finrank k (V 0) = r 0 + r 1 := by
    rw [← LinearMap.finrank_range_add_finrank_ker ε, LinearMap.range_eq_top.mpr hε,
      finrank_top, hr0]
    congr 1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [LinearMap.ker_eq_bot.mpr (h0 hn), finrank_bot]
      show 0 = (if h : 0 < n then Module.finrank k (LinearMap.range (d ⟨0, h⟩)) else 0)
      rw [dif_neg (by omega)]
    · rw [hfirst hn]
      show _ = (if h : 0 < n then Module.finrank k (LinearMap.range (d ⟨0, h⟩)) else 0)
      rw [dif_pos hn]
      rfl
  have hVs : ∀ i : Fin n, Module.finrank k (V i.succ) = r (i.1 + 1) + r (i.1 + 2) := by
    intro i
    rw [← LinearMap.finrank_range_add_finrank_ker (d i), hrs i]
    congr 1
    by_cases hj : i.1 + 1 < n
    · rw [hmid i hj]
      show _ = (if h : i.1 + 1 < n then
        Module.finrank k (LinearMap.range (d ⟨i.1 + 1, h⟩)) else 0)
      rw [dif_pos hj]
      rfl
    · rw [LinearMap.ker_eq_bot.mpr (hlast i (by omega)), finrank_bot]
      show 0 = (if h : i.1 + 1 < n then
        Module.finrank k (LinearMap.range (d ⟨i.1 + 1, h⟩)) else 0)
      rw [dif_neg hj]
  have hsum : ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * (Module.finrank k (V j) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * ((r j : ℤ) + r (j + 1)) := by
    rw [Fin.sum_univ_succ, Finset.sum_range_succ']
    have e2 : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * (Module.finrank k (V i.succ) : ℤ) =
        ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + 1) * ((r ((i : ℕ) + 1) : ℤ) + r ((i : ℕ) + 1 + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hVs i]
      simp
    rw [e2, Fin.sum_univ_eq_sum_range
      (fun i => (-1 : ℤ) ^ (i + 1) * ((r (i + 1) : ℤ) + r (i + 1 + 1))), hV0]
    simp only [Fin.val_zero, pow_zero, one_mul, zero_add, Nat.cast_add]
    ring
  rw [hsum, telescope, hrn, hr0]
  simp

end X198w2B

open X198w2B in
theorem OMA.solution : type_of% @OMA.S_mo_153729.main :=
  ⟨fun R _ ι A B C _ _ _ _ _ _ f g => part1 R ι A B C f g,
   fun k _ n V _ _ _ M _ _ _ d ε => part2 k n V M d ε⟩
