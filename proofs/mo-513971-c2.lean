import OMAStatements.S_mo_513971_c2
import Mathlib

namespace W4a513971

open OMA.S_mo_513971_c2

variable {n : ℕ}

/-- The weight that both sorts decrease. -/
def W (A : Fin n → Fin n → Bool) : ℕ := ∑ i : Fin n, 2 ^ (n - 1 - (i : ℕ)) * rowVal A i

theorem W_transpose (A : Fin n → Fin n → Bool) : W (fun a b => A b a) = W A := by
  unfold W rowVal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem rowVal_R (A : Fin n → Fin n → Bool) : rowVal (R A) = rowVal A ∘ Tuple.sort (rowVal A) := rfl

theorem R_of_mono {A : Fin n → Fin n → Bool} (h : Monotone (rowVal A)) : R A = A := by
  unfold R
  rw [Tuple.sort_eq_refl_iff_monotone.mpr h]
  rfl

theorem R_R (A : Fin n → Fin n → Bool) : R (R A) = R A :=
  R_of_mono (by rw [rowVal_R]; exact Tuple.monotone_sort _)

theorem C_C (A : Fin n → Fin n → Bool) : C (C A) = C A := by
  funext i j
  exact congrFun (congrFun (R_R (fun a b => A b a)) j) i

theorem W_R_lt {A : Fin n → Fin n → Bool} (h : R A ≠ A) : W (R A) < W A := by
  let f : Fin n → ℕ := fun i => 2 ^ (n - 1 - (i : ℕ))
  have hf : StrictAnti f := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    exact Nat.pow_lt_pow_right (by norm_num) (by have := j.isLt; omega)
  let g : Fin n → ℕ := rowVal (R A)
  have hg : Monotone g := by
    change Monotone (rowVal (R A))
    rw [rowVal_R]; exact Tuple.monotone_sort _
  have hav : Antivary f g := by
    intro i j hij
    exact hf.antitone (le_of_lt (hg.reflect_lt hij))
  let σ : Equiv.Perm (Fin n) := (Tuple.sort (rowVal A))⁻¹
  have hA : rowVal A = g ∘ σ := by
    funext i
    change _ = rowVal (R A) _
    rw [rowVal_R]
    simp [σ]
  have key := (hav.sum_mul_lt_sum_mul_comp_perm_iff (σ := σ)).mpr (by
    rw [← hA]
    intro hcon
    apply h
    apply R_of_mono
    intro i j hij
    by_contra hlt
    have h1 := hcon (not_le.mp hlt)
    have h2 := hf.le_iff_ge.mp h1
    have h3 : i = j := le_antisymm hij h2
    exact hlt (by rw [h3]))
  calc W (R A) = ∑ i, f i * g i := rfl
    _ < ∑ i, f i * g (σ i) := key
    _ = W A := Finset.sum_congr rfl fun i _ => by rw [congrFun hA i]; rfl

theorem W_C_lt {A : Fin n → Fin n → Bool} (h : C A ≠ A) : W (C A) < W A := by
  have h' : R (fun a b => A b a) ≠ fun a b => A b a := by
    intro hc
    apply h
    funext i j
    exact congrFun (congrFun hc j) i
  calc W (C A) = W (R fun a b => A b a) := W_transpose (R fun a b => A b a)
    _ < W (fun a b => A b a) := W_R_lt h'
    _ = W A := W_transpose A

theorem step {A : Fin n → Fin n → Bool} {t : ℕ} (ht : 1 ≤ t) (h : ¬ Stable (iter A t)) :
    W (iter A (t + 1)) < W (iter A t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  by_cases hs : s % 2 = 0
  · have e1 : iter A (s + 1) = R (iter A s) := by simp [iter, hs]
    have e2 : iter A (s + 1 + 1) = C (iter A (s + 1)) := by
      rw [iter]; rw [if_neg (by omega)]
    rw [e2]
    refine W_C_lt fun hc => h ⟨?_, hc⟩
    rw [e1, R_R]
  · have e1 : iter A (s + 1) = C (iter A s) := by simp [iter, hs]
    have e2 : iter A (s + 1 + 1) = R (iter A (s + 1)) := by
      rw [iter]; rw [if_pos (by omega)]
    rw [e2]
    refine W_R_lt fun hc => h ⟨hc, ?_⟩
    rw [e1, C_C]

theorem geom (n : ℕ) : ∑ i : Fin n, 2 ^ (n - 1 - (i : ℕ)) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (n - 1 - i)) n, Finset.sum_range_reflect (fun i => 2 ^ i) n,
    Nat.geomSum_eq le_rfl]
  simp

theorem W_le (A : Fin n → Fin n → Bool) : W A ≤ (2 ^ n - 1) * (2 ^ n - 1) := by
  have h1 : ∀ i, rowVal A i ≤ 2 ^ n - 1 := by
    intro i
    rw [← geom n]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> simp
  calc W A ≤ ∑ i : Fin n, 2 ^ (n - 1 - (i : ℕ)) * (2 ^ n - 1) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h1 i)
    _ = _ := by rw [← Finset.sum_mul, geom]

theorem exists_stable (A : Fin n → Fin n → Bool) : ∃ t, 1 ≤ t ∧ t ≤ 4 ^ n ∧ Stable (iter A t) := by
  have main : ∀ t, (∃ s, 1 ≤ s ∧ s ≤ t ∧ Stable (iter A s)) ∨ W (iter A (t + 1)) + t ≤ W (iter A 1) := by
    intro t
    induction t with
    | zero => exact Or.inr le_rfl
    | succ t ih =>
      rcases ih with ⟨s, h1, h2, h3⟩ | ih
      · exact Or.inl ⟨s, h1, h2.trans (Nat.le_succ t), h3⟩
      · by_cases hs : Stable (iter A (t + 1))
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hs⟩
        · have := step (by omega) hs
          exact Or.inr (by omega)
  rcases main (W (iter A 1) + 1) with ⟨s, h1, h2, h3⟩ | h
  · refine ⟨s, h1, h2.trans ?_, h3⟩
    have hW := W_le (iter A 1)
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [e]
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ n = q + 1 := ⟨2 ^ n - 1, by omega⟩
    rw [hq] at hW ⊢
    simp only [Nat.add_sub_cancel] at hW
    nlinarith
  · omega

theorem T_bounds (A : Fin n → Fin n → Bool) : 1 ≤ T A ∧ T A ≤ 4 ^ n := by
  obtain ⟨t, h1, h2, h3⟩ := exists_stable A
  exact ⟨(Nat.sInf_mem (s := {t | 1 ≤ t ∧ Stable (iter A t)}) ⟨t, h1, h3⟩).1,
    (Nat.sInf_le (show t ∈ {t | 1 ≤ t ∧ Stable (iter A t)} from ⟨h1, h3⟩)).trans h2⟩

/-- The row sort for two rows, written without a sorting routine. -/
def R2 (A : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool :=
  if rowVal A 0 ≤ rowVal A 1 then A else fun i => A (Equiv.swap 0 1 i)

def C2 (A : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool := fun i j => R2 (fun a b => A b a) j i

theorem R_two (A : Fin 2 → Fin 2 → Bool) : R A = R2 A := by
  unfold R2
  split_ifs with h
  · apply R_of_mono
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact absurd hij (by decide)
    · exact le_rfl
  · have hp : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases hp (Tuple.sort (rowVal A)) with h1 | h1
    · exact absurd (Tuple.sort_eq_refl_iff_monotone.mp h1 (show (0 : Fin 2) ≤ 1 by decide)) h
    · unfold R
      rw [h1]

theorem C_two (A : Fin 2 → Fin 2 → Bool) : C A = C2 A := by
  unfold C C2
  rw [R_two]

/-- Stability after the first step, in the explicit form. -/
def S1 (A : Fin 2 → Fin 2 → Bool) : Prop := R2 (R2 A) = R2 A ∧ C2 (R2 A) = R2 A

instance (A : Fin 2 → Fin 2 → Bool) : Decidable (S1 A) := by unfold S1; infer_instance

theorem stable_one (A : Fin 2 → Fin 2 → Bool) : Stable (iter A 1) ↔ S1 A := by
  change (R (R A) = R A ∧ C (R A) = R A) ↔ _
  rw [R_two, C_two, R_two]
  rfl

theorem stable_two (A : Fin 2 → Fin 2 → Bool) : Stable (iter A 2) := by
  change R (C (R A)) = C (R A) ∧ C (C (R A)) = C (R A)
  refine ⟨?_, C_C _⟩
  rw [R_two A, C_two, R_two]
  revert A
  decide +kernel

theorem T_two (A : Fin 2 → Fin 2 → Bool) : T A = if S1 A then 1 else 2 := by
  split_ifs with h
  · exact le_antisymm (Nat.sInf_le ⟨le_rfl, (stable_one A).mpr h⟩) (T_bounds A).1
  · refine le_antisymm (Nat.sInf_le ⟨by norm_num, stable_two A⟩) ?_
    have h1 := (T_bounds A).1
    have hm := (Nat.sInf_mem (s := {t | 1 ≤ t ∧ Stable (iter A t)}) ⟨2, by norm_num, stable_two A⟩).2
    by_contra hlt
    have h2 : T A = 1 := by omega
    change Stable (iter A (T A)) at hm
    rw [h2] at hm
    exact h ((stable_one A).mp hm)

theorem sum_two : ∑ A : Fin 2 → Fin 2 → Bool, (if S1 A then 1 else 2) = 21 := by
  decide +kernel

end W4a513971

open W4a513971 OMA.S_mo_513971_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_513971_c2.main := by
  refine ⟨fun n A => exists_stable A, ?_, ?_⟩
  · intro n
    have hcard : (Finset.univ : Finset (Fin n → Fin n → Bool)).card = 2 ^ (n ^ 2) := by
      simp [← pow_mul, sq]
    have hpos : (0 : ℚ) < 2 ^ (n ^ 2) := by positivity
    unfold mean
    constructor
    · rw [le_div_iff₀ hpos, one_mul]
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n → Fin n → Bool)) (fun A => (T A : ℚ)) 1
        fun A _ => by exact_mod_cast (T_bounds A).1
      rw [hcard] at this
      simpa using this
    · rw [div_le_iff₀ hpos]
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n → Fin n → Bool)) (fun A => (T A : ℚ)) (4 ^ n)
        fun A _ => by exact_mod_cast (T_bounds A).2
      rw [hcard] at this
      simpa [mul_comm] using this
  · unfold mean
    have : ∑ A : Fin 2 → Fin 2 → Bool, (T A : ℚ) = 21 := by
      rw [← Nat.cast_sum, Finset.sum_congr rfl fun A _ => T_two A, sum_two]
      norm_num
    rw [this]
    norm_num
