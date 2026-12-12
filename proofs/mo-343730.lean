import OMAStatements.S_mo_343730
import Mathlib
-- Credit: @pankajarm
namespace OMA.X175A

open OMA.S_mo_343730

theorem sumNat_eq (f : Nat → Nat) (n : Nat) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

theorem ppc_succ (m r k : Nat) : polyPowCoeff m (r + 1) k =
    ∑ j ∈ Finset.range m, (if j ≤ k then polyPowCoeff m r (k - j) else 0) := by
  rw [polyPowCoeff, sumNat_eq]

theorem ppc_vanish (m : Nat) : ∀ r k, r * (m - 1) < k → polyPowCoeff m r k = 0 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [polyPowCoeff]
    rw [if_neg (by omega)]
  | succ r ih =>
    intro k hk
    rw [ppc_succ]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with h
    · apply ih
      rw [Nat.succ_mul] at hk
      omega
    · rfl

theorem sum_shift (g : Nat → Nat) (j : Nat) : ∀ N : Nat,
    ∑ k ∈ Finset.range N, (if j ≤ k then g (k - j) else 0) =
      ∑ i ∈ Finset.range (N - j), g i := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : j ≤ N
    · rw [if_pos h, show N + 1 - j = (N - j) + 1 by omega, Finset.sum_range_succ]
    · rw [if_neg h, show N + 1 - j = N - j by omega, add_zero]

theorem ppc_total (m : Nat) : ∀ r N, r * (m - 1) < N →
    ∑ k ∈ Finset.range N, polyPowCoeff m r k = m ^ r := by
  intro r
  induction r with
  | zero =>
    intro N hN
    simp only [polyPowCoeff, pow_zero]
    rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => 1)]
    rw [if_pos (Finset.mem_range.mpr (by omega))]
  | succ r ih =>
    intro N hN
    simp only [ppc_succ]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range m,
        ∑ k ∈ Finset.range N, (if j ≤ k then polyPowCoeff m r (k - j) else 0) = m ^ r := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [sum_shift]
      apply ih
      rw [Nat.succ_mul] at hN
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ,
      mul_comm]

theorem ppc_symm (m : Nat) (hm : 1 ≤ m) : ∀ r k, k ≤ r * (m - 1) →
    polyPowCoeff m r k = polyPowCoeff m r (r * (m - 1) - k) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simp
  | succ r ih =>
    intro k hk
    have hK : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := Nat.succ_mul r (m - 1)
    rw [hK] at hk ⊢
    generalize hn : r * (m - 1) = n at ih hk
    rw [ppc_succ, ppc_succ]
    conv_rhs => rw [← Finset.sum_range_reflect _ m]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h1 : j ≤ k
    · by_cases h2 : k - j ≤ n
      · rw [if_pos h1, if_pos (by omega), ih (k - j) h2]
        congr 1
        omega
      · rw [if_pos h1, if_neg (by omega), ppc_vanish m r (k - j) (by omega)]
    · rw [if_neg h1, if_pos (by omega), ppc_vanish m r _ (by omega)]

theorem comp3_comp3 (a : Fin 3) : comp3 (comp3 a) = a := by
  revert a; decide

theorem compMono_inj (m m0 : Mono4) : compMono m = compMono m0 ↔ m = m0 := by
  constructor
  · intro h
    have := congrArg compMono h
    obtain ⟨a, b, c, d⟩ := m
    obtain ⟨a', b', c', d'⟩ := m0
    simpa [compMono, comp3_comp3] using this
  · intro h; rw [h]

theorem socle_eq {K : Type} [CommRing K] (f g : Mono4 → K) :
    soclePairing f g = ∑ m : Mono4, f m * g (compMono m) := by
  simp only [soclePairing, sumFin3, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

theorem part3b (K : Type) [CommRing K] (f : Mono4 → K)
    (hf : ∀ m : Mono4, monoDeg m ≠ 4 → f m = 0) (hne : ∃ m₀ : Mono4, f m₀ ≠ 0) :
    ∃ g : Mono4 → K, (∀ m : Mono4, monoDeg m ≠ 4 → g m = 0) ∧ soclePairing f g ≠ 0 := by
  classical
  obtain ⟨m0, hm0⟩ := hne
  have hdeg : monoDeg m0 = 4 := by
    by_contra h; exact hm0 (hf m0 h)
  refine ⟨fun m => if m = compMono m0 then 1 else 0, ?_, ?_⟩
  · intro m hm
    dsimp only
    rw [if_neg]
    rintro rfl
    apply hm
    obtain ⟨a, b, c, d⟩ := m0
    simp only [monoDeg, compMono, comp3] at hdeg ⊢
    omega
  · rw [socle_eq]
    simp only [compMono_inj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ m0 f, if_pos (Finset.mem_univ _)]
    exact hm0

theorem part1a (d : Int) (hd : d ≥ 2) :
    lineLatticePair d (1, 0) (1, 0) = d ∧
        lineLatticePair d (1, 0) (0, 1) = 1 ∧
        lineLatticePair d (0, 1) (0, 1) = 2 - d ∧
        lineLatticePair d (1, 0) (1, 0) * lineLatticePair d (0, 1) (0, 1) -
          lineLatticePair d (1, 0) (0, 1) * lineLatticePair d (1, 0) (0, 1) =
            -((d - 1) * (d - 1)) ∧
        lineLatticePair d (1, 0) (-1, d) = 0 ∧
        lineLatticePair d (-1, d) (-1, d) = -(d * ((d - 1) * (d - 1))) ∧
        (∀ a b : Int,
          (∀ w : Int × Int, lineLatticePair d (a, b) w = 0) → a = 0 ∧ b = 0) := by
  simp only [lineLatticePair]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
  intro a b h
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  simp only at h1 h2
  have h3 : a * ((d - 1) * (d - 1)) = 0 := by linear_combination h2 - (2 - d) * h1
  have h4 : (d - 1) * (d - 1) ≠ 0 := by
    have : d - 1 ≠ 0 := by omega
    exact mul_ne_zero this this
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · exact h5
    · exact absurd h5 h4
  subst ha
  constructor
  · rfl
  · linarith

theorem part2gen (d : Nat) (hd : d ≥ 2) :
    (∀ k : Nat, k > 4 * (d - 2) → jacDim d k = 0) ∧
       sumNat (fun k => jacDim d k) (4 * (d - 2) + 1) = (d - 1) ^ 4 ∧
       (∀ k : Nat, k ≤ 4 * (d - 2) → jacDim d k = jacDim d (4 * (d - 2) - k)) := by
  have he : 4 * (d - 2) = 4 * (d - 1 - 1) := by congr 1
  simp only [jacDim]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact ppc_vanish (d - 1) 4 k hk
  · rw [sumNat_eq]
    exact ppc_total (d - 1) 4 _ (by omega)
  · intro k hk
    exact ppc_symm (d - 1) (by omega) 4 k hk

end OMA.X175A

theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨fun d hd => OMA.X175A.part1a d hd, by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      fun d hd => OMA.X175A.part2gen d hd⟩,
    ⟨fun T V11 V02 ivhs z02 hw v γ => hw _, fun K _ f hf hne => OMA.X175A.part3b K f hf hne⟩, ?_⟩
  intro K _ f₂ g₂ F₃
  constructor
  · intro z w; simp
  · intro t z w; simp
