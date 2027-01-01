import OMAStatements.S_mo_90563_c2
import Mathlib

namespace FermatH1Aux

open OMA.S_mo_90563_c2

lemma fiber_card (N s : ℕ) (hs : s ∈ Finset.Icc 1 (N - 1)) :
    ((Finset.Icc 1 (N - 1)).filter (fun r => r + s ≠ N)).card = N - 2 := by
  rw [Finset.mem_Icc] at hs
  have h : (Finset.Icc 1 (N - 1)).filter (fun r => r + s ≠ N) = (Finset.Icc 1 (N - 1)).erase (N - s) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · intro h; omega
    · intro h; omega
  rw [h, Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc]
  omega

lemma sum_idx {M : Type} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ∑ p ∈ Idx N, g p.2 = ∑ s ∈ Finset.Icc 1 (N - 1), (N - 2) • g s := by
  unfold Idx
  rw [Finset.sum_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const, fiber_card N s hs]

lemma fixed_z (K : Type) [Field K] (N : ℕ) (hN : 0 < N) (ζ : K) (hζ1 : ζ ≠ 1)
    (v : Fin 3 → K) (hv : v ≠ 0) (hc : OnCurve N v) (hf : Fixed ζ v) : v 2 ≠ 0 := by
  intro hz
  obtain ⟨c, _, e0, e1, _⟩ := hf
  unfold OnCurve at hc
  rw [hz, zero_pow hN.ne'] at hc
  have h1 : v 0 = 0 → v 1 = 0 := by
    intro h0
    rw [h0, zero_pow hN.ne', zero_add] at hc
    exact pow_eq_zero_iff hN.ne' |>.1 hc
  have h0 : v 0 = 0 := by
    by_contra h0
    have hcz : ζ = c := mul_right_cancel₀ h0 e0
    have hv1 : v 1 = 0 := by
      rw [← hcz] at e1
      have : (1 - ζ) * v 1 = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm hζ1
      · exact h
    rw [hv1, zero_pow hN.ne', add_zero] at hc
    exact h0 (pow_eq_zero_iff hN.ne' |>.1 hc)
  apply hv
  funext i
  fin_cases i
  · exact h0
  · exact h1 h0
  · exact hz

lemma fixed_set (K : Type) [Field K] (N : ℕ) (hN : 0 < N) (ζ : K) (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    {v : Fin 3 → K | v 2 = 1 ∧ OnCurve N v ∧ Fixed ζ v} =
      (fun x : K => ![x, 0, 1]) '' ↑(Polynomial.nthRootsFinset N (1 : K)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Polynomial.mem_nthRootsFinset hN]
  constructor
  · rintro ⟨h2, hc, c, _, _, e1, e2⟩
    rw [h2, mul_one, mul_one] at e2
    have hv1 : v 1 = 0 := by
      rw [← e2] at e1
      have : (1 - ζ) * v 1 = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm hζ1
      · exact h
    refine ⟨v 0, ?_, ?_⟩
    · unfold OnCurve at hc
      rw [hv1, h2, zero_pow hN.ne', add_zero, one_pow] at hc
      exact hc
    · funext i
      fin_cases i
      · rfl
      · simp [hv1]
      · simp [h2]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simp, ?_, ζ, hζ0, by simp, by simp, by simp⟩
    unfold OnCurve
    simp [hx, zero_pow hN.ne']

end FermatH1Aux

open OMA.S_mo_90563_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_90563_c2.main := by
  intro K _ N ζ hN hζ
  have hN0 : 0 < N := by omega
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  refine ⟨?_, ?_, ?_, fun v hv hc hf => FermatH1Aux.fixed_z K N hN0 ζ hζ1 v hv hc hf, ?_⟩
  · have h := FermatH1Aux.sum_idx N (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h
    rw [h, show N - 1 + 1 - 1 = N - 1 by omega]
  · intro s hs
    rw [Finset.card_filter]
    have h : ∑ p ∈ Idx N, (if p.2 = s then (1 : ℕ) else 0)
        = ∑ t ∈ Finset.Icc 1 (N - 1), (N - 2) • (if t = s then (1 : ℕ) else 0) :=
      FermatH1Aux.sum_idx N (fun t => if t = s then (1 : ℕ) else 0)
    rw [h]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 (N - 1)) s (fun _ => N - 2), if_pos hs]
  · rw [FermatH1Aux.sum_idx N (fun t => ζ ^ t)]
    have hgeom := hζ.geom_sum_eq_zero (by omega : 1 < N)
    have hsplit : ∑ i ∈ Finset.range N, ζ ^ i = 1 + ∑ s ∈ Finset.Icc 1 (N - 1), ζ ^ s := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero]
      congr 1
    rw [← Finset.smul_sum]
    have hs : ∑ s ∈ Finset.Icc 1 (N - 1), ζ ^ s = -1 := by
      rw [hsplit] at hgeom; linear_combination hgeom
    rw [hs, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [FermatH1Aux.fixed_set K N hN0 ζ hζ0 hζ1, Set.ncard_image_of_injective,
      Set.ncard_coe_finset, hζ.card_nthRootsFinset]
    intro x y h
    have := congrFun h 0
    simpa using this
