import OMAStatements.S_oeis_a383165_c2
import Mathlib

/-! Peter Bala's conjecture, with first Lean proof #45501 and the finite-state
argument of shortening #52653. The cutoff below works for every column of the
first-kind Stirling triangle, and the period works for every output weight. -/

namespace C2a383165.StirlingTransform
open Nat Finset

/-- After each block of m rows, one more low column vanishes modulo m. -/
theorem cutoff {m : ℕ} (hm : 0 < m) (r k : ℕ) (hk : r*m < k) :
    (stirlingFirst k r : ZMod m) = 0 := by
  induction r generalizing k with
  | zero => cases k <;> simp_all
  | succ r ih =>
    induction k, hk using Nat.le_induction with
    | base =>
      rw [stirlingFirst_succ_succ]
      push_cast
      simp [ih _ (by rw [Nat.succ_mul]; omega : r*m < (r+1)*m)]
    | succ k hk prev =>
      rw [stirlingFirst_succ_succ]
      push_cast
      rw [prev, ih k (by rw [Nat.succ_mul] at hk; omega)]
      ring

def entry {m : ℕ} (b : ZMod m) (t k : ℕ) := b^(t-k) * stirlingSecond t k

/-- A single eventual period serves every linear combination of the retained columns. -/
theorem periodic {m : ℕ} (hm : 0 < m) (r : ℕ) (b : ZMod m) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, ∀ w : ℕ → ZMod m,
      let row t := ∑ k ∈ range (t+1),
        entry b t k * (w k * stirlingFirst k r)
      row (n+p) = row n := by
  have : NeZero m := ⟨hm.ne'⟩
  let L := r*m
  let V (n : ℕ) (k : Fin (L+1)) : ZMod m := entry b n k
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n => V (L+n)) (fun _ => Set.mem_univ _)
  have step (s : ℕ) (hs : L ≤ s) : V (s+1) = fun k =>
      if k.val = 0 then 0 else b*k*V s k + V s ⟨k-1,by omega⟩ := by
    funext ⟨k,hk⟩
    cases k with
    | zero => simp [V,entry]
    | succ k =>
      simp [V,entry,stirlingSecond_succ_succ,show s-k = s-(k+1)+1 by omega,pow_succ]
      ring
  refine ⟨L+i,j-i,by omega,fun n hn w => ?_⟩
  have cycle : V (n+(j-i)) = V n := by
    induction n, hn using Nat.le_induction with
    | base => rwa [show L+i+(j-i) = L+j by omega,eq_comm]
    | succ n hn ih =>
      rw [Nat.succ_add,step (n+(j-i)) (by omega),step n (by omega),ih]
  have trunc (t : ℕ) (ht : L ≤ t) :
      (∑ k ∈ range (t+1), entry b t k * (w k * stirlingFirst k r)) =
      ∑ k : Fin (L+1), V t k * (w k * stirlingFirst k r) := by
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ ht), sum_eq_zero (s := Ico _ _) (fun k hk => ?_),
      add_zero, ← Fin.sum_univ_eq_sum_range]
    simp [cutoff hm r k (mem_Ico.mp hk).1]
  dsimp only
  rw [trunc _ (by omega),trunc _ (by omega),cycle]

end C2a383165.StirlingTransform


/-! Part (ii): the e.g.f. coefficients. E = (exp(2x) - 1)/2 and H = log(1 + x)^2 / 2. -/

namespace C2a383165.Egf
open PowerSeries Nat

noncomputable def E : ℚ⟦X⟧ := (1/2 : ℚ) • (rescale (2:ℚ) (exp ℚ) - 1)

lemma coeff_E (n : ℕ) : coeff n E = if n = 0 then 0 else (2:ℚ)^n / 2 / (n ! : ℚ) := by
  rcases n with _ | n
  · simp only [E, map_smul, map_sub, coeff_rescale, coeff_exp, coeff_one]; simp
  · simp [E, coeff_rescale, coeff_exp]
    ring

lemma cc_E : constantCoeff E = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_E]; simp

lemma dE : d⁄dX ℚ E = 2 * E + 1 := by
  ext n
  rw [coeff_derivative, coeff_E, map_add, coeff_one]
  rw [two_mul, map_add, coeff_E]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero]
    rw [Nat.factorial_succ (n+1)]
    push_cast
    field_simp
    ring

/-- c(n,k) = n!/k! * coeff n (E^k) -/
lemma coeff_E_pow (n k : ℕ) :
    (n ! : ℚ) * coeff n (E ^ k) = (k ! : ℚ) * 2 ^ (n - k) * (stirlingSecond n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [coeff_zero_eq_constantCoeff_apply, cc_E]
  | succ n ih =>
    rcases k with _ | k
    · simp [coeff_one]
    · have hd := congrArg (coeff n) (derivative_pow E (k+1))
      rw [coeff_derivative, dE] at hd
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] at hd
      have : ((k:ℚ⟦X⟧) + 1) * E ^ k * (2 * E + 1) =
          C ((2:ℚ) * (k+1)) * E ^ (k+1) + C ((k:ℚ)+1) * E ^ k := by
        simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]; ring
      rw [this, map_add, coeff_C_mul, coeff_C_mul] at hd
      have h1 := ih (k+1)
      have h2 := ih k
      rw [stirlingSecond_succ_succ]
      rw [Nat.factorial_succ n]
      push_cast
      rcases Nat.lt_or_ge n (k+1) with hlt | hge
      · rw [stirlingSecond_eq_zero_of_lt hlt] at h1 ⊢
        have hn0 : n - k = 0 := by omega
        have hn1 : n + 1 - (k + 1) = 0 := by omega
        simp only [Nat.cast_zero, mul_zero] at h1
        have hf : (n ! : ℚ) ≠ 0 := by positivity
        have c1 : coeff n (E ^ (k+1)) = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact absurd h hf
          · exact h
        rw [c1] at hd
        have : coeff (n+1) (E^(k+1)) * ((n:ℚ)+1) = ((k:ℚ)+1) * coeff n (E^k) := by
          linarith
        rw [hn0] at h2 ⊢
        rw [Nat.factorial_succ k]
        push_cast
        calc ((n:ℚ)+1) * n ! * coeff (n+1) (E^(k+1))
            = n ! * (coeff (n+1) (E^(k+1)) * ((n:ℚ)+1)) := by ring
          _ = ((k:ℚ)+1) * (n ! * coeff n (E^k)) := by rw [this]; ring
          _ = _ := by rw [h2]; ring
      · have e1 : n + 1 - (k + 1) = n - (k+1) + 1 := by omega
        have e2 : n - k = n - (k+1) + 1 := by omega
        rw [e2] at h2 ⊢
        rw [Nat.factorial_succ k] at h1 ⊢
        push_cast at h1 ⊢
        have : coeff (n+1) (E^(k+1)) * ((n:ℚ)+1) =
            2 * ((k:ℚ)+1) * coeff n (E^(k+1)) + ((k:ℚ)+1) * coeff n (E^k) := by linarith
        calc ((n:ℚ)+1) * n ! * coeff (n+1) (E^(k+1))
            = n ! * (coeff (n+1) (E^(k+1)) * ((n:ℚ)+1)) := by ring
          _ = 2 * ((k:ℚ)+1) * (n ! * coeff n (E^(k+1))) + ((k:ℚ)+1) * (n ! * coeff n (E^k)) := by
              rw [this]; ring
          _ = _ := by rw [h1, h2]; ring


lemma one_add_X_mul_dlog : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul]
    simp [coeff_one, pow_succ]

noncomputable def H : ℚ⟦X⟧ := (1/2 : ℚ) • (log ℚ) ^ 2

lemma dH : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ H = log ℚ := by
  have : d⁄dX ℚ H = log ℚ * d⁄dX ℚ (log ℚ) := by
    rw [H, Derivation.map_smul, derivative_pow]
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    rw [mul_assoc, two_mul, smul_add, ← two_smul ℚ, smul_smul]
    norm_num
  rw [this, mul_left_comm, one_add_X_mul_dlog, mul_one]

lemma coeff_H (k : ℕ) :
    (k ! : ℚ) * coeff k H = (-1) ^ k * (stirlingFirst k 2 : ℚ) := by
  have hrec : ∀ j : ℕ,
      ((j:ℚ) + 2) * coeff (j+2) H + ((j:ℚ)+1) * coeff (j+1) H = (-1) ^ j / ((j:ℚ)+1) := by
    intro j
    have := congrArg (coeff (j+1)) dH
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_log] at this
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      eq_ratCast, Rat.cast_id] at this
    rw [show (-1:ℚ) ^ (j+1+1) = (-1)^j by ring] at this

    linarith
  have h1 : coeff 1 H = 0 := by
    have := congrArg (coeff 0) dH
    rw [add_mul, one_mul, map_add, coeff_derivative] at this
    simp at this
    linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [H, coeff_zero_eq_constantCoeff_apply]
    | 1, _ => simp [h1, stirlingFirst_eq_zero_of_lt]
    | j+2, ih =>
      have hj := ih (j+1) (by omega)
      have r := hrec j
      rw [stirlingFirst_succ_succ, stirlingFirst_one_right]
      rw [Nat.factorial_succ (j+1)]
      push_cast
      have hf : ((j+1).factorial : ℚ) = ((j:ℚ)+1) * (j ! : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hj0 : (j ! : ℚ) ≠ 0 := by positivity
      have hj1 : ((j:ℚ) + 1) ≠ 0 := by positivity
      have key : ((j:ℚ)+2) * coeff (j+2) H = (-1) ^ j / ((j:ℚ)+1) - ((j:ℚ)+1) * coeff (j+1) H := by
        linarith
      calc ((j:ℚ)+1+1) * ((j+1).factorial : ℚ) * coeff (j+2) H
          = ((j+1).factorial : ℚ) * (((j:ℚ)+2) * coeff (j+2) H) := by ring
        _ = ((j+1).factorial : ℚ) * ((-1) ^ j / ((j:ℚ)+1)) - ((j:ℚ)+1) *
              (((j+1).factorial : ℚ) * coeff (j+1) H) := by rw [key]; ring
        _ = _ := by
              rw [hj, hf]; field_simp; ring


lemma hasSubst_E : HasSubst E := HasSubst.of_constantCoeff_zero' cc_E

lemma coeff_pow_E_eq_zero {n d : ℕ} (h : n < d) : coeff n (E ^ d) = 0 := by
  have := coeff_E_pow n d
  rw [stirlingSecond_eq_zero_of_lt h] at this
  simp only [Nat.cast_zero, mul_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by positivity)
  · exact h

lemma coeff_subst_E (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (f.subst E) = ∑ d ∈ Finset.range (n+1), coeff d f * coeff n (E ^ d) := by
  rw [coeff_subst' hasSubst_E]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    exact hd (by rw [coeff_pow_E_eq_zero (by omega), mul_zero])

lemma coeff_HE (n : ℕ) :
    (n ! : ℚ) * coeff n (H.subst E) = ∑ k ∈ Finset.range (n + 1),
      2 ^ (n - k) * (stirlingSecond n k : ℚ) * ((-1) ^ k * (stirlingFirst k 2 : ℚ)) := by
  rw [coeff_subst_E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := coeff_E_pow n k
  have h2 := coeff_H k
  have hk : (k ! : ℚ) ≠ 0 := by positivity
  calc (n ! : ℚ) * (coeff k H * coeff n (E ^ k))
      = ((k ! : ℚ) * coeff k H) * ((n ! : ℚ) * coeff n (E ^ k)) / k ! := by field_simp
    _ = _ := by rw [h1, h2]; field_simp

end C2a383165.Egf

open C2a383165.StirlingTransform OMA.S_oeis_a383165_c2 in
/-- The former edition's periodicity of the formula, with the proof on upstream main. -/
theorem C2a383165.partOne : ∀ m : ℕ, 0 < m →
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → (m : ℤ) ∣ a (n + p) - a n := by
  intro m hm
  obtain ⟨N,p,hp,h⟩ := periodic hm 2 2
  refine ⟨N,p,hp,fun n hn => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simpa [a, entry] using h n hn (fun k => (-1)^(k+2))

open PowerSeries C2a383165.Egf OMA.S_oeis_a383165_c2 in
theorem C2a383165.partTwo (n : ℕ) : egfTerm n = (a n : ℚ) := by
  have he : egf = H.subst E := by
    rw [egf, logOf_eq, add_sub_cancel_left, H, subst_smul hasSubst_E, subst_pow hasSubst_E]
    rfl
  rw [egfTerm, he, coeff_HE, a]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add]; norm_num

open C2a383165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383165_c2.main := by
  refine ⟨partOne, partTwo, fun m hm => ?_⟩
  obtain ⟨N, p, hp, h⟩ := partOne m hm
  refine ⟨N, p, hp, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := h n hn
  refine ⟨z, ?_⟩
  rw [partTwo, partTwo]
  exact_mod_cast hz
