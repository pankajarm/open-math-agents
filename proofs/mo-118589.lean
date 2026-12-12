import OMAStatements.S_mo_118589
import Mathlib
-- Credit: @pankajarm

namespace OMA.X169C

open OMA.S_mo_118589 Finset


lemma list_sum_flatMap {α : Type} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma sym_succ_list (n : ℕ) (x : Fin (n + 1) → ℂ) (d : ℕ) :
    symTrace (n + 1) x d = ((List.Nat.antidiagonal d).map
      (fun p => x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2)).sum := by
  unfold symTrace
  rw [List.Nat.antidiagonalTuple, List.map_flatMap, list_sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [Fin.prod_univ_succ]

lemma sym_succ (n : ℕ) (x : Fin (n + 1) → ℂ) (d : ℕ) :
    symTrace (n + 1) x d = ∑ p ∈ antidiagonal d,
      x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2 := by
  rw [sym_succ_list]
  rfl

lemma sym_zero_deg (n : ℕ) (x : Fin n → ℂ) : symTrace n x 0 = 1 := by
  unfold symTrace
  rw [List.Nat.antidiagonalTuple_zero_right]
  simp

lemma sym_nil (x : Fin 0 → ℂ) (d : ℕ) : symTrace 0 x (d + 1) = 0 := by
  unfold symTrace
  rw [List.Nat.antidiagonalTuple_zero_succ]
  simp

lemma sym_rec (n : ℕ) (x : Fin (n + 1) → ℂ) (d : ℕ) :
    symTrace (n + 1) x (d + 1) = symTrace n (fun i => x i.succ) (d + 1) +
      x 0 * symTrace (n + 1) x d := by
  rw [sym_succ, sym_succ, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma sym_bound (n : ℕ) (x : Fin n → ℂ) (M : ℝ) (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) (d : ℕ) :
    ‖symTrace n x d‖ ≤ ((d : ℝ) + 1) ^ n * M ^ d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [sym_zero_deg]
    | succ d => rw [sym_nil]; simp; positivity
  | succ n ih =>
    rw [sym_succ]
    calc ‖∑ p ∈ antidiagonal d, x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2‖
        ≤ ∑ p ∈ antidiagonal d, ‖x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ antidiagonal d, ((d : ℝ) + 1) ^ n * M ^ d := by
          apply Finset.sum_le_sum
          intro p hp
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          rw [norm_mul, norm_pow]
          have h1 : ‖x 0‖ ^ p.1 ≤ M ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) (hx 0) _
          have h2 := ih (fun i => x i.succ) (fun i => hx i.succ) p.2
          have h3 : ((p.2 : ℝ) + 1) ^ n ≤ ((d : ℝ) + 1) ^ n := by
            apply pow_le_pow_left₀ (by positivity)
            have : p.2 ≤ d := by omega
            exact_mod_cast Nat.add_le_add_right this 1
          calc ‖x 0‖ ^ p.1 * ‖symTrace n (fun i => x i.succ) p.2‖
              ≤ M ^ p.1 * (((p.2 : ℝ) + 1) ^ n * M ^ p.2) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ ≤ M ^ p.1 * (((d : ℝ) + 1) ^ n * M ^ p.2) := by gcongr
            _ = ((d : ℝ) + 1) ^ n * M ^ d := by rw [← hp, pow_add]; ring
      _ = ((d : ℝ) + 1) ^ (n + 1) * M ^ d := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast; ring



lemma geom_summable (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun d : ℕ => ((d : ℝ) + 1) ^ K * r ^ d) := by
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one K hr'
  have h2 := summable_geometric_of_lt_one hr0 hr
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
    ((h1.add h2).mul_left (2 ^ K))
  have hb : ((d : ℝ) + 1) ^ K ≤ 2 ^ K * ((d : ℝ) ^ K + 1) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have h1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h2 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ K := by positivity
      have h3 : (2 : ℝ) ^ K * 1 ≤ 2 ^ K * (((0 : ℕ) : ℝ) ^ K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      simp only [Nat.cast_zero, zero_add, one_pow] at h3 ⊢
      linarith
    · have : (d : ℝ) + 1 ≤ 2 * d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      calc ((d : ℝ) + 1) ^ K ≤ (2 * d) ^ K := pow_le_pow_left₀ (by positivity) this K
        _ = 2 ^ K * (d : ℝ) ^ K := by rw [mul_pow]
        _ ≤ 2 ^ K * ((d : ℝ) ^ K + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  calc ((d : ℝ) + 1) ^ K * r ^ d ≤ 2 ^ K * ((d : ℝ) ^ K + 1) * r ^ d :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 2 ^ K * ((d : ℝ) ^ K * r ^ d + r ^ d) := by ring

lemma term_summable (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) (Mx My : ℝ)
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My) (hx : ∀ i, ‖x i‖ ≤ Mx) (hy : ∀ j, ‖y j‖ ≤ My)
    (hr : ‖t‖ * Mx * My < 1) :
    Summable (fun d => symTrace n x d * symTrace m y d * t ^ d) := by
  have hr0 : 0 ≤ ‖t‖ * Mx * My := by positivity
  refine Summable.of_norm_bounded (geom_summable (n + m) hr0 hr) (fun d => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := sym_bound n x Mx hMx hx d
  have h2 := sym_bound m y My hMy hy d
  calc ‖symTrace n x d‖ * ‖symTrace m y d‖ * ‖t‖ ^ d
      ≤ (((d : ℝ) + 1) ^ n * Mx ^ d) * (((d : ℝ) + 1) ^ m * My ^ d) * ‖t‖ ^ d := by
        gcongr
    _ = ((d : ℝ) + 1) ^ (n + m) * (‖t‖ * Mx * My) ^ d := by ring

lemma eval_zero_left (m : ℕ) (x : Fin 0 → ℂ) (y : Fin m → ℂ) (t : ℂ) :
    evaluation 0 m x y t = 1 := by
  rw [evaluation]

lemma eval_zero_right (n : ℕ) (x : Fin (n + 1) → ℂ) (y : Fin 0 → ℂ) (t : ℂ) :
    evaluation (n + 1) 0 x y t = 1 := by
  rw [evaluation]

lemma eval_succ (n m : ℕ) (x : Fin (n + 1) → ℂ) (y : Fin (m + 1) → ℂ) (t : ℂ) :
    evaluation (n + 1) (m + 1) x y t =
      (evaluation n (m + 1) (fun i => x i.succ) y t +
        evaluation (n + 1) m x (fun j => y j.succ) t -
        evaluation n m (fun i => x i.succ) (fun j => y j.succ) t) /
        (1 - t * x 0 * y 0) := by
  rw [evaluation]

lemma hs_single (f : ℕ → ℂ) (h0 : f 0 = 1) (h : ∀ d, f (d + 1) = 0) : HasSum f 1 := by
  have := hasSum_single (f := f) 0 (fun b hb => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    exact h d)
  rwa [h0] at this

lemma gen (N : ℕ) : ∀ (n m : ℕ), n + m ≤ N → ∀ (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ),
    (∀ i j, ‖t * x i * y j‖ < 1) →
    HasSum (fun d => symTrace n x d * symTrace m y d * t ^ d) (evaluation n m x y t) := by
  induction N with
  | zero =>
    intro n m hnm x y t _
    have hn : n = 0 := by omega
    subst hn
    rw [eval_zero_left]
    exact hs_single _ (by simp [sym_zero_deg]) (fun d => by rw [sym_nil]; ring)
  | succ N ih =>
    intro n m hnm x y t ht
    rcases n with _ | n
    · rw [eval_zero_left]
      exact hs_single _ (by simp [sym_zero_deg]) (fun d => by rw [sym_nil]; ring)
    rcases m with _ | m
    · rw [eval_zero_right]
      exact hs_single _ (by simp [sym_zero_deg]) (fun d => by rw [sym_nil]; ring)
    set x' : Fin n → ℂ := fun i => x i.succ with hx'
    set y' : Fin m → ℂ := fun j => y j.succ with hy'
    have hA := ih n (m + 1) (by omega) x' y t (fun i j => ht i.succ j)
    have hB := ih (n + 1) m (by omega) x y' t (fun i j => ht i j.succ)
    have hC := ih n m (by omega) x' y' t (fun i j => ht i.succ j.succ)
    obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖x i‖)
    obtain ⟨j0, hj0⟩ := Finite.exists_max (fun j => ‖y j‖)
    have hsum := term_summable (n + 1) (m + 1) x y t ‖x i0‖ ‖y j0‖ (norm_nonneg _)
      (norm_nonneg _) hi0 hj0 (by
        have := ht i0 j0
        rwa [norm_mul, norm_mul] at this)
    set c : ℕ → ℂ := fun d => symTrace (n + 1) x d * symTrace (m + 1) y d * t ^ d with hc
    set S := ∑' d, c d
    have hS : HasSum c S := hsum.hasSum
    set k := t * x 0 * y 0 with hk
    have hk1 : 1 - k ≠ 0 := by
      intro h
      have : k = 1 := by linear_combination -h
      have h2 := ht 0 0
      rw [← hk, this] at h2
      simp at h2
    set A := evaluation n (m + 1) x' y t
    set B := evaluation (n + 1) m x y' t
    set C := evaluation n m x' y' t
    have hg := (hA.add hB).sub hC
    have hg1 := (hasSum_nat_add_iff' 1).mpr hg
    have hc1 := (hasSum_nat_add_iff' 1).mpr hS
    have hc2 := hc1.sub (hS.mul_left k)
    have hid : ∀ d : ℕ,
        (symTrace n x' (d + 1) * symTrace (m + 1) y (d + 1) * t ^ (d + 1) +
          symTrace (n + 1) x (d + 1) * symTrace m y' (d + 1) * t ^ (d + 1) -
          symTrace n x' (d + 1) * symTrace m y' (d + 1) * t ^ (d + 1)) =
        c (d + 1) - k * c d := by
      intro d
      simp only [hc, hk]
      have hxr : symTrace (n + 1) x (d + 1) = symTrace n x' (d + 1) +
          x 0 * symTrace (n + 1) x d := sym_rec n x d
      have hyr : symTrace (m + 1) y (d + 1) = symTrace m y' (d + 1) +
          y 0 * symTrace (m + 1) y d := sym_rec m y d
      linear_combination -t ^ (d + 1) *
        ((symTrace (m + 1) y (d + 1) - symTrace m y' (d + 1)) * hxr +
          x 0 * symTrace (n + 1) x d * hyr)
    simp only [hid] at hg1
    have huniq := hg1.unique hc2
    simp only [Finset.range_one, Finset.sum_singleton, sym_zero_deg, pow_zero, mul_one,
      hc] at huniq
    have hS' : S = (A + B - C) / (1 - k) := by
      field_simp
      linear_combination -huniq
    rw [eval_succ, ← hk]
    rw [← hS'] 
    exact hS


lemma star_sym (n : ℕ) (x : Fin n → ℂ) (d : ℕ) :
    star (symTrace n x d) = symTrace n (fun j => star (x j)) d := by
  unfold symTrace
  change (starRingEnd ℂ) _ = _
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [map_prod, map_pow]

end OMA.X169C

theorem OMA.solution : type_of% @OMA.S_mo_118589.main := by
  intro n _ α t ht
  have := OMA.X169C.gen (n + n) n n le_rfl (OMA.S_mo_118589.wedgeEigenvalues n α)
    (fun j => star (OMA.S_mo_118589.wedgeEigenvalues n α j)) t ht
  simpa only [OMA.S_mo_118589.rectangularTrace, OMA.X169C.star_sym] using this
