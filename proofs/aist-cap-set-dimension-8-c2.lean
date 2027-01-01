import OMAStatements.S_aist_cap_set_dimension_8_c2
import Mathlib

namespace CapUpper

open OMA.S_aist_cap_set_dimension_8_c2 Finset

lemma bdd (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCap S ∧ S.card = k} := by
  refine ⟨Fintype.card (Fin n → ZMod 3), ?_⟩
  rintro k ⟨S, -, rfl⟩
  exact card_le_univ S

lemma le_r {n : ℕ} {S : Finset (Fin n → ZMod 3)} (h : IsCap S) : #S ≤ r₃ n :=
  le_csSup (bdd n) ⟨S, h, rfl⟩

lemma exists_max (n : ℕ) : ∃ S : Finset (Fin n → ZMod 3), IsCap S ∧ #S = r₃ n :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCap S ∧ S.card = k})
    ⟨0, ∅, by simp [IsCap], rfl⟩ (bdd n)

lemma three1 : ∀ t : ZMod 3, t + t + t = 0 := by decide

/-- a hyperplane meets a cap set in at most `r₃ n` points -/
lemma slice {n : ℕ} {S : Finset (Fin (n + 1) → ZMod 3)} (h : IsCap S) (u : Fin (n + 1) → ZMod 3)
    (hu : u ≠ 0) (t : ZMod 3) : #{x ∈ S | u ⬝ᵥ x = t} ≤ r₃ n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  simp only [Pi.zero_apply] at hi
  have hdot : ∀ x : Fin (n + 1) → ZMod 3, u ⬝ᵥ x = u i * x i + ∑ j, u (i.succAbove j) * x (i.succAbove j) := by
    intro x
    rw [dotProduct, Fin.sum_univ_succAbove _ i]
  have hinj : Set.InjOn (fun x : Fin (n + 1) → ZMod 3 => fun j => x (i.succAbove j))
      ({x ∈ S | u ⬝ᵥ x = t} : Finset _) := by
    intro x hx y hy he
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    have h1 := hx.2.trans hy.2.symm
    rw [hdot, hdot] at h1
    have h2 : ∀ j, x (i.succAbove j) = y (i.succAbove j) := fun j => congrFun he j
    simp only [h2, add_left_inj] at h1
    have h3 := mul_left_cancel₀ hi h1
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · exact h3
    · exact h2 j
  rw [← card_image_of_injOn hinj]
  apply le_r
  intro x' hx y' hy z' hz h1 h2 h3 h0
  rw [mem_image] at hx hy hz
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  rw [mem_filter] at hx hy hz
  refine h x hx.1 y hy.1 z hz.1 (by rintro rfl; exact h1 rfl) (by rintro rfl; exact h2 rfl)
    (by rintro rfl; exact h3 rfl) ?_
  have h4 : ∀ j, (x + y + z) (i.succAbove j) = 0 := fun j => congrFun h0 j
  have h5 : u ⬝ᵥ (x + y + z) = 0 := by
    rw [dotProduct_add, dotProduct_add, hx.2, hy.2, hz.2]
    exact three1 t
  rw [hdot] at h5
  simp only [h4, mul_zero, sum_const_zero, add_zero, mul_eq_zero, hi, false_or] at h5
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · exact h5
  · exact h4 j

noncomputable abbrev ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

lemma map_sumψ {ι : Type} (s : Finset ι) (f : ι → ZMod 3) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma orth {n : ℕ} (v : Fin n → ZMod 3) :
    ∑ u : Fin n → ZMod 3, ψ (u ⬝ᵥ v) = if v = 0 then (3 : ℂ) ^ n else 0 := by
  have h1 : ∀ u : Fin n → ZMod 3, ψ (u ⬝ᵥ v) = ∏ i, ψ (u i * v i) := by
    intro u
    rw [dotProduct, map_sumψ]
  simp only [h1]
  have h2 := prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod 3))) (fun i t => ψ (t * v i))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ b : ZMod 3, ∑ t : ZMod 3, ψ (t * b) = if b = 0 then (3 : ℂ) else 0 := by
    intro b
    have := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 3)
    simpa using this
  simp only [h3]
  split_ifs with hv
  · subst hv; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma sumψ : ∑ t : ZMod 3, ψ t = 0 := by
  have := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
  simpa using this

noncomputable def F {n : ℕ} (S : Finset (Fin n → ZMod 3)) (u : Fin n → ZMod 3) : ℂ := ∑ x ∈ S, ψ (u ⬝ᵥ x)

lemma cubes {n : ℕ} {S : Finset (Fin n → ZMod 3)} (h : IsCap S) :
    ∑ u, F S u ^ 3 = (3 : ℂ) ^ n * #S := by
  have h1 : ∀ u, F S u ^ 3 = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ψ (u ⬝ᵥ (x + y + z)) := by
    intro u
    simp only [dotProduct_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, F]
    ring
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ x ∈ S, ∑ u : Fin n → ZMod 3, ∑ y ∈ S, ∑ z ∈ S, ψ (u ⬝ᵥ (x + y + z)) = (3 : ℂ) ^ n := by
    intro x hx
    rw [sum_comm]
    have h3 : ∀ y ∈ S, ∑ u : Fin n → ZMod 3, ∑ z ∈ S, ψ (u ⬝ᵥ (x + y + z)) =
        if y = x then (3 : ℂ) ^ n else 0 := by
      intro y hy
      rw [sum_comm]
      simp only [orth]
      have three : ∀ a : Fin n → ZMod 3, a + a + a = 0 := by
        intro a; funext i; simp only [Pi.add_apply, Pi.zero_apply]
        generalize a i = t; revert t; decide
      have key : ∀ z ∈ S, x + y + z = 0 ↔ (y = x ∧ z = x) := by
        intro z hz
        constructor
        · intro h0
          by_cases hxy : x = y
          · subst hxy
            exact ⟨rfl, add_left_cancel (h0.trans (three x).symm)⟩
          · exfalso
            by_cases hyz : y = z
            · subst hyz
              have := three y
              rw [← h0, add_assoc, add_assoc] at this
              exact hxy (add_right_cancel this).symm
            · by_cases hxz : x = z
              · subst hxz
                have h4 : x + (x + y) = x + (x + x) := by
                  rw [← add_assoc x x x, three x, ← h0]; abel
                exact hxy (add_left_cancel (add_left_cancel h4)).symm
              · exact h x hx y hy z hz hxy hyz hxz h0
        · rintro ⟨rfl, rfl⟩; exact three _
      rw [sum_congr rfl (fun z hz => if_congr (key z hz) rfl rfl)]
      by_cases hyx : y = x
      · simp [hyx, hx]
      · simp [hyx]
    rw [sum_congr rfl h3]
    simp [hx]
  rw [sum_congr rfl h2]
  simp [mul_comm]

lemma parseval {n : ℕ} (S : Finset (Fin n → ZMod 3)) :
    ∑ u, ‖F S u‖ ^ 2 = (3 : ℝ) ^ n * #S := by
  have h1 : ∀ u, ((‖F S u‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ S, ∑ y ∈ S, ψ (u ⬝ᵥ (x - y)) := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, F, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, dotProduct_sub, sub_eq_add_neg]
  have h2 : ((∑ u, ‖F S u‖ ^ 2 : ℝ) : ℂ) = ((3 : ℝ) ^ n * #S : ℝ) := by
    rw [Complex.ofReal_sum]
    simp only [h1]
    rw [sum_comm]
    have h3 : ∀ x ∈ S, ∑ u : Fin n → ZMod 3, ∑ y ∈ S, ψ (u ⬝ᵥ (x - y)) = (3 : ℂ) ^ n := by
      intro x hx
      rw [sum_comm]
      simp only [orth, sub_eq_zero]
      simp [hx]
    rw [sum_congr rfl h3]
    simp [mul_comm]
  exact_mod_cast h2

lemma normF {n : ℕ} {S : Finset (Fin (n + 1) → ZMod 3)} (h : IsCap S) (u : Fin (n + 1) → ZMod 3)
    (hu : u ≠ 0) : ‖F S u‖ ≤ 3 * r₃ n - #S := by
  have h1 : F S u = ∑ t : ZMod 3, (#{x ∈ S | u ⬝ᵥ x = t} : ℂ) * ψ t := by
    rw [F, ← sum_fiberwise S (fun x => u ⬝ᵥ x)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
  have h2 : F S u = -∑ t : ZMod 3, ((r₃ n : ℂ) - #{x ∈ S | u ⬝ᵥ x = t}) * ψ t := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← mul_sum, sumψ, ← h1]; ring
  have h3 : (#S : ℝ) = ∑ t : ZMod 3, (#{x ∈ S | u ⬝ᵥ x = t} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := fun x => u ⬝ᵥ x) (t := univ) (fun x _ => mem_univ _)
  rw [h2, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have h4 : ∀ t : ZMod 3, ‖((r₃ n : ℂ) - #{x ∈ S | u ⬝ᵥ x = t}) * ψ t‖ =
      (r₃ n : ℝ) - #{x ∈ S | u ⬝ᵥ x = t} := by
    intro t
    have h5 : (#{x ∈ S | u ⬝ᵥ x = t} : ℝ) ≤ r₃ n := by exact_mod_cast slice h u hu t
    rw [norm_mul, AddChar.norm_apply, mul_one]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  simp only [h4]
  rw [sum_sub_distrib, ← h3]
  simp

lemma meshulam (n : ℕ) : (r₃ (n + 1) : ℝ) * (3 ^ (n + 1) + 3 * r₃ n) ≤ 3 ^ (n + 1) * (1 + 3 * r₃ n) := by
  obtain ⟨S, hS, hc⟩ := exists_max (n + 1)
  rw [← hc]
  rcases Nat.eq_zero_or_pos #S with h0 | h0
  · rw [h0]; simp; positivity
  have hs : (0 : ℝ) < #S := by exact_mod_cast h0
  have hF0 : F S 0 = #S := by simp [F]
  have h1 := cubes hS
  have h2 := parseval S
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin (n + 1) → ZMod 3)), hF0] at h1 h2
  have h3 : ‖∑ u ∈ univ.erase (0 : Fin (n + 1) → ZMod 3), F S u ^ 3‖ ≤
      (3 * r₃ n - #S) * ∑ u ∈ univ.erase (0 : Fin (n + 1) → ZMod 3), ‖F S u‖ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [norm_pow, pow_succ']
    exact mul_le_mul_of_nonneg_right (normF hS u (ne_of_mem_erase hu)) (by positivity)
  have h4 : ∑ u ∈ univ.erase (0 : Fin (n + 1) → ZMod 3), F S u ^ 3 =
      (((3 : ℝ) ^ (n + 1) * #S - (#S : ℝ) ^ 3 : ℝ) : ℂ) := by
    push_cast
    linear_combination h1
  have h5 : ∑ u ∈ univ.erase (0 : Fin (n + 1) → ZMod 3), ‖F S u‖ ^ 2 =
      (3 : ℝ) ^ (n + 1) * #S - (#S : ℝ) ^ 2 := by
    rw [Complex.norm_natCast] at h2
    linear_combination h2
  rw [h4, h5, Complex.norm_real] at h3
  have h6 := (neg_abs_le _).trans' (neg_le_neg h3)
  have h7 : (#S : ℝ) * (#S * (3 ^ (n + 1) + 3 * r₃ n)) ≤ #S * (3 ^ (n + 1) * (1 + 3 * r₃ n)) := by
    linarith
  exact le_of_mul_le_mul_left h7 hs

lemma rec_nat (n : ℕ) : r₃ (n + 1) * (3 ^ (n + 1) + 3 * r₃ n) ≤ 3 ^ (n + 1) * (1 + 3 * r₃ n) := by
  exact_mod_cast meshulam n

lemma up (n C D : ℕ) (h : r₃ n ≤ C) (hD : 3 ^ (n + 1) * (1 + 3 * C) < (D + 1) * (3 ^ (n + 1) + 3 * C)) :
    r₃ (n + 1) ≤ D := by
  by_contra hlt
  push Not at hlt
  have h1 := rec_nat n
  have h2 : r₃ (n + 1) ≤ 3 ^ (n + 1) := by
    obtain ⟨S, -, hc⟩ := exists_max (n + 1)
    rw [← hc]
    refine (card_le_univ S).trans ?_
    simp
  have h3 : (D + 1) * (3 ^ (n + 1) + 3 * C) ≤ r₃ (n + 1) * (3 ^ (n + 1) + 3 * C) := Nat.mul_le_mul_right _ hlt
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  have h4 : r₃ (n + 1) * e ≤ 3 ^ (n + 1) * e := Nat.mul_le_mul_right _ h2
  nlinarith

end CapUpper

open CapUpper OMA.S_aist_cap_set_dimension_8_c2 in
theorem OMA.solution : type_of% @OMA.S_aist_cap_set_dimension_8_c2.main := by
  refine ⟨rec_nat, ?_, fun h6 => ?_⟩
  · have h0 : r₃ 0 ≤ 1 := by
      obtain ⟨S, -, hc⟩ := exists_max 0
      rw [← hc]
      exact (Finset.card_le_univ S).trans (by simp)
    have h1 := up 0 1 2 h0 (by norm_num)
    have h2 := up 1 2 4 h1 (by norm_num)
    have h3 := up 2 4 9 h2 (by norm_num)
    have h4 := up 3 9 21 h3 (by norm_num)
    have h5 := up 4 21 50 h4 (by norm_num)
    have h6 := up 5 50 125 h5 (by norm_num)
    have h7 := up 6 125 320 h6 (by norm_num)
    exact up 7 320 838 h7 (by norm_num)
  · have h7 := up 6 112 292 h6 (by norm_num)
    exact up 7 292 773 h7 (by norm_num)
