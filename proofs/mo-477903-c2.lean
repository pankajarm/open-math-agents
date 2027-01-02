import OMAStatements.S_mo_477903_c2
import Mathlib

namespace MO477903
open OMA.S_mo_477903_c2

lemma part1 (n : ℕ) (hn : 0 < n) : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ j i,
      b j (finRotate n i) = Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / n) * b j i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set ω := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) with hω
  have prim : IsPrimitiveRoot ω (m + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have ej : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((m + 1 : ℕ) : ℂ)) = ω ^ j := fun j => by
    rw [hω, ← Complex.exp_nat_mul]; congr 1; ring
  let v : Fin (m + 1) → Fin (m + 1) → ℂ := fun j i => ω ^ ((j : ℕ) * (i : ℕ))
  let T : Module.End ℂ (Fin (m + 1) → ℂ) := LinearMap.funLeft ℂ ℂ (finRotate (m + 1))
  have hT : ∀ j i, v j (finRotate (m + 1) i) = ω ^ (j : ℕ) * v j i := fun j i => by
    change ω ^ ((j : ℕ) * (finRotate (m + 1) i : ℕ)) = ω ^ (j : ℕ) * ω ^ ((j : ℕ) * (i : ℕ))
    by_cases hi : i = Fin.last m
    · subst hi
      rw [finRotate_last, ← pow_add]
      have : (j : ℕ) + (j : ℕ) * ((Fin.last m : Fin (m+1)) : ℕ) = (m + 1) * j := by rw [Fin.val_last]; ring
      rw [this, pow_mul ω (m + 1), prim.pow_eq_one]; simp
    · rw [coe_finRotate_of_ne_last hi, ← pow_add]; congr 1; ring
  have li : LinearIndependent ℂ v := by
    refine Module.End.eigenvectors_linearIndependent' T (fun j : Fin (m + 1) => ω ^ (j : ℕ)) ?_ v ?_
    · intro a b hab
      exact Fin.ext (prim.pow_inj a.2 b.2 hab)
    · intro j
      refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩
      · ext i; exact hT j i
      · have := congrFun h0 0
        simp [v] at this
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun j i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, ej]; exact hT j i

lemma half (m : ℕ) (k : ZMod (m + 1)) (hk : k ≠ 0) :
    (m + 1) * (m + 1) ≤ 4 * ∑ j : ZMod (m + 1), (k * j).val := by
  classical
  have e1 : ∑ j : ZMod (m + 1), (k * j).val = ∑ j : ZMod (m + 1), (-(k * j)).val := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod (m + 1))) (fun j => (k * j).val)]; simp
  have e2 : ∑ j : ZMod (m + 1), (k * j).val = ∑ j : ZMod (m + 1), (k * (j + 1)).val :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod (m + 1))) (fun j => (k * j).val)).symm
  have e3 : ∑ j : ZMod (m + 1), (-(k * j)).val = ∑ j : ZMod (m + 1), (-(k * (j + 1))).val :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod (m + 1))) (fun j => (-(k * j)).val)).symm
  have pt : ∀ a : ZMod (m + 1), a ≠ 0 → a.val + (-a).val = m + 1 := fun a ha => by
    rw [ZMod.neg_val, if_neg ha]; have := ZMod.val_lt a; omega
  have : ∑ _j : ZMod (m + 1), (m + 1) ≤ ∑ j : ZMod (m + 1),
      ((k * j).val + (-(k * j)).val + ((k * (j + 1)).val + (-(k * (j + 1))).val)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : k * j = 0
    · have : k * (j + 1) ≠ 0 := by rw [mul_add, h, zero_add, mul_one]; exact hk
      have := pt _ this; omega
    · have := pt _ h; omega
  simp only [Finset.sum_add_distrib, ← e3, ← e2, ← e1, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at this
  linarith

lemma part2 (n : ℕ) (hn : 5 ≤ n) (v : Fin n → ℚ) (hv : v ∈ N n) (h0 : v ≠ 0) (hp : ∀ j, 0 ≤ v j)
    (hs : ∑ j, v j ≤ 1) : ∃ j, v = Pi.single j 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, a, hv⟩ := hv
  have n0 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
  let w : Fin (m + 1) → ℤ := fun j => k * (j : ℕ) + (m + 1 : ℕ) * a j
  have hw : ∀ j, (w j : ℚ) = (m + 1 : ℕ) * v j := fun j => by
    rw [hv]; simp only [w]; push_cast; push_cast at n0; field_simp
  have w0 : ∀ j, 0 ≤ w j := fun j => by
    have : (0 : ℚ) ≤ w j := by rw [hw]; exact mul_nonneg n0.le (hp j)
    exact_mod_cast this
  have ws : ∑ j, w j ≤ (m + 1 : ℕ) := by
    have : ((∑ j, w j : ℤ) : ℚ) ≤ (m + 1 : ℕ) := by
      rw [Int.cast_sum]; simp_rw [hw]; rw [← Finset.mul_sum]; nlinarith
    exact_mod_cast this
  have wz : ∀ j : Fin (m + 1), ((w j : ℤ) : ZMod (m + 1)) = (k : ZMod (m + 1)) * (show ZMod (m + 1) from j) := fun j => by
    have : (((j : ℕ) : ℕ) : ZMod (m + 1)) = (show ZMod (m + 1) from j) := ZMod.natCast_zmod_val (n := m + 1) j
    simp only [w]
    push_cast
    have h1 : ((m : ZMod (m + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
    rw [h1, zero_mul, add_zero]
    exact congrArg _ this
  have hk : (k : ZMod (m + 1)) = 0 := by
    by_contra hk
    have h1 := half m _ hk
    have h2 : ((∑ j : ZMod (m + 1), ((k : ZMod (m + 1)) * j).val : ℕ) : ℤ) ≤ ∑ j, w j := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1))))
      intro j _
      rw [← wz j, ZMod.val_intCast]
      have a1 := Int.emod_add_mul_ediv (w j) (m + 1 : ℕ)
      have a2 := Int.ediv_nonneg (w0 j) (Int.natCast_nonneg (m + 1))
      have a3 := mul_nonneg (Int.natCast_nonneg (m + 1)) a2
      linarith
    have h3 : (((m + 1) * (m + 1) : ℕ) : ℤ) ≤ 4 * (m + 1 : ℕ) := by
      have h1' : (((m + 1) * (m + 1) : ℕ) : ℤ) ≤ ((4 * ∑ j : ZMod (m + 1), ((k : ZMod (m + 1)) * j).val : ℕ) : ℤ) := by
        exact_mod_cast h1
      rw [Nat.cast_mul 4] at h1'
      push_cast at h1' h2 ws ⊢
      linarith
    have h4 : (m + 1) * (m + 1) ≤ 4 * (m + 1) := by exact_mod_cast h3
    nlinarith
  have hint : ∀ j, ∃ c : ℤ, v j = c := fun j => by
    have := wz j
    rw [hk, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    obtain ⟨c, hc⟩ := this
    refine ⟨c, ?_⟩
    have h := hw j
    rw [hc] at h
    push_cast at h
    have n1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_left_cancel₀ n1 h).symm
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hj1 : 1 ≤ v j := by
    obtain ⟨c, hc⟩ := hint j
    have h := hp j
    rw [hc] at h hj ⊢
    have h' : (0:ℤ) ≤ c := by exact_mod_cast h
    have h'' : c ≠ 0 := by intro h; apply hj; simp [h]
    exact_mod_cast (show (1:ℤ) ≤ c by omega)
  have hsum := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)
  have hr : 0 ≤ ∑ i ∈ Finset.univ.erase j, v i := Finset.sum_nonneg fun i _ => hp i
  have hr0 : ∑ i ∈ Finset.univ.erase j, v i = 0 := by linarith
  refine ⟨j, funext fun i => ?_⟩
  by_cases hi : i = j
  · subst hi; rw [Pi.single_eq_same]; linarith
  · rw [Pi.single_eq_of_ne hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).1 hr0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

lemma part3 (n : ℕ) (hn : 4 ≤ n) : ¬ ∃ v : Fin n → Fin n → ℚ, IsSmoothCone v ∧ IsCrepantCone v := by
  rintro ⟨v, ⟨h1, h2⟩, h3⟩
  have hw : (fun j : Fin n => ((j : ℕ) : ℚ) / n) ∈ N n := ⟨1, 0, fun j => by simp⟩
  obtain ⟨c, hc, -⟩ := h2 _ hw
  rcases Nat.lt_or_ge n 5 with h | h
  · obtain rfl : n = 4 := by omega
    have e : ∑ j : Fin 4, ((j : ℕ) : ℚ) / (4 : ℕ) = ∑ i, (c i : ℚ) := by
      rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, (h3 i).2, mul_one]
    have e2 : (3 : ℚ) = ((2 * ∑ i, c i : ℤ) : ℚ) := by
      push_cast; rw [← e]; simp [Fin.sum_univ_four]; norm_num
    have e3 : (3 : ℤ) = 2 * ∑ i, c i := by exact_mod_cast e2
    omega
  · have hi : ∀ i, ∃ z : ℤ, v i ⟨1, by omega⟩ = z := fun i => by
      obtain ⟨j, hj⟩ := part2 n h (v i) (h1 i) (fun h0 => by have := (h3 i).2; simp [h0] at this) (h3 i).1 (h3 i).2.le
      rw [hj]
      by_cases h : (⟨1, by omega⟩ : Fin n) = j
      · exact ⟨1, by rw [← h]; simp⟩
      · exact ⟨0, by rw [Pi.single_eq_of_ne h]; simp⟩
    choose z hz using hi
    have := hc ⟨1, by omega⟩
    simp only [hz] at this
    have n0 : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have e : (1 : ℚ) = ((n * ∑ i, c i * z i : ℤ) : ℚ) := by
      push_cast; rw [← this]; field_simp; simp
    have e' : (1 : ℤ) = n * ∑ i, c i * z i := by exact_mod_cast e
    have : (n : ℤ) ∣ 1 := ⟨_, e'⟩
    have := Int.le_of_dvd one_pos this
    omega

def V : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![![1, 0, 0], ![0, 1/3, 2/3], ![0, 0, 1]], ![![1, 0, 0], ![0, 1/3, 2/3], ![0, 2/3, 1/3]],
    ![![1, 0, 0], ![0, 2/3, 1/3], ![0, 1, 0]]]

lemma part4 : (∀ s, IsSmoothCone (V s) ∧ IsCrepantCone (V s)) ∧
      ∀ w : Fin 3 → ℚ, (∀ j, 0 ≤ w j) → ∃ s, ∃ c : Fin 3 → ℚ, (∀ i, 0 ≤ c i) ∧ ∀ j, w j = ∑ i, c i * V s i j := by
  have m1 : (![1, 0, 0] : Fin 3 → ℚ) ∈ N 3 := ⟨0, ![1, 0, 0], fun j => by fin_cases j <;> simp⟩
  have m2 : (![0, 1, 0] : Fin 3 → ℚ) ∈ N 3 := ⟨0, ![0, 1, 0], fun j => by fin_cases j <;> simp⟩
  have m3 : (![0, 0, 1] : Fin 3 → ℚ) ∈ N 3 := ⟨0, ![0, 0, 1], fun j => by fin_cases j <;> simp⟩
  have m4 : (![0, 1/3, 2/3] : Fin 3 → ℚ) ∈ N 3 := ⟨1, ![0, 0, 0], fun j => by fin_cases j <;> simp⟩
  have m5 : (![0, 2/3, 1/3] : Fin 3 → ℚ) ∈ N 3 := ⟨2, ![0, 0, -1], fun j => by fin_cases j <;> simp <;> norm_num⟩
  constructor
  · intro s
    refine ⟨⟨fun i => by fin_cases s <;> fin_cases i <;> first | exact m1 | exact m2 | exact m3 | exact m4 | exact m5, ?_⟩, ?_⟩
    · rintro w ⟨k, m, hw⟩
      have w0 := hw 0
      have w1 := hw 1
      have w2 := hw 2
      simp at w0 w1 w2
      fin_cases s
      · refine ⟨![m 0, k + 3 * m 1, m 2 - 2 * m 1], fun j => ?_, fun c hc => ?_⟩
        · fin_cases j <;> simp [V, Fin.sum_univ_three, w0, w1, w2] <;> ring
        · have a0 := hc 0; have a1 := hc 1; have a2 := hc 2
          simp [V, Fin.sum_univ_three, w0, w1, w2] at a0 a1 a2
          have b1 : (c 1 : ℚ) = ((k + 3 * m 1 : ℤ) : ℚ) := by push_cast; linarith
          have b2 : (c 2 : ℚ) = ((m 2 - 2 * m 1 : ℤ) : ℚ) := by push_cast; linarith
          ext i; fin_cases i
          · exact a0.symm
          · exact_mod_cast b1
          · exact_mod_cast b2
      · refine ⟨![m 0, k + 2 * m 2 - m 1, 2 * m 1 - m 2], fun j => ?_, fun c hc => ?_⟩
        · fin_cases j <;> simp [V, Fin.sum_univ_three, w0, w1, w2] <;> ring
        · have a0 := hc 0; have a1 := hc 1; have a2 := hc 2
          simp [V, Fin.sum_univ_three, w0, w1, w2] at a0 a1 a2
          have b1 : (c 1 : ℚ) = ((k + 2 * m 2 - m 1 : ℤ) : ℚ) := by push_cast; linarith
          have b2 : (c 2 : ℚ) = ((2 * m 1 - m 2 : ℤ) : ℚ) := by push_cast; linarith
          ext i; fin_cases i
          · exact a0.symm
          · exact_mod_cast b1
          · exact_mod_cast b2
      · refine ⟨![m 0, 2 * k + 3 * m 2, m 1 - k - 2 * m 2], fun j => ?_, fun c hc => ?_⟩
        · fin_cases j <;> simp [V, Fin.sum_univ_three, w0, w1, w2] <;> ring
        · have a0 := hc 0; have a1 := hc 1; have a2 := hc 2
          simp [V, Fin.sum_univ_three, w0, w1, w2] at a0 a1 a2
          have b1 : (c 1 : ℚ) = ((2 * k + 3 * m 2 : ℤ) : ℚ) := by push_cast; linarith
          have b2 : (c 2 : ℚ) = ((m 1 - k - 2 * m 2 : ℤ) : ℚ) := by push_cast; linarith
          ext i; fin_cases i
          · exact a0.symm
          · exact_mod_cast b1
          · exact_mod_cast b2
    · intro i
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
      · fin_cases s <;> fin_cases i <;> simp [V, Fin.sum_univ_three] <;> norm_num
  · intro w hw
    have p0 := hw 0; have p1 := hw 1; have p2 := hw 2
    rcases le_total (2 * w 1) (w 2) with h | h
    · refine ⟨0, ![w 0, 3 * w 1, w 2 - 2 * w 1], fun i => ?_, fun j => ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases j <;> simp [V, Fin.sum_univ_three] <;> ring
    rcases le_total (2 * w 2) (w 1) with h' | h'
    · refine ⟨2, ![w 0, 3 * w 2, w 1 - 2 * w 2], fun i => ?_, fun j => ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases j <;> simp [V, Fin.sum_univ_three] <;> ring
    · refine ⟨1, ![w 0, 2 * w 2 - w 1, 2 * w 1 - w 2], fun i => ?_, fun j => ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases j <;> simp [V, Fin.sum_univ_three] <;> ring

end MO477903

theorem OMA.solution : type_of% @OMA.S_mo_477903_c2.main :=
  ⟨MO477903.part1, fun n hn v hv h0 hp hs => MO477903.part2 n hn v hv h0 hp hs, MO477903.part3,
    MO477903.V, MO477903.part4⟩
