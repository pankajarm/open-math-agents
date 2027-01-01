import OMAStatements.S_arxiv_2509_02319_c2
import Mathlib

/-
Route (the paper's argument around (16), made quantitative). Every `g ∈ T_q` is nonzero, so `1 ≤ ∑ g_i`,
and summing the `n + 1` constraints bounds the value by `n + 1`. If `gcd(n_k, n_j) ≠ 1` for some `k ≠ j`,
the unit vector `e_k` is not in `M_q`; then `2 + g_k ≤ 2 ∑ g_i` for every `g ∈ T_q` (if `∑ g_i = 1`, `g` is
a unit vector other than `e_k`), and summing gives `2 · value ≤ L_k + 2 ∑_{i ≠ k} L_i ≤ 2n + 1`. If the
`n_i` are pairwise coprime, the unit vectors lie in `T_q` and weight one on each is feasible of value `n+1`.
-/

namespace K2_arxiv_2509_02319

open OMA.S_arxiv_2509_02319_c2

theorem one_le_sum {n : ℕ} (g : Fin (n + 1) → ℕ) (hg : g ≠ 0) : 1 ≤ ∑ i, g i := by
  by_contra h
  rw [not_le] at h
  have h0 : ∑ i, g i = 0 := by omega
  apply hg
  funext i
  exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)

/-- A nonzero vector with coordinate sum one that has `g k ≠ 0` is the unit vector at `k`. -/
theorem eq_single {n : ℕ} (g : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (hs : ∑ i, g i = 1)
    (hk : g k ≠ 0) : g = Pi.single k 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)
  have hgk : g k ≤ 1 := by
    have := Finset.single_le_sum (f := g) (fun i _ => Nat.zero_le _) (Finset.mem_univ k); omega
  have hk1 : g k = 1 := by omega
  have hrest : ∑ i ∈ Finset.univ.erase k, g i = 0 := by omega
  funext i
  by_cases hi : i = k
  · subst hi; simp [hk1]
  · rw [Pi.single_eq_of_ne hi]
    exact (Finset.sum_eq_zero_iff.1 hrest) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem single_not_mem {n : ℕ} (weight : Fin (n + 1) → ℕ) (k j : Fin (n + 1)) (hkj : k ≠ j)
    (hnc : ¬ Nat.Coprime (exponent weight k) (exponent weight j)) :
    (Pi.single k 1 : Fin (n + 1) → ℕ) ∉ liftingSet weight := by
  rintro ⟨_, hcong⟩
  have h := hcong k j
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hkj)] at h
  apply hnc
  have hd : Nat.gcd (exponent weight k) (exponent weight j) ∣ 1 := by
    have := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).1 h.symm
    simpa using this
  exact Nat.eq_one_of_dvd_one hd

theorem single_mem {n : ℕ} (weight : Fin (n + 1) → ℕ) (hn : 1 ≤ n)
    (hcop : Pairwise (fun i j => Nat.Coprime (exponent weight i) (exponent weight j)))
    (k : Fin (n + 1)) : (Pi.single k 1 : Fin (n + 1) → ℕ) ∈ minimalSet weight := by
  have hM : (Pi.single k 1 : Fin (n + 1) → ℕ) ∈ liftingSet weight := by
    refine ⟨?_, ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ k := by
        by_cases h : k = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩; rw [h]; intro h'; simp [Fin.ext_iff] at h'
        · exact ⟨0, Ne.symm h⟩
      exact ⟨j, Pi.single_eq_of_ne hj _⟩
    · intro i j
      by_cases hij : i = j
      · subst hij; exact Nat.ModEq.refl _
      · rw [hcop hij]; exact Nat.modEq_one
  refine ⟨hM, ?_, ?_⟩
  · intro h
    have := congrFun h k
    simp at this
  · intro s _ hs0 hle
    have hsum : ∑ i, s i = 1 := by
      have h1 := one_le_sum s hs0
      have h2 : ∑ i, s i ≤ ∑ i, (Pi.single k 1 : Fin (n + 1) → ℕ) i :=
        Finset.sum_le_sum fun i _ => hle i
      simp at h2
      omega
    have hsk : s k ≠ 0 := by
      intro h0
      apply hs0; funext i
      by_cases hi : i = k
      · subst hi; exact h0
      · have := hle i; rw [Pi.single_eq_of_ne hi] at this; simpa using this
    exact eq_single s k hsum hsk

theorem upper {n : ℕ} (weight : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1) → ℕ))
    (c : (Fin (n + 1) → ℕ) → ℝ) (hf : Feasible weight S c) :
    (∑ g ∈ S, c g) ≤ n + 1 := by
  obtain ⟨hS, hc, hL⟩ := hf
  calc (∑ g ∈ S, c g) ≤ ∑ g ∈ S, c g * ∑ i, (g i : ℝ) := by
        apply Finset.sum_le_sum
        intro g hg
        have h1 : (1 : ℝ) ≤ ∑ i, (g i : ℝ) := by
          have := one_le_sum g (hS hg).2.1
          exact_mod_cast this
        nlinarith [hc g hg]
    _ = ∑ i, ∑ g ∈ S, c g * (g i : ℝ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hL i
    _ = n + 1 := by simp

theorem gap {n : ℕ} (weight : Fin (n + 1) → ℕ)
    (hnc : ¬ Pairwise (fun i j => Nat.Coprime (exponent weight i) (exponent weight j)))
    (S : Finset (Fin (n + 1) → ℕ)) (c : (Fin (n + 1) → ℕ) → ℝ) (hf : Feasible weight S c) :
    (∑ g ∈ S, c g) ≤ n + 1 / 2 := by
  obtain ⟨hS, hc, hL⟩ := hf
  simp only [Pairwise, not_forall] at hnc
  obtain ⟨k, j, hkj, hkjc⟩ := hnc
  have hnot := single_not_mem weight k j hkj hkjc
  -- per-vector inequality
  have hper : ∀ g ∈ S, (2 : ℝ) + g k ≤ 2 * ∑ i, (g i : ℝ) := by
    intro g hg
    have hgT := hS hg
    have h1 := one_le_sum g hgT.2.1
    have hk : g k ≤ ∑ i, g i :=
      Finset.single_le_sum (f := g) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    have hnat : 2 + g k ≤ 2 * ∑ i, g i := by
      by_cases h2 : 2 ≤ ∑ i, g i
      · omega
      · have hs : ∑ i, g i = 1 := by omega
        have hgk : g k = 0 := by
          by_contra hne
          have := eq_single g k hs hne
          exact hnot (this ▸ hgT.1)
        omega
    have : ((2 + g k : ℕ) : ℝ) ≤ ((2 * ∑ i, g i : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    exact this
  set L : Fin (n + 1) → ℝ := fun i => ∑ g ∈ S, c g * (g i : ℝ) with hLdef
  have hmain : 2 * (∑ g ∈ S, c g) + L k ≤ 2 * ∑ i, L i := by
    calc 2 * (∑ g ∈ S, c g) + L k = ∑ g ∈ S, c g * (2 + g k) := by
          simp only [hLdef, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ ∑ g ∈ S, c g * (2 * ∑ i, (g i : ℝ)) :=
          Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hper g hg) (hc g hg)
      _ = 2 * ∑ i, L i := by
          simp only [hLdef, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
  have hsplit := Finset.add_sum_erase Finset.univ L (Finset.mem_univ k)
  have hrest : ∑ i ∈ Finset.univ.erase k, L i ≤ n := by
    calc ∑ i ∈ Finset.univ.erase k, L i ≤ ∑ _i ∈ Finset.univ.erase k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hL i
      _ = n := by simp [Finset.card_erase_of_mem]
  have hLk : L k ≤ 1 := hL k
  linarith

end K2_arxiv_2509_02319

open K2_arxiv_2509_02319 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02319_c2.main := by
  intro n weight hn _
  refine ⟨fun S c hf => upper weight S c hf, ⟨?_, ?_⟩, fun hnc S c hf => gap weight hnc S c hf⟩
  · intro hcop
    refine ⟨Finset.univ.image (fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℕ)),
      fun _ => 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro g hg
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hg
      obtain ⟨i, rfl⟩ := hg
      exact single_mem weight hn hcop i
    · intro g _; norm_num
    · intro j
      have hinj : Function.Injective (fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℕ)) := by
        intro a b h
        have := congrFun h a
        by_contra hab
        simp only at this
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab] at this
        exact one_ne_zero this
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      simp [Pi.single_apply]
    · have hinj : Function.Injective (fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℕ)) := by
        intro a b h
        have := congrFun h a
        by_contra hab
        simp only at this
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab] at this
        exact one_ne_zero this
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      simp
  · rintro ⟨S, c, hf, hval⟩
    by_contra hnc
    have := gap weight hnc S c hf
    linarith
