import OMAStatements.S_arxiv_1906_05614
import Mathlib

namespace OMA.W239

open Filter OMA.S_arxiv_1906_05614

theorem rank0 {W : Type} [Fintype W] (A : Matrix (Fin 0) W ℤ) : rationalRank A = 0 := by
  unfold rationalRank
  have := Matrix.rank_le_card_height (A.map fun a => (a : ℚ))
  simpa using this

theorem pd (A : Matrix (Fin 0) (Fin 2) ℤ) (W : Finset (Fin 2)) (hW : 2 ≤ W.card) :
    projectedDimension A W = 2 := by
  have hU : W = Finset.univ := Finset.eq_univ_of_card W (le_antisymm (by simpa using Finset.card_le_univ W) hW)
  subst hU
  unfold projectedDimension
  simp only [rank0]
  simp

theorem dens (A : Matrix (Fin 0) (Fin 2) ℤ) : density A = 1 := by
  unfold density
  have : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = ((W.card : ℝ) - 1) / (projectedDimension A W - 1)} = {1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [pd A W hW]
      have hU : W = Finset.univ := Finset.eq_univ_of_card W (le_antisymm (by simpa using Finset.card_le_univ W) hW)
      subst hU
      norm_num
    · rintro rfl
      refine ⟨Finset.univ, by simp, ?_⟩
      rw [pd A _ (by simp)]
      norm_num
  rw [this, csSup_singleton]

theorem adens (A B : Matrix (Fin 0) (Fin 2) ℤ) : asymmetricDensity A B = 1 := by
  unfold asymmetricDensity
  rw [dens B]
  have : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = (W.card : ℝ) / (projectedDimension A W - 1 + (1:ℝ)⁻¹)} = {1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [pd A W hW]
      have hU : W = Finset.univ := Finset.eq_univ_of_card W (le_antisymm (by simpa using Finset.card_le_univ W) hW)
      subst hU
      norm_num
    · rintro rfl
      refine ⟨Finset.univ, by simp, ?_⟩
      rw [pd A _ (by simp)]
      norm_num
  rw [this, csSup_singleton]

theorem rado (A : Matrix (Fin 0) (Fin 2) ℤ) : IsRadoMatrix A := by
  refine ⟨le_rfl, rank0 A, ?_, ?_⟩
  · refine ⟨fun j : Fin 2 => ⟨j.val + 1, Nat.succ_pos _⟩, ?_, fun i => i.elim0⟩
    intro i j h
    apply Fin.ext
    have h2 := congrArg Subtype.val h
    dsimp only at h2
    omega
  · intro q _ color
    exact ⟨color ⟨1, by norm_num⟩, fun _ => ⟨1, by norm_num⟩, fun i => i.elim0, fun _ => rfl⟩

def rows0 : Fin 2 → ℕ := fun _ => 0
def cols2 : Fin 2 → ℕ := fun _ => 2
def AA : ∀ i : Fin 2, Matrix (Fin (rows0 i)) (Fin (cols2 i)) ℤ := fun _ => 0

theorem prop3 (n : ℕ) (X : Finset (Fin n)) (hX : X.card = 3) :
    HasAsymmetricRadoProperty AA X := by
  intro color
  have hc : Fintype.card (Fin 2) < Fintype.card {v : Fin n // v ∈ X} := by simp [hX]
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt color hc
  refine ⟨color a, fun j => if j.val = 0 then a else b, ?_, fun i => i.elim0, ?_⟩
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [cols2] at hi hj
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd h hab
    · exact absurd h.symm hab
    · omega
  · intro j
    dsimp only
    split_ifs <;> simp [he]

end OMA.W239

namespace OMA.W239
open Filter OMA.S_arxiv_1906_05614

theorem prob_lb (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose 3 : ℝ) * (p ^ 3 * (1 - p) ^ (n - 3)) ≤ radoProbability AA n p := by
  classical
  have hq : 0 ≤ 1 - p := by linarith
  unfold radoProbability
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((Finset.univ : Finset (Fin n)).powersetCard 3)) ?_)
  · have : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        p ^ 3 * (1 - p) ^ (n - 3) ≤
          (if HasAsymmetricRadoProperty AA X then p ^ X.card * (1 - p) ^ (n - X.card) else 0) := by
      intro X hX
      have h3 := (Finset.mem_powersetCard.1 hX).2
      rw [if_pos (prop3 n X h3), h3]
    refine le_trans ?_ (Finset.sum_le_sum this)
    simp [Finset.card_powersetCard]
  · intro X _ _
    split_ifs
    · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq _)
    · exact le_rfl

theorem choose3 (n : ℕ) (hn : 6 ≤ n) : (n : ℝ) ^ 3 / 48 ≤ (n.choose 3 : ℝ) := by
  have h : Nat.factorial 3 * n.choose 3 = n.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  have h2 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp [Nat.descFactorial]
    ring
  rw [h2] at h
  have h4 : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h5 : ((Nat.factorial 3 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at h5
    simp [Nat.factorial] at h5
    linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 6) (by linarith : (0:ℝ) ≤ n)]

theorem lb (n : ℕ) (hn : 6 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    δ ^ 3 / 96 ≤ (n.choose 3 : ℝ) * ((δ / n) ^ 3 * (1 - δ / n) ^ (n - 3)) := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hb : 1 - δ ≤ (1 - δ / n) ^ (n - 3) := by
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(δ / n) by
      have : δ / n ≤ 1 := by rw [div_le_one hnpos]; linarith
      linarith) (n - 3)
    have hc : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at hpow
    have hm : ((n : ℝ) - 3) * (δ / n) ≤ δ := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hnpos]
      nlinarith
    have e : (1 : ℝ) - δ / n = 1 + -(δ / n) := by ring
    rw [e]
    nlinarith
  have hc3 := choose3 n hn
  have e1 : (δ / n) ^ 3 = δ ^ 3 / (n : ℝ) ^ 3 := by rw [div_pow]
  rw [e1]
  have hp : 0 < (n : ℝ) ^ 3 := by positivity
  have hd3 : 0 < δ ^ 3 := by positivity
  have k1 : δ ^ 3 / 48 ≤ (n.choose 3 : ℝ) * (δ ^ 3 / (n : ℝ) ^ 3) := by
    rw [mul_div_assoc', le_div_iff₀ hp]
    nlinarith
  have k2 : (1 : ℝ) / 2 ≤ (1 - δ / n) ^ (n - 3) := by linarith
  have k3 : 0 ≤ (n.choose 3 : ℝ) * (δ ^ 3 / (n : ℝ) ^ 3) := by positivity
  calc δ ^ 3 / 96 = δ ^ 3 / 48 * (1 / 2) := by ring
    _ ≤ (n.choose 3 : ℝ) * (δ ^ 3 / (n : ℝ) ^ 3) * (1 / 2) := by nlinarith
    _ ≤ (n.choose 3 : ℝ) * (δ ^ 3 / (n : ℝ) ^ 3) * (1 - δ / n) ^ (n - 3) :=
        mul_le_mul_of_nonneg_left k2 k3
    _ = _ := by ring

end OMA.W239

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := by
  intro h
  obtain ⟨c, C, hc, _, hall⟩ := h 0 OMA.W239.rows0 OMA.W239.cols2 OMA.W239.AA
    (fun i => OMA.W239.rado (OMA.W239.AA i)) (fun i j _ => le_rfl)
  set δ : ℝ := min c (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hc (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδc : δ ≤ c := min_le_left _ _
  have hmem : ∀ n : ℕ, δ / n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]
      linarith
  have h0 := (hall (fun n => ⟨δ / n, hmem n⟩)).2
  have hA : OMA.S_arxiv_1906_05614.asymmetricDensity (OMA.W239.AA 0) (OMA.W239.AA 1) = 1 :=
    OMA.W239.adens _ _
  rw [hA, inv_one] at h0
  have hev : ∀ᶠ n : ℕ in atTop, δ / (n : ℝ) ≤ c * (n : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hδc this.le
  have ht := h0 hev
  have hpos : (0 : ℝ) < δ ^ 3 / 96 := by positivity
  have := (ht.eventually (gt_mem_nhds hpos))
  obtain ⟨n, hn⟩ := (this.and (eventually_ge_atTop 6)).exists
  have l1 := OMA.W239.lb n hn.2 δ hδ0 hδ1
  have l2 := OMA.W239.prob_lb n (δ / n) (hmem n).1 (hmem n).2
  linarith [hn.1]
