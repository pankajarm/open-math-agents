import OMAStatements.S_arxiv_2309_05149_c2
import Mathlib

namespace P2309
open OMA.S_arxiv_2309_05149_c2 Finset

variable {I : Type} [Fintype I]

lemma prob_all (p : ℝ) (A : I → Bool → Prop) [∀ i b, Decidable (A i b)] :
    prob p {g | ∀ i, A i (g i)}
      = ∏ i, ((if A i true then p else 0) + (if A i false then 1 - p else 0)) := by
  classical
  have h1 : ∀ i, (if A i true then p else 0) + (if A i false then 1 - p else 0)
      = ∑ b ∈ (Finset.univ : Finset Bool),
        if A i b then (if b = true then p else 1 - p) else 0 := by
    intro i; simp
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold prob
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : ∀ i, A i (g i)
  · rw [if_pos (by exact h)]
    exact Finset.prod_congr rfl fun i _ => by rw [if_pos (h i)]
  · rw [if_neg (by exact h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

lemma prob_univ (p : ℝ) : prob p (Set.univ : Set (I → Bool)) = 1 := by
  have h := prob_all (I := I) p (fun _ _ => True)
  simpa [Set.ofPred_true] using h

lemma prob_true (p : ℝ) (T : Finset I) : prob p {g | ∀ i ∈ T, g i = true} = p ^ T.card := by
  classical
  have h := prob_all (I := I) p (fun i b => i ∈ T → b = true)
  rw [h, ← Finset.prod_const]
  have h2 : ∀ i, ((if i ∈ T → true = true then p else 0) + (if i ∈ T → false = true then 1 - p else 0))
      = if i ∈ T then p else 1 := by
    intro i; by_cases hi : i ∈ T <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter]

lemma prob_false (p : ℝ) : prob p {g : I → Bool | ∀ i, g i = false} = (1 - p) ^ Fintype.card I := by
  have h := prob_all (I := I) p (fun _ b => b = false)
  rw [h]; simp

lemma w_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : I → Bool) :
    0 ≤ ∏ i, (if g i = true then p else 1 - p) :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma prob_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {E F : Set (I → Bool)} (h : E ⊆ F) :
    prob p E ≤ prob p F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hE : g ∈ E
  · rw [if_pos hE, if_pos (h hE)]
  · rw [if_neg hE]; split_ifs
    · exact w_nonneg h0 h1 g
    · exact le_rfl

lemma prob_biUnion {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {J : Type} (s : Finset J)
    (E : J → Set (I → Bool)) : prob p {g | ∃ j ∈ s, g ∈ E j} ≤ ∑ j ∈ s, prob p (E j) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  have hn : ∀ j ∈ s, 0 ≤ if g ∈ E j then ∏ i, (if g i = true then p else 1 - p) else 0 := by
    intro j _; split_ifs
    · exact w_nonneg h0 h1 g
    · exact le_rfl
  split_ifs with h
  · obtain ⟨j, hj, hg⟩ := h
    refine le_trans ?_ (Finset.single_le_sum hn hj)
    rw [if_pos hg]
  · exact Finset.sum_nonneg hn

lemma prob_compl (p : ℝ) (E : Set (I → Bool)) : prob p E + prob p Eᶜ = 1 := by
  classical
  rw [← prob_univ (I := I) p]
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g ∈ E <;> simp [h]

lemma le_tv (n m k : ℕ) (p q : ℝ) (E : Set (Set (Finset (Fin n)))) :
    prob q (linialMeshulam (n := n) k ⁻¹' E) - prob p (neighborComplex (n := n) m ⁻¹' E)
      ≤ tvDist n m k p q := by
  have h := le_ciSup (f := fun E : Set (Set (Finset (Fin n))) =>
    |prob p (neighborComplex (n := n) m ⁻¹' E) - prob q (linialMeshulam (n := n) k ⁻¹' E)|)
    (Set.finite_range _).bddAbove E
  refine le_trans ?_ h
  rw [abs_sub_comm]
  exact le_abs_self _

lemma face_le {n m k : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset (Fin n)) (hS : S.card = k)
    (hp : p ^ (m * k) ≤ ((n : ℝ) ^ m)⁻¹) (hn : 0 < n) :
    prob p {g | S ∈ neighborComplex (n := n) m g} ≤ 1 / (m.factorial : ℝ) := by
  classical
  let T : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun W => (W ×ˢ S).image fun x => s(x.1, x.2)
  have hT : ∀ W ∈ (univ \ S).powersetCard m, (T W).card = m * k := by
    intro W hW
    obtain ⟨hW1, hW2⟩ := Finset.mem_powersetCard.mp hW
    rw [Finset.card_image_of_injOn, Finset.card_product, hW2, hS]
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hcd
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · simp only at h1
      have := (Finset.mem_sdiff.mp (hW1 hab.1)).2
      exact absurd (h1 ▸ hcd.2) this
  have hsub : {g | S ∈ neighborComplex (n := n) m g} ⊆
      {g | ∃ W ∈ (univ \ S).powersetCard m, g ∈ {g : Sym2 (Fin n) → Bool | ∀ i ∈ T W, g i = true}} := by
    intro g hg
    have hg' : m ≤ Nat.card {v : Fin n // v ∉ S ∧ ∀ u ∈ S, g s(v, u) = true} := hg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hg'
    obtain ⟨W, hW1, hW2⟩ := Finset.exists_subset_card_eq hg'
    refine ⟨W, Finset.mem_powersetCard.mpr ⟨fun v hv => ?_, hW2⟩, ?_⟩
    · simpa using (Finset.mem_filter.mp (hW1 hv)).2.1
    · intro i hi
      obtain ⟨⟨v, u⟩, hvu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hv, hu⟩ := Finset.mem_product.mp hvu
      exact (Finset.mem_filter.mp (hW1 hv)).2.2 u hu
  refine (prob_mono h0 h1 hsub).trans ((prob_biUnion h0 h1 _ _).trans ?_)
  rw [Finset.sum_congr rfl fun W hW => by rw [prob_true, hT W hW], Finset.sum_const,
    Finset.card_powersetCard, nsmul_eq_mul]
  have hc : (((univ \ S).card.choose m : ℕ) : ℝ) ≤ (n : ℝ) ^ m / m.factorial := by
    refine (Nat.choose_le_pow_div m _).trans ?_
    have : (univ \ S).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    gcongr
  have hn' : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  calc _ ≤ (n : ℝ) ^ m / m.factorial * ((n : ℝ) ^ m)⁻¹ := by
        refine mul_le_mul hc hp (by positivity) (by positivity)
    _ = 1 / (m.factorial : ℝ) := by field_simp

lemma choose_ge (n k : ℕ) (hk : 1 ≤ k) (h : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have h1 : 1 ≤ n.choose j := Nat.choose_pos (by omega)
    rcases Nat.lt_or_ge (j + 1) n with h2 | h2
    · have := ih (j + 1) hk h2
      omega
    · have h3 : n = j + 1 := by omega
      subst h3
      simp

section params
variable {n k : ℕ}

lemma beta_bd (hn : 2 ≤ n) (hk : 2 ≤ k) : 0 < beta n k ∧ beta n k ≤ k := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : 0 < 1 / (n : ℝ) := by positivity
  unfold beta
  constructor <;> linarith

lemma exp_eq (hn : 2 ≤ n) (hk : 2 ≤ k) : 1 - (k : ℝ) / beta n k = -(1 / ((n : ℝ) * k - 1)) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (0 : ℝ) < (n : ℝ) * k - 1 := by nlinarith
  have h4 : beta n k = ((n : ℝ) * k - 1) / n := by unfold beta; field_simp
  have h5 := h3.ne'
  rw [h4, div_div_eq_mul_div, eq_comm, ← neg_div, div_eq_iff h5, sub_mul, div_mul_cancel₀ _ h5]
  ring

lemma edge_bd (hn : 2 ≤ n) (hk : 2 ≤ k) : 0 ≤ edgeProb n k ∧ edgeProb n k ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by unfold edgeProb; positivity, Real.rpow_le_one_of_one_le_of_nonpos h1 ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (beta_bd hn hk).1.le

lemma edge_pow (hn : 2 ≤ n) (hk : 2 ≤ k) (m : ℕ) :
    edgeProb n k ^ (m * k) ≤ ((n : ℝ) ^ m)⁻¹ := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨hb0, hb⟩ := beta_bd hn hk
  rw [edgeProb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast,
    ← Real.rpow_neg (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  push_cast
  have h2 : (1 : ℝ) ≤ k / beta n k := by rwa [one_le_div hb0]
  have h3 : -1 / beta n k * (m * k) = -(m * (k / beta n k)) := by ring
  rw [h3]
  have : (0 : ℝ) ≤ m := by positivity
  nlinarith

lemma face_bd (hn : 2 ≤ n) (hk : 2 ≤ k) (m : ℕ) : 0 ≤ faceProb n m k ∧ faceProb n m k ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by unfold faceProb; positivity, Real.rpow_le_one_of_one_le_of_nonpos h1 ?_⟩
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  obtain ⟨hb0, hb⟩ := beta_bd hn hk
  have h2 : (1 : ℝ) ≤ k / beta n k := by rwa [one_le_div hb0]
  linarith

lemma face_ge (hn : 2 ≤ n) (hk : 2 ≤ k) {m : ℕ} (hm : m ≤ n) : (n : ℝ)⁻¹ ≤ faceProb n m k := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (m : ℝ) ≤ n := by exact_mod_cast hm
  rw [← Real.rpow_neg_one, faceProb, exp_eq hn hk]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h4 : (m : ℝ) ≤ n * k - 1 := by nlinarith
  have h5 : (0 : ℝ) < n * k - 1 := by nlinarith
  have h6 : (m : ℝ) * (1 / (n * k - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one h5]; exact h4
  linarith

/-- If `q < 1/2` then `n ≤ m²` (for `m` large). -/
lemma small_n (hn : 2 ≤ n) (hk : 2 ≤ k) {m : ℕ} (hm : 100 ≤ m) (hq : faceProb n m k < 1 / 2) :
    n ≤ m ^ 2 := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h5 : (0 : ℝ) < n * k - 1 := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h6 := Real.log_lt_log (by unfold faceProb; positivity) hq
  rw [faceProb, Real.log_rpow hn0, exp_eq hn hk,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]] at h6
  have h7 : Real.log 2 * (n * k - 1) < m * Real.log n := by
    have : m * (1 / (n * k - 1)) * Real.log n > Real.log 2 := by linarith
    rw [gt_iff_lt, mul_one_div, div_mul_eq_mul_div, lt_div_iff₀ h5] at this
    exact this
  have h8 := Real.log_two_gt_d9
  have h9 : (n : ℝ) / 2 < m * Real.log n := by nlinarith
  -- log n ≤ 4 n^(1/4)
  set x : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx4 : x ^ 4 = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h10 : Real.log n ≤ 4 * x := by
    have := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [← hx] at this; linarith
  by_contra hc
  have h11 : ((m : ℝ)) ^ 2 < n := by exact_mod_cast not_le.mp hc
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have h12 : (m : ℝ) < x ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (m : ℝ) ^ 2 < n := h11
      _ = (x ^ 2) ^ 2 := by rw [← hx4]; ring
  have h13 : x ^ 3 < 8 * m := by
    have : x ^ 4 / 2 < m * (4 * x) := by
      rw [hx4]; exact h9.trans_le (by gcongr)
    have : x * x ^ 3 < x * (8 * m) := by nlinarith
    exact lt_of_mul_lt_mul_left this hx0.le
  have h14 : 10 < x := by
    by_contra h; nlinarith
  nlinarith [sq_nonneg x]

end params

lemma ev_small (k : ℕ) : ∃ M : ℕ, ∀ m ≥ M, ((m : ℝ) ^ 2) ^ k / m.factorial ≤ 1 / 4 := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (show (1 : ℝ) < 2 by norm_num)
  have h2 := FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ)
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  have h4 := h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h4
  refine ⟨M, fun m hm => ?_⟩
  have := (hM m hm).le
  rw [← pow_mul]
  refine le_trans (le_of_eq ?_) this
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

lemma unif (k : ℕ) (hk : 2 ≤ k) : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ 2,
    1 / 4 ≤ tvDist n m k (edgeProb n k) (faceProb n m k) := by
  classical
  obtain ⟨M, hM⟩ := ev_small k
  refine ⟨max M 100, fun m hm n hn => ?_⟩
  have hm1 : 100 ≤ m := (le_max_right _ _).trans hm
  have hm2 := hM m ((le_max_left _ _).trans hm)
  obtain ⟨hp0, hp1⟩ := edge_bd hn hk
  obtain ⟨hq0, hq1⟩ := face_bd hn hk m
  have hfac : (m.factorial : ℝ) ≥ 100 := by
    exact_mod_cast hm1.trans (Nat.self_le_factorial m)
  have hfac' : 1 / (m.factorial : ℝ) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le <;> linarith
  by_cases hA : n < m + (k - 1)
  · -- too few vertices: a small set has fewer than `m` common neighbors
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := min n (k - 1)) (by simp)
    have h := le_tv n m k (edgeProb n k) (faceProb n m k) {F | S ∈ F}
    have h1 : linialMeshulam (n := n) k ⁻¹' {F | S ∈ F} = Set.univ := by
      ext h; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Or.inl (by rw [hS]; omega)
    have h2 : neighborComplex (n := n) m ⁻¹' {F | S ∈ F} ⊆ {g | ∀ i : Sym2 (Fin n), False} := by
      intro g hg
      exfalso
      have hg' : m ≤ Nat.card {v : Fin n // v ∉ S ∧ ∀ u ∈ S, g s(v, u) = true} := hg
      have h3 : Nat.card {v : Fin n // v ∉ S ∧ ∀ u ∈ S, g s(v, u) = true} ≤ (univ \ S).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_le_card fun v hv => ?_
        simpa using (Finset.mem_filter.mp hv).2.1
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hS, Finset.card_univ,
        Fintype.card_fin] at h3
      omega
    have h3 := prob_mono hp0 hp1 h2
    have h4 := prob_all (I := Sym2 (Fin n)) (edgeProb n k) (fun _ _ => False)
    have h5 : Fintype.card (Sym2 (Fin n)) ≠ 0 := by
      have : Nonempty (Sym2 (Fin n)) := ⟨s(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      exact Fintype.card_ne_zero
    rw [h4] at h3
    rw [h1, prob_univ] at h
    simp only [if_false, add_zero, Finset.prod_const, Finset.card_univ, zero_pow h5] at h3
    linarith
  · have hmn : m ≤ n := by omega
    have hkn : k < n := by omega
    by_cases hq : 1 / 2 ≤ faceProb n m k
    · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
        (n := k) (by simp; omega)
      have h := le_tv n m k (edgeProb n k) (faceProb n m k) {F | S ∈ F}
      have h1 : linialMeshulam (n := n) k ⁻¹' {F | S ∈ F}
          = {h | ∀ i ∈ ({⟨S, hS⟩} : Finset {S : Finset (Fin n) // S.card = k}), h i = true} := by
        ext h
        simp [linialMeshulam, hS]
      have h2 := face_le hp0 hp1 S hS (edge_pow hn hk m) (by omega)
      rw [h1, prob_true] at h
      simp only [Finset.card_singleton, pow_one] at h
      have h3 : neighborComplex (n := n) m ⁻¹' {F | S ∈ F}
        = {g | S ∈ neighborComplex (n := n) m g} := rfl
      rw [h3] at h
      linarith
    · have hn2 := small_n hn hk hm1 (not_le.mp hq)
      have h := le_tv n m k (edgeProb n k) (faceProb n m k) {F | ∃ S ∈ F, S.card = k}
      have hcard : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
        rw [Fintype.card_finset_len, Fintype.card_fin]
      have h1 : (linialMeshulam (n := n) k ⁻¹' {F | ∃ S ∈ F, S.card = k})ᶜ
          ⊆ {h | ∀ i, h i = false} := by
        intro h hh i
        by_contra hi
        exact hh ⟨i.1, Or.inr ⟨i.2, by simpa using hi⟩, i.2⟩
      have h2 := prob_mono hq0 hq1 h1
      have h3 := prob_compl (faceProb n m k) (linialMeshulam (n := n) k ⁻¹' {F | ∃ S ∈ F, S.card = k})
      rw [prob_false, hcard] at h2
      have h4 : (1 - faceProb n m k) ^ n.choose k ≤ 1 / 2 := by
        have h5 := choose_ge n k (by omega) hkn
        have h6 := face_ge hn hk hmn
        have h7 : 1 - faceProb n m k ≤ Real.exp (-(n : ℝ)⁻¹) := by
          have := Real.add_one_le_exp (-(n : ℝ)⁻¹); linarith
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        calc (1 - faceProb n m k) ^ n.choose k ≤ (1 - faceProb n m k) ^ n :=
              pow_le_pow_of_le_one (by linarith) (by linarith) h5
          _ ≤ Real.exp (-(n : ℝ)⁻¹) ^ n := by gcongr
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
          _ ≤ 1 / 2 := by
              have := Real.exp_one_gt_d9
              rw [Real.exp_neg, ← one_div]
              apply one_div_le_one_div_of_le <;> linarith
      have h8 : prob (edgeProb n k) (neighborComplex (n := n) m ⁻¹' {F | ∃ S ∈ F, S.card = k})
          ≤ 1 / 4 := by
        have h9 : neighborComplex (n := n) m ⁻¹' {F | ∃ S ∈ F, S.card = k}
            ⊆ {g | ∃ S ∈ (univ : Finset (Fin n)).powersetCard k,
              g ∈ {g | S ∈ neighborComplex (n := n) m g}} := by
          rintro g ⟨S, hS, hc⟩
          exact ⟨S, by simp [hc], hS⟩
        refine (prob_mono hp0 hp1 h9).trans ((prob_biUnion hp0 hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun S hS => face_le hp0 hp1 S (Finset.mem_powersetCard.mp hS).2
          (edge_pow hn hk m) (by omega)).trans ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one_div]
        refine le_trans ?_ hm2
        have h10 : ((n.choose k : ℕ) : ℝ) ≤ ((m : ℝ) ^ 2) ^ k := by
          exact_mod_cast (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_left hn2 k)
        gcongr
      linarith

end P2309

open P2309 OMA.S_arxiv_2309_05149_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05149_c2.main := by
  intro k hk
  refine ⟨unif k hk, ?_⟩
  rintro ⟨n, hn, ht⟩
  obtain ⟨M, hM⟩ := unif k hk
  have h1 := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
  exact absurd (hN (max M N) (le_max_right _ _))
    (not_lt.mpr (hM (max M N) (le_max_left _ _) _ (hn _)))
