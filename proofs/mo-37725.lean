import OMAStatements.S_mo_37725

open OMA.S_mo_37725 OMA.S_mo_37725.Polygon OMA.S_mo_37725.MO37725

section MO37725Proof

private lemma bounded_iff {d m : ℕ} (p : Finset (Fin d) → Bool) (r : Trial d m)
    (cap j : ℕ) (hj : j ≤ cap) :
    j ≤ bounded p r cap ↔
      ∃ W : Finset (Finset (Fin d)), W.card = j ∧
        ∀ s ∈ W, p s = true ∧ hashBits r.1 s = r.2 := by
  unfold bounded
  rw [le_min_iff]
  simp only [hj, true_and]
  constructor
  · intro hcard
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨W, hWcard, fun s hs => ?_⟩
    have hmem := hWsub hs
    simp only [cell, solutions, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · rintro ⟨W, hWcard, hW⟩
    have hsub : W ⊆ cell (solutions p) r := by
      intro s hs
      simp only [cell, solutions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hW s hs
    rw [← hWcard]
    exact Finset.card_le_card hsub

private lemma card_bucket (m : ℕ) : Fintype.card (Bucket m) = 2 ^ m := by
  simp [Bucket, ZMod.card]

private lemma card_trial (d m : ℕ) :
    Fintype.card (Trial d m) = Fintype.card (MatrixBits d m) * 2 ^ m := by
  dsimp [Trial]
  rw [Fintype.card_prod, card_bucket]

private lemma card_hash_eq {d m : ℕ} (s : Finset (Fin d)) :
    (Finset.univ.filter (fun r : Trial d m => hashBits r.1 s = r.2)).card * 2 ^ m =
      Fintype.card (Trial d m) := by
  classical
  rw [card_trial]
  congr 1
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun r => r.1.1
      invFun := fun a => ⟨(a, hashBits a s), rfl⟩
      left_inv := fun r => by
        rcases r with ⟨⟨a, b⟩, h⟩
        ext <;> simp_all
      right_inv := fun _ => rfl }

private lemma card_hash_pair_aux {d m : ℕ} (s₁ s₂ : Finset (Fin d)) (j₀ : Fin d)
    (hj₁ : j₀ ∈ s₁) (hj₂ : j₀ ∉ s₂) :
    (Finset.univ.filter (fun r : Trial d m =>
      hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2)).card * (2 ^ m) ^ 2 =
      Fintype.card (Trial d m) := by
  classical
  let R := { j : Fin d // j ≠ j₀ } → Bucket m
  have hmat : Fintype.card (MatrixBits d m) = 2 ^ m * Fintype.card R := by
    have he := (Equiv.piSplitAt j₀ (fun _ : Fin d => Bucket m))
    calc Fintype.card (MatrixBits d m)
        = Fintype.card (Bucket m × R) := Fintype.card_congr he
      _ = Fintype.card (Bucket m) * Fintype.card R := Fintype.card_prod _ _
      _ = 2 ^ m * Fintype.card R := by rw [card_bucket]
  have hsub : (Finset.univ.filter (fun r : Trial d m =>
      hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2)).card = Fintype.card R := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun r j => r.1.1 j.1
        invFun := fun g =>
          let a : MatrixBits d m := fun j =>
            if h : j = j₀ then
              (∑ i ∈ s₂, if h₂ : i = j₀ then 0 else g ⟨i, h₂⟩) -
              (∑ i ∈ s₁.erase j₀, if h₁ : i = j₀ then 0 else g ⟨i, h₁⟩)
            else g ⟨j, h⟩
          ⟨(a, hashBits a s₂), by
            refine ⟨?_, rfl⟩
            have hs2 : hashBits a s₂ = ∑ i ∈ s₂, if h₂ : i = j₀ then 0 else g ⟨i, h₂⟩ := by
              unfold hashBits
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ j₀ := fun heq => hj₂ (heq ▸ hi)
              simp [a, hne]
            have hse : ∑ i ∈ s₁.erase j₀, a i =
                ∑ i ∈ s₁.erase j₀, if h₁ : i = j₀ then 0 else g ⟨i, h₁⟩ := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
              simp [a, hne]
            unfold hashBits
            rw [← Finset.add_sum_erase s₁ a hj₁]
            change a j₀ + ∑ i ∈ s₁.erase j₀, a i = hashBits a s₂
            rw [hs2, hse]
            simp [a]⟩
        left_inv := fun r => by
          rcases r with ⟨⟨a, b⟩, h₁, h₂⟩
          have ha : (fun j : Fin d =>
              if h : j = j₀ then
                (∑ i ∈ s₂, if h₂' : i = j₀ then 0 else a i) -
                (∑ i ∈ s₁.erase j₀, if h₁' : i = j₀ then 0 else a i)
              else a j) = a := by
            funext j
            by_cases h : j = j₀
            · subst h
              simp only [↓reduceDIte]
              have hs2 : ∑ i ∈ s₂, (if h₂' : i = j then 0 else a i) = hashBits a s₂ := by
                unfold hashBits
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ j := fun heq => hj₂ (heq ▸ hi)
                simp [hne]
              have hse : ∑ i ∈ s₁.erase j, (if h₁' : i = j then 0 else a i) =
                  ∑ i ∈ s₁.erase j, a i := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ j := (Finset.mem_erase.mp hi).1
                simp [hne]
              rw [hs2, hse, h₂, ← h₁]
              unfold hashBits
              rw [← Finset.add_sum_erase s₁ a hj₁]
              abel
            · simp [h]
          apply Subtype.ext
          apply Prod.ext
          · exact ha
          · simp only [ha]
            exact h₂
        right_inv := fun g => by
          funext j
          simp [j.2] }
  rw [card_trial, hmat, hsub]
  ring

private lemma card_hash_pair_eq {d m : ℕ} (s₁ s₂ : Finset (Fin d)) (hne : s₁ ≠ s₂) :
    (Finset.univ.filter (fun r : Trial d m =>
      hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2)).card * (2 ^ m) ^ 2 =
      Fintype.card (Trial d m) := by
  by_cases h : ∃ j₀, j₀ ∈ s₁ ∧ j₀ ∉ s₂
  · obtain ⟨j₀, hj₁, hj₂⟩ := h
    exact card_hash_pair_aux s₁ s₂ j₀ hj₁ hj₂
  · push_neg at h
    have hsub1 : s₁ ⊆ s₂ := h
    have hnot : ¬ s₂ ⊆ s₁ := fun hsub2 => hne (Finset.Subset.antisymm hsub1 hsub2)
    obtain ⟨j₀, hj₂, hj₁⟩ := Finset.not_subset.mp hnot
    have heq : (Finset.univ.filter (fun r : Trial d m =>
        hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2)) =
      (Finset.univ.filter (fun r : Trial d m =>
        hashBits r.1 s₂ = r.2 ∧ hashBits r.1 s₁ = r.2)) := by
      ext r
      simp [and_comm]
    rw [heq]
    exact card_hash_pair_aux s₂ s₁ j₀ hj₂ hj₁

private lemma card_hash_eq_q {d m : ℕ} (s : Finset (Fin d)) :
    (∑ r : Trial d m, if hashBits r.1 s = r.2 then (1 : ℚ) else 0) =
      (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) := by
  classical
  have h := congrArg (fun n : ℕ => (n : ℚ)) (card_hash_eq (m := m) s)
  push_cast at h
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  rw [show (∑ r : Trial d m, if hashBits r.1 s = r.2 then (1 : ℚ) else 0) =
      ((Finset.univ.filter (fun r : Trial d m => hashBits r.1 s = r.2)).card : ℚ) by
    simp [Finset.sum_boole]]
  field_simp [hpos]
  linarith

private lemma card_hash_pair_eq_q {d m : ℕ} (s₁ s₂ : Finset (Fin d)) (hne : s₁ ≠ s₂) :
    (∑ r : Trial d m, if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0) =
      (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2 := by
  classical
  have h := congrArg (fun n : ℕ => (n : ℚ)) (card_hash_pair_eq (m := m) s₁ s₂ hne)
  push_cast at h
  have hpos : (2 ^ m : ℚ) ^ 2 ≠ 0 := by positivity
  rw [show (∑ r : Trial d m,
        if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0) =
      ((Finset.univ.filter (fun r : Trial d m =>
        hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2)).card : ℚ) by
    simp [Finset.sum_boole]]
  field_simp [hpos]
  linarith

private lemma sum_cell_card {d m : ℕ} (S : Finset (Finset (Fin d))) :
    (∑ r : Trial d m, ((cell S r).card : ℚ)) =
      (S.card : ℚ) * (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) := by
  classical
  have hrewrite : ∀ r : Trial d m,
      ((cell S r).card : ℚ) = ∑ s ∈ S, if hashBits r.1 s = r.2 then (1 : ℚ) else 0 := by
    intro r
    simp [cell, Finset.sum_boole]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  simp_rw [card_hash_eq_q]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_cell_card_sq {d m : ℕ} (S : Finset (Finset (Fin d))) :
    (∑ r : Trial d m, ((cell S r).card : ℚ) ^ 2) =
      (S.card : ℚ) * (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) +
      (S.card : ℚ) * ((S.card : ℚ) - 1) * (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2 := by
  classical
  have hrewrite : ∀ r : Trial d m,
      ((cell S r).card : ℚ) ^ 2 =
        ∑ s₁ ∈ S, ∑ s₂ ∈ S,
          if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0 := by
    intro r
    rw [show ((cell S r).card : ℚ) =
        ∑ s ∈ S, if hashBits r.1 s = r.2 then (1 : ℚ) else 0 by simp [cell, Finset.sum_boole]]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    by_cases h1 : hashBits r.1 s₁ = r.2 <;> by_cases h2 : hashBits r.1 s₂ = r.2 <;> simp [h1, h2]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  have hinner : ∀ s₁ ∈ S,
      (∑ r : Trial d m, ∑ s₂ ∈ S,
        if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0) =
      (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) +
      ((S.card : ℚ) - 1) * ((Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2) := by
    intro s₁ hs₁
    rw [Finset.sum_comm, ← Finset.add_sum_erase S _ hs₁]
    have hdiag : (∑ r : Trial d m,
        if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₁ = r.2 then (1 : ℚ) else 0) =
      (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) := by
      simpa using card_hash_eq_q (m := m) s₁
    have hoff : (∑ s₂ ∈ S.erase s₁, ∑ r : Trial d m,
        if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0) =
      ((S.erase s₁).card : ℚ) * ((Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2) := by
      calc (∑ s₂ ∈ S.erase s₁, ∑ r : Trial d m,
              if hashBits r.1 s₁ = r.2 ∧ hashBits r.1 s₂ = r.2 then (1 : ℚ) else 0)
          = ∑ _s₂ ∈ S.erase s₁, (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2 := by
            refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
            exact card_hash_pair_eq_q (m := m) s₁ s₂ (Finset.mem_erase.mp hs₂).1.symm
        _ = ((S.erase s₁).card : ℚ) * ((Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [hdiag, hoff, Finset.card_erase_of_mem hs₁]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₁, hs₁⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_cell_var_le {d m : ℕ} (S : Finset (Finset (Fin d))) :
    (∑ r : Trial d m, (((cell S r).card : ℚ) - (S.card : ℚ) / (2 ^ m : ℚ)) ^ 2) ≤
      (S.card : ℚ) * (Fintype.card (Trial d m) : ℚ) / (2 ^ m : ℚ) := by
  set μ : ℚ := (S.card : ℚ) / (2 ^ m : ℚ)
  set T : ℚ := (Fintype.card (Trial d m) : ℚ)
  have hexp : ∀ r : Trial d m,
      (((cell S r).card : ℚ) - μ) ^ 2 =
        ((cell S r).card : ℚ) ^ 2 - 2 * μ * ((cell S r).card : ℚ) + μ ^ 2 := by
    intro r; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cell_card_sq, sum_cell_card]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hT : (0 : ℚ) ≤ T := by positivity
  have hN : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
  have hdiff : (S.card : ℚ) * T / (2 ^ m : ℚ) +
      (S.card : ℚ) * ((S.card : ℚ) - 1) * T / (2 ^ m : ℚ) ^ 2 -
      2 * μ * ((S.card : ℚ) * T / (2 ^ m : ℚ)) + T * μ ^ 2 =
      (S.card : ℚ) * T / (2 ^ m : ℚ) - (S.card : ℚ) * T / (2 ^ m : ℚ) ^ 2 := by
    dsimp [μ]
    field_simp [hM.ne']
    ring
  rw [hdiff]
  have hnn : (0 : ℚ) ≤ (S.card : ℚ) * T / (2 ^ m : ℚ) ^ 2 := by positivity
  linarith

private abbrev badAt {d : ℕ} (p : Finset (Fin d) → Bool) (q : ℕ)
    (i : Fin (d + 1)) (t : Trial d i.val) : Prop :=
  (2 ^ i.val * width d q ≤ (solutions p).card ∧
    ((solutions p).card : ℚ) / (2 ^ i.val : ℚ) / (q : ℚ) <
      |((cell (solutions p) t).card : ℚ) - ((solutions p).card : ℚ) / (2 ^ i.val : ℚ)|) ∨
  (¬ (2 ^ i.val * width d q ≤ (solutions p).card) ∧
    2 * width d q ≤ (cell (solutions p) t).card)

private lemma badAt_card_le {d : ℕ} (p : Finset (Fin d) → Bool) (q : ℕ) (hq : 2 ≤ q)
    (hN : 1 ≤ (solutions p).card) (i : Fin (d + 1)) :
    4 * ((d + 1 : ℕ) : ℚ) *
      ((Finset.univ.filter (fun t : Trial d i.val => badAt p q i t)).card : ℚ) ≤
      (Fintype.card (Trial d i.val) : ℚ) := by
  classical
  set S := solutions p
  set N := S.card
  set L := width d q
  set M : ℚ := (2 ^ i.val : ℚ)
  set μ : ℚ := (N : ℚ) / M
  set T : ℚ := (Fintype.card (Trial d i.val) : ℚ)
  set B := Finset.univ.filter (fun t : Trial d i.val => badAt p q i t)
  have hM : (0 : ℚ) < M := by positivity
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hd_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
  have hL_eq : (L : ℚ) = 4 * ((d + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 := by
    simp [L, width]
  have hL_pos : (0 : ℚ) < (L : ℚ) := by rw [hL_eq]; positivity
  have hvar : (∑ t ∈ B, (((cell S t).card : ℚ) - μ) ^ 2) ≤ μ * T := by
    calc (∑ t ∈ B, (((cell S t).card : ℚ) - μ) ^ 2)
        ≤ ∑ t : Trial d i.val, (((cell S t).card : ℚ) - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ (N : ℚ) * T / M := sum_cell_var_le S
      _ = μ * T := by dsimp [μ]; ring
  by_cases hcase : 2 ^ i.val * L ≤ N
  · have hμ_ge : (L : ℚ) ≤ μ := by
      have hc : M * (L : ℚ) ≤ (N : ℚ) := by
        change (2 ^ i.val : ℚ) * (L : ℚ) ≤ (N : ℚ)
        exact_mod_cast hcase
      dsimp [μ]
      exact (le_div_iff₀ hM).mpr (by linarith)
    have hμ_pos : (0 : ℚ) < μ := lt_of_lt_of_le hL_pos hμ_ge
    have hpoint : ∀ t ∈ B, (μ / (q : ℚ)) ^ 2 ≤ (((cell S t).card : ℚ) - μ) ^ 2 := by
      intro t ht
      have hb : badAt p q i t := (Finset.mem_filter.mp ht).2
      have h1' : μ / (q : ℚ) < |((cell S t).card : ℚ) - μ| := by
        rcases hb with ⟨_, h⟩ | ⟨hc, _⟩
        · exact h
        · exact (hc hcase).elim
      have h1 : μ / (q : ℚ) ≤ |((cell S t).card : ℚ) - μ| := le_of_lt h1'
      calc (μ / (q : ℚ)) ^ 2
          ≤ |((cell S t).card : ℚ) - μ| ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (((cell S t).card : ℚ) - μ) ^ 2 := sq_abs _
    have hmarkov : (B.card : ℚ) * (μ / (q : ℚ)) ^ 2 ≤ μ * T := by
      calc (B.card : ℚ) * (μ / (q : ℚ)) ^ 2
          = ∑ _t ∈ B, (μ / (q : ℚ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ B, (((cell S t).card : ℚ) - μ) ^ 2 := Finset.sum_le_sum hpoint
        _ ≤ μ * T := hvar
    have hstep : (B.card : ℚ) * (μ / (q : ℚ) ^ 2) ≤ T := by
      have h1 : μ * ((B.card : ℚ) * (μ / (q : ℚ) ^ 2)) ≤ μ * T := by
        calc μ * ((B.card : ℚ) * (μ / (q : ℚ) ^ 2))
            = (B.card : ℚ) * (μ / (q : ℚ)) ^ 2 := by ring
          _ ≤ μ * T := hmarkov
      exact le_of_mul_le_mul_left h1 hμ_pos
    calc 4 * ((d + 1 : ℕ) : ℚ) * (B.card : ℚ)
        = (B.card : ℚ) * ((L : ℚ) / (q : ℚ) ^ 2) := by
          rw [hL_eq]; field_simp [hq_pos.ne']
      _ ≤ (B.card : ℚ) * (μ / (q : ℚ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hμ_ge (by positivity)
      _ ≤ T := hstep
  · have hμ_lt : μ < (L : ℚ) := by
      have hc : (N : ℚ) < M * (L : ℚ) := by
        change (N : ℚ) < (2 ^ i.val : ℚ) * (L : ℚ)
        exact_mod_cast (Nat.lt_of_not_ge hcase)
      dsimp [μ]
      exact (div_lt_iff₀ hM).mpr (by linarith)
    have hpoint : ∀ t ∈ B, (L : ℚ) ^ 2 ≤ (((cell S t).card : ℚ) - μ) ^ 2 := by
      intro t ht
      have hb : badAt p q i t := (Finset.mem_filter.mp ht).2
      have hb' : 2 * L ≤ (cell S t).card := by
        rcases hb with ⟨hc, _⟩ | ⟨_, h⟩
        · exact (hcase hc).elim
        · exact h
      have h2L : (2 * (L : ℚ)) ≤ ((cell S t).card : ℚ) := by exact_mod_cast hb'
      have h1 : (L : ℚ) ≤ ((cell S t).card : ℚ) - μ := by linarith
      nlinarith
    have hmarkov : (B.card : ℚ) * (L : ℚ) ^ 2 ≤ (L : ℚ) * T := by
      calc (B.card : ℚ) * (L : ℚ) ^ 2
          = ∑ _t ∈ B, (L : ℚ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ B, (((cell S t).card : ℚ) - μ) ^ 2 := Finset.sum_le_sum hpoint
        _ ≤ μ * T := hvar
        _ ≤ (L : ℚ) * T := mul_le_mul_of_nonneg_right hμ_lt.le (by positivity)
    have hstep : (B.card : ℚ) * (L : ℚ) ≤ T := by
      have h1 : (L : ℚ) * ((B.card : ℚ) * (L : ℚ)) ≤ (L : ℚ) * T := by
        linarith
      exact le_of_mul_le_mul_left h1 hL_pos
    have hq_sq : (1 : ℚ) ≤ (q : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      nlinarith
    have h4L : 4 * ((d + 1 : ℕ) : ℚ) ≤ (L : ℚ) := by
      rw [hL_eq]
      nlinarith
    calc 4 * ((d + 1 : ℕ) : ℚ) * (B.card : ℚ)
        ≤ (B.card : ℚ) * (L : ℚ) := by
          have : (0 : ℚ) ≤ (B.card : ℚ) := by positivity
          nlinarith
      _ ≤ T := hstep

private lemma card_filter_eval_eq {d : ℕ} (i : Fin (d + 1)) (P : Trial d i.val → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun r : Coins d => P (r i))).card * Fintype.card (Trial d i.val) =
      (Finset.univ.filter P).card * Fintype.card (Coins d) := by
  classical
  let R := (j : { j : Fin (d + 1) // j ≠ i }) → Trial d j.1.val
  let e := Equiv.piSplitAt i (fun j : Fin (d + 1) => Trial d j.val)
  have hcoins : Fintype.card (Coins d) = Fintype.card (Trial d i.val) * Fintype.card R := by
    calc Fintype.card (Coins d)
        = Fintype.card (Trial d i.val × R) := Fintype.card_congr e
      _ = Fintype.card (Trial d i.val) * Fintype.card R := Fintype.card_prod _ _
  have hfilt : (Finset.univ.filter (fun r : Coins d => P (r i))).card =
      (Finset.univ.filter P).card * Fintype.card R := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun r => (⟨r.1 i, r.2⟩, (e r.1).2)
        invFun := fun p => ⟨e.symm (p.1.1, p.2), by
          change P ((e.symm (p.1.1, p.2)) i)
          have hfst : (e (e.symm (p.1.1, p.2))).1 = p.1.1 := by simp
          change (e (e.symm (p.1.1, p.2))).1 = p.1.1 at hfst
          have heval : (e.symm (p.1.1, p.2)) i = (e (e.symm (p.1.1, p.2))).1 := rfl
          rw [heval, hfst]
          exact p.1.2⟩
        left_inv := fun r => by
          apply Subtype.ext
          exact e.symm_apply_apply r.1
        right_inv := fun p => by
          apply Prod.ext
          · apply Subtype.ext
            dsimp only
            exact congrArg Prod.fst (e.apply_symm_apply (p.1.1, p.2))
          · dsimp only
            exact congrArg Prod.snd (e.apply_symm_apply (p.1.1, p.2)) }
  rw [hcoins, hfilt]
  ring

private lemma bad_union_le {d : ℕ} (p : Finset (Fin d) → Bool) (q : ℕ) (hq : 2 ≤ q)
    (hN : 1 ≤ (solutions p).card) :
    4 * (∑ r : Coins d,
      if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0) ≤
      (Fintype.card (Coins d) : ℚ) := by
  classical
  have hd_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
  have hlevel : ∀ i : Fin (d + 1),
      4 * ((d + 1 : ℕ) : ℚ) *
        (∑ r : Coins d, if badAt p q i (r i) then (1 : ℚ) else 0) ≤
        (Fintype.card (Coins d) : ℚ) := by
    intro i
    have hmarg := congrArg (fun n : ℕ => (n : ℚ))
      (card_filter_eval_eq i (fun t => badAt p q i t))
    push_cast at hmarg
    have hTi : (0 : ℚ) < (Fintype.card (Trial d i.val) : ℚ) := by
      have : Nonempty (Trial d i.val) := ⟨(fun _ _ => 0, fun _ => 0)⟩
      exact_mod_cast Fintype.card_pos (α := Trial d i.val)
    have hb := badAt_card_le p q hq hN i
    have hsum_eq : (∑ r : Coins d, if badAt p q i (r i) then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun r : Coins d => badAt p q i (r i))).card : ℚ) := by
      simp [Finset.sum_boole]
    rw [hsum_eq]
    have hmul : (Fintype.card (Trial d i.val) : ℚ) *
        (4 * ((d + 1 : ℕ) : ℚ) *
          ((Finset.univ.filter (fun r : Coins d => badAt p q i (r i))).card : ℚ)) ≤
        (Fintype.card (Trial d i.val) : ℚ) * (Fintype.card (Coins d) : ℚ) := by
      calc (Fintype.card (Trial d i.val) : ℚ) *
              (4 * ((d + 1 : ℕ) : ℚ) *
                ((Finset.univ.filter (fun r : Coins d => badAt p q i (r i))).card : ℚ))
          = 4 * ((d + 1 : ℕ) : ℚ) *
              (((Finset.univ.filter (fun r : Coins d => badAt p q i (r i))).card : ℚ) *
                (Fintype.card (Trial d i.val) : ℚ)) := by ring
        _ = 4 * ((d + 1 : ℕ) : ℚ) *
              (((Finset.univ.filter (fun t : Trial d i.val => badAt p q i t)).card : ℚ) *
                (Fintype.card (Coins d) : ℚ)) := by rw [hmarg]
        _ = (4 * ((d + 1 : ℕ) : ℚ) *
              ((Finset.univ.filter (fun t : Trial d i.val => badAt p q i t)).card : ℚ)) *
              (Fintype.card (Coins d) : ℚ) := by ring
        _ ≤ (Fintype.card (Trial d i.val) : ℚ) * (Fintype.card (Coins d) : ℚ) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
    exact le_of_mul_le_mul_left hmul hTi
  have hpoint : ∀ r : Coins d,
      (if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0) ≤
        ∑ i : Fin (d + 1), if badAt p q i (r i) then (1 : ℚ) else 0 := by
    intro r
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      calc (1 : ℚ) = (if badAt p q i (r i) then (1 : ℚ) else 0) := by simp [hi]
        _ ≤ ∑ j : Fin (d + 1), if badAt p q j (r j) then (1 : ℚ) else 0 :=
            Finset.single_le_sum (f := fun j : Fin (d + 1) =>
              if badAt p q j (r j) then (1 : ℚ) else 0)
              (fun j _ => by positivity) (Finset.mem_univ i)
    · exact Finset.sum_nonneg (fun j _ => by positivity)
  have hsum_le : ((d + 1 : ℕ) : ℚ) *
      (4 * ∑ r : Coins d,
        if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0) ≤
      ((d + 1 : ℕ) : ℚ) * (Fintype.card (Coins d) : ℚ) := by
    calc ((d + 1 : ℕ) : ℚ) *
            (4 * ∑ r : Coins d,
              if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0)
        ≤ ((d + 1 : ℕ) : ℚ) *
            (4 * ∑ r : Coins d,
              ∑ i : Fin (d + 1), if badAt p q i (r i) then (1 : ℚ) else 0) := by
          apply mul_le_mul_of_nonneg_left _ hd_pos.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum (fun r _ => hpoint r)
      _ = ∑ i : Fin (d + 1),
            4 * ((d + 1 : ℕ) : ℚ) *
              (∑ r : Coins d, if badAt p q i (r i) then (1 : ℚ) else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ _i : Fin (d + 1), (Fintype.card (Coins d) : ℚ) :=
          Finset.sum_le_sum (fun i _ => hlevel i)
      _ = ((d + 1 : ℕ) : ℚ) * (Fintype.card (Coins d) : ℚ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hsum_le hd_pos

private lemma cell_zero_eq {d : ℕ} (S : Finset (Finset (Fin d))) (t : Trial d 0) :
    cell S t = S := by
  ext s
  simp only [cell, Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  funext j
  exact j.elim0

private lemma estimate_good {d : ℕ} (p : Finset (Fin d) → Bool) (q : ℕ) (hq : 2 ≤ q)
    (r : Coins d) (hgood : ∀ i : Fin (d + 1), ¬ badAt p q i (r i)) :
    (q : ℚ) * |(estimate p q r : ℚ) - ((solutions p).card : ℚ)| ≤ ((solutions p).card : ℚ) := by
  set S := solutions p
  set N := S.card
  set L := width d q
  set f : Fin (d + 1) → ℕ := fun i =>
    let y := bounded p (r i) (16 * L)
    if i.val = 0 ∨ 2 * L ≤ y then 2 ^ i.val * y else 0
  have hest : estimate p q r = Finset.univ.sup f := rfl
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hL_pos : 0 < L := by simp [L, width]; positivity
  have hupper : (estimate p q r : ℚ) ≤ (N : ℚ) + (N : ℚ) / (q : ℚ) := by
    rw [hest]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (d + 1))))
      ⟨⟨0, Nat.zero_lt_succ d⟩, Finset.mem_univ _⟩ f
    rw [hi]
    dsimp [f]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h0
      subst hi0
      simp only [Nat.zero_eq, true_or, ↓reduceIte, pow_zero, one_mul]
      have hbd : bounded p (r ⟨0, Nat.zero_lt_succ d⟩) (16 * L) ≤ N := by
        unfold bounded
        rw [cell_zero_eq]
        exact min_le_right _ _
      have hbdq : (bounded p (r ⟨0, Nat.zero_lt_succ d⟩) (16 * L) : ℚ) ≤ (N : ℚ) := by
        exact_mod_cast hbd
      have hnn : (0 : ℚ) ≤ (N : ℚ) / (q : ℚ) := by positivity
      linarith
    · by_cases hcase : 2 ^ i.val * L ≤ N
      · have hnb : |((cell S (r i)).card : ℚ) - (N : ℚ) / (2 ^ i.val : ℚ)| ≤
            (N : ℚ) / (2 ^ i.val : ℚ) / (q : ℚ) :=
          not_lt.mp (fun hlt => hgood i (Or.inl ⟨hcase, hlt⟩))
        split_ifs
        · have hbd : bounded p (r i) (16 * L) ≤ (cell S (r i)).card := min_le_right _ _
          have hbdq : (bounded p (r i) (16 * L) : ℚ) ≤ ((cell S (r i)).card : ℚ) := by
            exact_mod_cast hbd
          have habs := (abs_le.mp hnb).2
          have hM : (0 : ℚ) < (2 ^ i.val : ℚ) := by positivity
          have hmul : (2 ^ i.val : ℚ) * (bounded p (r i) (16 * L) : ℚ) ≤
              (2 ^ i.val : ℚ) * ((N : ℚ) / (2 ^ i.val : ℚ) +
                (N : ℚ) / (2 ^ i.val : ℚ) / (q : ℚ)) :=
            mul_le_mul_of_nonneg_left (le_trans hbdq (by linarith)) hM.le
          have hrhs : (2 ^ i.val : ℚ) * ((N : ℚ) / (2 ^ i.val : ℚ) +
              (N : ℚ) / (2 ^ i.val : ℚ) / (q : ℚ)) = (N : ℚ) + (N : ℚ) / (q : ℚ) := by
            field_simp [hM.ne']
          push_cast
          linarith
        · rw [Nat.cast_zero]
          positivity
      · have hnb : (cell S (r i)).card < 2 * L :=
          not_le.mp (fun hge => hgood i (Or.inr ⟨hcase, hge⟩))
        have hy_lt : bounded p (r i) (16 * L) < 2 * L :=
          lt_of_le_of_lt (min_le_right _ _) hnb
        rw [if_neg (by omega), Nat.cast_zero]
        positivity
  have hlower : (N : ℚ) - (N : ℚ) / (q : ℚ) ≤ (estimate p q r : ℚ) := by
    rw [hest]
    by_cases hsmall : N ≤ 16 * L
    · let i0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
      have hval : f i0 = N := by
        dsimp only [f, bounded]
        rw [if_pos (Or.inl rfl), pow_zero, one_mul, cell_zero_eq, min_eq_right hsmall]
      have hle : N ≤ Finset.univ.sup f := by
        rw [← hval]
        exact Finset.le_sup (Finset.mem_univ i0)
      have hleq : (N : ℚ) ≤ ((Finset.univ.sup f : ℕ) : ℚ) := by exact_mod_cast hle
      have hnn : (0 : ℚ) ≤ (N : ℚ) / (q : ℚ) := by positivity
      linarith
    · have hbig : 16 * L < N := Nat.lt_of_not_ge hsmall
      have h4L_pos : 0 < 4 * L := by omega
      have hdiv_ge : 4 ≤ N / (4 * L) := by
        exact (Nat.le_div_iff_mul_le h4L_pos).mpr (by omega)
      have hdiv_ne : N / (4 * L) ≠ 0 := by omega
      set k := Nat.log 2 (N / (4 * L))
      have hk_lo : 2 ^ k * (4 * L) ≤ N := by
        have h1 : 2 ^ k ≤ N / (4 * L) := Nat.pow_log_le_self 2 hdiv_ne
        exact le_trans (Nat.mul_le_mul_right (4 * L) h1) (Nat.div_mul_le_self N (4 * L))
      have hk_hi : N < 2 ^ k * (8 * L) := by
        have h1 : N / (4 * L) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have h2 : N < (N / (4 * L) + 1) * (4 * L) := by
          have := Nat.lt_div_mul_add (a := N) h4L_pos
          linarith
        have h3 : N / (4 * L) + 1 ≤ 2 ^ (k + 1) := h1
        have h4 : (N / (4 * L) + 1) * (4 * L) ≤ 2 ^ (k + 1) * (4 * L) :=
          Nat.mul_le_mul_right _ h3
        have h5 : 2 ^ (k + 1) * (4 * L) = 2 ^ k * (8 * L) := by ring
        omega
      have hk_lt : k < d + 1 := by
        have hcard : N ≤ 2 ^ d := by
          calc N = S.card := rfl
            _ ≤ Fintype.card (Finset (Fin d)) := Finset.card_le_univ S
            _ = 2 ^ d := by simp [Fintype.card_finset]
        have hpow : 2 ^ k ≤ 2 ^ d := by
          calc 2 ^ k ≤ 2 ^ k * (4 * L) := Nat.le_mul_of_pos_right _ h4L_pos
            _ ≤ N := hk_lo
            _ ≤ 2 ^ d := hcard
        have hk_le : k ≤ d := Nat.pow_le_pow_iff_right (by norm_num) |>.mp hpow
        omega
      let ik : Fin (d + 1) := ⟨k, hk_lt⟩
      have hcase : 2 ^ k * L ≤ N :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hk_lo
      set M : ℚ := (2 ^ k : ℚ)
      set μ : ℚ := (N : ℚ) / M
      have hnb : |((cell S (r ik)).card : ℚ) - μ| ≤ μ / (q : ℚ) :=
        not_lt.mp (fun hlt => hgood ik (Or.inl ⟨hcase, hlt⟩))
      have hM : (0 : ℚ) < M := by positivity
      have hμ_lo : 4 * (L : ℚ) ≤ μ := by
        have hc : M * (4 * (L : ℚ)) ≤ (N : ℚ) := by
          change (2 ^ k : ℚ) * (4 * (L : ℚ)) ≤ (N : ℚ)
          exact_mod_cast hk_lo
        exact (le_div_iff₀ hM).mpr (by linarith)
      have hμ_hi : μ < 8 * (L : ℚ) := by
        have hc : (N : ℚ) < M * (8 * (L : ℚ)) := by
          change (N : ℚ) < (2 ^ k : ℚ) * (8 * (L : ℚ))
          exact_mod_cast hk_hi
        exact (div_lt_iff₀ hM).mpr (by linarith)
      have habs := abs_le.mp hnb
      have hq_ge : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hμq_le : μ / (q : ℚ) ≤ μ / 2 := by
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hq_ge
      have hX_lo_q : 2 * (L : ℚ) ≤ ((cell S (r ik)).card : ℚ) := by linarith
      have hX_hi_q : ((cell S (r ik)).card : ℚ) ≤ 16 * (L : ℚ) := by linarith
      have hX_lo : 2 * L ≤ (cell S (r ik)).card := by exact_mod_cast hX_lo_q
      have hX_hi : (cell S (r ik)).card ≤ 16 * L := by exact_mod_cast hX_hi_q
      have hval : f ik = 2 ^ k * (cell S (r ik)).card := by
        dsimp [f, bounded]
        rw [min_eq_right hX_hi]
        simp [ik, hX_lo]
      have hle : 2 ^ k * (cell S (r ik)).card ≤ Finset.univ.sup f := by
        rw [← hval]
        exact Finset.le_sup (Finset.mem_univ ik)
      have hleq : M * ((cell S (r ik)).card : ℚ) ≤ ((Finset.univ.sup f : ℕ) : ℚ) := by
        change (2 ^ k : ℚ) * ((cell S (r ik)).card : ℚ) ≤ ((Finset.univ.sup f : ℕ) : ℚ)
        exact_mod_cast hle
      have hmul : M * (μ - μ / (q : ℚ)) ≤ M * ((cell S (r ik)).card : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        linarith
      have hlhs : M * (μ - μ / (q : ℚ)) = (N : ℚ) - (N : ℚ) / (q : ℚ) := by
        dsimp [μ]
        field_simp [hM.ne']
      linarith
  have habs_est : |(estimate p q r : ℚ) - (N : ℚ)| ≤ (N : ℚ) / (q : ℚ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_left habs_est hq_pos.le
  field_simp [hq_pos.ne'] at this
  exact this

private lemma accurate_general {d : ℕ} (p : Finset (Fin d) → Bool) (q : ℕ) (hq : 2 ≤ q) :
    accurate p q := by
  classical
  unfold accurate
  by_cases hzero : (solutions p).card = 0
  · have hemp : solutions p = ∅ := Finset.card_eq_zero.mp hzero
    have hest0 : ∀ r : Coins d, estimate p q r = 0 := by
      intro r
      unfold estimate bounded cell
      rw [hemp]
      simp
    simp_rw [hest0, hzero]
    simp
    positivity
  · have hN : 1 ≤ (solutions p).card := Nat.one_le_iff_ne_zero.mpr hzero
    have hpoint : ∀ r : Coins d,
        (if (solutions p).card < q * |(estimate p q r : ℚ) - ((solutions p).card : ℚ)|
          then (1 : ℚ) else 0) ≤
        (if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0) := by
      intro r
      by_cases hb : ∃ i : Fin (d + 1), badAt p q i (r i)
      · simp only [hb, ↓reduceIte]
        split_ifs <;> norm_num
      · have hnb : ∀ i : Fin (d + 1), ¬ badAt p q i (r i) := fun i hi => hb ⟨i, hi⟩
        have hok := estimate_good p q hq r hnb
        have hnotlt : ¬ ((solutions p).card : ℚ) <
            (q : ℚ) * |(estimate p q r : ℚ) - ((solutions p).card : ℚ)| := not_lt.mpr hok
        simp [hnotlt, hb]
    calc 4 * (∑ r : Coins d,
            if (solutions p).card < q * |(estimate p q r : ℚ) - ((solutions p).card : ℚ)|
            then (1 : ℚ) else 0)
        ≤ 4 * (∑ r : Coins d,
            if ∃ i : Fin (d + 1), badAt p q i (r i) then (1 : ℚ) else 0) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum (fun r _ => hpoint r)
      _ ≤ (Fintype.card (Coins d) : ℚ) := bad_union_le p q hq hN

end MO37725Proof

theorem OMA.solution : type_of% @OMA.S_mo_37725.main := by
  refine ⟨fun p r cap j hj => bounded_iff p r cap j hj, fun n G _ k q hq => ?_⟩
  exact ⟨accurate_general (ham G) q hq, accurate_general (tree G k) q hq⟩
