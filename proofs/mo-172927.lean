import OMAStatements.S_mo_172927

namespace W3_mo_172927

open OMA.S_mo_172927

private lemma norming_nonneg {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ f x := by
  induction hf with
  | empty => exact le_rfl
  | leaf i => exact hx i
  | branch s f _ _ _ ih =>
    exact div_nonneg (Finset.sum_nonneg fun t _ => ih t) (by norm_num)

private lemma norming_add {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    (x y : ℕ → ℝ) : f (fun i => x i + y i) = f x + f y := by
  induction hf with
  | empty => simp
  | leaf i => rfl
  | branch s f _ _ _ ih =>
    simp only [ih, Finset.sum_add_distrib, add_div]

private lemma norming_smul {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    (c : ℝ) (x : ℕ → ℝ) : f (fun i => c * x i) = c * f x := by
  induction hf with
  | empty => simp
  | leaf i => rfl
  | branch s f _ _ _ ih =>
    simp only [ih, ← Finset.mul_sum, mul_div_assoc]

private lemma norming_sum {ι : Type*} (I : Finset ι) {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ}
    (hf : Norming s f) (x : ι → ℕ → ℝ) :
    f (fun i => ∑ m ∈ I, x m i) = ∑ m ∈ I, f (x m) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := norming_smul hf 0 (fun _ => 0)
    simpa using h0
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [norming_add hf, ih]

private lemma norming_eq_zero_of_disjoint {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    {x : ℕ → ℝ} (hx : ∀ i ∈ s, x i = 0) : f x = 0 := by
  induction hf with
  | empty => rfl
  | leaf i => exact hx i (Finset.mem_singleton_self i)
  | branch s f _ _ _ ih =>
    have hsum : ∑ t, f t x = 0 := Finset.sum_eq_zero fun t _ =>
      ih t (fun i hi => hx i (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hi⟩))
    dsimp only
    rw [hsum, zero_div]

private lemma successive_pairwiseDisjoint {j : ℕ} {s : Fin j → Finset ℕ} (hs : Successive s) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin j)) s := by
  intro t _ u _ htu
  change Disjoint (s t) (s u)
  rw [Finset.disjoint_left]
  intro i hit hiu
  rcases lt_or_gt_of_ne htu with hlt | hgt
  · exact absurd (hs t u hlt i hit i hiu) (lt_irrefl i)
  · exact absurd (hs u t hgt i hiu i hit) (lt_irrefl i)

private lemma norming_le_sum {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : f x ≤ ∑ i ∈ s, x i := by
  induction hf with
  | empty => simp
  | leaf i => simp
  | branch s f hs _ _ ih =>
    have hsum : ∑ t, f t x ≤ ∑ i ∈ familyUnion s, x i := by
      rw [familyUnion, Finset.sum_biUnion (successive_pairwiseDisjoint hs)]
      exact Finset.sum_le_sum fun t _ => ih t
    have hnonneg : 0 ≤ ∑ i ∈ familyUnion s, x i := Finset.sum_nonneg fun i _ => hx i
    linarith

private lemma inUnitBall_singleton (i₀ : ℕ) :
    InUnitBall (fun i => if i = i₀ then (1 : ℝ) else 0) := by
  intro s f hf
  have hle := norming_le_sum hf (x := fun i => |if i = i₀ then (1 : ℝ) else 0|) (fun i => abs_nonneg _)
  calc f (fun i => |if i = i₀ then (1 : ℝ) else 0|)
      ≤ ∑ i ∈ s, |if i = i₀ then (1 : ℝ) else 0| := hle
    _ ≤ 1 := by
        by_cases h : i₀ ∈ s
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h'; exact absurd h h'
        · rw [Finset.sum_eq_zero]
          · norm_num
          · intro b hb
            have hne : b ≠ i₀ := fun heq => h (heq ▸ hb)
            simp [hne]

private lemma dualIndicator_bddAbove (n : ℕ → ℕ) (N : ℕ) :
    BddAbove {r : ℝ | ∃ x : ℕ → ℝ, InUnitBall x ∧ r = |∑ k ∈ Finset.range N, x (n k)|} := by
  refine ⟨(N : ℝ), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc |∑ k ∈ Finset.range N, x (n k)|
      ≤ ∑ k ∈ Finset.range N, |x (n k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ => hx {n k} _ (Norming.leaf (n k))
    _ = (N : ℝ) := by simp

private def TailVals (n : ℕ → ℕ) (M : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (N : ℕ) (x : ℕ → ℝ),
    InUnitBall x ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, x i ≠ 0 → ∃ k ∈ Finset.Ico M N, i = n k) ∧
    r = ∑ k ∈ Finset.Ico M N, x (n k)}

private lemma one_mem_tailVals (n : ℕ → ℕ) (M : ℕ) : (1 : ℝ) ∈ TailVals n M := by
  refine ⟨M + 1, (fun i => if i = n M then 1 else 0), inUnitBall_singleton (n M), ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · intro i hi
    by_cases h : i = n M
    · exact ⟨M, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self M⟩, h⟩
    · simp [h] at hi
  · rw [Finset.sum_eq_single M]
    · simp
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      omega
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self M⟩) h

private lemma tailVals_le_bound {n : ℕ → ℕ} (hn : StrictMono n) {C : ℝ}
    (hC : ∀ N : ℕ, 0 < N → dualIndicator n N < C) (M : ℕ) :
    ∀ r ∈ TailVals n M, r ≤ C := by
  rintro r ⟨N, x, hx, hnn, hsupp, rfl⟩
  by_cases hMN : M < N
  · have hNpos : 0 < N := by omega
    have hsum_eq : ∑ k ∈ Finset.Ico M N, x (n k) = ∑ k ∈ Finset.range N, x (n k) := by
      apply Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      intro k _ hk'
      by_contra hne
      rcases hsupp (n k) hne with ⟨k', hk'', heq⟩
      have := hn.injective heq
      subst this
      exact hk' hk''
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, x (n k) := Finset.sum_nonneg fun k _ => hnn (n k)
    rw [hsum_eq, ← abs_of_nonneg hnonneg]
    have hle : |∑ k ∈ Finset.range N, x (n k)| ≤ dualIndicator n N :=
      le_csSup (dualIndicator_bddAbove n N) ⟨x, hx, rfl⟩
    exact le_trans hle (le_of_lt (hC N hNpos))
  · have hemp : Finset.Ico M N = ∅ := Finset.Ico_eq_empty hMN
    rw [hemp, Finset.sum_empty]
    have h0 : 0 ≤ dualIndicator n 1 := by
      refine le_csSup (dualIndicator_bddAbove n 1) ⟨fun _ => 0, ?_, by simp⟩
      intro s f hf
      have := norming_eq_zero_of_disjoint hf (x := fun _ => |(0 : ℝ)|) (fun _ _ => by simp)
      linarith
    exact le_trans h0 (le_of_lt (hC 1 Nat.one_pos))

private lemma tailVals_antitone {n : ℕ → ℕ} (hn : StrictMono n) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    TailVals n M₂ ⊆ TailVals n M₁ := by
  rintro r ⟨N, x, hx, hnn, hsupp, rfl⟩
  refine ⟨N, x, hx, hnn, ?_, ?_⟩
  · intro i hi
    rcases hsupp i hi with ⟨k, hk, heq⟩
    exact ⟨k, Finset.mem_Ico.mpr ⟨le_trans h (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩, heq⟩
  · apply Finset.sum_subset (fun k hk =>
      Finset.mem_Ico.mpr ⟨le_trans h (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
    intro k _ hk'
    by_contra hne
    rcases hsupp (n k) hne with ⟨k', hk'', heq⟩
    have := hn.injective heq
    subst this
    exact hk' hk''

private lemma sum_over_finset_le_ico {n : ℕ → ℕ} (hn : StrictMono n) {M N : ℕ}
    {x : ℕ → ℝ} (hnn : ∀ i, 0 ≤ x i) (hsupp : ∀ i, x i ≠ 0 → ∃ k ∈ Finset.Ico M N, i = n k)
    (U : Finset ℕ) :
    ∑ i ∈ U, x i ≤ ∑ k ∈ Finset.Ico M N, x (n k) := by
  have hsub : U.filter (fun i => x i ≠ 0) ⊆ (Finset.Ico M N).image n := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_image]
    rcases hsupp i hi.2 with ⟨k, hk, heq⟩
    exact ⟨k, hk, heq.symm⟩
  calc ∑ i ∈ U, x i
      = ∑ i ∈ U.filter (fun i => x i ≠ 0), x i := by
        symm; exact Finset.sum_filter_of_ne fun i _ hi => hi
    _ ≤ ∑ i ∈ (Finset.Ico M N).image n, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i
    _ = ∑ k ∈ Finset.Ico M N, x (n k) :=
        Finset.sum_image fun a _ b _ hab => hn.injective hab

private lemma build_block_seq {n : ℕ → ℕ} {L : ℝ}
    (hex : ∀ M : ℕ, ∃ (N : ℕ) (x : ℕ → ℝ),
      M < N ∧ InUnitBall x ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, x i ≠ 0 → ∃ k ∈ Finset.Ico M N, i = n k) ∧
      (9 / 10 : ℝ) * L ≤ ∑ k ∈ Finset.Ico M N, x (n k))
    (M₀ : ℕ) :
    ∀ r : ℕ, ∃ (bd : Fin (r + 1) → ℕ) (xs : Fin r → ℕ → ℝ),
      bd 0 = M₀ ∧
      (∀ m : Fin r, bd m.castSucc < bd m.succ) ∧
      (∀ m : Fin r, InUnitBall (xs m)) ∧
      (∀ m : Fin r, ∀ i, 0 ≤ xs m i) ∧
      (∀ m : Fin r, ∀ i, xs m i ≠ 0 → ∃ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), i = n k) ∧
      (∀ m : Fin r, (9 / 10 : ℝ) * L ≤ ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k)) := by
  intro r
  induction r with
  | zero =>
    exact ⟨fun _ => M₀, fun m => Fin.elim0 m, rfl,
      fun m => Fin.elim0 m, fun m => Fin.elim0 m, fun m => Fin.elim0 m,
      fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
  | succ r ih =>
    rcases ih with ⟨bd, xs, hbd0, hlt, hball, hnn, hsupp, hsum⟩
    rcases hex (bd (Fin.last r)) with ⟨N, x, hNlt, hxball, hxnn, hxsupp, hxsum⟩
    refine ⟨Fin.snoc bd N, Fin.snoc xs x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hbd0]
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa [Fin.snoc] using hNlt
      · intro m'
        have h1 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.castSucc = bd m'.castSucc := by
          simp [Fin.snoc]
        have h2 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.succ = bd m'.succ := by
          change (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.succ.castSucc = bd m'.succ
          simp [Fin.snoc]; congr 1
        rw [h1, h2]
        exact hlt m'
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa [Fin.snoc] using hxball
      · intro m'
        simpa [Fin.snoc] using hball m'
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa [Fin.snoc] using hxnn
      · intro m'
        simpa [Fin.snoc] using hnn m'
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa [Fin.snoc] using hxsupp
      · intro m'
        have h1 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.castSucc = bd m'.castSucc := by
          simp [Fin.snoc]
        have h2 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.succ = bd m'.succ := by
          change (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.succ.castSucc = bd m'.succ
          simp [Fin.snoc]; congr 1
        rw [h1, h2]
        simpa [Fin.snoc] using hsupp m'
    · intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa [Fin.snoc] using hxsum
      · intro m'
        have h1 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.castSucc = bd m'.castSucc := by
          simp [Fin.snoc]
        have h2 : (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.castSucc.succ = bd m'.succ := by
          change (Fin.snoc bd N : Fin (r + 2) → ℕ) m'.succ.castSucc = bd m'.succ
          simp [Fin.snoc]; congr 1
        rw [h1, h2]
        simpa [Fin.snoc] using hsum m'

private lemma bd_mono {r : ℕ} {bd : Fin (r + 1) → ℕ}
    (hlt : ∀ m : Fin r, bd m.castSucc < bd m.succ) :
    StrictMono bd := by
  refine Fin.strictMono_iff_lt_succ.mpr hlt

theorem main_proof :
    ∀ (C : ℝ), 0 < C → ∀ (n : ℕ → ℕ), StrictMono n →
    ∃ N : ℕ, 0 < N ∧ C ≤ dualIndicator n N := by
  intro C hCpos n hn
  by_contra hno
  push Not at hno
  have hC_bdd : ∀ M, BddAbove (TailVals n M) := fun M => ⟨C, tailVals_le_bound hn hno M⟩
  let L_seq : ℕ → ℝ := fun M => sSup (TailVals n M)
  have hL_ge_one : ∀ M, 1 ≤ L_seq M := fun M => le_csSup (hC_bdd M) (one_mem_tailVals n M)
  have hL_anti : Antitone L_seq := fun M₁ M₂ h =>
    csSup_le_csSup (hC_bdd M₁) ⟨1, one_mem_tailVals n M₂⟩ (tailVals_antitone hn h)
  let L : ℝ := sInf (Set.range L_seq)
  have hL_bddBelow : BddBelow (Set.range L_seq) := ⟨1, by rintro _ ⟨M, rfl⟩; exact hL_ge_one M⟩
  have hL_ge_one' : 1 ≤ L := le_csInf (Set.range_nonempty L_seq) (by rintro _ ⟨M, rfl⟩; exact hL_ge_one M)
  have hL_pos : 0 < L := by linarith
  have hL_le : ∀ M, L ≤ L_seq M := fun M => csInf_le hL_bddBelow ⟨M, rfl⟩
  -- Pick M such that L_seq M < (11/10) * L
  have hexM : ∃ M : ℕ, L_seq M < (11 / 10 : ℝ) * L := by
    by_contra hall
    push Not at hall
    have hle : (11 / 10 : ℝ) * L ≤ L :=
      le_csInf (Set.range_nonempty L_seq) (by rintro _ ⟨M, rfl⟩; exact hall M)
    linarith
  rcases hexM with ⟨M, hM⟩
  -- For every M', there is a block vector with sum ≥ (9/10) * L
  have hex_block : ∀ M' : ℕ, ∃ (N : ℕ) (x : ℕ → ℝ),
      M' < N ∧ InUnitBall x ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, x i ≠ 0 → ∃ k ∈ Finset.Ico M' N, i = n k) ∧
      (9 / 10 : ℝ) * L ≤ ∑ k ∈ Finset.Ico M' N, x (n k) := by
    intro M'
    have hlt : (9 / 10 : ℝ) * L < L_seq M' := by linarith [hL_le M']
    rcases exists_lt_of_lt_csSup ⟨1, one_mem_tailVals n M'⟩ hlt with ⟨r, hr, hrt⟩
    rcases hr with ⟨N, x, hx, hnn, hsupp, rfl⟩
    have hMN : M' < N := by
      by_contra hle
      have hemp : Finset.Ico M' N = ∅ := Finset.Ico_eq_empty hle
      rw [hemp, Finset.sum_empty] at hrt
      linarith
    exact ⟨N, x, hMN, hx, hnn, hsupp, le_of_lt hrt⟩
  -- Pick the first block x₀ on [M, N₀)
  rcases hex_block M with ⟨N₀, x₀, hMN₀, hx₀ball, hx₀nn, hx₀supp, hx₀sum⟩
  let K : ℕ := n N₀ + 1
  let r : ℕ := Nat.ceil (5 * (K : ℝ) * C) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_ge : 5 * (K : ℝ) * C ≤ (r : ℝ) := by
    have h1 := Nat.le_ceil (5 * (K : ℝ) * C)
    push_cast [r]
    linarith
  -- Pick r successive blocks x₁, ..., xᵣ starting at N₀
  rcases build_block_seq hex_block N₀ r with ⟨bd, xs, hbd0, hbd_lt, hxs_ball, hxs_nn, hxs_supp, hxs_sum⟩
  have hbd_sm : StrictMono bd := bd_mono hbd_lt
  let N_end : ℕ := bd (Fin.last r)
  have hN₀_le_end : N₀ ≤ N_end := by
    have h0 : (0 : Fin (r + 1)) ≤ Fin.last r := Fin.zero_le _
    rw [← hbd0]
    exact hbd_sm.monotone h0
  -- Define y = (1/2) x₀ + (1/(2r)) ∑ m, xs m
  let y : ℕ → ℝ := fun i => (1 / 2 : ℝ) * x₀ i + (1 / (2 * (r : ℝ))) * ∑ m : Fin r, xs m i
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by
    apply add_nonneg
    · exact mul_nonneg (by norm_num) (hx₀nn i)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hxs_nn m i)
  have hy_supp : ∀ i, y i ≠ 0 → ∃ k ∈ Finset.Ico M N_end, i = n k := by
    intro i hi
    by_cases h0 : x₀ i ≠ 0
    · rcases hx₀supp i h0 with ⟨k, hk, heq⟩
      exact ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hN₀_le_end⟩, heq⟩
    · push Not at h0
      have hsum_ne : ∑ m : Fin r, xs m i ≠ 0 := by
        intro hz
        apply hi
        simp [y, h0, hz]
      rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨m, _, hm⟩
      rcases hxs_supp m i hm with ⟨k, hk, heq⟩
      have hM_le : M ≤ bd m.castSucc := by
        have h1 : N₀ ≤ bd m.castSucc := by rw [← hbd0]; exact hbd_sm.monotone (Fin.zero_le _)
        omega
      have h_le_end : bd m.succ ≤ N_end := hbd_sm.monotone (Fin.le_last _)
      exact ⟨k, Finset.mem_Ico.mpr ⟨le_trans hM_le (Finset.mem_Ico.mp hk).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 h_le_end⟩, heq⟩
  -- Bound f y ≤ 4/5 for every Norming s f
  have hy_norm : ∀ s f, Norming s f → f y ≤ 4 / 5 := by
    intro s f hf
    cases hf with
    | empty => norm_num
    | leaf i =>
      -- Supports of x₀ and xs m are pairwise disjoint
      have hx₀_le : x₀ i ≤ 1 := by
        have := hx₀ball {i} _ (Norming.leaf i)
        simpa [abs_of_nonneg (hx₀nn i)] using this
      by_cases h0 : x₀ i ≠ 0
      · rcases hx₀supp i h0 with ⟨k₀, hk₀, rfl⟩
        have hxs_zero : ∀ m : Fin r, xs m (n k₀) = 0 := by
          intro m
          by_contra hm
          rcases hxs_supp m (n k₀) hm with ⟨km, hkm, heq⟩
          have hk_eq := hn.injective heq
          subst hk_eq
          have h1 : N₀ ≤ bd m.castSucc := by rw [← hbd0]; exact hbd_sm.monotone (Fin.zero_le _)
          have := (Finset.mem_Ico.mp hk₀).2
          have := (Finset.mem_Ico.mp hkm).1
          omega
        simp only [y, hxs_zero, Finset.sum_const_zero, mul_zero, add_zero]
        linarith
      · push Not at h0
        have hsum_le : ∑ m : Fin r, xs m i ≤ 1 := by
          by_cases hex : ∃ m : Fin r, xs m i ≠ 0
          · rcases hex with ⟨m₀, hm₀⟩
            rcases hxs_supp m₀ i hm₀ with ⟨k₀, hk₀, rfl⟩
            rw [Finset.sum_eq_single m₀]
            · have := hxs_ball m₀ {n k₀} _ (Norming.leaf (n k₀))
              simpa [abs_of_nonneg (hxs_nn m₀ (n k₀))] using this
            · intro m _ hne
              by_contra hm
              rcases hxs_supp m (n k₀) hm with ⟨km, hkm, heq⟩
              have hk_eq := hn.injective heq
              subst hk_eq
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle : bd m.succ ≤ bd m₀.castSucc := hbd_sm.monotone (Nat.succ_le_of_lt hlt)
                have := (Finset.mem_Ico.mp hkm).2
                have := (Finset.mem_Ico.mp hk₀).1
                omega
              · have hle : bd m₀.succ ≤ bd m.castSucc := hbd_sm.monotone (Nat.succ_le_of_lt hgt)
                have := (Finset.mem_Ico.mp hk₀).2
                have := (Finset.mem_Ico.mp hkm).1
                omega
            · intro h; exact absurd (Finset.mem_univ m₀) h
          · push Not at hex
            simp [hex]
        simp only [y, h0, mul_zero, zero_add]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have hdiv : 1 / (2 * (r : ℝ)) * ∑ m : Fin r, xs m i ≤ 1 / 2 := by
          calc 1 / (2 * (r : ℝ)) * ∑ m : Fin r, xs m i
              ≤ 1 / (2 * (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 1 / (2 * (r : ℝ)) := mul_one _
            _ ≤ 1 / 2 := by
                apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                linarith
        linarith
    | @branch j s g hs ha hg =>
      have hbranch : Norming (familyUnion s) (fun x => (∑ t : Fin j, g t x) / 2) :=
        Norming.branch s g hs ha hg
      have hfy : (∑ t : Fin j, g t y) / 2 =
          (1 / 2 : ℝ) * ((∑ t : Fin j, g t x₀) / 2) +
          (1 / (2 * (r : ℝ))) * ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 := by
        have h1 := norming_add hbranch (fun i => (1 / 2 : ℝ) * x₀ i)
          (fun i => (1 / (2 * (r : ℝ))) * ∑ m : Fin r, xs m i)
        rw [norming_smul hbranch, norming_smul hbranch, norming_sum Finset.univ hbranch] at h1
        exact h1
      dsimp only
      rw [hfy]
      by_cases hhit : ∃ i ∈ familyUnion s, x₀ i ≠ 0
      · rcases hhit with ⟨i₀, hi₀, hx₀i₀⟩
        rcases Finset.mem_biUnion.mp hi₀ with ⟨t₀, _, hit₀⟩
        have hj_le_i₀ : j ≤ i₀ + 1 := ha t₀ i₀ hit₀
        rcases hx₀supp i₀ hx₀i₀ with ⟨k₀, hk₀, rfl⟩
        have hi₀_lt : n k₀ < n N₀ := hn (Finset.mem_Ico.mp hk₀).2
        have hj_le_K : j ≤ K := by omega
        -- Term 1: (1/2) * f x₀ ≤ 1/2
        have hterm1 : (∑ t : Fin j, g t x₀) / 2 ≤ 1 := by
          have := hx₀ball _ _ hbranch
          simpa [abs_of_nonneg (hx₀nn _)] using this
        -- Term 2: split m ∈ Fin r into those hitting ≥ 2 blocks vs ≤ 1 block
        classical
        let hits (m : Fin r) : Finset (Fin j) :=
          Finset.univ.filter (fun t => ∃ i ∈ s t, xs m i ≠ 0)
        let splitSet : Finset (Fin r) := Finset.univ.filter (fun m => 2 ≤ (hits m).card)
        -- Every m ∈ splitSet has a unique smallest t ∈ hits m, and this map is injective
        have hsplit_card : splitSet.card ≤ j := by
          have hne : ∀ m ∈ splitSet, (hits m).Nonempty := by
            intro m hm
            rw [Finset.mem_filter] at hm
            exact Finset.card_pos.mp (by omega)
          by_cases hj0 : j = 0
          · subst hj0
            have hemp : splitSet = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro m hm
              have := hne m hm
              rcases this with ⟨t, _⟩
              exact Fin.elim0 t
            rw [hemp]; simp
          · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
            let ψ : Fin r → Fin j := fun m =>
              if h : (hits m).Nonempty then (hits m).min' h else ⟨0, hjpos⟩
            have hinj : Set.InjOn ψ splitSet := by
              intro m₁ hm₁ m₂ hm₂ heq
              by_contra hne_m
              have h1ne : (hits m₁).Nonempty := hne m₁ hm₁
              have h2ne : (hits m₂).Nonempty := hne m₂ hm₂
              simp only [ψ, dif_pos h1ne, dif_pos h2ne] at heq
              wlog hlt_m : m₁ < m₂ generalizing m₁ m₂
              · exact this hm₂ hm₁ (Ne.symm hne_m) h2ne h1ne heq.symm (lt_of_le_of_ne (not_lt.mp hlt_m) (Ne.symm hne_m))
              -- Since (hits m₁).card ≥ 2, there is t₁' ∈ hits m₁ with min' < t₁'
              have hcard1 : 2 ≤ (hits m₁).card := (Finset.mem_filter.mp hm₁).2
              have hex_t1' : ∃ t₁' ∈ hits m₁, (hits m₁).min' h1ne < t₁' := by
                have hgt : 1 < (hits m₁).card := by omega
                rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
                by_cases ha_eq : a = (hits m₁).min' h1ne
                · exact ⟨b, hb, lt_of_le_of_ne (Finset.min'_le _ b hb) (by rw [← ha_eq]; exact hab)⟩
                · exact ⟨a, ha, lt_of_le_of_ne (Finset.min'_le _ a ha) (Ne.symm ha_eq)⟩
              rcases hex_t1' with ⟨t₁', ht₁', hlt_t⟩
              have ht₂_mem : (hits m₁).min' h1ne ∈ hits m₂ := heq ▸ Finset.min'_mem _ h2ne
              -- t₁' ∈ hits m₁ and min' ∈ hits m₂, with min' < t₁'
              rcases (Finset.mem_filter.mp ht₁').2 with ⟨i₁, hi₁s, hi₁x⟩
              rcases (Finset.mem_filter.mp ht₂_mem).2 with ⟨i₂, hi₂s, hi₂x⟩
              have hi₂_lt_i₁ : i₂ < i₁ := hs _ _ hlt_t i₂ hi₂s i₁ hi₁s
              rcases hxs_supp m₁ i₁ hi₁x with ⟨k₁, hk₁, rfl⟩
              rcases hxs_supp m₂ i₂ hi₂x with ⟨k₂, hk₂, rfl⟩
              have hk₁_lt_k₂ : k₁ < k₂ := by
                have hle : bd m₁.succ ≤ bd m₂.castSucc := hbd_sm.monotone (Nat.succ_le_of_lt hlt_m)
                have := (Finset.mem_Ico.mp hk₁).2
                have := (Finset.mem_Ico.mp hk₂).1
                omega
              have := hn hk₁_lt_k₂
              omega
            calc splitSet.card ≤ (Finset.univ : Finset (Fin j)).card :=
                  Finset.card_le_card_of_injOn ψ (fun _ _ => Finset.mem_univ _) hinj
              _ = j := Fintype.card_fin j
        -- Bound (∑ t, g t (xs m)) / 2 for each m
        have hm_bound : ∀ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 ≤
            if m ∈ splitSet then C / 2 else 1 / 2 := by
          intro m
          by_cases hm : m ∈ splitSet
          · rw [if_pos hm]
            have hsum_le : ∑ t : Fin j, g t (xs m) ≤ ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k) := by
              calc ∑ t : Fin j, g t (xs m)
                  ≤ ∑ t : Fin j, ∑ i ∈ s t, xs m i := Finset.sum_le_sum fun t _ => norming_le_sum (hg t) (hxs_nn m)
                _ = ∑ i ∈ familyUnion s, xs m i := (Finset.sum_biUnion (successive_pairwiseDisjoint hs)).symm
                _ ≤ ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k) :=
                    sum_over_finset_le_ico hn (hxs_nn m) (hxs_supp m) (familyUnion s)
            have hleC : ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k) ≤ C :=
              tailVals_le_bound hn hno (bd m.castSucc) _ ⟨bd m.succ, xs m, hxs_ball m, hxs_nn m, hxs_supp m, rfl⟩
            linarith
          · rw [if_neg hm]
            have hcard_le : (hits m).card ≤ 1 := by
              have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩) hm
              omega
            have hsum_le : ∑ t : Fin j, g t (xs m) ≤ 1 := by
              by_cases hemp : (hits m).card = 0
              · rw [Finset.sum_eq_zero]
                · norm_num
                · intro t _
                  apply norming_eq_zero_of_disjoint (hg t)
                  intro i hi
                  by_contra hne
                  have ht : t ∈ hits m := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨i, hi, hne⟩⟩
                  have := Finset.card_pos.mpr ⟨t, ht⟩
                  omega
              · have hcard1 : (hits m).card = 1 := by omega
                rcases Finset.card_eq_one.mp hcard1 with ⟨t₁, ht₁⟩
                rw [Finset.sum_eq_single t₁]
                · have := hxs_ball m (s t₁) (g t₁) (hg t₁)
                  simpa [abs_of_nonneg (hxs_nn m _)] using this
                · intro t _ hne
                  apply norming_eq_zero_of_disjoint (hg t)
                  intro i hi
                  by_contra hne'
                  have ht : t ∈ hits m := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨i, hi, hne'⟩⟩
                  rw [ht₁, Finset.mem_singleton] at ht
                  exact hne ht
                · intro h; exact absurd (Finset.mem_univ t₁) h
            linarith
        have hsum_m : ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 ≤ (r : ℝ) / 2 + (K : ℝ) * C / 2 := by
          calc ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2
              ≤ ∑ m : Fin r, (if m ∈ splitSet then C / 2 else 1 / 2) :=
                Finset.sum_le_sum fun m _ => hm_bound m
            _ ≤ ∑ m : Fin r, (1 / 2 + if m ∈ splitSet then C / 2 else 0) :=
                Finset.sum_le_sum fun m _ => by split_ifs <;> linarith
            _ = (r : ℝ) / 2 + (splitSet.card : ℝ) * (C / 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp only [nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
                ring
            _ ≤ (r : ℝ) / 2 + (K : ℝ) * C / 2 := by
                have hle : (splitSet.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hsplit_card hj_le_K
                nlinarith
        have hKC_div : (K : ℝ) * C / (4 * (r : ℝ)) ≤ 1 / 20 := by
          have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hterm2 : (1 / (2 * (r : ℝ))) * ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 ≤ 1 / 4 + 1 / 20 := by
          have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
          calc (1 / (2 * (r : ℝ))) * ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2
              ≤ (1 / (2 * (r : ℝ))) * ((r : ℝ) / 2 + (K : ℝ) * C / 2) :=
                mul_le_mul_of_nonneg_left hsum_m (by positivity)
            _ = 1 / 4 + (K : ℝ) * C / (4 * (r : ℝ)) := by field_simp; ring
            _ ≤ 1 / 4 + 1 / 20 := by linarith
        linarith
      · push Not at hhit
        have h0 : (∑ t : Fin j, g t x₀) / 2 = 0 := norming_eq_zero_of_disjoint hbranch hhit
        rw [h0, mul_zero, zero_add]
        have hsum_m : ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 ≤ (r : ℝ) := by
          calc ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2
              ≤ ∑ _m : Fin r, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                have := hxs_ball m _ _ hbranch
                simpa [abs_of_nonneg (hxs_nn m _)] using this
            _ = (r : ℝ) := by simp
        have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hle : (1 / (2 * (r : ℝ))) * ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2 ≤ 1 / 2 := by
          calc (1 / (2 * (r : ℝ))) * ∑ m : Fin r, (∑ t : Fin j, g t (xs m)) / 2
              ≤ (1 / (2 * (r : ℝ))) * (r : ℝ) := mul_le_mul_of_nonneg_left hsum_m (by positivity)
            _ = 1 / 2 := by field_simp
        linarith
  -- Now z = (5/4) • y is in the unit ball and has sum ≥ (9/8) * L > (11/10) * L > L_seq M!
  let z : ℕ → ℝ := fun i => (5 / 4 : ℝ) * y i
  have hz_nn : ∀ i, 0 ≤ z i := fun i => mul_nonneg (by norm_num) (hy_nn i)
  have hz_ball : InUnitBall z := by
    intro s f hf
    have habs : (fun i => |z i|) = fun i => (5 / 4 : ℝ) * y i :=
      funext fun i => abs_of_nonneg (hz_nn i)
    rw [habs, norming_smul hf]
    linarith [hy_norm s f hf]
  have hz_supp : ∀ i, z i ≠ 0 → ∃ k ∈ Finset.Ico M N_end, i = n k := by
    intro i hi
    apply hy_supp i
    intro h0; apply hi; simp [z, h0]
  have hy_sum_ge : (9 / 10 : ℝ) * L ≤ ∑ k ∈ Finset.Ico M N_end, y (n k) := by
    simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0_sum : ∑ k ∈ Finset.Ico M N₀, x₀ (n k) ≤ ∑ k ∈ Finset.Ico M N_end, x₀ (n k) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right hN₀_le_end) (fun k _ _ => hx₀nn (n k))
    have hm_sum : ∀ m : Fin r,
        ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k) ≤
        ∑ k ∈ Finset.Ico M N_end, xs m (n k) := by
      intro m
      have hM_le : M ≤ bd m.castSucc := by
        have h1 : N₀ ≤ bd m.castSucc := by rw [← hbd0]; exact hbd_sm.monotone (Fin.zero_le _)
        omega
      have h_le_end : bd m.succ ≤ N_end := hbd_sm.monotone (Fin.le_last _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico hM_le h_le_end) (fun k _ _ => hxs_nn m (n k))
    have hxs_tot : (r : ℝ) * ((9 / 10 : ℝ) * L) ≤ ∑ k ∈ Finset.Ico M N_end, ∑ m : Fin r, xs m (n k) := by
      rw [Finset.sum_comm]
      calc (r : ℝ) * ((9 / 10 : ℝ) * L)
          = ∑ _m : Fin r, (9 / 10 : ℝ) * L := by simp
        _ ≤ ∑ m : Fin r, ∑ k ∈ Finset.Ico (bd m.castSucc) (bd m.succ), xs m (n k) :=
            Finset.sum_le_sum fun m _ => hxs_sum m
        _ ≤ ∑ m : Fin r, ∑ k ∈ Finset.Ico M N_end, xs m (n k) :=
            Finset.sum_le_sum fun m _ => hm_sum m
    have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have h2 : (1 / (2 * (r : ℝ))) * ((r : ℝ) * ((9 / 10 : ℝ) * L)) ≤
        (1 / (2 * (r : ℝ))) * ∑ k ∈ Finset.Ico M N_end, ∑ m : Fin r, xs m (n k) :=
      mul_le_mul_of_nonneg_left hxs_tot (by positivity)
    have h2' : (1 / (2 * (r : ℝ))) * ((r : ℝ) * ((9 / 10 : ℝ) * L)) = (1 / 2) * ((9 / 10 : ℝ) * L) := by
      field_simp
    linarith
  have hz_sum_ge : (9 / 8 : ℝ) * L ≤ ∑ k ∈ Finset.Ico M N_end, z (n k) := by
    simp only [z, ← Finset.mul_sum]
    linarith
  have hz_mem : ∑ k ∈ Finset.Ico M N_end, z (n k) ∈ TailVals n M :=
    ⟨N_end, z, hz_ball, hz_nn, hz_supp, rfl⟩
  have hle_sup : ∑ k ∈ Finset.Ico M N_end, z (n k) ≤ L_seq M := le_csSup (hC_bdd M) hz_mem
  linarith

end W3_mo_172927

theorem OMA.solution : type_of% @OMA.S_mo_172927.main := W3_mo_172927.main_proof
