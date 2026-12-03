import OMAStatements.S_arxiv_2506_22522

open scoped BigOperators

private lemma norm_weighted_sum_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z : ℕ → E} {δ : ℝ} (hδ : 0 ≤ δ) {A : Finset ℕ}
    (hsub : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ δ) :
    ∀ (a : ℕ → ℝ) (u : ℝ), 0 ≤ u → (∀ m ∈ A, 0 ≤ a m ∧ a m ≤ u) →
      ‖∑ m ∈ A, (a m : 𝕜) • z m‖ ≤ u * δ := by
  classical
  intro a
  induction hn : (A.filter (fun m => 0 < a m)).card using Nat.strong_induction_on generalizing a with
  | h k ih =>
    intro u hu ha
    set B := A.filter (fun m => 0 < a m)
    by_cases hB : B.Nonempty
    · set r : ℝ := B.inf' hB a
      obtain ⟨m0, hm0B, hm0_eq⟩ := Finset.exists_mem_eq_inf' hB a
      have hm0A : m0 ∈ A := (Finset.mem_filter.mp hm0B).1
      have hr_eq : r = a m0 := hm0_eq
      have hr_pos : 0 < r := by
        rw [hr_eq]
        exact (Finset.mem_filter.mp hm0B).2
      have hr_le : ∀ m ∈ B, r ≤ a m := fun m hm => Finset.inf'_le a hm
      have hr_le_u : r ≤ u := by
        rw [hr_eq]
        exact (ha m0 hm0A).2
      let a' : ℕ → ℝ := fun m => if 0 < a m then a m - r else 0
      have hB'_sub : A.filter (fun m => 0 < a' m) ⊆ B.erase m0 := by
        intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨?_, hm.1, ?_⟩
        · intro heq
          subst m
          have : a' m0 = 0 := by
            dsimp only [a']
            rw [if_pos (Finset.mem_filter.mp hm0B).2, ← hr_eq, sub_self]
          linarith [hm.2]
        · by_contra hle
          have : a' m = 0 := by dsimp only [a']; rw [if_neg hle]
          linarith [hm.2]
      have hB'_card : (A.filter (fun m => 0 < a' m)).card < k := by
        calc
          (A.filter (fun m => 0 < a' m)).card ≤ (B.erase m0).card := Finset.card_le_card hB'_sub
          _ < B.card := Finset.card_erase_lt_of_mem hm0B
          _ = k := hn
      have ha' : ∀ m ∈ A, 0 ≤ a' m ∧ a' m ≤ u - r := by
        intro m hmA
        dsimp only [a']
        split_ifs with hpos
        · have hmB : m ∈ B := Finset.mem_filter.mpr ⟨hmA, hpos⟩
          exact ⟨sub_nonneg.mpr (hr_le m hmB), sub_le_sub_right (ha m hmA).2 r⟩
        · exact ⟨le_rfl, sub_nonneg.mpr hr_le_u⟩
      have hih := ih _ hB'_card a' rfl (u - r) (sub_nonneg.mpr hr_le_u) ha'
      have hdecomp :
          (∑ m ∈ A, (a m : 𝕜) • z m) =
            (r : 𝕜) • (∑ m ∈ B, z m) + ∑ m ∈ A, (a' m : 𝕜) • z m := by
        rw [Finset.smul_sum]
        have hBsum : (∑ m ∈ B, (r : 𝕜) • z m) =
            ∑ m ∈ A, (if 0 < a m then (r : 𝕜) • z m else 0) := by
          rw [← Finset.sum_filter]
        rw [hBsum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hmA => ?_
        dsimp only [a']
        split_ifs with hpos
        · rw [← add_smul]
          congr 1
          push_cast
          ring
        · have ham0 : a m = 0 := le_antisymm (not_lt.mp hpos) (ha m hmA).1
          simp [ham0]
      rw [hdecomp]
      calc
        ‖(r : 𝕜) • (∑ m ∈ B, z m) + ∑ m ∈ A, (a' m : 𝕜) • z m‖
            ≤ ‖(r : 𝕜) • (∑ m ∈ B, z m)‖ + ‖∑ m ∈ A, (a' m : 𝕜) • z m‖ := norm_add_le _ _
        _ = r * ‖∑ m ∈ B, z m‖ + ‖∑ m ∈ A, (a' m : 𝕜) • z m‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
        _ ≤ r * δ + (u - r) * δ := add_le_add
          (mul_le_mul_of_nonneg_left (hsub B (Finset.filter_subset _ A)) hr_pos.le) hih
        _ = u * δ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hsum0 : ∑ m ∈ A, (a m : 𝕜) • z m = 0 := by
        refine Finset.sum_eq_zero fun m hmA => ?_
        have hnotpos : ¬ 0 < a m := by
          intro hpos
          have : m ∈ B := Finset.mem_filter.mpr ⟨hmA, hpos⟩
          rw [hB] at this
          exact Finset.notMem_empty m this
        have ham0 : a m = 0 := le_antisymm (not_lt.mp hnotpos) (ha m hmA).1
        simp [ham0]
      rw [hsum0, norm_zero]
      exact mul_nonneg hu hδ

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  constructor
  · intro hz ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hz (ε / 5) (by positivity)
    refine ⟨s.sup id + 1, fun A hA c hc => ?_⟩
    have hsub : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ ε / 5 := by
      intro B hBA
      have hdisj : Disjoint B s := by
        rw [Finset.disjoint_left]
        intro m hmB hms
        have h1 : s.sup id + 1 ≤ m := hA m (hBA hmB)
        have h2 : m ≤ s.sup id := Finset.le_sup (f := id) hms
        omega
      exact (hs B hdisj).le
    let a1 : ℕ → ℝ := fun m => max (RCLike.re (c m)) 0
    let a2 : ℕ → ℝ := fun m => max (-RCLike.re (c m)) 0
    let b1 : ℕ → ℝ := fun m => max (RCLike.im (c m)) 0
    let b2 : ℕ → ℝ := fun m => max (-RCLike.im (c m)) 0
    have hre_abs : ∀ m ∈ A, |RCLike.re (c m)| ≤ 1 := fun m hm =>
      (RCLike.abs_re_le_norm (c m)).trans (hc m hm)
    have him_abs : ∀ m ∈ A, |RCLike.im (c m)| ≤ 1 := fun m hm =>
      (RCLike.abs_im_le_norm (c m)).trans (hc m hm)
    have ha1 : ∀ m ∈ A, 0 ≤ a1 m ∧ a1 m ≤ 1 := fun m hm =>
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hre_abs m hm)) zero_le_one⟩
    have ha2 : ∀ m ∈ A, 0 ≤ a2 m ∧ a2 m ≤ 1 := fun m hm =>
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hre_abs m hm)) zero_le_one⟩
    have hb1 : ∀ m ∈ A, 0 ≤ b1 m ∧ b1 m ≤ 1 := fun m hm =>
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (him_abs m hm)) zero_le_one⟩
    have hb2 : ∀ m ∈ A, 0 ≤ b2 m ∧ b2 m ≤ 1 := fun m hm =>
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (him_abs m hm)) zero_le_one⟩
    have h1 := norm_weighted_sum_le (𝕜 := 𝕜) (by positivity : (0 : ℝ) ≤ ε / 5) hsub a1 1 zero_le_one ha1
    have h2 := norm_weighted_sum_le (𝕜 := 𝕜) (by positivity : (0 : ℝ) ≤ ε / 5) hsub a2 1 zero_le_one ha2
    have h3 := norm_weighted_sum_le (𝕜 := 𝕜) (by positivity : (0 : ℝ) ≤ ε / 5) hsub b1 1 zero_le_one hb1
    have h4 := norm_weighted_sum_le (𝕜 := 𝕜) (by positivity : (0 : ℝ) ≤ ε / 5) hsub b2 1 zero_le_one hb2
    have hdecomp :
        (∑ m ∈ A, c m • z m) =
          (∑ m ∈ A, (a1 m : 𝕜) • z m) - (∑ m ∈ A, (a2 m : 𝕜) • z m) +
          (RCLike.I : 𝕜) • ((∑ m ∈ A, (b1 m : 𝕜) • z m) - (∑ m ∈ A, (b2 m : 𝕜) • z m)) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul, ← sub_smul, ← add_smul]
      congr 1
      have hre : a1 m - a2 m = RCLike.re (c m) := by
        dsimp only [a1, a2]
        rcases le_total 0 (RCLike.re (c m)) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have him : b1 m - b2 m = RCLike.im (c m) := by
        dsimp only [b1, b2]
        rcases le_total 0 (RCLike.im (c m)) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hc_eq : (RCLike.re (c m) : 𝕜) + (RCLike.im (c m) : 𝕜) * (RCLike.I : 𝕜) = c m :=
        RCLike.re_add_im (c m)
      rw [← hc_eq, ← hre, ← him]
      push_cast
      ring
    rw [hdecomp]
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
      · rw [hI, norm_zero]; exact zero_le_one
      · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
          rw [sq, ← norm_mul, hI, norm_neg, norm_one]
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    calc
      ‖(∑ m ∈ A, (a1 m : 𝕜) • z m) - (∑ m ∈ A, (a2 m : 𝕜) • z m) +
          (RCLike.I : 𝕜) • ((∑ m ∈ A, (b1 m : 𝕜) • z m) - (∑ m ∈ A, (b2 m : 𝕜) • z m))‖
          ≤ ‖(∑ m ∈ A, (a1 m : 𝕜) • z m) - (∑ m ∈ A, (a2 m : 𝕜) • z m)‖ +
              ‖(RCLike.I : 𝕜) • ((∑ m ∈ A, (b1 m : 𝕜) • z m) - (∑ m ∈ A, (b2 m : 𝕜) • z m))‖ :=
        norm_add_le _ _
      _ ≤ (‖∑ m ∈ A, (a1 m : 𝕜) • z m‖ + ‖∑ m ∈ A, (a2 m : 𝕜) • z m‖) +
            1 * (‖∑ m ∈ A, (b1 m : 𝕜) • z m‖ + ‖∑ m ∈ A, (b2 m : 𝕜) • z m‖) := by
        gcongr
        · exact norm_sub_le _ _
        · rw [norm_smul]
          calc
            ‖(RCLike.I : 𝕜)‖ * ‖(∑ m ∈ A, (b1 m : 𝕜) • z m) - (∑ m ∈ A, (b2 m : 𝕜) • z m)‖
                ≤ 1 * ‖(∑ m ∈ A, (b1 m : 𝕜) • z m) - (∑ m ∈ A, (b2 m : 𝕜) • z m)‖ :=
              mul_le_mul_of_nonneg_right hI_le (norm_nonneg _)
            _ ≤ 1 * (‖∑ m ∈ A, (b1 m : 𝕜) • z m‖ + ‖∑ m ∈ A, (b2 m : 𝕜) • z m‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
      _ ≤ (1 * (ε / 5) + 1 * (ε / 5)) + 1 * (1 * (ε / 5) + 1 * (ε / 5)) := by linarith
      _ < ε := by linarith
  · intro h
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Finset.range M, fun A hdisj => ?_⟩
    have hge : ∀ m ∈ A, M ≤ m := by
      intro m hmA
      by_contra hlt
      have : m ∈ Finset.range M := Finset.mem_range.mpr (not_le.mp hlt)
      exact Finset.disjoint_left.mp hdisj hmA this
    simpa using hM A hge (fun _ => (1 : 𝕜)) (fun _ _ => by simp)
