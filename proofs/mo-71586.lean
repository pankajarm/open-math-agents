import OMAStatements.S_mo_71586

namespace OMA.S_mo_71586

-- ============================================================================
-- Part 1: Uniqueness of Haar Functionals in Any Finite-Dimensional Hopf Algebra
-- ============================================================================

private lemma haar_unique (ι : Type) [Fintype ι] [DecidableEq ι] (k : Type) [CommRing k]
    (H : FinHopfAlg ι k) (hL hR : ι → k)
    (h1 : IsLeftHaar H hL) (h2 : IsRightHaar H hR) : hL = hR := by
  funext a
  have hLHS : ∑ c : ι, ∑ b : ι, H.comul a b c * hL b * hR c = hL a := by
    calc ∑ c : ι, ∑ b : ι, H.comul a b c * hL b * hR c
        = ∑ c : ι, (∑ b : ι, H.comul a b c * hL b) * hR c := by
          congr 1; ext c; rw [Finset.sum_mul]
      _ = ∑ c : ι, (hL a * H.one c) * hR c := by
          congr 1; ext c; rw [h1.2 a c]
      _ = hL a * ∑ c : ι, H.one c * hR c := by
          rw [Finset.mul_sum]; congr 1; ext c; exact mul_assoc _ _ _
      _ = hL a := by rw [h2.1, mul_one]
  have hRHS : ∑ b : ι, ∑ c : ι, H.comul a b c * hL b * hR c = hR a := by
    calc ∑ b : ι, ∑ c : ι, H.comul a b c * hL b * hR c
        = ∑ b : ι, (∑ c : ι, H.comul a b c * hR c) * hL b := by
          congr 1; ext b; rw [Finset.sum_mul]; congr 1; ext c; exact mul_right_comm _ _ _
      _ = ∑ b : ι, (hR a * H.one b) * hL b := by
          congr 1; ext b; rw [h2.2 a b]
      _ = hR a * ∑ b : ι, H.one b * hL b := by
          rw [Finset.mul_sum]; congr 1; ext b; exact mul_assoc _ _ _
      _ = hR a := by rw [h1.1, mul_one]
  rw [← hLHS, Finset.sum_comm, hRHS]

-- ============================================================================
-- Part 2: Coquasi-triangularity Does Not Imply Existence of a Haar Functional
-- ============================================================================

private lemma dualNumbers_coquasi_no_haar (k : Type) [CommRing k] [Nontrivial k] (h2 : (2 : k) = 0) :
    Nonempty (Coquasitriangular (dualNumbersHopf k h2)) ∧
    ¬ ∃ h : Fin 2 → k, IsLeftHaar (dualNumbersHopf k h2) h := by
  constructor
  · refine ⟨{
      r := fun a b => (dualNumbersHopf k h2).counit a * (dualNumbersHopf k h2).counit b
      rInv := fun a b => (dualNumbersHopf k h2).counit a * (dualNumbersHopf k h2).counit b
      conv_right_inv := fun a b => by
        fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf]
      conv_left_inv := fun a b => by
        fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf]
      braided_comm := fun a b c => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf, Fin.sum_univ_two]
      hexagon_left := fun a b c => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf]
      hexagon_right := fun a b c => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf]
    }⟩
  · rintro ⟨h, hnorm, hinv⟩
    have h0 : h 0 = 1 := by
      simpa [dualNumbersHopf, Fin.sum_univ_two] using hnorm
    have h1 : h 0 = 0 := by
      simpa [dualNumbersHopf, Fin.sum_univ_two] using hinv 1 1
    exact zero_ne_one (h1.symm.trans h0)

-- ============================================================================
-- Part 3: Group Hopf Algebras k[G]
-- ============================================================================

private lemma groupHaar_isHaar (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (k : Type) [CommRing k] :
    IsHaar (groupHopfAlg G k) (groupHaar G k) ∧
    ∀ h : G → k, IsHaar (groupHopfAlg G k) h → h = groupHaar G k := by
  have hL : IsLeftHaar (groupHopfAlg G k) (groupHaar G k) := by
    refine ⟨?_, fun a c => ?_⟩
    · rw [Finset.sum_eq_single (1 : G)]
      · simp [groupHopfAlg, groupHaar]
      · intro g _ hg; simp [groupHopfAlg, hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single a]
      · by_cases ha : a = 1 <;> by_cases hc : c = 1 <;>
          simp [groupHopfAlg, groupHaar, ha, hc, eq_comm]
      · intro b _ hb; simp [groupHopfAlg, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hR : IsRightHaar (groupHopfAlg G k) (groupHaar G k) := by
    refine ⟨hL.1, fun a b => ?_⟩
    rw [Finset.sum_eq_single a]
    · by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
        simp [groupHopfAlg, groupHaar, ha, hb, eq_comm]
    · intro c _ hc; simp [groupHopfAlg, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨⟨hL, hR⟩, fun h hh => haar_unique G k (groupHopfAlg G k) h (groupHaar G k) hh.1 hR⟩

private lemma groupHaar_pos_def (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (x : G → ℚ) (hx : x ≠ 0) :
    0 < evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x) := by
  have heval : evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x) =
      ∑ a : G, x a⁻¹ * x a⁻¹ := by
    unfold evalFun mulVec groupHaar groupHopfAlg groupStar
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [↓reduceIte, mul_one]
      congr 1; ext a
      rw [Finset.sum_eq_single a⁻¹]
      · simp
      · intro b _ hb
        have hne : a * b ≠ 1 := fun h => hb (eq_inv_of_mul_eq_one_right h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heval]
  have hex : ∃ g : G, x g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨g, hg⟩
  have hpos : 0 < x (g⁻¹)⁻¹ * x (g⁻¹)⁻¹ := by
    rw [inv_inv]
    exact mul_self_pos.mpr hg
  have hsum_nn : ∀ s : Finset G, 0 ≤ ∑ a ∈ s, x a⁻¹ * x a⁻¹ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_nonneg (mul_self_nonneg (x a⁻¹)) ih
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g⁻¹)]
  exact add_pos_of_pos_of_nonneg hpos (hsum_nn _)

private lemma group_sum4_collapse {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {k : Type} [CommRing k] (a b : G) (f : G → G → G → G → k) :
    (∑ a₁ : G, ∑ a₂ : G, ∑ b₁ : G, ∑ b₂ : G,
      (groupHopfAlg G k).comul a a₁ a₂ * (groupHopfAlg G k).comul b b₁ b₂ * f a₁ a₂ b₁ b₂) =
      f a a b b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · simp [groupHopfAlg]
        · intro b₂ _ hb₂; simp [groupHopfAlg, hb₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hb₁
        apply Finset.sum_eq_zero; intro b₂ _; simp [groupHopfAlg, hb₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂
      apply Finset.sum_eq_zero; intro b₁ _
      apply Finset.sum_eq_zero; intro b₂ _; simp [groupHopfAlg, ha₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a₁ _ ha₁
    apply Finset.sum_eq_zero; intro a₂ _
    apply Finset.sum_eq_zero; intro b₁ _
    apply Finset.sum_eq_zero; intro b₂ _; simp [groupHopfAlg, ha₁]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma group_coquasi_iff_abelian (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (k : Type) [CommRing k] [Nontrivial k] :
    Nonempty (Coquasitriangular (groupHopfAlg G k)) ↔ ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁ := by
  constructor
  · rintro ⟨C⟩ g₁ g₂
    have hinv := C.conv_right_inv g₁ g₂
    have hinv' : C.r g₁ g₂ * C.rInv g₁ g₂ = 1 := by
      have hcol := group_sum4_collapse (G := G) (k := k) g₁ g₂ (fun a₁ a₂ b₁ b₂ => C.r a₁ b₁ * C.rInv a₂ b₂)
      simp only [mul_assoc] at hinv hcol
      rw [hcol] at hinv
      simpa [groupHopfAlg] using hinv
    have hbr := C.braided_comm g₁ g₂ (g₁ * g₂)
    have hbrL := group_sum4_collapse (G := G) (k := k) g₁ g₂
      (fun a₁ a₂ b₁ b₂ => C.r a₁ b₁ * (groupHopfAlg G k).mul a₂ b₂ (g₁ * g₂))
    have hbrR := group_sum4_collapse (G := G) (k := k) g₁ g₂
      (fun a₁ a₂ b₁ b₂ => (groupHopfAlg G k).mul b₁ a₁ (g₁ * g₂) * C.r a₂ b₂)
    simp only [mul_assoc] at hbr hbrL hbrR
    rw [hbrL, hbrR] at hbr
    by_contra hne
    have hne' : g₂ * g₁ ≠ g₁ * g₂ := Ne.symm hne
    simp only [groupHopfAlg, ↓reduceIte, mul_one, hne', zero_mul] at hbr
    rw [hbr, zero_mul] at hinv'
    exact zero_ne_one hinv'
  · intro hcomm
    refine ⟨{
      r := fun _ _ => 1
      rInv := fun _ _ => 1
      conv_right_inv := fun a b => by
        have hcol := group_sum4_collapse (G := G) (k := k) a b (fun _ _ _ _ => (1 : k) * 1)
        simp only [mul_assoc] at hcol ⊢
        rw [hcol]; simp [groupHopfAlg]
      conv_left_inv := fun a b => by
        have hcol := group_sum4_collapse (G := G) (k := k) a b (fun _ _ _ _ => (1 : k) * 1)
        simp only [mul_assoc] at hcol ⊢
        rw [hcol]; simp [groupHopfAlg]
      braided_comm := fun a b c => by
        have hL := group_sum4_collapse (G := G) (k := k) a b
          (fun _ a₂ _ b₂ => (1 : k) * (groupHopfAlg G k).mul a₂ b₂ c)
        have hR := group_sum4_collapse (G := G) (k := k) a b
          (fun a₁ _ b₁ _ => (groupHopfAlg G k).mul b₁ a₁ c * (1 : k))
        simp only [mul_assoc] at hL hR ⊢
        rw [hL, hR]; simp [groupHopfAlg, hcomm a b]
      hexagon_left := fun a b c => by
        rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single c]
          · simp [groupHopfAlg]
          · intro c₂ _ hc₂; simp [groupHopfAlg, hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c₁ _ hc₁; apply Finset.sum_eq_zero; intro c₂ _; simp [groupHopfAlg, hc₁]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro t _ ht; simp [groupHopfAlg, ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      hexagon_right := fun a b c => by
        rw [Finset.sum_eq_single (b * c), Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp [groupHopfAlg]
          · intro a₂ _ ha₂; simp [groupHopfAlg, ha₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁; apply Finset.sum_eq_zero; intro a₂ _; simp [groupHopfAlg, ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro t _ ht; simp [groupHopfAlg, ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    }⟩

private lemma s3_not_coquasi :
    IsEmpty (Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 3)) ℚ)) := by
  refine ⟨fun C => ?_⟩
  have hcomm := (group_coquasi_iff_abelian (Equiv.Perm (Fin 3)) ℚ).mp ⟨C⟩
  have h := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h0; decide

-- ============================================================================
-- Part 4: Distinct Coquasi-triangular Structures on ℚ[S_2]
-- ============================================================================

private lemma perm_fin2_cases (a : Equiv.Perm (Fin 2)) : a = 1 ∨ a = Equiv.swap (0 : Fin 2) 1 := by
  have fin2_eq : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
  rcases fin2_eq (a 0) with h0 | h0
  · left
    apply Equiv.ext; intro x
    fin_cases x
    · exact h0
    · rcases fin2_eq (a 1) with h1 | h1
      · exact absurd (a.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · right
    apply Equiv.ext; intro x
    fin_cases x
    · simpa [Equiv.swap_apply_left] using h0
    · rcases fin2_eq (a 1) with h1 | h1
      · simpa [Equiv.swap_apply_right] using h1
      · exact absurd (a.injective (h1.trans h0.symm)) (by decide)

private lemma s2_distinct_coquasi :
    ∃ (C₁ C₂ : Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ)),
      C₁.r ≠ C₂.r ∧
      ∀ h : Equiv.Perm (Fin 2) → ℚ,
        IsHaar (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ) h →
          h = groupHaar (Equiv.Perm (Fin 2)) ℚ := by
  have hswap_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    revert h0; decide
  have hswap_sq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by
    ext x; fin_cases x <;> decide
  have hcomm : ∀ g₁ g₂ : Equiv.Perm (Fin 2), g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂
    rcases perm_fin2_cases g₁ with rfl | rfl <;> rcases perm_fin2_cases g₂ with rfl | rfl <;> simp
  let C₁ : Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ) := {
    r := fun _ _ => 1
    rInv := fun _ _ => 1
    conv_right_inv := fun a b => by
      have hcol := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b (fun _ _ _ _ => (1 : ℚ) * 1)
      simp only [mul_assoc] at hcol ⊢
      rw [hcol]; simp [groupHopfAlg]
    conv_left_inv := fun a b => by
      have hcol := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b (fun _ _ _ _ => (1 : ℚ) * 1)
      simp only [mul_assoc] at hcol ⊢
      rw [hcol]; simp [groupHopfAlg]
    braided_comm := fun a b c => by
      have hL := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun _ a₂ _ b₂ => (1 : ℚ) * (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ).mul a₂ b₂ c)
      have hR := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun a₁ _ b₁ _ => (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ).mul b₁ a₁ c * (1 : ℚ))
      simp only [mul_assoc] at hL hR ⊢
      rw [hL, hR]; simp [groupHopfAlg, hcomm a b]
    hexagon_left := fun a b c => by
      rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single c]
        · simp [groupHopfAlg]
        · intro c₂ _ hc₂; simp [groupHopfAlg, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c₁ _ hc₁; apply Finset.sum_eq_zero; intro c₂ _; simp [groupHopfAlg, hc₁]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht; simp [groupHopfAlg, ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    hexagon_right := fun a b c => by
      rw [Finset.sum_eq_single (b * c), Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp [groupHopfAlg]
        · intro a₂ _ ha₂; simp [groupHopfAlg, ha₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁ _ ha₁; apply Finset.sum_eq_zero; intro a₂ _; simp [groupHopfAlg, ha₁]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht; simp [groupHopfAlg, ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  }
  let r2 : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 2) → ℚ :=
    fun a b => if a ≠ 1 ∧ b ≠ 1 then -1 else 1
  have hr2_sq : ∀ a b, r2 a b * r2 a b = 1 := by
    intro a b; dsimp only [r2]; split_ifs <;> simp
  have hr2_mul_l : ∀ a b c, r2 (a * b) c = r2 a c * r2 b c := by
    intro a b c
    rcases perm_fin2_cases a with rfl | rfl <;>
    rcases perm_fin2_cases b with rfl | rfl <;>
    rcases perm_fin2_cases c with rfl | rfl <;>
    simp [r2, hswap_ne, hswap_sq]
  have hr2_mul_r : ∀ a b c, r2 a (b * c) = r2 a c * r2 a b := by
    intro a b c
    rcases perm_fin2_cases a with rfl | rfl <;>
    rcases perm_fin2_cases b with rfl | rfl <;>
    rcases perm_fin2_cases c with rfl | rfl <;>
    simp [r2, hswap_ne, hswap_sq]
  let C₂ : Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ) := {
    r := r2
    rInv := r2
    conv_right_inv := fun a b => by
      have hcol := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun a₁ a₂ b₁ b₂ => r2 a₁ b₁ * r2 a₂ b₂)
      simp only [mul_assoc] at hcol ⊢
      rw [hcol, hr2_sq]; simp [groupHopfAlg]
    conv_left_inv := fun a b => by
      have hcol := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun a₁ a₂ b₁ b₂ => r2 a₁ b₁ * r2 a₂ b₂)
      simp only [mul_assoc] at hcol ⊢
      rw [hcol, hr2_sq]; simp [groupHopfAlg]
    braided_comm := fun a b c => by
      have hL := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun a₁ a₂ b₁ b₂ => r2 a₁ b₁ * (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ).mul a₂ b₂ c)
      have hR := group_sum4_collapse (G := Equiv.Perm (Fin 2)) (k := ℚ) a b
        (fun a₁ a₂ b₁ b₂ => (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ).mul b₁ a₁ c * r2 a₂ b₂)
      simp only [mul_assoc] at hL hR ⊢
      rw [hL, hR]; simp [groupHopfAlg, hcomm a b, mul_comm]
    hexagon_left := fun a b c => by
      rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single c]
        · simp [groupHopfAlg, hr2_mul_l]
        · intro c₂ _ hc₂; simp [groupHopfAlg, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c₁ _ hc₁; apply Finset.sum_eq_zero; intro c₂ _; simp [groupHopfAlg, hc₁]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht; simp [groupHopfAlg, ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    hexagon_right := fun a b c => by
      rw [Finset.sum_eq_single (b * c), Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp [groupHopfAlg, hr2_mul_r]
        · intro a₂ _ ha₂; simp [groupHopfAlg, ha₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁ _ ha₁; apply Finset.sum_eq_zero; intro a₂ _; simp [groupHopfAlg, ha₁]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht; simp [groupHopfAlg, ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  }
  refine ⟨C₁, C₂, ?_, (groupHaar_isHaar (Equiv.Perm (Fin 2)) ℚ).2⟩
  intro heq
  have hval := congrFun (congrFun heq (Equiv.swap (0 : Fin 2) 1)) (Equiv.swap (0 : Fin 2) 1)
  simp only [C₁, C₂, r2] at hval
  rw [if_pos ⟨hswap_ne, hswap_ne⟩] at hval
  exact absurd hval (by decide)

end OMA.S_mo_71586

-- ============================================================================
-- Main Theorem
-- ============================================================================

open OMA.S_mo_71586 in
theorem OMA.solution : type_of% @OMA.S_mo_71586.main :=
  ⟨haar_unique,
   dualNumbers_coquasi_no_haar,
   groupHaar_isHaar,
   groupHaar_pos_def,
   group_coquasi_iff_abelian,
   ⟨(groupHaar_isHaar (Equiv.Perm (Fin 3)) ℚ).1, s3_not_coquasi⟩,
   s2_distinct_coquasi⟩
