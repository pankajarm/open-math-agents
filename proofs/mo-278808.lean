import OMAStatements.S_mo_278808

open OMA.S_mo_278808

-- Helper: card of pairs {(i, j) : Fin m × Fin m | i < j} is m.choose 2
private lemma card_lt_pairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card = m.choose 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    -- Split by whether p.2 = Fin.last k
    let S := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 < p.2)
    have hsplit : S.card = (S.filter (fun p => p.2 = Fin.last k)).card +
        (S.filter (fun p => p.2 ≠ Fin.last k)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2 = Fin.last k)]
    have h1 : (S.filter (fun p => p.2 = Fin.last k)).card = k := by
      have hcard : (Finset.univ : Finset (Fin k)).card = (S.filter (fun p => p.2 = Fin.last k)).card := by
        apply Finset.card_bij (fun (i : Fin k) _ => (i.castSucc, Fin.last k))
        · intro i _
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.castSucc_lt_last i, trivial⟩
        · intro a _ b _ h
          exact Fin.castSucc_injective k (congrArg Prod.fst h)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hlt, hlast⟩
          have hlt' : p.1.val < k := by rw [hlast] at hlt; exact hlt
          refine ⟨⟨p.1.val, hlt'⟩, Finset.mem_univ _, ?_⟩
          exact Prod.ext (Fin.ext rfl) hlast.symm
      rw [← hcard, Finset.card_univ, Fintype.card_fin]
    have h2 : (S.filter (fun p => p.2 ≠ Fin.last k)).card = k.choose 2 := by
      rw [← ih]
      symm
      apply Finset.card_bij (fun (p : Fin k × Fin k) _ => (p.1.castSucc, p.2.castSucc))
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hp, Fin.castSucc_ne_last p.2⟩
      · intro a _ b _ h
        exact Prod.ext (Fin.castSucc_injective k (congrArg Prod.fst h))
          (Fin.castSucc_injective k (congrArg Prod.snd h))
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hlt, hne⟩
        have hp2 : p.2.val < k := by
          have := p.2.isLt
          have hne' : p.2.val ≠ k := fun h => hne (Fin.ext h)
          omega
        have hp1 : p.1.val < k := Nat.lt_trans hlt hp2
        refine ⟨(⟨p.1.val, hp1⟩, ⟨p.2.val, hp2⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
    rw [hsplit, h1, h2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

-- Helper: product of X's equals monomial
private lemma prod_X_eq_monomial {n : ℕ} {α : Type*} (s : Finset α) (f : α → Fin (n + 1)) :
    ∏ a ∈ s, (MvPolynomial.X (f a) : MvPolynomial (Fin (n + 1)) ℤ) =
      MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (f a) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul]

-- Helper: sum of single in AddMonoidAlgebra
private lemma prod_single_eq_single {α G : Type*} [AddCommMonoid G] (s : Finset α) (f : α → G) :
    ∏ a ∈ s, (AddMonoidAlgebra.single (f a) (1 : ℤ)) =
      AddMonoidAlgebra.single (∑ a ∈ s, f a) (1 : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul]

-- Direct additive/multiplicative lemmas for f.coeff.sum (fun _ c => c)
private lemma aug_add {G : Type*} [AddCommMonoid G] (f g : AddMonoidAlgebra ℤ G) :
    (f + g).coeff.sum (fun _ c => c) = f.coeff.sum (fun _ c => c) + g.coeff.sum (fun _ c => c) := by
  change (f.coeff + g.coeff).sum (fun _ c => c) = _
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma aug_single {G : Type*} [AddCommMonoid G] (g : G) (c : ℤ) :
    (AddMonoidAlgebra.single g c).coeff.sum (fun _ x => x) = c := by
  change (Finsupp.single g c).sum (fun _ x => x) = c
  exact Finsupp.sum_single_index rfl

private lemma aug_sum {α G : Type*} [AddCommMonoid G] (s : Finset α) (f : α → AddMonoidAlgebra ℤ G) :
    (∑ a ∈ s, f a).coeff.sum (fun _ c => c) = ∑ a ∈ s, (f a).coeff.sum (fun _ c => c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aug_add, ih]

-- Part 1: Type A_n
private lemma part1_A (n : ℕ) :
    weylDenomA n * charRhoA n = weylNumRhoA n ∧
    (∀ d : Fin (n + 1) → ℕ,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d) (charRhoA n) =
        (((pairsA n).powerset.filter (fun S => outdegA n S = d)).card : ℤ)) ∧
    (AddMonoidAlgebra.coeff (charRhoA n)).sum (fun _ c => c) = (2 : ℤ) ^ (n + 1).choose 2 := by
  have hexpand : charRhoA n = ∑ S ∈ (pairsA n).powerset,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ) := by
    rw [charRhoA, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [prod_X_eq_monomial, prod_X_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    ext i
    simp [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, outdegA]
  refine ⟨?_, ?_, ?_⟩
  · -- weylDenomA n * charRhoA n = weylNumRhoA n
    rw [weylDenomA, charRhoA, weylNumRhoA, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    ring
  · -- coeff formula
    intro d
    rw [hexpand, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Equiv.apply_eq_iff_eq]
    rw [Finset.sum_boole]
  · -- total dimension = 2 ^ (n + 1).choose 2
    rw [hexpand]
    have haug : (AddMonoidAlgebra.coeff (∑ S ∈ (pairsA n).powerset,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ))).sum
        (fun _ c => c) = ∑ S ∈ (pairsA n).powerset, (1 : ℤ) := by
      rw [aug_sum]
      apply Finset.sum_congr rfl
      intro S _
      exact aug_single _ _
    rw [haug, Finset.sum_const, Finset.card_powerset, pairsA, card_lt_pairs (n + 1),
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

-- Part 2 helpers for Type C_n
private lemma posRootsC_disjoint_and_card (n : ℕ) :
    2 • rhoC n = ∑ α ∈ posRootsC n, α ∧ (posRootsC n).card = n ^ 2 := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let f1 : Fin n × Fin n → (Fin n → ℤ) := fun p => stdVec n p.1 - stdVec n p.2
  let f2 : Fin n × Fin n → (Fin n → ℤ) := fun p => stdVec n p.1 + stdVec n p.2
  let f3 : Fin n → (Fin n → ℤ) := fun i => (2 : ℤ) • stdVec n i
  let A := pairs.image f1
  let B := pairs.image f2
  let C := (Finset.univ : Finset (Fin n)).image f3
  have hf1_inj : Set.InjOn f1 pairs := by
    intro p hp q hq heq
    simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h1 := congrFun heq p.1
    have h2 := congrFun heq p.2
    simp only [f1, Pi.sub_apply, stdVec, ite_true, if_neg (ne_of_lt hp),
      if_neg (ne_of_gt hp)] at h1 h2
    have hp1q1 : p.1 = q.1 := by
      by_contra hne
      simp only [if_neg hne] at h1
      split_ifs at h1 <;> omega
    have hp2q2 : p.2 = q.2 := by
      by_contra hne
      simp only [if_neg hne] at h2
      split_ifs at h2 <;> omega
    exact Prod.ext hp1q1 hp2q2
  have hf2_inj : Set.InjOn f2 pairs := by
    intro p hp q hq heq
    simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h1 := congrFun heq p.1
    have h2 := congrFun heq p.2
    simp only [f2, Pi.add_apply, stdVec, ite_true, if_neg (ne_of_lt hp),
      if_neg (ne_of_gt hp)] at h1 h2
    have hmem1 : p.1 = q.1 ∨ p.1 = q.2 := by
      by_contra h; push Not at h; simp [h.1, h.2] at h1
    have hmem2 : p.2 = q.1 ∨ p.2 = q.2 := by
      by_contra h; push Not at h; simp [h.1, h.2] at h2
    rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2'
    · exfalso; exact ne_of_lt hp (h1'.trans h2'.symm)
    · exact Prod.ext h1' h2'
    · exfalso; rw [h1', h2'] at hp; exact lt_asymm hp hq
    · exfalso; exact ne_of_lt hp (h1'.trans h2'.symm)
  have hf3_inj : Set.InjOn f3 (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ heq
    have h := congrFun heq i
    simp only [f3, Pi.smul_apply, smul_eq_mul, stdVec, ite_true] at h
    by_contra hne
    simp [hne] at h
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro α hA hB
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨q, hq, heq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h := congrFun heq p.2
    simp only [f1, f2, Pi.sub_apply, Pi.add_apply, stdVec, ite_true, if_neg (ne_of_gt hp)] at h
    split_ifs at h <;> omega
  have hdisj_AC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro α hA hC
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨i, _, heq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h := congrFun heq p.2
    simp only [f1, f3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec, ite_true,
      if_neg (ne_of_gt hp)] at h
    split_ifs at h <;> omega
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro α hB hC
    rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨i, _, heq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h := congrFun heq i
    simp only [f2, f3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec, ite_true] at h
    split_ifs at h with h1 h2
    · exact ne_of_lt hp (h1.symm.trans h2)
    · omega
    · omega
    · omega
  have hdisj_ABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
  have hpos_eq : posRootsC n = (A ∪ B) ∪ C := rfl
  constructor
  · -- 2 • rhoC n = ∑ α ∈ posRootsC n, α
    rw [hpos_eq, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB,
      Finset.sum_image hf1_inj, Finset.sum_image hf2_inj, Finset.sum_image hf3_inj]
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, f1, f2, f3, Pi.sub_apply,
      smul_eq_mul, rhoC]
    have hAB : (∑ p ∈ pairs, (stdVec n p.1 k - stdVec n p.2 k)) +
        (∑ p ∈ pairs, (stdVec n p.1 k + stdVec n p.2 k)) =
        2 * ∑ p ∈ pairs, stdVec n p.1 k := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    have hsum1 : ∑ p ∈ pairs, stdVec n p.1 k = ((n - 1 - k.val : ℕ) : ℤ) := by
      have hfilt : ∑ p ∈ pairs, stdVec n p.1 k = ((pairs.filter (fun p => p.1 = k)).card : ℤ) := by
        simp only [stdVec, Finset.sum_boole]
        congr 2; ext p; simp [eq_comm]
      rw [hfilt]
      congr 1
      have hcard : (pairs.filter (fun p => p.1 = k)).card = (Finset.Ioo k.val n).card := by
        apply Finset.card_bij (fun p _ => p.2.val)
        · intro p hp
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo] at hp ⊢
          exact ⟨hp.2 ▸ hp.1, p.2.isLt⟩
        · intro p hp q hq heq
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) (Fin.ext heq)
        · intro m hm
          rw [Finset.mem_Ioo] at hm
          refine ⟨(k, ⟨m, hm.2⟩), ?_, rfl⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hm.1, trivial⟩
      rw [hcard, Nat.card_Ioo]
      omega
    have hsum3 : ∑ i : Fin n, 2 * stdVec n i k = 2 := by
      rw [Finset.sum_eq_single k]
      · simp [stdVec]
      · intro i _ hne; simp [stdVec, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hAB, hsum1, hsum3, two_smul]
    have hlt := k.isLt
    omega
  · -- (posRootsC n).card = n ^ 2
    rw [hpos_eq, Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB,
      Finset.card_image_of_injOn hf1_inj, Finset.card_image_of_injOn hf2_inj,
      Finset.card_image_of_injOn hf3_inj, card_lt_pairs n, Finset.card_univ, Fintype.card_fin]
    have h2c : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    rw [show n.choose 2 + n.choose 2 = 2 * n.choose 2 by ring, h2c]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      ring

-- Part 2: Type C_n
private lemma part2_C (n : ℕ) :
    2 • rhoC n = ∑ α ∈ posRootsC n, α ∧
    (posRootsC n).card = n ^ 2 ∧
    weylDenomC n * charRhoC n = weylNumRhoC n ∧
    (∀ μ : Fin n → ℤ,
      (charRhoC n).coeff μ =
        (((posRootsC n).powerset.filter (fun S => rhoC n - ∑ α ∈ S, α = μ)).card : ℤ)) ∧
    (charRhoC n).coeff.sum (fun _ c => c) = (2 : ℤ) ^ (n ^ 2) := by
  obtain ⟨hrho, hcard⟩ := posRootsC_disjoint_and_card n
  have hexpand : charRhoC n = ∑ S ∈ (posRootsC n).powerset,
      AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ) := by
    rw [charRhoC]
    have hcomm : ∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) + AddMonoidAlgebra.single (-α) (1 : ℤ)) =
        ∏ α ∈ posRootsC n, (AddMonoidAlgebra.single (-α) (1 : ℤ) + 1) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hcomm, Finset.prod_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const_one, mul_one, prod_single_eq_single, AddMonoidAlgebra.single_mul_single,
      one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine ⟨hrho, hcard, ?_, ?_, ?_⟩
  · -- weylDenomC n * charRhoC n = weylNumRhoC n
    rw [weylDenomC, charRhoC, weylNumRhoC]
    calc (AddMonoidAlgebra.single (rhoC n) (1 : ℤ) * ∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) - AddMonoidAlgebra.single (-α) (1 : ℤ))) *
          (AddMonoidAlgebra.single (rhoC n) (1 : ℤ) * ∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) + AddMonoidAlgebra.single (-α) (1 : ℤ)))
        = (AddMonoidAlgebra.single (rhoC n) (1 : ℤ) * AddMonoidAlgebra.single (rhoC n) (1 : ℤ)) *
          ((∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) - AddMonoidAlgebra.single (-α) (1 : ℤ))) *
            (∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) + AddMonoidAlgebra.single (-α) (1 : ℤ)))) := by ring
      _ = AddMonoidAlgebra.single (2 • rhoC n) (1 : ℤ) *
          ∏ α ∈ posRootsC n, ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) - AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ)) := by
            congr 1
            · rw [AddMonoidAlgebra.single_mul_single, one_mul, two_smul]
            · rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro α _
              have hsq : AddMonoidAlgebra.single (-α) (1 : ℤ) * AddMonoidAlgebra.single (-α) (1 : ℤ) =
                  AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ) := by
                rw [AddMonoidAlgebra.single_mul_single, one_mul, two_smul, neg_add]
              calc ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) - AddMonoidAlgebra.single (-α) (1 : ℤ)) *
                    ((1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) + AddMonoidAlgebra.single (-α) (1 : ℤ))
                  = 1 - AddMonoidAlgebra.single (-α) (1 : ℤ) * AddMonoidAlgebra.single (-α) (1 : ℤ) := by ring
                _ = 1 - AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ) := by rw [hsq]
  · -- coeff formula
    intro μ
    rw [hexpand]
    have hcs : ∀ (s : Finset (Finset (Fin n → ℤ)))
        (f : Finset (Fin n → ℤ) → AddMonoidAlgebra ℤ (Fin n → ℤ)),
        (∑ x ∈ s, f x).coeff μ = ∑ x ∈ s, (f x).coeff μ := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [hcs]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole]
  · -- total dimension = 2 ^ (n ^ 2)
    rw [hexpand, aug_sum]
    have h1 : ∑ S ∈ (posRootsC n).powerset,
        (AddMonoidAlgebra.single (rhoC n - ∑ α ∈ S, α) (1 : ℤ)).coeff.sum (fun _ c => c) =
        ∑ _S ∈ (posRootsC n).powerset, (1 : ℤ) :=
      Finset.sum_congr rfl (fun S _ => aug_single _ _)
    rw [h1, Finset.sum_const, Finset.card_powerset, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]

theorem OMA.solution : type_of% @OMA.S_mo_278808.main :=
  ⟨part1_A, part2_C⟩
