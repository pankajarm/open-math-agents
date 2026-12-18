import OMAStatements.S_mo_477473

open Filter OMA.S_mo_477473

-- Helper lemmas for LaurentPolynomial = AddMonoidAlgebra ℂ ℤ

private lemma coeff_T_eq (n k : ℤ) :
    (LaurentPolynomial.T n : L).coeff k = if n = k then 1 else 0 := by
  change (Finsupp.single n (1 : ℂ)) k = if n = k then 1 else 0
  exact Finsupp.single_apply

private lemma coeff_one_eq (k : ℤ) :
    (1 : L).coeff k = if (0 : ℤ) = k then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero]
  exact coeff_T_eq 0 k

private lemma coeff_zero_eq (k : ℤ) : (0 : L).coeff k = 0 := rfl

private lemma coeff_single_eq (n : ℤ) (c : ℂ) (k : ℤ) :
    (AddMonoidAlgebra.single n c : L).coeff k = if n = k then c else 0 := by
  change (Finsupp.single n c) k = if n = k then c else 0
  exact Finsupp.single_apply

-- Part 1: R = QuadraticAlgebra L branch 0 is an integral domain.

private lemma laurent_support_nonempty {f : L} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h
  apply hf
  ext k
  simpa using congrFun (congrArg DFunLike.coe h) k

private lemma laurent_min_deg_mul (f g : L) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff.support.min' (laurent_support_nonempty (mul_ne_zero hf hg)) =
    f.coeff.support.min' (laurent_support_nonempty hf) +
    g.coeff.support.min' (laurent_support_nonempty hg) := by
  set mf := f.coeff.support.min' (laurent_support_nonempty hf)
  set mg := g.coeff.support.min' (laurent_support_nonempty hg)
  have hmf : mf ∈ f.coeff.support := Finset.min'_mem _ _
  have hmg : mg ∈ g.coeff.support := Finset.min'_mem _ _
  have hcoeff : (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single mf]
    · rw [Finsupp.sum, Finset.sum_eq_single mg]
      · simp
      · intro b _ hne
        simp [hne]
      · intro h; exact absurd hmg h
    · intro a ha hne
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro b hb
      have hge1 : mf ≤ a := Finset.min'_le _ _ ha
      have hge2 : mg ≤ b := Finset.min'_le _ _ hb
      have hlt : mf + mg < a + b := by
        have : mf < a := lt_of_le_of_ne hge1 hne.symm
        omega
      simp [hlt.ne']
    · intro h; exact absurd hmf h
  have hmem : mf + mg ∈ (f * g).coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hmf) (Finsupp.mem_support_iff.mp hmg)
  apply le_antisymm
  · exact Finset.min'_le _ _ hmem
  · apply Finset.le_min'
    intro k hk
    have hk' : (f * g).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    rw [AddMonoidAlgebra.coeff_mul] at hk'
    by_contra hlt
    push Not at hlt
    apply hk'
    rw [Finsupp.sum, Finset.sum_eq_zero]
    intro a ha
    rw [Finsupp.sum, Finset.sum_eq_zero]
    intro b hb
    have hge1 : mf ≤ a := Finset.min'_le _ _ ha
    have hge2 : mg ≤ b := Finset.min'_le _ _ hb
    have hne : a + b ≠ k := by omega
    simp [hne]

private lemma branch_ne_zero : branch ≠ 0 := by
  intro h
  have h1 : branch.coeff 1 = 0 := by rw [h]; rfl
  simp [branch, coeff_T_eq] at h1

private lemma branch_min_deg :
    branch.coeff.support.min' (laurent_support_nonempty branch_ne_zero) = 1 := by
  have h1 : (1 : ℤ) ∈ branch.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [branch, coeff_T_eq]
  apply le_antisymm
  · exact Finset.min'_le _ _ h1
  · apply Finset.le_min'
    intro k hk
    have hk' : branch.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    rw [branch, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_eq, coeff_T_eq] at hk'
    by_contra hlt
    push Not at hlt
    have h7 : (7 : ℤ) ≠ k := by omega
    have h1' : (1 : ℤ) ≠ k := by omega
    simp [h7, h1'] at hk'

private lemma R_mul_eq_zero_iff {u v : R} (h : u * v = 0) : u = 0 ∨ v = 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hu, hv⟩ := hboth
  have hre : u.re * v.re + branch * (u.im * v.im) = 0 := by
    have := congrArg QuadraticAlgebra.re h
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have him : u.re * v.im + u.im * v.re = 0 := by
    have := congrArg QuadraticAlgebra.im h
    simpa using this
  by_cases hui : u.im = 0
  · have hur : u.re ≠ 0 := fun h0 => hu (QuadraticAlgebra.ext h0 hui)
    rw [hui, zero_mul, mul_zero, add_zero] at hre
    rw [hui, zero_mul, add_zero] at him
    have hvr : v.re = 0 := (mul_eq_zero.mp hre).resolve_left hur
    have hvi : v.im = 0 := (mul_eq_zero.mp him).resolve_left hur
    exact hv (QuadraticAlgebra.ext hvr hvi)
  · by_cases hvi : v.im = 0
    · have hvr : v.re ≠ 0 := fun h0 => hv (QuadraticAlgebra.ext h0 hvi)
      rw [hvi, mul_zero, mul_zero, add_zero] at hre
      rw [hvi, mul_zero, zero_add] at him
      exact hui ((mul_eq_zero.mp him).resolve_right hvr)
    · have heq : branch * (v.im * v.im) = v.re * v.re := by
        have h1 : u.im * (branch * (v.im * v.im) - v.re * v.re) = 0 := by
          have h2 : v.im * (u.re * v.re + branch * (u.im * v.im)) -
              v.re * (u.re * v.im + u.im * v.re) = 0 := by rw [hre, him]; ring
          linear_combination h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hui)
      have hvr : v.re ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at heq
        exact mul_ne_zero branch_ne_zero (mul_ne_zero hvi hvi) heq
      have hmin1 := laurent_min_deg_mul branch (v.im * v.im) branch_ne_zero (mul_ne_zero hvi hvi)
      have hmin2 := laurent_min_deg_mul v.im v.im hvi hvi
      have hmin3 := laurent_min_deg_mul v.re v.re hvr hvr
      have hmin_eq : (branch * (v.im * v.im)).coeff.support.min'
          (laurent_support_nonempty (mul_ne_zero branch_ne_zero (mul_ne_zero hvi hvi))) =
          (v.re * v.re).coeff.support.min' (laurent_support_nonempty (mul_ne_zero hvr hvr)) := by
        congr 1; rw [heq]
      rw [hmin1, branch_min_deg, hmin2, hmin3] at hmin_eq
      omega

-- Part 2: finrank of box, firstSpace, secondSpace, and globalV.

private lemma mem_box_iff {l u b v : ℤ} {r : R} :
    r ∈ box l u b v ↔
      (∀ k, r.re.coeff k ≠ 0 → l ≤ k ∧ k ≤ u) ∧
      (∀ k, r.im.coeff k ≠ 0 → b ≤ k ∧ k ≤ v) := by
  simp only [box, Submodule.mem_comap, Submodule.mem_prod, AddMonoidAlgebra.mem_supported,
    Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_Icc]
  rfl

private lemma finrank_supported_Icc (l u : ℤ) :
    Module.finrank ℂ (AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u)) = (u + 1 - l).toNat := by
  let s : Finset ℤ := Finset.Icc l u
  have hs : (s : Set ℤ) = Set.Icc l u := Finset.coe_Icc l u
  rw [← hs]
  let e : AddMonoidAlgebra.supported ℂ ℂ (s : Set ℤ) ≃ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f i => f.1.coeff i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨∑ i : s, AddMonoidAlgebra.single i.1 (g i), by
        rw [AddMonoidAlgebra.mem_supported, Set.subset_def]
        intro k hk
        rw [Finset.mem_coe]
        by_contra hnot
        have h0 : (∑ i : s, AddMonoidAlgebra.single i.1 (g i) : L).coeff k = 0 := by
          rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_zero]
          intro i _
          have hne : i.1 ≠ k := fun h => hnot (h ▸ i.2)
          rw [coeff_single_eq]; simp [hne]
        exact Finsupp.mem_support_iff.mp hk h0⟩
      left_inv := fun f => by
        ext k
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
        by_cases hk : k ∈ s
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [coeff_single_eq]; simp
          · intro b _ hne
            have hne' : b.1 ≠ k := fun h => hne (Subtype.ext h)
            rw [coeff_single_eq]; simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · by_contra hne
            have hmem := AddMonoidAlgebra.mem_supported.mp f.2
              (Finsupp.mem_support_iff.mpr (Ne.symm hne))
            exact hk hmem
          · intro b _
            have hne' : b.1 ≠ k := fun h => hk (h ▸ b.2)
            rw [coeff_single_eq]; simp [hne']
      right_inv := fun g => by
        ext ⟨k, hk⟩
        dsimp only
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single ⟨k, hk⟩]
        · rw [coeff_single_eq]; simp
        · intro b _ hne
          have hne' : b.1 ≠ k := fun h => hne (Subtype.ext h)
          rw [coeff_single_eq]; simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  exact Int.card_Icc l u

private lemma submodule_finrank_prod {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (A : Submodule ℂ E) (B : Submodule ℂ F)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] :
    Module.finrank ℂ ↥(A.prod B) = Module.finrank ℂ A + Module.finrank ℂ B := by
  let e : ↥(A.prod B) ≃ₗ[ℂ] A × B :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma finite_supported_Icc (l u : ℤ) :
    FiniteDimensional ℂ (AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u)) := by
  let s : Finset ℤ := Finset.Icc l u
  have hs : (s : Set ℤ) = Set.Icc l u := Finset.coe_Icc l u
  rw [← hs]
  let e : AddMonoidAlgebra.supported ℂ ℂ (s : Set ℤ) ≃ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f i => f.1.coeff i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨∑ i : s, AddMonoidAlgebra.single i.1 (g i), by
        rw [AddMonoidAlgebra.mem_supported, Set.subset_def]
        intro k hk
        rw [Finset.mem_coe]
        by_contra hnot
        have h0 : (∑ i : s, AddMonoidAlgebra.single i.1 (g i) : L).coeff k = 0 := by
          rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_zero]
          intro i _
          have hne : i.1 ≠ k := fun h => hnot (h ▸ i.2)
          rw [coeff_single_eq]; simp [hne]
        exact Finsupp.mem_support_iff.mp hk h0⟩
      left_inv := fun f => by
        ext k
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
        by_cases hk : k ∈ s
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [coeff_single_eq]; simp
          · intro b _ hne
            have hne' : b.1 ≠ k := fun h => hne (Subtype.ext h)
            rw [coeff_single_eq]; simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · by_contra hne
            have hmem := AddMonoidAlgebra.mem_supported.mp f.2
              (Finsupp.mem_support_iff.mpr (Ne.symm hne))
            exact hk hmem
          · intro b _
            have hne' : b.1 ≠ k := fun h => hk (h ▸ b.2)
            rw [coeff_single_eq]; simp [hne']
      right_inv := fun g => by
        ext ⟨k, hk⟩
        dsimp only
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single ⟨k, hk⟩]
        · rw [coeff_single_eq]; simp
        · intro b _ hne
          have hne' : b.1 ≠ k := fun h => hne (Subtype.ext h)
          rw [coeff_single_eq]; simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h }
  exact e.symm.finiteDimensional

private lemma finite_box (l u b v : ℤ) : FiniteDimensional ℂ (box l u b v) := by
  haveI := finite_supported_Icc l u
  haveI := finite_supported_Icc b v
  let e : ↥(box l u b v) ≃ₗ[ℂ]
      ↥(AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u)) ×
      ↥(AddMonoidAlgebra.supported ℂ ℂ (Set.Icc b v)) :=
    { toFun := fun x => (⟨x.1.re, x.2.1⟩, ⟨x.1.im, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.1.1, y.2.1⟩, y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.symm.finiteDimensional

private lemma finrank_box (l u b v : ℤ) :
    Module.finrank ℂ (box l u b v) = (u + 1 - l).toNat + (v + 1 - b).toNat := by
  haveI := finite_supported_Icc l u
  haveI := finite_supported_Icc b v
  let e : ↥(box l u b v) ≃ₗ[ℂ]
      ↥(AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u)) ×
      ↥(AddMonoidAlgebra.supported ℂ ℂ (Set.Icc b v)) :=
    { toFun := fun x => (⟨x.1.re, x.2.1⟩, ⟨x.1.im, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.1.1, y.2.1⟩, y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, finrank_supported_Icc, finrank_supported_Icc]

private lemma finrank_globalV (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ (globalV n) = 4 * n - 3 := by
  haveI : FiniteDimensional ℂ (firstSpace n) := finite_box _ _ _ _
  haveI : FiniteDimensional ℂ (secondSpace n) := finite_box _ _ _ _
  have h1 : Module.finrank ℂ (firstSpace n) = 2 * n - 1 := by
    unfold firstSpace
    rw [finrank_box]
    omega
  have h2 : Module.finrank ℂ (secondSpace n) = 2 * n - 1 := by
    unfold secondSpace
    rw [finrank_box]
    omega
  have hprod : Module.finrank ℂ ((firstSpace n).prod (secondSpace n)) = 4 * n - 2 := by
    rw [submodule_finrank_prod, h1, h2]
    omega
  haveI : FiniteDimensional ℂ ↥((firstSpace n).prod (secondSpace n)) :=
    Module.finite_of_finrank_pos (by omega)
  let φ : ↥((firstSpace n).prod (secondSpace n)) →ₗ[ℂ] ℂ :=
    fiberDifference.domRestrict ((firstSpace n).prod (secondSpace n))
  have hsurj : Function.Surjective φ := by
    intro c
    let v : R × R := (⟨0, AddMonoidAlgebra.single (-1) c⟩, 0)
    have hv : v ∈ (firstSpace n).prod (secondSpace n) := by
      refine ⟨?_, Submodule.zero_mem _⟩
      change v.1 ∈ box 0 (n : ℤ) (-1) ((n : ℤ) - 4)
      rw [mem_box_iff]
      refine ⟨fun k hk => by simp [v, coeff_zero_eq] at hk, fun k hk => ?_⟩
      have heq : k = -1 := by
        by_contra hne
        apply hk
        change (AddMonoidAlgebra.single (-1) c : L).coeff k = 0
        rw [coeff_single_eq]
        simp [Ne.symm hne]
      omega
    refine ⟨⟨v, hv⟩, ?_⟩
    change (AddMonoidAlgebra.single (-1) c : L).coeff (-1) - (0 : L).coeff 0 = c
    rw [coeff_single_eq, coeff_zero_eq]
    simp
  have hker_eq : Module.finrank ℂ (globalV n) = Module.finrank ℂ (LinearMap.ker φ) := by
    let e : globalV n ≃ₗ[ℂ] LinearMap.ker φ :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hker_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hprod] at hrk
  omega

-- Part 3: slopeStable.

private lemma slopeStable_proof : slopeStable := by
  constructor
  · -- horizontal
    unfold hasNonpositiveDegree
    rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn => ?_⟩
    haveI : FiniteDimensional ℂ ↥(box 0 n 0 ((n : ℤ) - 4)) := finite_box _ _ _ _
    let f : ↥(globalV n ⊓ horizontal) →ₗ[ℂ] ↥(box 0 n 0 ((n : ℤ) - 4)) :=
      { toFun := fun v => ⟨v.1.1, by
          have hv1 := (mem_box_iff.mp v.2.1.1.1)
          have hv2 : v.1.2 = 0 := v.2.2
          have hdiff : v.1.1.im.coeff (-1) = 0 := by
            have hd : v.1.1.im.coeff (-1) - v.1.2.re.coeff 0 = 0 := v.2.1.2
            rw [hv2] at hd
            simpa using hd
          rw [mem_box_iff]
          refine ⟨hv1.1, fun k hk => ?_⟩
          have hk' := hv1.2 k hk
          have hne : k ≠ -1 := fun h => hk (h ▸ hdiff)
          omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective f := by
      intro x y hxy
      have hx : x.1.2 = 0 := x.2.2
      have hy : y.1.2 = 0 := y.2.2
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hxy) (by rw [hx, hy]))
    calc Module.finrank ℂ ↥(globalV n ⊓ horizontal)
        ≤ Module.finrank ℂ ↥(box 0 n 0 ((n : ℤ) - 4)) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = ((n : ℤ) + 1 - 0).toNat + (((n : ℤ) - 4) + 1 - 0).toNat := finrank_box _ _ _ _
      _ ≤ 2 * n - 2 := by omega
  · -- lineEq a b (b ≠ 0)
    intro a b hb
    unfold hasNonpositiveDegree
    rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn => ?_⟩
    haveI : FiniteDimensional ℂ (secondSpace n) := finite_box _ _ _ _
    let proj2 : ↥(globalV n ⊓ lineEq a b) →ₗ[ℂ] ↥(secondSpace n) :=
      { toFun := fun v => ⟨v.1.2, v.2.1.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj2 := by
      intro x y hxy
      have h2 : x.1.2 = y.1.2 := congrArg Subtype.val hxy
      have hx : b * x.1.1 = a * x.1.2 := sub_eq_zero.mp x.2.2
      have hy : b * y.1.1 = a * y.1.2 := sub_eq_zero.mp y.2.2
      have h1 : x.1.1 = y.1.1 := by
        have hmul : b * (x.1.1 - y.1.1) = 0 := by rw [mul_sub, hx, hy, h2, sub_self]
        exact sub_eq_zero.mp ((R_mul_eq_zero_iff hmul).resolve_left hb)
      exact Subtype.ext (Prod.ext h1 h2)
    have hnot_surj : ¬ Function.Surjective proj2 := by
      intro hsurj
      have h1_mem : (1 : R) ∈ secondSpace n := by
        rw [secondSpace, mem_box_iff]
        refine ⟨fun k hk => ?_, fun k hk => by simp [QuadraticAlgebra.im_one, coeff_zero_eq] at hk⟩
        have : k = 0 := by
          by_contra hne
          apply hk
          rw [QuadraticAlgebra.re_one, coeff_one_eq]
          simp [Ne.symm hne]
        omega
      have hxn_mem : xpow n ∈ secondSpace n := by
        rw [secondSpace, mem_box_iff]
        refine ⟨fun k hk => ?_, fun k hk => by simp [xpow, coeff_zero_eq] at hk⟩
        have : k = n := by
          by_contra hne
          apply hk
          simp [xpow, coeff_T_eq, Ne.symm hne]
        omega
      obtain ⟨⟨⟨u1, w1⟩, hw1⟩, hproj1⟩ := hsurj ⟨1, h1_mem⟩
      obtain ⟨⟨⟨u2, w2⟩, hw2⟩, hproj2⟩ := hsurj ⟨xpow n, hxn_mem⟩
      have hw1_eq : w1 = 1 := congrArg Subtype.val hproj1
      have hw2_eq : w2 = xpow n := congrArg Subtype.val hproj2
      have hu1_eq : b * u1 = a := by
        have := sub_eq_zero.mp hw1.2
        simpa [hw1_eq] using this
      have hu2_eq : b * u2 = a * xpow n := by
        have := sub_eq_zero.mp hw2.2
        simpa [hw2_eq] using this
      have hu2_mul : u2 = xpow n * u1 := by
        have hmul : b * (u2 - xpow n * u1) = 0 := by
          rw [mul_sub, hu2_eq, ← mul_assoc, mul_comm b (xpow n), mul_assoc, hu1_eq, mul_comm, sub_self]
        exact sub_eq_zero.mp ((R_mul_eq_zero_iff hmul).resolve_left hb)
      have hu1_im : u1.im.coeff (-1) = 1 := by
        have hd : u1.im.coeff (-1) - w1.re.coeff 0 = 0 := hw1.1.2
        rw [hw1_eq, QuadraticAlgebra.re_one, coeff_one_eq] at hd
        simp only [if_true] at hd
        exact sub_eq_zero.mp hd
      have hu2_im : u2.im.coeff ((n : ℤ) - 1) = 1 := by
        rw [hu2_mul]
        have him : (xpow n * u1).im = LaurentPolynomial.T (n : ℤ) * u1.im := by
          simp [xpow]
        rw [him, AddMonoidAlgebra.coeff_mul]
        change (Finsupp.single (n : ℤ) (1 : ℂ)).sum (fun m₁ r₁ =>
          u1.im.coeff.sum (fun m₂ r₂ => if m₁ + m₂ = (n : ℤ) - 1 then r₁ * r₂ else 0)) = 1
        rw [Finsupp.sum_single_index (by simp)]
        rw [Finsupp.sum, Finset.sum_eq_single (-1 : ℤ)]
        · simp [hu1_im]; omega
        · intro b _ hne
          have : (n : ℤ) + b ≠ (n : ℤ) - 1 := by omega
          simp [this]
        · intro hnot
          have h0 : u1.im.coeff (-1) = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [hu1_im] at h0
          exact absurd h0 one_ne_zero
      have hu2_box := mem_box_iff.mp hw2.1.1.1
      have hle := (hu2_box.2 ((n : ℤ) - 1) (by rw [hu2_im]; exact one_ne_zero)).2
      omega
    have hlt : LinearMap.range proj2 < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hnot_surj (LinearMap.range_eq_top.mp htop)
    have hfin_lt : Module.finrank ℂ (LinearMap.range proj2) < Module.finrank ℂ (secondSpace n) := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt
    have hfin_eq : Module.finrank ℂ ↥(globalV n ⊓ lineEq a b) =
        Module.finrank ℂ (LinearMap.range proj2) :=
      (LinearEquiv.ofInjective proj2 hinj).finrank_eq
    have h2 : Module.finrank ℂ (secondSpace n) = 2 * n - 1 := by
      unfold secondSpace; rw [finrank_box]; omega
    omega

-- Part 4: Higgs fields have a.im = b.im = c.im = 0, hitchin M ∈ quadratics, ¬ isDominant.

private lemma lower_upper_zero {f : L} {l u : ℤ} (hl : lower l f) (hu : upper u f) (h : u < l) :
    f = 0 := by
  ext k
  by_cases hk : k < l
  · exact hl k hk
  · exact hu k (by omega)

private lemma lower_mul {f g : L} {a b : ℤ} (hf : lower a f) (hg : lower b g) :
    lower (a + b) (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi
  rw [Finsupp.sum, Finset.sum_eq_zero]
  intro j hj
  have hi' : a ≤ i := by
    by_contra hlt; push Not at hlt
    exact Finsupp.mem_support_iff.mp hi (hf i hlt)
  have hj' : b ≤ j := by
    by_contra hlt; push Not at hlt
    exact Finsupp.mem_support_iff.mp hj (hg j hlt)
  have hne : i + j ≠ k := by omega
  simp [hne]

private lemma upper_mul {f g : L} {a b : ℤ} (hf : upper a f) (hg : upper b g) :
    upper (a + b) (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
  intro i hi
  rw [Finsupp.sum, Finset.sum_eq_zero]
  intro j hj
  have hi' : i ≤ a := by
    by_contra hgt; push Not at hgt
    exact Finsupp.mem_support_iff.mp hi (hf i hgt)
  have hj' : j ≤ b := by
    by_contra hgt; push Not at hgt
    exact Finsupp.mem_support_iff.mp hj (hg j hgt)
  have hne : i + j ≠ k := by omega
  simp [hne]

private lemma higgs_bounds (M : Higgs) :
    M.1.a.im = 0 ∧ M.1.b.im = 0 ∧ M.1.c.im = 0 ∧
    lower 0 M.1.a.re ∧ upper 2 M.1.a.re ∧
    lower (-1) M.1.b.re ∧ upper 2 M.1.b.re ∧
    lower 1 M.1.c.re ∧ upper 2 M.1.c.re := by
  have h10_L : leftV ((1 : R), (0 : R)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [QuadraticAlgebra.re_one, coeff_one_eq]; omega
    · intro k hk; simp [QuadraticAlgebra.im_one]
    · intro k hk; simp
    · intro k hk; simp
    · simp [QuadraticAlgebra.im_one]
  have h10_R : rightV 0 ((1 : R), (0 : R)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk; simp [QuadraticAlgebra.re_one, coeff_one_eq]; omega
    · intro k hk; simp [QuadraticAlgebra.im_one]
    · intro k hk; simp
    · intro k hk; simp
  have h01_R : rightV 0 ((0 : R), (1 : R)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk; simp
    · intro k hk; simp
    · intro k hk; simp [QuadraticAlgebra.re_one, coeff_one_eq]; omega
    · intro k hk; simp [QuadraticAlgebra.im_one]
  have h0y_L : leftV ((0 : R), y) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp
    · intro k hk; simp
    · intro k hk; simp [y]
    · intro k hk; simp [y, coeff_one_eq]; omega
    · simp [y]
  have hL10 := M.2.1 _ h10_L
  have hR10 := M.2.2 _ h10_R
  have hR01 := M.2.2 _ h01_R
  have hL0y := M.2.1 _ h0y_L
  simp only [TraceFree.act, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at hL10 hR10 hR01 hL0y
  have ha_im : M.1.a.im = 0 := lower_upper_zero hL10.2.1 hR10.2.1 (by omega)
  have hc_im : M.1.c.im = 0 := lower_upper_zero hL10.2.2.2.1 hR10.2.2.2 (by omega)
  have hc0 : M.1.c.re.coeff 0 = 0 := by
    have := hL10.2.2.2.2
    rw [ha_im, coeff_zero_eq] at this
    exact this.symm
  have hc_lo : lower 1 M.1.c.re := fun k hk => by
    by_cases hk0 : k = 0
    · rw [hk0]; exact hc0
    · exact hL10.2.2.1 k (by omega)
  have hb_re_lo : lower (-1) M.1.b.re := by
    have h := hL0y.2.1
    simpa [y] using h
  have hb_im_lo : lower (-1) M.1.b.im := by
    have h := hL0y.1
    intro k hk
    by_contra hne
    have hne0 : M.1.b.im ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
    set m := M.1.b.im.coeff.support.min' (laurent_support_nonempty hne0)
    have hm_le : m ≤ k := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hne)
    have hprod_ne : (branch * M.1.b.im).coeff (1 + m) ≠ 0 := by
      have hmin := laurent_min_deg_mul branch M.1.b.im branch_ne_zero hne0
      rw [branch_min_deg] at hmin
      have hmem : 1 + m ∈ (branch * M.1.b.im).coeff.support := by
        rw [← hmin]; exact Finset.min'_mem _ _
      exact Finsupp.mem_support_iff.mp hmem
    have hprod_0 : (branch * M.1.b.im).coeff (1 + m) = 0 := by
      have := h (1 + m) (by omega)
      simpa [y, mul_comm] using this
    exact hprod_ne hprod_0
  have hb_im : M.1.b.im = 0 := lower_upper_zero hb_im_lo hR01.2.1 (by omega)
  exact ⟨ha_im, hb_im, hc_im, hL10.1, hR10.1, hb_re_lo, hR01.1, hc_lo, hR10.2.2.1⟩

private lemma hitchin_mem_quadratics (M : Higgs) : hitchin M ∈ quadratics := by
  obtain ⟨ha_im, hb_im, hc_im, ha_lo, ha_hi, hb_lo, hb_hi, hc_lo, hc_hi⟩ := higgs_bounds M
  have hre : (hitchin M).re = -M.1.a.re * M.1.a.re - M.1.b.re * M.1.c.re := by
    simp [hitchin, ha_im, hb_im, hc_im]
  have him : (hitchin M).im = 0 := by
    simp [hitchin, ha_im, hb_im, hc_im]
  rw [quadratics, mem_box_iff, hre, him]
  refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
  have hlo : lower 0 (-M.1.a.re * M.1.a.re - M.1.b.re * M.1.c.re) := fun j hj => by
    have h1 : (M.1.a.re * M.1.a.re).coeff j = 0 := lower_mul ha_lo ha_lo j (by omega)
    have h2 : (M.1.b.re * M.1.c.re).coeff j = 0 := lower_mul hb_lo hc_lo j (by omega)
    simp [h1, h2]
  have hhi : upper 4 (-M.1.a.re * M.1.a.re - M.1.b.re * M.1.c.re) := fun j hj => by
    have h1 : (M.1.a.re * M.1.a.re).coeff j = 0 := upper_mul ha_hi ha_hi j (by omega)
    have h2 : (M.1.b.re * M.1.c.re).coeff j = 0 := upper_mul hb_hi hc_hi j (by omega)
    simp [h1, h2]
  constructor
  · by_contra hlt; push Not at hlt; exact hk (hlo k hlt)
  · by_contra hgt; push Not at hgt; exact hk (hhi k hgt)

private lemma not_isDominant : ¬ isDominant := by
  intro hdom
  have h0 := hdom (MvPolynomial.X (5 : Fin 6)) (fun M => by
    obtain ⟨ha_im, hb_im, hc_im, _⟩ := higgs_bounds M
    have him : (hitchin M).im = 0 := by simp [hitchin, ha_im, hb_im, hc_im]
    simp [coefficients, him])
  have hy_mem : y ∈ quadratics := by
    rw [quadratics, mem_box_iff]
    refine ⟨fun k hk => by simp [y] at hk, fun k hk => ?_⟩
    have : k = 0 := by
      by_contra hne
      apply hk
      simp [y, coeff_one_eq, Ne.symm hne]
    omega
  have h1 := h0 y hy_mem
  simp [coefficients, y] at h1

theorem OMA.solution : type_of% @OMA.S_mo_477473.main :=
  ⟨finrank_globalV, slopeStable_proof, hitchin_mem_quadratics, not_isDominant⟩
