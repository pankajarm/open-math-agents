import OMAStatements.S_mo_293064_c2

/-!
# Proof of `mo-293064-c2`

Credit: @pankajarm (conjunct (i) builds on `proofs/mo-293064.lean` by @faddat, PR #175063).

Proves all four conjuncts of `OMA.S_mo_293064_c2.main`:
- Conjunct (i): Connor's displayed arithmetic chain at `v_G = 2^(k - 1) + 1` for even `k ≥ 2`.
- Conjunct (ii): Harper's edge-isoperimetric theorem on `Q_k` via Hart's 4-case parity induction
  `harperMax a + harperMax b + a ≤ harperMax (a + b)` (`a ≤ b`), coordinate splitting on `Q_k`,
  and exact attainment by the first `m` binary strings.
- Conjunct (iii): closed form `harperMax (2^(k - 1) + s) = (k - 1) * 2^(k - 2) + s + harperMax s`.
- Conjunct (iv): universal bound `harperMax m ≤ ⌊m * log₂ m / 2⌋` for all `m ≥ 1`, and strict
  non-tightness at `v_G = 2^(k - 1) + 1` for every even `k ≥ 4`.
-/

open OMA.S_mo_293064_c2 Finset

private instance (k : ℕ) : DecidableRel (cubeGraph k).Adj := fun x y =>
  inferInstanceAs (Decidable ((Finset.univ.filter (fun i : Fin k => x i ≠ y i)).card = 1))

private theorem inducedEdgeCount_eq {k : ℕ} (S : Finset (Fin k → Bool)) :
    inducedEdgeCount S = ((cubeGraph k).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  unfold inducedEdgeCount
  congr 1
  ext e
  simp only [mem_filter, SimpleGraph.mem_edgeFinset]

/-- Part (i): exact displayed chain from `mo-293064`. -/
private theorem part1 (k : ℕ) (hk : 2 ≤ k) (hev : Even k) :
    ⌊((2 : ℝ) ^ (k - 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) / 2⌋ ≥
        ⌊((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2⌋ ∧
      ⌊((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2⌋ =
        (((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1) - 1) / 2 ∧
      (((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1) - 1) / 2 =
        ((k : ℤ) - 1) * 2 ^ (k - 2) + ((k : ℤ) - 2) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 2 := by
    obtain ⟨r, hr⟩ := hev
    exact ⟨r - 1, by omega⟩
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * j + 2 - 2 = 2 * j by omega]
  push_cast
  have key : ((2 : ℤ) ^ (2 * j + 1) + 1) * (2 * (j : ℤ) + 2 - 1) - 1 =
      2 * ((2 * (j : ℤ) + 1) * 2 ^ (2 * j) + j) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.logb 2 ((2 : ℝ) ^ (2 * j + 1)) = 2 * j + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      push_cast
      ring
    have h2 : Real.logb 2 ((2 : ℝ) ^ (2 * j + 1)) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * j + 1) + 1) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    rw [ge_iff_le]
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · rw [key, Int.mul_ediv_cancel_left _ two_ne_zero, Int.floor_eq_iff]
    have e : ((2 : ℝ) ^ (2 * j + 1) + 1) * (2 * (j : ℝ) + 2 - 1) / 2 =
        ((2 * (j : ℝ) + 1) * 2 ^ (2 * j) + j) + 1 / 2 := by
      rw [pow_succ]
      ring
    rw [e]
    push_cast
    constructor <;> linarith
  · rw [key, Int.mul_ediv_cancel_left _ two_ne_zero,
      show (2 * (j : ℤ) + 2 - 2) = 2 * j by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring

@[simp] private theorem popcount_zero : popcount 0 = 0 := by rw [popcount]

private theorem popcount_two_mul (j : ℕ) : popcount (2 * j) = popcount j := by
  cases j with
  | zero => rfl
  | succ j =>
    have hpos : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [hpos, popcount]
    have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have hmod : (2 * j + 1 + 1) % 2 = 0 := by omega
    rw [hdiv, hmod, add_zero]

private theorem popcount_two_mul_add_one (j : ℕ) : popcount (2 * j + 1) = popcount j + 1 := by
  rw [popcount]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

private theorem harperMax_succ (m : ℕ) : harperMax (m + 1) = harperMax m + popcount m := by
  simp [harperMax, Finset.sum_range_succ]

@[simp] private theorem harperMax_zero : harperMax 0 = 0 := by
  simp [harperMax]

@[simp] private theorem harperMax_one : harperMax 1 = 0 := by
  simp [harperMax]

private theorem harperMax_two_mul (j : ℕ) : harperMax (2 * j) = 2 * harperMax j + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [h, harperMax_succ, harperMax_succ, ih, popcount_two_mul, popcount_two_mul_add_one,
      harperMax_succ]
    omega

private theorem harperMax_two_mul_add_one (j : ℕ) :
    harperMax (2 * j + 1) = harperMax j + harperMax (j + 1) + j := by
  rw [harperMax_succ, harperMax_two_mul, popcount_two_mul, harperMax_succ]
  omega

/-- Hart's 4-case parity induction (1976): `f(a) + f(b) + a ≤ f(a + b)` for `a ≤ b`. -/
private theorem hart_ineq_aux :
    ∀ N a b : ℕ, a + b = N → a ≤ b → harperMax a + harperMax b + a ≤ harperMax (a + b) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b hsum hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    · set p := a / 2
      set q := b / 2
      have hpq : p ≤ q := Nat.div_le_div_right hab
      rcases Nat.even_or_odd a with ⟨p', hp'⟩ | ⟨p', hp'⟩ <;>
      rcases Nat.even_or_odd b with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · have ha : a = 2 * p' := by omega
        have hb : b = 2 * q' := by omega
        subst ha; subst hb
        have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
        rw [show 2 * p' + 2 * q' = 2 * (p' + q') by omega,
          harperMax_two_mul, harperMax_two_mul, harperMax_two_mul]
        omega
      · have ha : a = 2 * p' := by omega
        subst ha; subst hq'
        have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
        have h2 := ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl (by omega)
        rw [show 2 * p' + (2 * q' + 1) = 2 * (p' + q') + 1 by omega,
          harperMax_two_mul, harperMax_two_mul_add_one, harperMax_two_mul_add_one]
        have hsum2 : p' + (q' + 1) = p' + q' + 1 := by omega
        rw [hsum2] at h2
        omega
      · have hb : b = 2 * q' := by omega
        subst hp'; subst hb
        have hlt : p' < q' := by omega
        have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
        have h2 := ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl (by omega)
        rw [show 2 * p' + 1 + 2 * q' = 2 * (p' + q') + 1 by omega,
          harperMax_two_mul_add_one, harperMax_two_mul, harperMax_two_mul_add_one]
        have hsum2 : p' + 1 + q' = p' + q' + 1 := by omega
        rw [hsum2] at h2
        omega
      · subst hp'; subst hq'
        by_cases heq : p' = q'
        · subst heq
          rw [show 2 * p' + 1 + (2 * p' + 1) = 2 * (2 * p' + 1) by omega,
            harperMax_two_mul, harperMax_two_mul_add_one]
          omega
        · have hlt : p' < q' := by omega
          have h1 := ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl (by omega)
          have h2 := ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl (by omega)
          rw [show 2 * p' + 1 + (2 * q' + 1) = 2 * (p' + q' + 1) by omega,
            harperMax_two_mul_add_one, harperMax_two_mul_add_one, harperMax_two_mul]
          have hs1 : p' + (q' + 1) = p' + q' + 1 := by omega
          have hs2 : p' + 1 + q' = p' + q' + 1 := by omega
          rw [hs1] at h1
          rw [hs2] at h2
          omega

private theorem hart_ineq (a b : ℕ) :
    harperMax a + harperMax b + min a b ≤ harperMax (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact hart_ineq_aux (a + b) a b rfl h
  · rw [min_eq_right h, Nat.add_comm a b, Nat.add_comm (harperMax a)]
    exact hart_ineq_aux (b + a) b a rfl h

private theorem cubeAdj_iff_update {k : ℕ} (x y : Fin k → Bool) :
    (cubeGraph k).Adj x y ↔ ∃ i : Fin k, x i ≠ y i ∧ y = Function.update x i (y i) := by
  constructor
  · intro h
    change (Finset.univ.filter (fun i : Fin k => x i ≠ y i)).card = 1 at h
    rw [Finset.card_eq_one] at h
    obtain ⟨i, hi⟩ := h
    have himem : i ∈ Finset.univ.filter (fun j : Fin k => x j ≠ y j) := by
      rw [hi]; exact mem_singleton_self i
    have hne : x i ≠ y i := (mem_filter.mp himem).2
    refine ⟨i, hne, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update, dif_neg hji]
      by_contra hxy
      have hjmem : j ∈ Finset.univ.filter (fun l : Fin k => x l ≠ y l) :=
        mem_filter.mpr ⟨mem_univ j, Ne.symm hxy⟩
      rw [hi, mem_singleton] at hjmem
      exact hji hjmem
  · rintro ⟨i, hne, hy⟩
    change (Finset.univ.filter (fun j : Fin k => x j ≠ y j)).card = 1
    have hset : Finset.univ.filter (fun j : Fin k => x j ≠ y j) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hji : j = i
      · subst hji; simp [hne]
      · rw [hy]; simp [Function.update, hji]
    rw [hset, card_singleton]

private theorem inducedEdgeCount_split {k : ℕ} (S : Finset (Fin (k + 1) → Bool))
    (i : Fin (k + 1)) :
    let S₀ := S.filter (fun x => x i = false)
    let S₁ := S.filter (fun x => x i = true)
    let proj : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun x j => x (i.succAbove j)
    inducedEdgeCount S ≤
      inducedEdgeCount (S₀.image proj) + inducedEdgeCount (S₁.image proj) +
        min (S₀.image proj).card (S₁.image proj).card := by
  classical
  intro S₀ S₁ proj
  set T₀ := S₀.image proj
  set T₁ := S₁.image proj
  let lift : Bool → (Fin k → Bool) → (Fin (k + 1) → Bool) := fun b y => i.insertNth b y
  have hlift_proj : ∀ (b : Bool) (x : Fin (k + 1) → Bool), x i = b → lift b (proj x) = x := by
    intro b x hxb
    funext j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [lift, hxb]
    · intro l
      simp [lift, proj]
  have hproj_adj_same : ∀ (x y : Fin (k + 1) → Bool),
      x i = y i → (cubeGraph (k + 1)).Adj x y → (cubeGraph k).Adj (proj x) (proj y) := by
    intro x y hxy hadj
    rw [cubeAdj_iff_update] at hadj ⊢
    obtain ⟨j, hjne, hy⟩ := hadj
    have hji : j ≠ i := by
      rintro rfl
      exact hjne hxy
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
    refine ⟨l, hjne, ?_⟩
    funext m
    have hval := congrFun hy (i.succAbove m)
    by_cases hml : m = l
    · subst hml; simp [proj]
    · have hne' : i.succAbove m ≠ i.succAbove l := fun h => hml (Fin.succAbove_right_injective h)
      simp only [proj, Function.update, dif_neg hml]
      rw [hval]
      simp [Function.update, hne']
  have hproj_eq_diff : ∀ (x y : Fin (k + 1) → Bool),
      x i ≠ y i → (cubeGraph (k + 1)).Adj x y → proj x = proj y := by
    intro x y hxy hadj
    rw [cubeAdj_iff_update] at hadj
    obtain ⟨j, hjne, hy⟩ := hadj
    have hji : j = i := by
      by_contra hne
      have := congrFun hy i
      simp [Function.update, Ne.symm hne] at this
      exact hxy this.symm
    rw [hji] at hy
    funext l
    have hval := congrFun hy (i.succAbove l)
    have hne' : i.succAbove l ≠ i := Fin.succAbove_ne i l
    simp only [proj]
    rw [hval]
    simp [Function.update, hne']
  set E_S := (cubeGraph (k + 1)).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  set E₀ := (cubeGraph k).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T₀)
  set E₁ := (cubeGraph k).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T₁)
  have hsub : E_S ⊆
      (E₀.image (Sym2.map (lift false))) ∪
      (E₁.image (Sym2.map (lift true))) ∪
      ((T₀ ∩ T₁).image (fun z => s(lift false z, lift true z))) := by
    intro e he
    simp only [E_S, mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (cubeGraph (k + 1)).Adj x y := he.1
      have hxS : x ∈ S := he.2 x (Sym2.mem_mk_left x y)
      have hyS : y ∈ S := he.2 y (Sym2.mem_mk_right x y)
      cases hxi : x i <;> cases hyi : y i
      · apply mem_union_left
        apply mem_union_left
        rw [mem_image]
        refine ⟨s(proj x, proj y), ?_, ?_⟩
        · simp only [E₀, mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨hproj_adj_same x y (by rw [hxi, hyi]) hadj, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact mem_image_of_mem proj (mem_filter.mpr ⟨hxS, hxi⟩)
          · exact mem_image_of_mem proj (mem_filter.mpr ⟨hyS, hyi⟩)
        · rw [Sym2.map_mk, hlift_proj false x hxi, hlift_proj false y hyi]
      · apply mem_union_right
        rw [mem_image]
        have hpeq : proj x = proj y := hproj_eq_diff x y (by rw [hxi, hyi]; decide) hadj
        refine ⟨proj x, mem_inter.mpr ⟨mem_image_of_mem proj (mem_filter.mpr ⟨hxS, hxi⟩), ?_⟩, ?_⟩
        · rw [hpeq]
          exact mem_image_of_mem proj (mem_filter.mpr ⟨hyS, hyi⟩)
        · rw [hlift_proj false x hxi, hpeq, hlift_proj true y hyi]
      · apply mem_union_right
        rw [mem_image]
        have hpeq : proj x = proj y := hproj_eq_diff x y (by rw [hxi, hyi]; decide) hadj
        refine ⟨proj y, mem_inter.mpr ⟨mem_image_of_mem proj (mem_filter.mpr ⟨hyS, hyi⟩), ?_⟩, ?_⟩
        · rw [← hpeq]
          exact mem_image_of_mem proj (mem_filter.mpr ⟨hxS, hxi⟩)
        · rw [hlift_proj false y hyi, ← hpeq, hlift_proj true x hxi, Sym2.eq_swap]
      · apply mem_union_left
        apply mem_union_right
        rw [mem_image]
        refine ⟨s(proj x, proj y), ?_, ?_⟩
        · simp only [E₁, mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨hproj_adj_same x y (by rw [hxi, hyi]) hadj, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact mem_image_of_mem proj (mem_filter.mpr ⟨hxS, hxi⟩)
          · exact mem_image_of_mem proj (mem_filter.mpr ⟨hyS, hyi⟩)
        · rw [Sym2.map_mk, hlift_proj true x hxi, hlift_proj true y hyi]
  have hcard_le : E_S.card ≤ E₀.card + E₁.card + (T₀ ∩ T₁).card := by
    calc
      E_S.card
          ≤ ((E₀.image (Sym2.map (lift false))) ∪ (E₁.image (Sym2.map (lift true))) ∪
              ((T₀ ∩ T₁).image (fun z => s(lift false z, lift true z)))).card := card_le_card hsub
      _ ≤ ((E₀.image (Sym2.map (lift false))) ∪ (E₁.image (Sym2.map (lift true)))).card +
            ((T₀ ∩ T₁).image (fun z => s(lift false z, lift true z))).card := card_union_le _ _
      _ ≤ (E₀.image (Sym2.map (lift false))).card + (E₁.image (Sym2.map (lift true))).card +
            ((T₀ ∩ T₁).image (fun z => s(lift false z, lift true z))).card :=
            Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ E₀.card + E₁.card + (T₀ ∩ T₁).card := by
            have h1 := card_image_le (s := E₀) (f := Sym2.map (lift false))
            have h2 := card_image_le (s := E₁) (f := Sym2.map (lift true))
            have h3 := card_image_le (s := T₀ ∩ T₁) (f := fun z => s(lift false z, lift true z))
            omega
  have hinter : (T₀ ∩ T₁).card ≤ min T₀.card T₁.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  rw [inducedEdgeCount_eq S, inducedEdgeCount_eq T₀, inducedEdgeCount_eq T₁]
  change E_S.card ≤ E₀.card + E₁.card + min T₀.card T₁.card
  omega

/-- Harper's upper bound on `Q_k`: `inducedEdgeCount S ≤ harperMax S.card`. -/
private theorem harper_upper :
    ∀ k (S : Finset (Fin k → Bool)), inducedEdgeCount S ≤ harperMax S.card := by
  intro k
  induction k with
  | zero =>
    intro S
    have h0 : inducedEdgeCount S = 0 := by
      rw [inducedEdgeCount_eq, card_eq_zero, filter_eq_empty_iff]
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x = y := funext (fun i => Fin.elim0 i)
        subst hxy
        exact absurd he ((cubeGraph 0).loopless.irrefl x)
    rw [h0]
    exact Nat.zero_le _
  | succ k ih =>
    intro S
    by_cases hcard : S.card ≤ 1
    · have h0 : inducedEdgeCount S = 0 := by
        rw [inducedEdgeCount_eq, card_eq_zero, filter_eq_empty_iff]
        intro e he hmem
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hxS := hmem x (Sym2.mem_mk_left x y)
          have hyS := hmem y (Sym2.mem_mk_right x y)
          have hxy : x = y := Finset.card_le_one.mp hcard x hxS y hyS
          subst hxy
          exact (cubeGraph (k + 1)).loopless.irrefl x he
      rw [h0]
      exact Nat.zero_le _
    · have h2 : 1 < S.card := by omega
      obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp h2
      have hex_i : ∃ i : Fin (k + 1), x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i, _⟩ := hex_i
      let S₀ := S.filter (fun v => v i = false)
      let S₁ := S.filter (fun v => v i = true)
      let proj : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun v j => v (i.succAbove j)
      have hsplit := inducedEdgeCount_split S i
      dsimp only at hsplit
      have hT₀_card : (S₀.image proj).card = S₀.card := by
        refine Finset.card_image_of_injOn fun u hu v hv huv => ?_
        simp only [Finset.mem_coe, S₀, mem_filter] at hu hv
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · rw [hu.2, hv.2]
        · intro l
          exact congrFun huv l
      have hT₁_card : (S₁.image proj).card = S₁.card := by
        refine Finset.card_image_of_injOn fun u hu v hv huv => ?_
        simp only [Finset.mem_coe, S₁, mem_filter] at hu hv
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · rw [hu.2, hv.2]
        · intro l
          exact congrFun huv l
      have hsum_card : S₀.card + S₁.card = S.card := by
        have hdisj : Disjoint S₀ S₁ := by
          rw [Finset.disjoint_left]
          intro v hv₀ hv₁
          simp only [S₀, S₁, mem_filter] at hv₀ hv₁
          rw [hv₀.2] at hv₁
          exact Bool.false_ne_true hv₁.2
        have hunion : S₀ ∪ S₁ = S := by
          ext v
          simp only [S₀, S₁, mem_union, mem_filter]
          cases v i <;> simp
        rw [← card_union_of_disjoint hdisj, hunion]
      have hih0 := ih (S₀.image proj)
      have hih1 := ih (S₁.image proj)
      have hhart := hart_ineq S₀.card S₁.card
      rw [hT₀_card] at hsplit hih0
      rw [hT₁_card] at hsplit hih1
      rw [hsum_card] at hhart
      change inducedEdgeCount S ≤
        inducedEdgeCount (S₀.image proj) + inducedEdgeCount (S₁.image proj) +
          min S₀.card S₁.card at hsplit
      omega

private theorem inducedEdgeCount_insert {k : ℕ} (S : Finset (Fin k → Bool))
    (v : Fin k → Bool) (hv : v ∉ S) :
    inducedEdgeCount (insert v S) =
      inducedEdgeCount S + (S.filter (fun u => (cubeGraph k).Adj u v)).card := by
  rw [inducedEdgeCount_eq (insert v S), inducedEdgeCount_eq S]
  set E_S := (cubeGraph k).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)
  set N_v := S.filter (fun u => (cubeGraph k).Adj u v)
  set E_new := N_v.image (fun u => s(u, v))
  have hunion : (cubeGraph k).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ insert v S) =
      E_S ∪ E_new := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [E_S, E_new, N_v, mem_union, mem_filter, mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨hadj, hmem⟩
        have hx := mem_insert.mp (hmem x (Sym2.mem_mk_left x y))
        have hy := mem_insert.mp (hmem y (Sym2.mem_mk_right x y))
        rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
        · exact absurd hadj ((cubeGraph k).loopless.irrefl _)
        · right
          exact ⟨y, ⟨hyS, hadj.symm⟩, Sym2.eq_swap⟩
        · right
          exact ⟨x, ⟨hxS, hadj⟩, rfl⟩
        · left
          refine ⟨hadj, fun w hw => ?_⟩
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption
      · rintro (⟨hadj, hmem⟩ | ⟨u, ⟨huS, hadj⟩, heq⟩)
        · exact ⟨hadj, fun w hw => mem_insert_of_mem (hmem w hw)⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hadj, fun w hw => ?_⟩
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact mem_insert_of_mem huS
            · exact mem_insert_self _ _
          · refine ⟨hadj.symm, fun w hw => ?_⟩
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem huS
  have hdisj : Disjoint E_S E_new := by
    rw [Finset.disjoint_left]
    intro e heS heN
    simp only [E_S, E_new, mem_filter, mem_image] at heS heN
    obtain ⟨u, _, rfl⟩ := heN
    exact hv (heS.2 v (Sym2.mem_mk_right u v))
  have hinj : Set.InjOn (fun u => s(u, v)) (N_v : Set (Fin k → Bool)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, N_v, mem_filter] at hu₁ hu₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact h
    · exact absurd hu₁.1 hv
  rw [hunion, card_union_of_disjoint hdisj, card_image_of_injOn hinj]

private def ofNatBool (k m : ℕ) : Fin k → Bool :=
  fun i => Nat.testBit m i.val

private theorem ofNatBool_inj :
    ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → ofNatBool k a = ofNatBool k b → a = b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    omega
  | succ k ih =>
    intro a b ha hb heq
    have h0 : Nat.testBit a 0 = Nat.testBit b 0 := congrFun heq ⟨0, Nat.succ_pos k⟩
    have hmod : a % 2 = b % 2 := by
      simp only [Nat.testBit_zero] at h0
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at h0 ⊢
    have hdiv_eq : ofNatBool k (a / 2) = ofNatBool k (b / 2) := by
      funext i
      have hsucc := congrFun heq i.succ
      simpa [ofNatBool, Nat.testBit_succ] using hsucc
    have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2)
      (by rw [pow_succ'] at ha; omega) (by rw [pow_succ'] at hb; omega) hdiv_eq
    omega

private theorem popcount_eq_card_testBit :
    ∀ k m : ℕ, m < 2 ^ k →
      popcount m = (Finset.univ.filter (fun i : Fin k => Nat.testBit m i.val = true)).card := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  | succ k ih =>
    intro m hm
    have hdiv_lt : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hrec : popcount m = popcount (m / 2) + m % 2 := by
      cases m with
      | zero => simp
      | succ m => rw [popcount]
    rw [hrec, ih (m / 2) hdiv_lt]
    set S := Finset.univ.filter (fun i : Fin (k + 1) => Nat.testBit m i.val = true)
    set T := Finset.univ.filter (fun i : Fin k => Nat.testBit (m / 2) i.val = true)
    have hT_img : S.erase 0 = T.image Fin.succ := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [S, T]
      · intro l
        simp [S, T, Nat.testBit_succ]
    have hcard_erase : (S.erase 0).card = T.card := by
      rw [hT_img, Finset.card_image_of_injective _ (Fin.succ_injective k)]
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · have h0not : (0 : Fin (k + 1)) ∉ S := by
        simp [S, Nat.testBit_zero, hm2]
      rw [erase_eq_of_notMem h0not] at hcard_erase
      omega
    · have h0mem : (0 : Fin (k + 1)) ∈ S := by
        simp [S, Nat.testBit_zero, hm2]
      rw [card_erase_of_mem h0mem] at hcard_erase
      have hpos : 0 < S.card := card_pos.mpr ⟨0, h0mem⟩
      omega

private theorem testBit_sub_two_pow :
    ∀ t m : ℕ, Nat.testBit m t = true →
      2 ^ t ≤ m ∧
      ∀ r : ℕ, Nat.testBit (m - 2 ^ t) r = if r = t then false else Nat.testBit m r := by
  intro t
  induction t with
  | zero =>
    intro m hm
    rw [Nat.testBit_zero] at hm
    have hm2 : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at hm ⊢
    refine ⟨by omega, fun r => ?_⟩
    cases r with
    | zero =>
      simp only [Nat.testBit_zero, ↓reduceIte, pow_zero]
      have : (m - 1) % 2 = 0 := by omega
      simp [this]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_zero, Nat.testBit_succ]
      have : (m - 1) / 2 = m / 2 := by omega
      rw [this]
  | succ t ih =>
    intro m hm
    rw [Nat.testBit_succ] at hm
    obtain ⟨hle, hbits⟩ := ih (m / 2) hm
    have hle' : 2 ^ (t + 1) ≤ m := by rw [pow_succ']; omega
    refine ⟨hle', fun r => ?_⟩
    cases r with
    | zero =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.testBit_zero]
      have hmod : (m - 2 ^ (t + 1)) % 2 = m % 2 := by
        rw [pow_succ']
        omega
      rw [hmod]
    | succ r =>
      simp only [Nat.add_right_cancel_iff, Nat.testBit_succ]
      have hdiv : (m - 2 ^ (t + 1)) / 2 = m / 2 - 2 ^ t := by
        rw [pow_succ']
        omega
      rw [hdiv]
      exact hbits r

/-- Harper's attainment: the first `m` binary strings induce `harperMax m` edges in `Q_k`. -/
private theorem harper_attained (k : ℕ) :
    ∀ m : ℕ, m ≤ 2 ^ k →
      ∃ S : Finset (Fin k → Bool), S.card = m ∧ inducedEdgeCount S = harperMax m := by
  intro m hm
  let init (r : ℕ) : Finset (Fin k → Bool) := (Finset.range r).image (ofNatBool k)
  have hinit : ∀ r : ℕ, r ≤ 2 ^ k →
      (init r).card = r ∧ inducedEdgeCount (init r) = harperMax r := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp [init], ?_⟩
      rw [inducedEdgeCount_eq, harperMax_zero, card_eq_zero, filter_eq_empty_iff]
      intro e _ hmem
      induction e using Sym2.ind with
      | _ x y =>
        have hx := hmem x (Sym2.mem_mk_left x y)
        simp [init] at hx
    | succ r ih =>
      intro hr
      obtain ⟨hcard, hedge⟩ := ih (by omega)
      have hnotmem : ofNatBool k r ∉ init r := by
        intro hmem
        simp only [init, mem_image, mem_range] at hmem
        obtain ⟨j, hjr, hjeq⟩ := hmem
        have : j = r := ofNatBool_inj k j r (by omega) (by omega) hjeq
        omega
      have hins : init (r + 1) = insert (ofNatBool k r) (init r) := by
        simp only [init, Finset.range_add_one, Finset.image_insert]
      have hcard' : (init (r + 1)).card = r + 1 := by
        rw [hins, card_insert_of_notMem hnotmem, hcard]
      have hnbrs :
          ((init r).filter (fun u => (cubeGraph k).Adj u (ofNatBool k r))).card = popcount r := by
        rw [popcount_eq_card_testBit k r (by omega)]
        set Bits := Finset.univ.filter (fun i : Fin k => Nat.testBit r i.val = true)
        let flip : Fin k → (Fin k → Bool) := fun i => Function.update (ofNatBool k r) i false
        have hset : (init r).filter (fun u => (cubeGraph k).Adj u (ofNatBool k r)) =
            Bits.image flip := by
          ext u
          simp only [mem_filter, mem_image, Bits, mem_univ, true_and]
          constructor
          · rintro ⟨hu_init, hadj⟩
            simp only [init, mem_image, mem_range] at hu_init
            obtain ⟨j, hjr, rfl⟩ := hu_init
            have hadj' := hadj.symm
            rw [cubeAdj_iff_update] at hadj'
            obtain ⟨i, hne, hupd⟩ := hadj'
            cases hbit : Nat.testBit r i.val
            · have hjbit : Nat.testBit j i.val = true := by
                change Nat.testBit r i.val ≠ Nat.testBit j i.val at hne
                rw [hbit] at hne
                cases hj : Nat.testBit j i.val
                · exact absurd hj.symm hne
                · rfl
              obtain ⟨h2le, hsub_bits⟩ := testBit_sub_two_pow i.val j hjbit
              have heq_sub : ofNatBool k (j - 2 ^ i.val) = ofNatBool k r := by
                funext l
                simp only [ofNatBool, hsub_bits l.val]
                by_cases hli : l = i
                · subst hli; simp [hbit]
                · have hval := congrFun hupd l
                  have hne' : l.val ≠ i.val := fun h => hli (Fin.ext h)
                  simp only [hne', ↓reduceIte]
                  simpa [ofNatBool, Function.update, hli] using hval
              have hjeq : j - 2 ^ i.val = r :=
                ofNatBool_inj k (j - 2 ^ i.val) r
                  (lt_of_le_of_lt (Nat.sub_le j _) (by omega)) (by omega) heq_sub
              have h2pos : 0 < 2 ^ i.val := Nat.two_pow_pos i.val
              omega
            · have hjbit : Nat.testBit j i.val = false := by
                change Nat.testBit r i.val ≠ Nat.testBit j i.val at hne
                rw [hbit] at hne
                cases hj : Nat.testBit j i.val
                · rfl
                · exact absurd hj.symm hne
              refine ⟨i, hbit, ?_⟩
              simpa [flip, ofNatBool, hjbit] using hupd.symm
          · rintro ⟨i, hbit, rfl⟩
            obtain ⟨h2le, hsub_bits⟩ := testBit_sub_two_pow i.val r hbit
            have hflip_eq : flip i = ofNatBool k (r - 2 ^ i.val) := by
              funext l
              simp only [flip, ofNatBool, hsub_bits l.val]
              by_cases hli : l = i
              · subst hli; simp
              · have hne' : l.val ≠ i.val := fun h => hli (Fin.ext h)
                simp [Function.update, hli, hne', ofNatBool]
            refine ⟨?_, ?_⟩
            · rw [hflip_eq]
              have h2pos : 0 < 2 ^ i.val := Nat.two_pow_pos i.val
              exact mem_image.mpr ⟨r - 2 ^ i.val, mem_range.mpr (by omega), rfl⟩
            · apply SimpleGraph.Adj.symm
              rw [cubeAdj_iff_update]
              refine ⟨i, ?_, ?_⟩
              · simp [flip, ofNatBool, hbit]
              · funext l
                by_cases hli : l = i
                · subst hli; simp [flip]
                · simp [flip, Function.update, hli]
        have hinj : Set.InjOn flip (Bits : Set (Fin k)) := by
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_coe, Bits, mem_filter, mem_univ, true_and] at hi₁ hi₂
          by_contra hne
          have hval := congrFun heq i₁
          simp only [flip, Function.update, dite_true, dif_neg hne, ofNatBool, hi₁] at hval
          exact Bool.false_ne_true hval
        rw [hset, card_image_of_injOn hinj]
      refine ⟨hcard', ?_⟩
      rw [hins, inducedEdgeCount_insert (init r) (ofNatBool k r) hnotmem, hedge, hnbrs,
        harperMax_succ]
  exact ⟨init m, hinit m hm⟩

/-- Part (ii): Harper's edge-isoperimetric theorem (upper bound + attainment). -/
private theorem part2 (k m : ℕ) (hm : m ≤ 2 ^ k) :
    (∀ S : Finset (Fin k → Bool), S.card = m → inducedEdgeCount S ≤ harperMax m) ∧
    (∃ S : Finset (Fin k → Bool), S.card = m ∧ inducedEdgeCount S = harperMax m) :=
  ⟨fun S hS => hS ▸ harper_upper k S, harper_attained k m hm⟩

private theorem popcount_two_pow_add :
    ∀ r j : ℕ, j < 2 ^ r → popcount (2 ^ r + j) = popcount j + 1 := by
  intro r
  induction r with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show 2 ^ 0 + 0 = 2 * 0 + 1 by rfl, popcount_two_mul_add_one]
  | succ r ih =>
    intro j hj
    rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hj2 : j = 2 * q := by omega
      subst hj2
      have hsum : 2 ^ (r + 1) + 2 * q = 2 * (2 ^ r + q) := by rw [pow_succ']; omega
      rw [hsum, popcount_two_mul, popcount_two_mul]
      exact ih q (by rw [pow_succ'] at hj; omega)
    · subst hq
      have hsum : 2 ^ (r + 1) + (2 * q + 1) = 2 * (2 ^ r + q) + 1 := by rw [pow_succ']; omega
      rw [hsum, popcount_two_mul_add_one, popcount_two_mul_add_one]
      rw [ih q (by rw [pow_succ'] at hj; omega)]

private theorem harperMax_two_pow (r : ℕ) : 2 * harperMax (2 ^ r) = r * 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', harperMax_two_mul]
    nlinarith

/-- Part (iii): exact closed form on `2^(k - 1) + s` vertices. -/
private theorem part3 (k s : ℕ) (hk : 2 ≤ k) (hs : s ≤ 2 ^ (k - 1)) :
    harperMax (2 ^ (k - 1) + s) = (k - 1) * 2 ^ (k - 2) + s + harperMax s := by
  have hbase : harperMax (2 ^ (k - 1)) = (k - 1) * 2 ^ (k - 2) := by
    have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, pow_succ']
    have h1 : 2 * harperMax (2 ^ (k - 1)) = (k - 1) * (2 * 2 ^ (k - 2)) := by
      rw [← hpow]
      exact harperMax_two_pow (k - 1)
    linarith
  have hsplit : harperMax (2 ^ (k - 1) + s) =
      harperMax (2 ^ (k - 1)) + ∑ j ∈ Finset.range s, popcount (2 ^ (k - 1) + j) := by
    unfold harperMax
    rw [Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range s, popcount (2 ^ (k - 1) + j) = s + harperMax s := by
    have hcongr : ∑ j ∈ Finset.range s, popcount (2 ^ (k - 1) + j) =
        ∑ j ∈ Finset.range s, (popcount j + 1) := by
      refine sum_congr rfl fun j hj => ?_
      have hjs : j < 2 ^ (k - 1) := lt_of_lt_of_le (mem_range.mp hj) hs
      exact popcount_two_pow_add (k - 1) j hjs
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    unfold harperMax
    omega
  rw [hsplit, hbase, htail]
  omega

private theorem harperMax_le_half_logb :
    ∀ m : ℕ, 1 ≤ m → (harperMax m : ℝ) ≤ (m : ℝ) * Real.logb 2 (m : ℝ) / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hm2 : m = 2 * j := by omega
        subst hm2
        have hj1 : 1 ≤ j := by omega
        have hih := ih j (by omega) hj1
        rw [harperMax_two_mul]
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
        have hlog : Real.logb 2 ((2 * j : ℕ) : ℝ) = Real.logb 2 (j : ℝ) + 1 := by
          push_cast
          rw [Real.logb_mul two_ne_zero (ne_of_gt hjpos), Real.logb_self_eq_one one_lt_two]
          ring
        rw [hlog]
        push_cast
        linarith
      · subst hj
        have hj1 : 1 ≤ j := by omega
        have hih1 := ih j (by omega) hj1
        have hih2 := ih (j + 1) (by omega) (by omega)
        rw [harperMax_two_mul_add_one]
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
        have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hmain :
            (j : ℝ) * Real.logb 2 (j : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.logb 2 ((j + 1 : ℕ) : ℝ) +
              2 * (j : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) * Real.logb 2 ((2 * j + 1 : ℕ) : ℝ) := by
          simp only [Real.logb]
          have hmul :
              (j : ℝ) * Real.log (j : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) +
                2 * (j : ℝ) * Real.log 2 ≤
                ((2 * j + 1 : ℕ) : ℝ) * Real.log ((2 * j + 1 : ℕ) : ℝ) := by
            have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by linarith
            have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
            have h2j2_pos : (0 : ℝ) < 2 * (j : ℝ) + 2 := by linarith
            have hle1 : Real.log ((2 * (j : ℝ)) / (2 * (j : ℝ) + 1)) ≤
                (2 * (j : ℝ)) / (2 * (j : ℝ) + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos h2j_pos h2j1_pos)
            have hle2 : Real.log ((2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 1)) ≤
                (2 * (j : ℝ) + 2) / (2 * (j : ℝ) + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos h2j2_pos h2j1_pos)
            rw [Real.log_div (ne_of_gt h2j_pos) (ne_of_gt h2j1_pos),
              Real.log_mul two_ne_zero (ne_of_gt hjpos)] at hle1
            have h2j2_eq : 2 * (j : ℝ) + 2 = 2 * ((j : ℝ) + 1) := by ring
            rw [Real.log_div (ne_of_gt h2j2_pos) (ne_of_gt h2j1_pos), h2j2_eq,
              Real.log_mul two_ne_zero (by linarith)] at hle2
            have hcomb :
                (j : ℝ) * (Real.log 2 + Real.log (j : ℝ) - Real.log (2 * (j : ℝ) + 1)) +
                ((j : ℝ) + 1) * (Real.log 2 + Real.log ((j : ℝ) + 1) - Real.log (2 * (j : ℝ) + 1)) ≤
                (j : ℝ) * ((2 * (j : ℝ)) / (2 * (j : ℝ) + 1) - 1) +
                ((j : ℝ) + 1) * ((2 * ((j : ℝ) + 1)) / (2 * (j : ℝ) + 1) - 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hle1 (by linarith))
                (mul_le_mul_of_nonneg_left hle2 (by linarith))
            have hrhs_eq :
                (j : ℝ) * ((2 * (j : ℝ)) / (2 * (j : ℝ) + 1) - 1) +
                ((j : ℝ) + 1) * ((2 * ((j : ℝ) + 1)) / (2 * (j : ℝ) + 1) - 1) =
                1 / (2 * (j : ℝ) + 1) := by
              field_simp [ne_of_gt h2j1_pos]
              ring
            have hinv_le : 1 / (2 * (j : ℝ) + 1) ≤ 1 / 3 := by
              have h3 : (3 : ℝ) ≤ 2 * (j : ℝ) + 1 := by
                have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
                linarith
              exact one_div_le_one_div_of_le (by norm_num) h3
            have hlog2_gt : (1 / 3 : ℝ) < Real.log 2 := by
              linarith [Real.log_two_gt_d9]
            push_cast
            linarith
          have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2pos)
          have hL :
              ((j : ℝ) * Real.log (j : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) +
                2 * (j : ℝ) * Real.log 2) / Real.log 2 =
              (j : ℝ) * (Real.log (j : ℝ) / Real.log 2) +
                ((j + 1 : ℕ) : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) / Real.log 2) + 2 * (j : ℝ) := by
            field_simp [ne_of_gt hlog2pos]
          have hR :
              (((2 * j + 1 : ℕ) : ℝ) * Real.log ((2 * j + 1 : ℕ) : ℝ)) / Real.log 2 =
              ((2 * j + 1 : ℕ) : ℝ) * (Real.log ((2 * j + 1 : ℕ) : ℝ) / Real.log 2) := by
            ring
          linarith
        push_cast at hih2 hmain ⊢
        linarith

/-- Part (iv): universal bound `harperMax m ≤ ⌊m log₂ m / 2⌋` and strict non-tightness for even
`k ≥ 4` at `v_G = 2^(k - 1) + 1`. -/
private theorem part4 :
    (∀ m : ℕ, 1 ≤ m →
      (harperMax m : ℤ) ≤ ⌊(m : ℝ) * Real.logb 2 (m : ℝ) / 2⌋) ∧
    (∀ k : ℕ, 4 ≤ k → Even k →
      (harperMax (2 ^ (k - 1) + 1) : ℤ) <
        ⌊((2 : ℝ) ^ (k - 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) / 2⌋) := by
  refine ⟨fun m hm => Int.le_floor.mpr (by exact_mod_cast harperMax_le_half_logb m hm), ?_⟩
  intro k hk hev
  by_cases hk4 : k = 4
  · subst hk4
    have h13 : harperMax (2 ^ (4 - 1) + 1) = 13 := by
      have h := part3 4 1 (by omega) (by norm_num)
      rw [harperMax_one] at h
      omega
    rw [h13]
    have h14 : (14 : ℤ) ≤ ⌊((2 : ℝ) ^ (4 - 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (4 - 1) + 1) / 2⌋ := by
      rw [Int.le_floor]
      have hval : ((2 : ℝ) ^ (4 - 1) + 1) = 9 := by norm_num
      rw [hval]
      have hpow : (2 : ℝ) ^ (28 : ℕ) ≤ (9 : ℝ) ^ (9 : ℕ) := by norm_num
      have hlog : (28 : ℝ) ≤ 9 * Real.logb 2 9 := by
        have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h1
        push_cast at h1
        linarith
      push_cast
      linarith
    omega
  · have hk6 : 6 ≤ k := by
      obtain ⟨r, hr⟩ := hev
      omega
    have hform := part3 k 1 (by omega) (Nat.one_le_two_pow)
    rw [harperMax_one, add_zero] at hform
    have hchain := part1 k (by omega) hev
    have hge : ((k : ℤ) - 1) * 2 ^ (k - 2) + ((k : ℤ) - 2) / 2 ≤
        ⌊((2 : ℝ) ^ (k - 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) / 2⌋ := by
      linarith [hchain.1, hchain.2.1, hchain.2.2]
    have hcast : (harperMax (2 ^ (k - 1) + 1) : ℤ) = ((k : ℤ) - 1) * 2 ^ (k - 2) + 1 := by
      rw [hform]
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    rw [hcast]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_293064_c2.main :=
  ⟨part1, part2, part3, part4⟩
