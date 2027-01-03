import OMAStatements.S_oeis_a394676_c2

/-!
# Proof of OEIS A394676 (Conjectures 1 and 2)

Credit: Sudharsan Rajendiran (@SudharsanAnimations) for the original statement `oeis-a394676`;
@xor2k (PR 53435) for the first proof of Conjecture 1; @coulterj (PR 147904) and @bobcy2015
(PR 324468) for the shortened proof of Conjecture 1 on `main` (reused here for `bounds`);
@pankajarm for this proof of Conjectures 1 and 2.

Proof outline for Conjecture 2:
Let `d n = (5 * n - 1) / 4 - a n` and `D m = d m + d (m + 1) + d (m + 2) + d (m + 3)` for `m ≥ 1`.
Since `∑_{i=0}^3 (5 * (m + i) - 1) / 4 = 5 * m + 5`, the 4-term sum `s m = a m + a (m + 1) +
a (m + 2) + a (m + 3)` equals `5 * m + 5 - D m`. From `card_missing` and `skipped`, for all
`n ≥ 1` and `k ≥ 1`, `n + k ≤ a n ↔ s k < n + k`. This yields an exact 4-step automaton for
`d (4 * m + r)` (`r ∈ {1, 2, 3, 4}`):
- `d (4 * m + r) = 0 ↔ D m ≥ 6 - r`,
- `d (4 * m + r) ≤ 1` for `r ∈ {2, 3, 4}`, and `d (4 * m + 1) = 2 ↔ m ≥ 2 ∧ D (m - 1) = 0`.
Hence `D m ≤ 5`, and strong induction on `n` gives the exact characterization
`D n = 0 ↔ ∃ k ≥ 1, runStart k ≤ n ∧ n ≤ runEnd k - 3`, from which the main-run theorem follows.
-/

namespace OMA.S_oeis_a394676_c2

open Nat

noncomputable def term (i : ℕ) := a (i + 1)
noncomputable def sumFour (i : ℕ) :=
  term i + term (i + 1) + term (i + 2) + term (i + 3)

theorem term_succ (i : ℕ) : term (i + 1) = next (terms (i + 1)) := by
  simp only [term, a, terms, List.getLastD_concat]

theorem history n : terms n = List.ofFn (fun i : Fin n => term i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have append : terms (n + 1) = terms n ++ [term n] := by
      cases n with
      | zero => rfl
      | succ n => simp only [term_succ]; rfl
    rw [append, List.ofFn_succ', List.concat_eq_append, ih]
    rfl

def eligible n :=
  {m | term n < m ∧ ∀ k, k + 3 ≤ n → sumFour k ≠ m}

theorem greedy n : term (n + 1) = sInf (eligible n) := by
  rw [term_succ, next]
  congr 1
  ext m
  change (term n < m ∧ _) ↔ (term n < m ∧ _)
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  rw [history, List.length_ofFn, Nat.lt_succ_iff]
  apply forall_congr'
  intro hk
  unfold sumFour
  have get i (hi : i < n + 1) :
      (List.ofFn (fun j : Fin (n + 1) => term j.val)).getD i 0 = term i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rw [get k (by omega), get (k + 1) (by omega), get (k + 2) (by omega), get (k + 3) (by omega)]

theorem chosen n : term (n + 1) ∈ eligible n := by
  rw [greedy]
  apply Nat.sInf_mem
  let M := (Finset.range (n + 1)).sup sumFour
  refine ⟨max (term n) M + 1, lt_succ_of_le (le_max_left _ _), fun k hk => ?_⟩
  have : sumFour k ≤ M := Finset.le_sup (f := sumFour) (Finset.mem_range.mpr (by omega))
  omega

theorem term_mono : StrictMono term :=
  strictMono_nat_of_lt_succ fun i => (chosen i).1

theorem index_le_term i : i + 1 ≤ term i := by
  induction i with
  | zero => change 1 ≤ 1; exact le_rfl
  | succ i ih =>
    exact (succ_le_succ ih).trans (term_mono (lt_succ_self i))

theorem term_pos i : 0 < term i :=
  (succ_pos i).trans_le (index_le_term i)

theorem sum_mono : StrictMono sumFour := by
  intro i j h
  dsimp [sumFour]
  have := term_mono h
  have := term_mono (show i + 1 < j + 1 by omega)
  have := term_mono (show i + 2 < j + 2 by omega)
  have := term_mono (show i + 3 < j + 3 by omega)
  omega

theorem sum_ne_term (k i) : sumFour k ≠ term i := by
  by_cases h : k + 3 < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (chosen j).2 k (by omega)
  · have hi := term_mono.monotone (show i ≤ k + 3 by omega)
    have hp := term_pos k
    unfold sumFour
    omega

theorem skipped (n m) (hm : 0 < m) (hn : m ≤ term n)
    (hne : ∀ i ≤ n, term i ≠ m) : ∃ k, k + 3 < n ∧ sumFour k = m := by
  induction n with
  | zero =>
    change m ≤ 1 at hn
    exact (hne 0 le_rfl (by change 1 = m; omega)).elim
  | succ n ih =>
    by_cases h : m ≤ term n
    · obtain ⟨k, hk, he⟩ := ih h (fun i hi => hne i (by omega))
      exact ⟨k, by omega, he⟩
    · by_contra! hall
      have hel : m ∈ eligible n := ⟨by omega, fun k hk => hall k (by omega)⟩
      have hmin := Nat.sInf_le hel
      rw [← greedy] at hmin
      exact hne (n + 1) le_rfl (by omega)

open Finset

noncomputable def used n := (range (n + 1)).image term
noncomputable def missing n x := Icc 1 x \ used n

theorem card_missing n x (hx : term n ≤ x) :
    (missing n x).card = x - (n + 1) := by
  have hsub : used n ⊆ Icc 1 x := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hi' : i ≤ n := by simpa using mem_range.mp hi
    exact mem_Icc.mpr ⟨term_pos i, (term_mono.monotone hi').trans hx⟩
  rw [missing, card_sdiff_of_subset hsub, card_Icc, used,
    card_image_of_injective _ term_mono.injective, card_range]
  omega

theorem bounds n :
    n + 1 + (n - 5) / 4 ≤ term n ∧ term n ≤ n + 1 + n / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have bracket k (hk : k + 3 < n) :
        5 * (k + 1) ≤ sumFour k ∧ sumFour k ≤ 5 * k + 10 := by
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have h₃ := ih (k + 3) hk
      unfold sumFour
      constructor <;> omega
    constructor
    · let j := (n - 5) / 4
      change n + 1 + j ≤ term n
      by_contra! h
      have hx : term n ≤ n + j := by omega
      have hsub : (range j).image sumFour ⊆ missing n (n + j) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk' := mem_range.mp hk
        have hj : 4 * j ≤ n - 5 := by dsimp [j]; omega
        have hbound := (bracket k (by omega)).2
        have hpos := term_pos k
        apply mem_sdiff.mpr
        refine ⟨mem_Icc.mpr ⟨?_, by omega⟩, ?_⟩
        · unfold sumFour
          omega
        · intro hmem
          obtain ⟨i, _, he⟩ := mem_image.mp hmem
          exact sum_ne_term k i he.symm
      have hc := card_le_card hsub
      rw [card_image_of_injective _ sum_mono.injective, card_range, card_missing n _ hx] at hc
      have := (index_le_term n).trans hx
      omega
    · have hsub : missing n (term n) ⊆ (range ((term n - 1) / 5)).image sumFour := by
        intro m hm
        obtain ⟨hm, hmiss⟩ := mem_sdiff.mp hm
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have hne i (hi : i ≤ n) : term i ≠ m := by
          intro he
          exact hmiss (mem_image.mpr ⟨i, mem_range.mpr (by omega), he⟩)
        obtain ⟨k, hk, rfl⟩ := skipped n m hpos hle hne
        have hb := (bracket k hk).1
        have ht := hne n le_rfl
        exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
      have hc := card_le_card hsub
      rw [card_missing n _ le_rfl, card_image_of_injective _ sum_mono.injective, card_range] at hc
      omega

-- Part 2 (exact automaton for `d n = (5 * n - 1) / 4 - a n` and characterization of main runs).

noncomputable def d (n : ℕ) : ℕ := (5 * n - 1) / 4 - a n

noncomputable def D (m : ℕ) : ℕ := d m + d (m + 1) + d (m + 2) + d (m + 3)

noncomputable def s (m : ℕ) : ℕ := a m + a (m + 1) + a (m + 2) + a (m + 3)

lemma a_eq_term (n : ℕ) (hn : 1 ≤ n) : a n = term (n - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rfl

lemma s_eq_sumFour (m : ℕ) (hm : 1 ≤ m) : s m = sumFour (m - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rfl

lemma a_le_upper (n : ℕ) (hn : 1 ≤ n) : a n ≤ (5 * n - 1) / 4 := by
  rw [a_eq_term n hn]
  have h := (bounds (n - 1)).2
  omega

lemma d_le_two (n : ℕ) (hn : 1 ≤ n) : d n ≤ 2 := by
  unfold d
  rw [a_eq_term n hn]
  have h := bounds (n - 1)
  omega

lemma a_eq_upper_sub_d (n : ℕ) (hn : 1 ≤ n) : a n = (5 * n - 1) / 4 - d n := by
  have h := a_le_upper n hn
  unfold d
  omega

lemma s_eq_five_add_sub_D (m : ℕ) (hm : 1 ≤ m) : s m + D m = 5 * m + 5 := by
  have h0 := a_le_upper m (by omega)
  have h1 := a_le_upper (m + 1) (by omega)
  have h2 := a_le_upper (m + 2) (by omega)
  have h3 := a_le_upper (m + 3) (by omega)
  have hsum : (5 * m - 1) / 4 + (5 * (m + 1) - 1) / 4 +
      (5 * (m + 2) - 1) / 4 + (5 * (m + 3) - 1) / 4 = 5 * m + 5 := by
    have hmod : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, by omega, by omega⟩
    obtain ⟨q, r, hr, rfl⟩ := hmod
    interval_cases r <;> omega
  unfold s D d
  omega

lemma le_a_iff_s_lt (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n + k ≤ a n ↔ s k < n + k := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_term (i + 1) (by omega), s_eq_sumFour (j + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  constructor
  · intro hle
    by_contra! hge
    have hsub : missing i (i + 1 + j) ⊆ (range j).image sumFour := by
      intro m hm
      obtain ⟨hm1, hmiss⟩ := mem_sdiff.mp hm
      obtain ⟨hpos, hmle⟩ := mem_Icc.mp hm1
      have hne : ∀ t ≤ i, term t ≠ m := by
        intro t ht he
        exact hmiss (mem_image.mpr ⟨t, mem_range.mpr (by omega), he⟩)
      obtain ⟨t, _, rfl⟩ := skipped i m hpos (by omega) hne
      have hlt : t < j := by
        by_contra! htj
        have := sum_mono.monotone htj
        omega
      exact mem_image.mpr ⟨t, mem_range.mpr hlt, rfl⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ sum_mono.injective, card_range] at hc
    -- Count elements of `Icc 1 (i + 1 + j)` that are in `used i`.
    -- `term i ≥ i + 1 + j + 1`, so `term i ∉ Icc 1 (i + 1 + j)`, hence at most `i` terms are in `Icc 1 (i + 1 + j)`.
    have hcard_inter : (Icc 1 (i + 1 + j) ∩ used i).card ≤ i := by
      have hsub2 : Icc 1 (i + 1 + j) ∩ used i ⊆ (range i).image term := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_inter.mp hm
        obtain ⟨_, hmle⟩ := mem_Icc.mp hm1
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hm2
        have hti : t ≤ i := by simpa using mem_range.mp ht
        have htne : t ≠ i := by
          intro he
          subst he
          omega
        exact mem_image.mpr ⟨t, mem_range.mpr (by omega), rfl⟩
      exact (card_le_card hsub2).trans (by rw [card_image_of_injective _ term_mono.injective, card_range])
    have hcard_miss : (Icc 1 (i + 1 + j)).card - (Icc 1 (i + 1 + j) ∩ used i).card ≤
        (missing i (i + 1 + j)).card := by
      have hpart := card_sdiff_add_card_inter (Icc 1 (i + 1 + j)) (used i)
      rw [missing]
      omega
    rw [card_Icc] at hcard_miss
    omega
  · intro hlt
    by_contra! hgt
    have hx : term i ≤ i + 1 + j := by omega
    have hsub : (range (j + 1)).image sumFour ⊆ missing i (i + 1 + j) := by
      intro m hm
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
      have htj : t ≤ j := by simpa using mem_range.mp ht
      have hsm := sum_mono.monotone htj
      have hpos := term_pos t
      apply mem_sdiff.mpr
      refine ⟨mem_Icc.mpr ⟨by unfold sumFour; omega, by omega⟩, ?_⟩
      intro hmem
      obtain ⟨u, _, he⟩ := mem_image.mp hmem
      exact sum_ne_term t u he.symm
    have hc := card_le_card hsub
    rw [card_image_of_injective _ sum_mono.injective, card_range, card_missing i _ hx] at hc
    omega

lemma d_eq_zero_iff (m r : ℕ) (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    d (4 * m + r) = 0 ↔ 6 ≤ D m + r := by
  have hup : (5 * (4 * m + r) - 1) / 4 = 5 * m + r := by omega
  have ha : a (4 * m + r) ≤ 5 * m + r := by
    have := a_le_upper (4 * m + r) (by omega)
    omega
  have hs := s_eq_five_add_sub_D m hm
  have hiff := le_a_iff_s_lt (4 * m + r) m (by omega) hm
  unfold d
  omega

lemma d_le_one_of_ne_one (m r : ℕ) (hm : 1 ≤ m) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) :
    d (4 * m + r) ≤ 1 := by
  have hup : (5 * (4 * m + r) - 1) / 4 = 5 * m + r := by omega
  unfold d
  rw [hup]
  by_cases hm1 : m = 1
  · subst hm1
    have hidx := index_le_term (4 + r - 1)
    rw [a_eq_term (4 + r) (by omega)]
    omega
  · have hm2 : 2 ≤ m := by omega
    have hs := s_eq_five_add_sub_D (m - 1) (by omega)
    have hiff := le_a_iff_s_lt (4 * m + r) (m - 1) (by omega) (by omega)
    have hlt : s (m - 1) < (4 * m + r) + (m - 1) := by omega
    have hle := hiff.mpr hlt
    omega

lemma d_eq_two_iff (m : ℕ) (hm : 1 ≤ m) :
    d (4 * m + 1) = 2 ↔ 2 ≤ m ∧ D (m - 1) = 0 := by
  have hup : (5 * (4 * m + 1) - 1) / 4 = 5 * m + 1 := by omega
  have hle2 := d_le_two (4 * m + 1) (by omega)
  by_cases hm1 : m = 1
  · subst hm1
    have hidx := index_le_term 4
    have ha : a 5 = term 4 := rfl
    norm_num
    unfold d
    omega
  · have hm2 : 2 ≤ m := by omega
    have hs := s_eq_five_add_sub_D (m - 1) (by omega)
    have hiff := le_a_iff_s_lt (4 * m + 1) (m - 1) (by omega) (by omega)
    have ha := a_le_upper (4 * m + 1) (by omega)
    unfold d at hle2 ⊢
    omega

lemma d_le_one_of_not_mod_one (n : ℕ) (hn : 1 ≤ n) (hmod : n % 4 ≠ 1) : d n ≤ 1 := by
  by_cases h4 : n ≤ 4
  · have hidx := index_le_term (n - 1)
    have ha := a_eq_term n hn
    unfold d
    omega
  · have hm : 1 ≤ (n - 1) / 4 := by omega
    have hr2 : 2 ≤ n - 4 * ((n - 1) / 4) := by omega
    have hr4 : n - 4 * ((n - 1) / 4) ≤ 4 := by omega
    have heq : 4 * ((n - 1) / 4) + (n - 4 * ((n - 1) / 4)) = n := by omega
    simpa [heq] using d_le_one_of_ne_one ((n - 1) / 4) (n - 4 * ((n - 1) / 4)) hm hr2 hr4

lemma D_le_five (m : ℕ) (hm : 1 ≤ m) : D m ≤ 5 := by
  unfold D
  have h0 := d_le_two m (by omega)
  have h1 := d_le_two (m + 1) (by omega)
  have h2 := d_le_two (m + 2) (by omega)
  have h3 := d_le_two (m + 3) (by omega)
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm4 with h | h | h | h
  · have := d_le_one_of_not_mod_one m (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 2) (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 3) (by omega) (by omega)
    omega
  · have := d_le_one_of_not_mod_one (m + 1) (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 2) (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 3) (by omega) (by omega)
    omega
  · have := d_le_one_of_not_mod_one m (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 1) (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 2) (by omega) (by omega)
    omega
  · have := d_le_one_of_not_mod_one m (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 1) (by omega) (by omega)
    have := d_le_one_of_not_mod_one (m + 3) (by omega) (by omega)
    omega

lemma exists_d_two_of_D_eq_five (m : ℕ) (hm : 1 ≤ m) (hD : D m = 5) :
    ∃ r : ℕ, 2 ≤ r ∧ m ≤ 4 * r + 1 ∧ 4 * r + 1 ≤ m + 3 ∧ D (r - 1) = 0 := by
  have h0 := d_le_two m (by omega)
  have h1 := d_le_two (m + 1) (by omega)
  have h2 := d_le_two (m + 2) (by omega)
  have h3 := d_le_two (m + 3) (by omega)
  have hmod : ∃ x, m ≤ x ∧ x ≤ m + 3 ∧ x % 4 = 1 := by
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases this with h | h | h | h
    · exact ⟨m + 1, by omega, by omega, by omega⟩
    · exact ⟨m, by omega, by omega, by omega⟩
    · exact ⟨m + 3, by omega, by omega, by omega⟩
    · exact ⟨m + 2, by omega, by omega, by omega⟩
  obtain ⟨x, hmx, hxm, hxmod⟩ := hmod
  have hx2 : d x = 2 := by
    have hne : ∀ y, m ≤ y → y ≤ m + 3 → y ≠ x → d y ≤ 1 := by
      intro y hmy hym hyx
      exact d_le_one_of_not_mod_one y (by omega) (by omega)
    unfold D at hD
    by_cases h0x : m = x
    · subst h0x
      have := hne (m + 1) (by omega) (by omega) (by omega)
      have := hne (m + 2) (by omega) (by omega) (by omega)
      have := hne (m + 3) (by omega) (by omega) (by omega)
      omega
    · by_cases h1x : m + 1 = x
      · subst h1x
        have := hne m (by omega) (by omega) (by omega)
        have := hne (m + 2) (by omega) (by omega) (by omega)
        have := hne (m + 3) (by omega) (by omega) (by omega)
        omega
      · by_cases h2x : m + 2 = x
        · subst h2x
          have := hne m (by omega) (by omega) (by omega)
          have := hne (m + 1) (by omega) (by omega) (by omega)
          have := hne (m + 3) (by omega) (by omega) (by omega)
          omega
        · have h3x : m + 3 = x := by omega
          subst h3x
          have := hne m (by omega) (by omega) (by omega)
          have := hne (m + 1) (by omega) (by omega) (by omega)
          have := hne (m + 2) (by omega) (by omega) (by omega)
          omega
  have hxgt1 : 5 ≤ x := by
    by_contra! hlt
    have hx1 : x = 1 := by omega
    subst hx1
    have h1a : a 1 = 1 := rfl
    unfold d at hx2
    omega
  obtain ⟨r, hr⟩ : ∃ r, x = 4 * r + 1 := ⟨x / 4, by omega⟩
  have hr1 : 1 ≤ r := by omega
  rw [hr] at hx2
  obtain ⟨hr2, hDr⟩ := (d_eq_two_iff r hr1).mp hx2
  exact ⟨r, hr2, by omega, by omega, hDr⟩

-- Arithmetic properties of `runStart` and `runEnd`.

lemma pow16_mod_five (t : ℕ) : 16 ^ t % 5 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

lemma runStart_one : runStart 1 = 1 := by decide
lemma runEnd_one : runEnd 1 = 4 := by decide

lemma five_mul_runStart (k : ℕ) (_hk : 1 ≤ k) :
    5 * runStart k = 7 * 16 ^ (k - 1) - 2 := by
  unfold runStart
  have h16 := pow16_mod_five (k - 1)
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma five_mul_runEnd (k : ℕ) (_hk : 1 ≤ k) :
    5 * runEnd k = 12 * 16 ^ (k - 1) + 8 := by
  unfold runEnd
  have h16 := pow16_mod_five (k - 1)
  omega

lemma runStart_succ (k : ℕ) (hk : 1 ≤ k) :
    runStart (k + 1) = 16 * runStart k + 6 := by
  have h1 := five_mul_runStart k hk
  have h2 := five_mul_runStart (k + 1) (by omega)
  have hpow : 16 ^ (k + 1 - 1) = 16 * 16 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    ring
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runEnd_succ (k : ℕ) (hk : 1 ≤ k) :
    runEnd (k + 1) = 16 * runEnd k - 24 := by
  have h1 := five_mul_runEnd k hk
  have h2 := five_mul_runEnd (k + 1) (by omega)
  have hpow : 16 ^ (k + 1 - 1) = 16 * 16 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    ring
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma run_len (k : ℕ) (hk : 1 ≤ k) :
    runEnd k - runStart k + 1 = 16 ^ (k - 1) + 3 := by
  have h1 := five_mul_runStart k hk
  have h2 := five_mul_runEnd k hk
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runStart_le_runEnd_sub_three (k : ℕ) (hk : 1 ≤ k) :
    runStart k + 3 ≤ runEnd k := by
  have h1 := five_mul_runStart k hk
  have h2 := five_mul_runEnd k hk
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runEnd_lt_runStart_succ (k : ℕ) (hk : 1 ≤ k) :
    runEnd k + 1 < runStart (k + 1) := by
  have h1 := five_mul_runEnd k hk
  have h2 := five_mul_runStart (k + 1) (by omega)
  have hpow : 16 ^ (k + 1 - 1) = 16 * 16 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    ring
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runStart_strictMono : StrictMono (fun k => runStart (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [runStart_succ (k + 1) (by omega)]
  have := runStart_le_runEnd_sub_three (k + 1) (by omega)
  have h1 := five_mul_runStart (k + 1) (by omega)
  have hpos : 1 ≤ 16 ^ (k + 1 - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runEnd_strictMono : StrictMono (fun k => runEnd (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [runEnd_succ (k + 1) (by omega)]
  have h1 := five_mul_runEnd (k + 1) (by omega)
  have hpos : 1 ≤ 16 ^ (k + 1 - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma runEnd_mod_four (k : ℕ) (hk : 1 ≤ k) : runEnd k % 4 = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  induction t with
  | zero => exact runEnd_one ▸ rfl
  | succ t ih =>
    have hsucc := runEnd_succ (t + 1) (by omega)
    have h1 := five_mul_runEnd (t + 1) (by omega)
    have hpos : 1 ≤ 16 ^ (t + 1 - 1) := Nat.one_le_pow _ _ (by omega)
    omega

lemma runEnd_div_four_in_gap (k : ℕ) (hk : 2 ≤ k) :
    runEnd (k - 1) < runEnd k / 4 - 1 ∧ runEnd k / 4 - 1 < runStart k := by
  have h1 := five_mul_runEnd (k - 1) (by omega)
  have h2 := five_mul_runEnd k (by omega)
  have h3 := five_mul_runStart k (by omega)
  have hmod := runEnd_mod_four k (by omega)
  have hpow : 16 ^ (k - 1) = 16 * 16 ^ (k - 1 - 1) := by
    conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hpos : 1 ≤ 16 ^ (k - 1 - 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma not_in_any_run_of_gap (x k : ℕ) (hk : 1 ≤ k)
    (hlo : runEnd k < x) (hhi : x < runStart (k + 1)) :
    ¬ ∃ j : ℕ, 1 ≤ j ∧ runStart j ≤ x ∧ x ≤ runEnd j := by
  rintro ⟨j, hj, hjl, hjr⟩
  by_cases hjk : j ≤ k
  · have hle : runEnd j ≤ runEnd k := by
      have := runEnd_strictMono.monotone (show j - 1 ≤ k - 1 by omega)
      simpa [show j - 1 + 1 = j by omega, show k - 1 + 1 = k by omega] using this
    omega
  · have hle : runStart (k + 1) ≤ runStart j := by
      have := runStart_strictMono.monotone (show k ≤ j - 1 by omega)
      simpa [show j - 1 + 1 = j by omega] using this
    omega

-- Base values for `d 1 .. d 21` and `D 1 .. D 21`.

lemma d_init :
    d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 0 := by
  have h0 := bounds 0
  have h1 := bounds 1
  have h2 := bounds 2
  have h3 := bounds 3
  have i0 := index_le_term 0
  have i1 := index_le_term 1
  have i2 := index_le_term 2
  have i3 := index_le_term 3
  have a1 : a 1 = term 0 := rfl
  have a2 : a 2 = term 1 := rfl
  have a3 : a 3 = term 2 := rfl
  have a4 : a 4 = term 3 := rfl
  unfold d
  omega

lemma D_small :
    D 1 = 0 ∧ ∀ n, 2 ≤ n → n ≤ 21 → D n ≠ 0 := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := d_init
  have hD1 : D 1 = 0 := by unfold D; norm_num; omega
  have hd5 : d 5 = 1 := by
    have h0 := (d_eq_zero_iff 1 1 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have h2 := (d_eq_two_iff 1 (by omega)).not.mpr (by omega)
    have hle := d_le_two 5 (by omega)
    norm_num at h0 h2; omega
  have hd6 : d 6 = 1 := by
    have h0 := (d_eq_zero_iff 1 2 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 1 2 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd7 : d 7 = 1 := by
    have h0 := (d_eq_zero_iff 1 3 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 1 3 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd8 : d 8 = 1 := by
    have h0 := (d_eq_zero_iff 1 4 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 1 4 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hD2 : D 2 = 1 := by unfold D; norm_num; omega
  have hD3 : D 3 = 2 := by unfold D; norm_num; omega
  have hD4 : D 4 = 3 := by unfold D; norm_num; omega
  have hD5 : D 5 = 4 := by unfold D; norm_num; omega
  have hd9 : d 9 = 2 := by
    have := (d_eq_two_iff 2 (by omega)).mpr ⟨by omega, hD1⟩
    norm_num at this; exact this
  have hd10 : d 10 = 1 := by
    have h0 := (d_eq_zero_iff 2 2 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 2 2 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd11 : d 11 = 1 := by
    have h0 := (d_eq_zero_iff 2 3 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 2 3 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd12 : d 12 = 1 := by
    have h0 := (d_eq_zero_iff 2 4 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 2 4 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd13 : d 13 = 1 := by
    have h0 := (d_eq_zero_iff 3 1 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have h2 := (d_eq_two_iff 3 (by omega)).not.mpr (by simp [hD2])
    have hle := d_le_two 13 (by omega)
    norm_num at h0 h2; omega
  have hd14 : d 14 = 1 := by
    have h0 := (d_eq_zero_iff 3 2 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 3 2 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd15 : d 15 = 1 := by
    have h0 := (d_eq_zero_iff 3 3 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 3 3 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd17 : d 17 = 1 := by
    have h0 := (d_eq_zero_iff 4 1 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have h2 := (d_eq_two_iff 4 (by omega)).not.mpr (by simp [hD3])
    have hle := d_le_two 17 (by omega)
    norm_num at h0 h2; omega
  have hd18 : d 18 = 1 := by
    have h0 := (d_eq_zero_iff 4 2 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have hle := d_le_one_of_ne_one 4 2 (by omega) (by omega) (by omega)
    norm_num at h0 hle; omega
  have hd21 : d 21 = 1 := by
    have h0 := (d_eq_zero_iff 5 1 (by omega) (by omega) (by omega)).not.mpr (by omega)
    have h2 := (d_eq_two_iff 5 (by omega)).not.mpr (by simp [hD4])
    have hle := d_le_two 21 (by omega)
    norm_num at h0 h2; omega
  refine ⟨hD1, fun n hn2 hn21 => ?_⟩
  unfold D
  interval_cases n <;> norm_num <;> omega

-- Main inductive characterization `D n = 0 ↔ ∃ k ≥ 1, runStart k ≤ n ∧ n ≤ runEnd k - 3`.

theorem D_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) :
    D n = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ runStart k ≤ n ∧ n ≤ runEnd k - 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 21
    · constructor
      · intro hDn
        have hn1 : n = 1 := by
          by_contra hne
          exact D_small.2 n (by omega) hsmall hDn
        subst hn1
        exact ⟨1, le_rfl, by rw [runStart_one], by rw [runEnd_one]⟩
      · rintro ⟨k, hk, hlo, hhi⟩
        by_cases hk1 : k = 1
        · subst hk1
          rw [runStart_one] at hlo
          rw [runEnd_one] at hhi
          have hn1 : n = 1 := by omega
          subst hn1
          exact D_small.1
        · have hk2 : 2 ≤ k := by omega
          have h22 : 22 ≤ runStart k := by
            have hle : runStart 2 ≤ runStart k := by
              have := runStart_strictMono.monotone (show 1 ≤ k - 1 by omega)
              simpa [show k - 1 + 1 = k by omega] using this
            have hs2 : runStart 2 = 22 := by decide
            omega
          omega
    · have hge22 : 22 ≤ n := by omega
      constructor
      · intro hDn
        -- Among `n, n+1, n+2, n+3`, pick the unique `4 * m + 1`.
        have hmod : ∃ x, n ≤ x ∧ x ≤ n + 3 ∧ x % 4 = 1 := by
          have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          rcases this with h | h | h | h
          · exact ⟨n + 1, by omega, by omega, by omega⟩
          · exact ⟨n, by omega, by omega, by omega⟩
          · exact ⟨n + 3, by omega, by omega, by omega⟩
          · exact ⟨n + 2, by omega, by omega, by omega⟩
        obtain ⟨x, hnx, hxn, hxmod⟩ := hmod
        obtain ⟨m, hm_eq⟩ : ∃ m, x = 4 * m + 1 := ⟨x / 4, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hdx : d (4 * m + 1) = 0 := by
          unfold D at hDn
          have hcases : 4 * m + 1 = n ∨ 4 * m + 1 = n + 1 ∨
              4 * m + 1 = n + 2 ∨ 4 * m + 1 = n + 3 := by omega
          rcases hcases with h | h | h | h <;> rw [h] <;> omega
        have hDm5 : D m = 5 := by
          have hge := (d_eq_zero_iff m 1 hm1 (by omega) (by omega)).mp hdx
          have hle := D_le_five m hm1
          omega
        obtain ⟨r, hr2, hmr, hrm, hDr⟩ := exists_d_two_of_D_eq_five m hm1 hDm5
        have hr_lt : r - 1 < n := by omega
        obtain ⟨k, hk, hlo, hhi⟩ := (ih (r - 1) hr_lt (by omega)).mp hDr
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [runStart_succ k hk]
          omega
        · rw [runEnd_succ k hk]
          have := runStart_le_runEnd_sub_three k hk
          omega
      · rintro ⟨k', hk', hlo, hhi⟩
        have hk'2 : 2 ≤ k' := by
          by_contra! hlt
          have hk1 : k' = 1 := by omega
          subst hk1
          rw [runEnd_one] at hhi
          omega
        obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [runStart_succ k hk] at hlo
        rw [runEnd_succ k hk] at hhi
        have hSE := runStart_le_runEnd_sub_three k hk
        have hS1 : 1 ≤ runStart k := by
          have := five_mul_runStart k hk
          have := Nat.one_le_pow (k - 1) 16 (by omega)
          omega
        -- First establish `d i` for all `i ∈ [4 * runStart k + 1, 4 * runEnd k - 4]`.
        have hD_run : ∀ j, runStart k ≤ j → j ≤ runEnd k - 3 → D j = 0 := by
          intro j hjl hjr
          have hj_lt : j < n := by
            have h1 := five_mul_runStart k hk
            have h2 := five_mul_runEnd k hk
            have hpos := Nat.one_le_pow (k - 1) 16 (by omega)
            omega
          exact (ih j hj_lt (by omega)).mpr ⟨k, hk, hjl, hjr⟩
        -- Show `d (runEnd k + 1) ≤ 1`, hence `D (runEnd k - 2) ≤ 1`.
        have hd_end_succ : d (runEnd k + 1) ≤ 1 := by
          have hmod := runEnd_mod_four k hk
          obtain ⟨q, hq⟩ : ∃ q, runEnd k = 4 * q := ⟨runEnd k / 4, by omega⟩
          have hq1 : 1 ≤ q := by
            have := five_mul_runEnd k hk
            have := Nat.one_le_pow (k - 1) 16 (by omega)
            omega
          have hle2 := d_le_two (4 * q + 1) (by omega)
          by_contra! hgt
          rw [hq] at hgt
          have heq2 : d (4 * q + 1) = 2 := by omega
          obtain ⟨hq2, hDq⟩ := (d_eq_two_iff q hq1).mp heq2
          have hq_lt : q - 1 < n := by
            have h1 := five_mul_runStart k hk
            have h2 := five_mul_runEnd k hk
            have hpos := Nat.one_le_pow (k - 1) 16 (by omega)
            omega
          have hgap : ¬ ∃ j : ℕ, 1 ≤ j ∧ runStart j ≤ q - 1 ∧ q - 1 ≤ runEnd j := by
            by_cases hk1 : k = 1
            · subst hk1
              rw [runEnd_one] at hq
              omega
            · have hk2 : 2 ≤ k := by omega
              have ⟨hgl, hgr⟩ := runEnd_div_four_in_gap k hk2
              have hq_eq : q = runEnd k / 4 := by omega
              rw [hq_eq]
              have := not_in_any_run_of_gap (runEnd k / 4 - 1) (k - 1) (by omega) hgl
                (by simpa [show k - 1 + 1 = k by omega] using hgr)
              exact this
          obtain ⟨j, hj, hjl, hjr⟩ := (ih (q - 1) hq_lt (by omega)).mp hDq
          exact hgap ⟨j, hj, hjl, by omega⟩
        have hD_end2 : D (runEnd k - 2) ≤ 1 := by
          have h0 := hD_run (runEnd k - 3) (by omega) (by omega)
          unfold D at h0 ⊢
          rw [show runEnd k - 3 + 1 = runEnd k - 2 by omega,
              show runEnd k - 3 + 2 = runEnd k - 1 by omega,
              show runEnd k - 3 + 3 = runEnd k by omega] at h0
          rw [show runEnd k - 2 + 1 = runEnd k - 1 by omega,
              show runEnd k - 2 + 2 = runEnd k by omega,
              show runEnd k - 2 + 3 = runEnd k + 1 by omega]
          omega
        -- Values of `d` on `[4 * runStart k + 1, 4 * runEnd k - 4]`.
        -- `d (4 * r + 1) = 2` for `r ∈ [runStart k + 1, runEnd k - 2]`,
        -- `d (4 * runStart k + 1) ≥ 1`, and `d i = 1` for all `i ≢ 1 (mod 4)` in `[4 * runStart k + 2, 4 * runEnd k - 4]`.
        have hd_mid_two : ∀ r, runStart k + 1 ≤ r → r ≤ runEnd k - 2 → d (4 * r + 1) = 2 := by
          intro r hrl hrr
          exact (d_eq_two_iff r (by omega)).mpr ⟨by omega, hD_run (r - 1) (by omega) (by omega)⟩
        have hd_mid_one : ∀ r c, runStart k ≤ r → r ≤ runEnd k - 2 → 2 ≤ c → c ≤ 4 →
            d (4 * r + c) = 1 := by
          intro r c hrl hrr hc2 hc4
          have hDr : D r ≤ 1 := by
            by_cases hre : r = runEnd k - 2
            · subst hre; exact hD_end2
            · have := hD_run r hrl (by omega); omega
          have h0 := (d_eq_zero_iff r c (by omega) (by omega) hc4).not.mpr (by omega)
          have hle := d_le_one_of_ne_one r c (by omega) hc2 hc4
          omega
        have hd_4S1_pos : 1 ≤ d (4 * runStart k + 1) := by
          have h0 := hD_run (runStart k) le_rfl (by omega)
          have hne := (d_eq_zero_iff (runStart k) 1 (by omega) (by omega) (by omega)).not.mpr (by omega)
          omega
        -- Hence `D (4 * runStart k + 1) ≥ 4` and `D m = 5` for all `m ∈ [4 * runStart k + 2, 4 * runEnd k - 7]`.
        have hD_4S1 : 4 ≤ D (4 * runStart k + 1) := by
          have h2 := hd_mid_one (runStart k) 2 le_rfl (by omega) (by omega) (by omega)
          have h3 := hd_mid_one (runStart k) 3 le_rfl (by omega) (by omega) (by omega)
          have h4 := hd_mid_one (runStart k) 4 le_rfl (by omega) (by omega) (by omega)
          unfold D
          rw [show 4 * runStart k + 1 + 1 = 4 * runStart k + 2 by omega,
              show 4 * runStart k + 1 + 2 = 4 * runStart k + 3 by omega,
              show 4 * runStart k + 1 + 3 = 4 * runStart k + 4 by omega]
          omega
        have hD_mid5 : ∀ m, 4 * runStart k + 2 ≤ m → m ≤ 4 * runEnd k - 7 → D m = 5 := by
          intro m hml hmr
          have hge5 : 5 ≤ D m := by
            -- Among `m, m+1, m+2, m+3`, one is `4 * r + 1` with `r ∈ [runStart k + 1, runEnd k - 2]`
            -- and the other three have `d = 1`.
            have hval : ∀ y, m ≤ y → y ≤ m + 3 →
                (y % 4 = 1 → d y = 2) ∧ (y % 4 ≠ 1 → d y = 1) := by
              intro y hmy hym
              constructor
              · intro hymod
                have hy := hd_mid_two (y / 4) (by omega) (by omega)
                simpa [show 4 * (y / 4) + 1 = y by omega] using hy
              · intro hymod
                have hy := hd_mid_one ((y - 1) / 4) (y - 4 * ((y - 1) / 4))
                  (by omega) (by omega) (by omega) (by omega)
                simpa [show 4 * ((y - 1) / 4) + (y - 4 * ((y - 1) / 4)) = y by omega] using hy
            have hv0 := hval m (by omega) (by omega)
            have hv1 := hval (m + 1) (by omega) (by omega)
            have hv2 := hval (m + 2) (by omega) (by omega)
            have hv3 := hval (m + 3) (by omega) (by omega)
            unfold D
            have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
            rcases this with h | h | h | h <;> omega
          have hle5 := D_le_five m (by omega)
          omega
        -- Therefore `d y = 0` for all `y ∈ [16 * runStart k + 6, 16 * runEnd k - 24]`.
        have hd_zero_range : ∀ y, 16 * runStart k + 6 ≤ y → y ≤ 16 * runEnd k - 24 → d y = 0 := by
          intro y hyl hyr
          let m := (y - 1) / 4
          let c := y - 4 * m
          have hy_eq : 4 * m + c = y := by dsimp [m, c]; omega
          have hc1 : 1 ≤ c := by dsimp [m, c]; omega
          have hc4 : c ≤ 4 := by dsimp [m, c]; omega
          have hm1 : 1 ≤ m := by dsimp [m]; omega
          rw [← hy_eq]
          apply (d_eq_zero_iff m c hm1 hc1 hc4).mpr
          by_cases hmS : m = 4 * runStart k + 1
          · have hc2 : 2 ≤ c := by dsimp [m, c] at hmS ⊢; omega
            rw [hmS]
            omega
          · have h5 := hD_mid5 m (by dsimp [m]; omega) (by dsimp [m]; omega)
            omega
        unfold D
        have h0 := hd_zero_range n (by omega) (by omega)
        have h1 := hd_zero_range (n + 1) (by omega) (by omega)
        have h2 := hd_zero_range (n + 2) (by omega) (by omega)
        have h3 := hd_zero_range (n + 3) (by omega) (by omega)
        omega

-- Every `[runStart k, runEnd k]` (`k ≥ 1`) is a maximal equality run.

lemma isMaximalEqRun_of_k (k : ℕ) (hk : 1 ≤ k) :
    IsMaximalEqRun (runStart k) (runEnd k) := by
  have hSE := runStart_le_runEnd_sub_three k hk
  have hS1 : 1 ≤ runStart k := by
    have := five_mul_runStart k hk
    have := Nat.one_le_pow (k - 1) 16 (by omega)
    omega
  refine ⟨hS1, by omega, ?_, ?_, ?_⟩
  · intro n hlo hhi
    have hd0 : d n = 0 := by
      by_cases h3 : n ≤ runEnd k - 3
      · have hD := (D_eq_zero_iff n (by omega)).mpr ⟨k, hk, hlo, h3⟩
        unfold D at hD; omega
      · have hD := (D_eq_zero_iff (runEnd k - 3) (by omega)).mpr ⟨k, hk, by omega, le_rfl⟩
        unfold D at hD
        rw [show runEnd k - 3 + 1 = runEnd k - 2 by omega,
            show runEnd k - 3 + 2 = runEnd k - 1 by omega,
            show runEnd k - 3 + 3 = runEnd k by omega] at hD
        have : n = runEnd k - 2 ∨ n = runEnd k - 1 ∨ n = runEnd k := by omega
        rcases this with rfl | rfl | rfl <;> omega
    have hle := a_le_upper n (by omega)
    unfold d at hd0
    omega
  · intro hgt
    have hne : D (runStart k - 1) ≠ 0 := by
      intro hD0
      obtain ⟨j, hj, hjl, hjr⟩ := (D_eq_zero_iff (runStart k - 1) (by omega)).mp hD0
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have hk1 : k = 1 := by omega
        subst hk1
        rw [runStart_one] at hgt
        omega
      have hgap := not_in_any_run_of_gap (runStart k - 1) (k - 1) (by omega)
        (by
          have hlt := runEnd_lt_runStart_succ (k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at hlt
          omega)
        (by
          have : k - 1 + 1 = k := by omega
          rw [this]; omega)
      exact hgap ⟨j, hj, hjl, by omega⟩
    have hD0 := (D_eq_zero_iff (runStart k) hS1).mpr ⟨k, hk, le_rfl, by omega⟩
    intro heq
    have hd_prev : d (runStart k - 1) = 0 := by unfold d; omega
    unfold D at hD0 hne
    rw [show runStart k - 1 + 1 = runStart k by omega,
        show runStart k - 1 + 2 = runStart k + 1 by omega,
        show runStart k - 1 + 3 = runStart k + 2 by omega] at hne
    omega
  · have hne : D (runEnd k - 2) ≠ 0 := by
      intro hD0
      obtain ⟨j, hj, hjl, hjr⟩ := (D_eq_zero_iff (runEnd k - 2) (by omega)).mp hD0
      by_cases hjk : j ≤ k
      · have hle : runEnd j ≤ runEnd k := by
          have := runEnd_strictMono.monotone (show j - 1 ≤ k - 1 by omega)
          simpa [show j - 1 + 1 = j by omega, show k - 1 + 1 = k by omega] using this
        omega
      · have hle : runStart (k + 1) ≤ runStart j := by
          have := runStart_strictMono.monotone (show k ≤ j - 1 by omega)
          simpa [show j - 1 + 1 = j by omega] using this
        have hlt := runEnd_lt_runStart_succ k hk
        omega
    have hD0 := (D_eq_zero_iff (runEnd k - 3) (by omega)).mpr ⟨k, hk, by omega, le_rfl⟩
    intro heq
    have hd_next : d (runEnd k + 1) = 0 := by unfold d; omega
    unfold D at hD0 hne
    rw [show runEnd k - 3 + 1 = runEnd k - 2 by omega,
        show runEnd k - 3 + 2 = runEnd k - 1 by omega,
        show runEnd k - 3 + 3 = runEnd k by omega] at hD0
    rw [show runEnd k - 2 + 1 = runEnd k - 1 by omega,
        show runEnd k - 2 + 2 = runEnd k by omega,
        show runEnd k - 2 + 3 = runEnd k + 1 by omega] at hne
    omega

-- Two overlapping maximal equality runs must coincide.

lemma maximalEqRun_eq_of_overlap {u₁ v₁ u₂ v₂ x : ℕ}
    (h1 : IsMaximalEqRun u₁ v₁) (h2 : IsMaximalEqRun u₂ v₂)
    (hx1 : u₁ ≤ x) (hx1' : x ≤ v₁) (hx2 : u₂ ≤ x) (hx2' : x ≤ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  rcases h1 with ⟨hu1, huv1, heq1, hpre1, hpost1⟩
  rcases h2 with ⟨hu2, huv2, heq2, hpre2, hpost2⟩
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpre2 (by omega) (heq1 (u₂ - 1) (by omega) (by omega))
    · exact hpre1 (by omega) (heq2 (u₁ - 1) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpost1 (heq2 (v₁ + 1) (by omega) (by omega))
    · exact hpost2 (heq1 (v₂ + 1) (by omega) (by omega))

-- Exact classification of main runs.

theorem isMainRun_iff (u v : ℕ) :
    IsMainRun u v ↔ ∃ k : ℕ, 1 ≤ k ∧ u = runStart k ∧ v = runEnd k := by
  constructor
  · rintro ⟨hmax, hlong⟩
    by_cases hu1 : u = 1
    · have h1 := isMaximalEqRun_of_k 1 le_rfl
      rw [runStart_one, runEnd_one] at h1
      have huv := hmax.2.1
      have ⟨_, hv⟩ := maximalEqRun_eq_of_overlap (x := 1) hmax h1 (by omega) (by omega) le_rfl (by omega)
      exact ⟨1, le_rfl, by rw [runStart_one]; omega, by rw [runEnd_one]; omega⟩
    · have h1 := isMaximalEqRun_of_k 1 le_rfl
      rw [runStart_one, runEnd_one] at h1
      have hgt3 : 4 - 1 < v - u := hlong 1 4 h1 (by have := hmax.1; omega)
      have hDu : D u = 0 := by
        have h0 := hmax.2.2.1 u le_rfl (by omega)
        have h1' := hmax.2.2.1 (u + 1) (by omega) (by omega)
        have h2' := hmax.2.2.1 (u + 2) (by omega) (by omega)
        have h3' := hmax.2.2.1 (u + 3) (by omega) (by omega)
        unfold D d
        omega
      obtain ⟨k, hk, hlo, hhi⟩ := (D_eq_zero_iff u hmax.1).mp hDu
      have hkmax := isMaximalEqRun_of_k k hk
      have ⟨hu, hv⟩ := maximalEqRun_eq_of_overlap hmax hkmax le_rfl hmax.2.1 hlo (by omega)
      exact ⟨k, hk, hu, hv⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨isMaximalEqRun_of_k k hk, ?_⟩
    intro u' v' hmax' hu'
    by_cases hlen : v' - u' ≤ 2
    · have hlenk := run_len k hk
      have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    · have hDu' : D u' = 0 := by
        have h0 := hmax'.2.2.1 u' le_rfl (by omega)
        have h1' := hmax'.2.2.1 (u' + 1) (by omega) (by omega)
        have h2' := hmax'.2.2.1 (u' + 2) (by omega) (by omega)
        have h3' := hmax'.2.2.1 (u' + 3) (by omega) (by omega)
        unfold D d
        omega
      obtain ⟨j, hj, hjl, hjr⟩ := (D_eq_zero_iff u' hmax'.1).mp hDu'
      have hjmax := isMaximalEqRun_of_k j hj
      obtain ⟨rfl, rfl⟩ := maximalEqRun_eq_of_overlap hmax' hjmax le_rfl hmax'.2.1 hjl (by omega)
      have hjk : j < k := by
        by_contra! hge
        have hle : runStart k ≤ runStart j := by
          have := runStart_strictMono.monotone (show k - 1 ≤ j - 1 by omega)
          simpa [show k - 1 + 1 = k by omega, show j - 1 + 1 = j by omega] using this
        omega
      have hlenj := run_len j hj
      have hlenk := run_len k hk
      have hpow : 16 ^ (j - 1) < 16 ^ (k - 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega

end OMA.S_oeis_a394676_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a394676_c2.main := by
  refine ⟨OMA.S_oeis_a394676_c2.a_le_upper, OMA.S_oeis_a394676_c2.isMainRun_iff, ?_⟩
  intro k hk
  refine ⟨OMA.S_oeis_a394676_c2.run_len k hk, ?_⟩
  rw [OMA.S_oeis_a394676_c2.runStart_succ k hk]
  have h1 := OMA.S_oeis_a394676_c2.five_mul_runStart k hk
  have hpos : 1 ≤ 16 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  omega
