import OMAStatements.S_mo_282789_c2

/-!
# Proof of `mo-282789-c2`

Credit: @pankajarm (conjunct (i) builds on the double-counting proof in `proofs/mo-282789.lean`
by @PieLord757, PR #102185).

Proves all four conjuncts of `OMA.S_mo_282789_c2.main`:
- Conjunct (i): incidence double counting (`Finset.sum_comm`).
- Conjunct (ii): full necessary and sufficient existence criterion for all `n, k, r : ℕ`, with
  sufficiency proved by strong induction on the degree imbalance
  `∑ v, ((deg E v - r) + (r - deg E v))` via an edge-swap step `e ↦ insert v (e.erase u)`.
- Conjunct (iii): equivalence with `r ≤ Nat.choose (n - 1) (k - 1)` for `1 ≤ k ≤ n`.
- Conjunct (iv): pairwise-disjoint neighborhood bound `r * (k - 1) ≤ n - 1` and Steiner
  `2`-design equality characterization for linear hypergraphs.
-/

open Finset

private def deg {n : ℕ} (E : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

private def imbalance {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  ∑ v : Fin n, ((deg E v - r) + (r - deg E v))

private theorem sum_deg_eq_card_mul {n k : ℕ} (E : Finset (Finset (Fin n)))
    (hk : ∀ e ∈ E, e.card = k) :
    ∑ v : Fin n, deg E v = E.card * k := by
  calc
    ∑ v : Fin n, deg E v
        = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [deg, card_filter]
    _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ E, e.card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]
          congr 1
          ext v
          simp
    _ = E.card * k := by
          rw [sum_congr rfl hk]
          simp

/-- Part (i): exact double-counting statement of `mo-282789`. -/
private theorem part1 (n k r : ℕ) (E : Finset (Finset (Fin n)))
    (hk : ∀ e ∈ E, e.card = k)
    (hr : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card = r) :
    n * r = E.card * k ∧ k ∣ n * r := by
  have h : n * r = E.card * k := by
    have hsum := sum_deg_eq_card_mul E hk
    have hconst : ∑ v : Fin n, deg E v = n * r := by
      simp [deg, hr]
    omega
  exact ⟨h, h ▸ dvd_mul_left k _⟩

private theorem exists_gt_and_lt_of_imbalance_pos {n r : ℕ} (E : Finset (Finset (Fin n)))
    (hsum : ∑ v : Fin n, deg E v = n * r) (hpos : 0 < imbalance r E) :
    (∃ u : Fin n, r < deg E u) ∧ (∃ v : Fin n, deg E v < r) := by
  have hsum_r : ∑ v : Fin n, deg E v = ∑ _v : Fin n, r := by
    simpa using hsum
  constructor
  · by_contra hno
    push Not at hno
    have heq : ∀ v ∈ (Finset.univ : Finset (Fin n)), deg E v = r :=
      (Finset.sum_eq_sum_iff_of_le (fun v _ => hno v)).mp hsum_r
    have himb : imbalance r E = 0 := by
      unfold imbalance
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [heq v hv]
      simp
    omega
  · by_contra hno
    push Not at hno
    have heq : ∀ v ∈ (Finset.univ : Finset (Fin n)), r = deg E v :=
      (Finset.sum_eq_sum_iff_of_le (fun v _ => hno v)).mp hsum_r.symm
    have himb : imbalance r E = 0 := by
      unfold imbalance
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [← heq v hv]
      simp
    omega

private theorem exists_swap_edge {n : ℕ} (E : Finset (Finset (Fin n))) (u v : Fin n)
    (huv : deg E v < deg E u) :
    ∃ e ∈ E, u ∈ e ∧ v ∉ e ∧ insert v (e.erase u) ∉ E := by
  have hne : u ≠ v := by
    rintro rfl
    omega
  set A := E.filter (fun e => u ∈ e ∧ v ∉ e)
  set B := E.filter (fun e => v ∈ e ∧ u ∉ e)
  set C := E.filter (fun e => u ∈ e ∧ v ∈ e)
  have hdu : deg E u = A.card + C.card := by
    unfold deg
    have hsplit : E.filter (fun e => u ∈ e) = A ∪ C := by
      ext e
      simp only [A, C, mem_filter, mem_union]
      tauto
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro e heA heC
      simp only [A, C, mem_filter] at heA heC
      exact heA.2.2 heC.2.2
    rw [hsplit, card_union_of_disjoint hdisj]
  have hdv : deg E v = B.card + C.card := by
    unfold deg
    have hsplit : E.filter (fun e => v ∈ e) = B ∪ C := by
      ext e
      simp only [B, C, mem_filter, mem_union]
      tauto
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro e heB heC
      simp only [B, C, mem_filter] at heB heC
      exact heB.2.2 heC.2.1
    rw [hsplit, card_union_of_disjoint hdisj]
  have hBA : B.card < A.card := by omega
  let sw : Finset (Fin n) → Finset (Fin n) := fun e => insert v (e.erase u)
  have hinj : Set.InjOn sw (A : Set (Finset (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, A, mem_filter] at he₁ he₂
    have herase : (sw e₁).erase v = (sw e₂).erase v := congrArg (fun s => s.erase v) heq
    have h1 : (sw e₁).erase v = e₁.erase u := by
      simp only [sw]
      rw [erase_insert (by simp [he₁.2.2])]
    have h2 : (sw e₂).erase v = e₂.erase u := by
      simp only [sw]
      rw [erase_insert (by simp [he₂.2.2])]
    rw [h1, h2] at herase
    have hins : insert u (e₁.erase u) = insert u (e₂.erase u) :=
      congrArg (insert u) herase
    rwa [insert_erase he₁.2.1, insert_erase he₂.2.1] at hins
  have hcard_img : (A.image sw).card = A.card := Finset.card_image_of_injOn hinj
  have hnot_sub : ¬ A.image sw ⊆ B := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨e', he'_img, he'_notB⟩ := hnot_sub
  rw [Finset.mem_image] at he'_img
  obtain ⟨e, heA, rfl⟩ := he'_img
  simp only [A, mem_filter] at heA
  refine ⟨e, heA.1, heA.2.1, heA.2.2, ?_⟩
  intro hmemE
  apply he'_notB
  simp only [B, mem_filter, sw]
  refine ⟨hmemE, mem_insert_self v _, ?_⟩
  simp [hne]

private theorem deg_swap_u {n : ℕ} (E : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (u v : Fin n) (hne : u ≠ v) (heE : e ∈ E) (hu : u ∈ e) :
    deg (insert (insert v (e.erase u)) (E.erase e)) u = deg E u - 1 := by
  set e' := insert v (e.erase u)
  have hu' : u ∉ e' := by simp [e', hne]
  have hf : (insert e' (E.erase e)).filter (fun x => u ∈ x) =
      (E.filter (fun x => u ∈ x)).erase e := by
    ext x
    simp only [mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hxe, hxE⟩, hux⟩
      · exact absurd hux hu'
      · exact ⟨hxe, hxE, hux⟩
    · rintro ⟨hxe, hxE, hux⟩
      exact ⟨Or.inr ⟨hxe, hxE⟩, hux⟩
  unfold deg
  rw [hf, card_erase_of_mem (mem_filter.mpr ⟨heE, hu⟩)]

private theorem deg_swap_v {n : ℕ} (E : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (u v : Fin n) (hv : v ∉ e) (he'E : insert v (e.erase u) ∉ E) :
    deg (insert (insert v (e.erase u)) (E.erase e)) v = deg E v + 1 := by
  set e' := insert v (e.erase u)
  have hv' : v ∈ e' := mem_insert_self v _
  have hf : (insert e' (E.erase e)).filter (fun x => v ∈ x) =
      insert e' (E.filter (fun x => v ∈ x)) := by
    ext x
    simp only [mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hxE⟩, hvx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxE, hvx⟩
    · rintro (rfl | ⟨hxE, hvx⟩)
      · exact ⟨Or.inl rfl, hv'⟩
      · exact ⟨Or.inr ⟨fun hxe => hv (hxe ▸ hvx), hxE⟩, hvx⟩
  unfold deg
  rw [hf, card_insert_of_notMem (by simp [he'E])]

private theorem deg_swap_other {n : ℕ} (E : Finset (Finset (Fin n))) (e : Finset (Fin n))
    (u v w : Fin n) (hwu : w ≠ u) (hwv : w ≠ v) (heE : e ∈ E)
    (he'E : insert v (e.erase u) ∉ E) :
    deg (insert (insert v (e.erase u)) (E.erase e)) w = deg E w := by
  set e' := insert v (e.erase u)
  have hiff : w ∈ e' ↔ w ∈ e := by simp [e', hwv, hwu]
  by_cases hwe : w ∈ e
  · have hwe' : w ∈ e' := hiff.mpr hwe
    have hf : (insert e' (E.erase e)).filter (fun x => w ∈ x) =
        insert e' ((E.filter (fun x => w ∈ x)).erase e) := by
      ext x
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxe, hxE⟩, hwx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxe, hxE, hwx⟩
      · rintro (rfl | ⟨hxe, hxE, hwx⟩)
        · exact ⟨Or.inl rfl, hwe'⟩
        · exact ⟨Or.inr ⟨hxe, hxE⟩, hwx⟩
    unfold deg
    rw [hf, card_insert_of_notMem (by simp [he'E]),
      card_erase_of_mem (mem_filter.mpr ⟨heE, hwe⟩)]
    have hpos : 0 < (E.filter (fun x => w ∈ x)).card :=
      Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heE, hwe⟩⟩
    omega
  · have hwe' : w ∉ e' := fun h => hwe (hiff.mp h)
    have hf : (insert e' (E.erase e)).filter (fun x => w ∈ x) =
        E.filter (fun x => w ∈ x) := by
      ext x
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxE⟩, hwx⟩
        · exact absurd hwx hwe'
        · exact ⟨hxE, hwx⟩
      · rintro ⟨hxE, hwx⟩
        exact ⟨Or.inr ⟨fun hxe => hwe (hxe ▸ hwx), hxE⟩, hwx⟩
    unfold deg
    rw [hf]

private theorem balance_hypergraph {n k r : ℕ} :
    ∀ M (E : Finset (Finset (Fin n))),
      imbalance r E = M →
      (∀ e ∈ E, e.card = k) →
      ∑ v : Fin n, deg E v = n * r →
      ∃ E' : Finset (Finset (Fin n)),
        (∀ e ∈ E', e.card = k) ∧
        (∀ v : Fin n, deg E' v = r) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro E hM hk hsum
    by_cases hM0 : M = 0
    · refine ⟨E, hk, fun v => ?_⟩
      have hzero : ∀ w ∈ (Finset.univ : Finset (Fin n)),
          (deg E w - r) + (r - deg E w) = 0 :=
        Finset.sum_eq_zero_iff.mp (hM.trans hM0)
      have hv := hzero v (mem_univ v)
      omega
    · have hpos : 0 < imbalance r E := by omega
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_gt_and_lt_of_imbalance_pos E hsum hpos
      have huv : u ≠ v := by
        rintro rfl
        omega
      obtain ⟨e, heE, hue, hve, he'E⟩ := exists_swap_edge E u v (by omega)
      set e' := insert v (e.erase u)
      set E' := insert e' (E.erase e)
      have hk' : ∀ x ∈ E', x.card = k := by
        intro x hx
        simp only [E', mem_insert, mem_erase] at hx
        rcases hx with rfl | ⟨_, hxE⟩
        · have hek : e.card = k := hk e heE
          have hcard_erase : (e.erase u).card = k - 1 := by
            rw [card_erase_of_mem hue, hek]
          have h1k : 1 ≤ k := by
            have := Finset.card_pos.mpr ⟨u, hue⟩
            omega
          rw [card_insert_of_notMem (by simp [hve]), hcard_erase]
          omega
        · exact hk x hxE
      have hdu : deg E' u = deg E u - 1 := deg_swap_u E e u v huv heE hue
      have hdv : deg E' v = deg E v + 1 := deg_swap_v E e u v hve he'E
      have hdw : ∀ w : Fin n, w ≠ u → w ≠ v → deg E' w = deg E w :=
        fun w hwu hwv => deg_swap_other E e u v w hwu hwv heE he'E
      have hcardE' : E'.card = E.card := by
        rw [card_insert_of_notMem (by simp [he'E]), card_erase_of_mem heE]
        have hposE : 0 < E.card := Finset.card_pos.mpr ⟨e, heE⟩
        omega
      have hsum' : ∑ w : Fin n, deg E' w = n * r := by
        rw [sum_deg_eq_card_mul E' hk', hcardE', ← sum_deg_eq_card_mul E hk, hsum]
      have himb_lt : imbalance r E' < M := by
        have hsplit : ∀ F : Finset (Finset (Fin n)),
            imbalance r F =
              ((deg F u - r) + (r - deg F u)) +
              ((deg F v - r) + (r - deg F v)) +
              ∑ w ∈ (Finset.univ.erase u).erase v, ((deg F w - r) + (r - deg F w)) := by
          intro F
          unfold imbalance
          rw [← Finset.add_sum_erase _ _ (mem_univ u)]
          rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)]
          omega
        have hrest :
            ∑ w ∈ (Finset.univ.erase u).erase v, ((deg E' w - r) + (r - deg E' w)) =
            ∑ w ∈ (Finset.univ.erase u).erase v, ((deg E w - r) + (r - deg E w)) := by
          refine sum_congr rfl fun w hw => ?_
          simp only [mem_erase] at hw
          rw [hdw w hw.2.1 hw.1]
        rw [hsplit E', hrest, hdu, hdv]
        have hM_eq := hsplit E
        omega
      exact ih (imbalance r E') himb_lt E' rfl hk' hsum'

/-- Part (ii): exact necessary and sufficient existence criterion for all `n, k, r : ℕ`. -/
private theorem part2 (n k r : ℕ) :
    (∃ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = k) ∧
      (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card = r)) ↔
    k ∣ n * r ∧ n * r ≤ k * Nat.choose n k := by
  constructor
  · rintro ⟨E, hk, hr⟩
    have h1 := part1 n k r E hk hr
    have hsub : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
      intro e he
      rw [mem_powersetCard]
      exact ⟨subset_univ e, hk e he⟩
    have hcard : E.card ≤ Nat.choose n k := by
      have := Finset.card_le_card hsub
      simpa [card_powersetCard] using this
    refine ⟨h1.2, ?_⟩
    calc
      n * r = E.card * k := h1.1
      _ ≤ Nat.choose n k * k := Nat.mul_le_mul_right k hcard
      _ = k * Nat.choose n k := Nat.mul_comm _ _
  · rintro ⟨hdvd, hle⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨∅, by simp, fun v => Fin.elim0 v⟩
    · by_cases hk0 : k = 0
      · subst hk0
        have hnr0 : n * r = 0 := zero_dvd_iff.mp hdvd
        have hr0 : r = 0 := by
          rcases Nat.mul_eq_zero.mp hnr0 with h | h
          · exact absurd h hn
          · exact h
        subst hr0
        exact ⟨∅, by simp, by simp⟩
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        set m := n * r / k
        have hmk : m * k = n * r := Nat.div_mul_cancel hdvd
        have hmle : m ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          have : m * k ≤ Nat.choose n k * k := by
            rw [hmk, Nat.mul_comm (Nat.choose n k) k]
            exact hle
          exact Nat.le_of_mul_le_mul_right this hkpos
        obtain ⟨E₀, hE₀sub, hE₀card⟩ := Finset.exists_subset_card_eq hmle
        have hk₀ : ∀ e ∈ E₀, e.card = k := fun e he => (mem_powersetCard.mp (hE₀sub he)).2
        have hsum₀ : ∑ v : Fin n, deg E₀ v = n * r := by
          rw [sum_deg_eq_card_mul E₀ hk₀, hE₀card, hmk]
        obtain ⟨E, hkE, hrE⟩ := balance_hypergraph (imbalance r E₀) E₀ rfl hk₀ hsum₀
        exact ⟨E, hkE, hrE⟩

/-- Part (iii): equivalent degree bound for `1 ≤ k ≤ n`. -/
private theorem part3 (n k r : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∃ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = k) ∧
      (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card = r)) ↔
    k ∣ n * r ∧ r ≤ Nat.choose (n - 1) (k - 1) := by
  rw [part2]
  have hchoose : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hn1, hk1] at h
    rw [Nat.mul_comm k, ← h]
  have hnpos : 0 < n := by omega
  rw [hchoose]
  constructor
  · rintro ⟨hdvd, hle⟩
    exact ⟨hdvd, Nat.le_of_mul_le_mul_left hle hnpos⟩
  · rintro ⟨hdvd, hle⟩
    exact ⟨hdvd, Nat.mul_le_mul_left n hle⟩

/-- Part (iv): linear hypergraph degree bound and Steiner `2`-design equality characterization. -/
private theorem part4 (n k r : ℕ) (hn : 0 < n) (_hk1 : 1 ≤ k) (E : Finset (Finset (Fin n)))
    (hk : ∀ e ∈ E, e.card = k)
    (hr : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card = r)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    r * (k - 1) ≤ n - 1 ∧
    (r * (k - 1) = n - 1 ↔
      ∀ u v : Fin n, u ≠ v → ∃! e, e ∈ E ∧ u ∈ e ∧ v ∈ e) := by
  have hnbhd : ∀ u : Fin n,
      ((E.filter (fun e => u ∈ e)).biUnion (fun e => e.erase u)).card = r * (k - 1) ∧
      (E.filter (fun e => u ∈ e)).biUnion (fun e => e.erase u) ⊆ Finset.univ.erase u := by
    intro u
    set Su := E.filter (fun e => u ∈ e)
    have hdisj : (Su : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.erase u) := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.mem_coe, Su, mem_filter] at he₁ he₂
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [mem_erase] at hw₁ hw₂
      have hsub : ({u, w} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨he₁.2, he₂.2⟩
        · exact mem_inter.mpr ⟨hw₁.2, hw₂.2⟩
      have hcard2 : 2 ≤ (e₁ ∩ e₂).card := by
        have hpair : ({u, w} : Finset (Fin n)).card = 2 :=
          card_pair hw₁.1.symm
        rw [← hpair]
        exact card_le_card hsub
      have hcard1 := hlin e₁ he₁.1 e₂ he₂.1 hne
      omega
    have hcard : (Su.biUnion (fun e => e.erase u)).card = r * (k - 1) := by
      rw [card_biUnion hdisj]
      have hterm : ∀ e ∈ Su, (e.erase u).card = k - 1 := by
        intro e he
        simp only [Su, mem_filter] at he
        rw [card_erase_of_mem he.2, hk e he.1]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hr u]
    have hsub : Su.biUnion (fun e => e.erase u) ⊆ Finset.univ.erase u := by
      intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨e, _, hwe⟩ := hw
      rw [mem_erase] at hwe ⊢
      exact ⟨hwe.1, mem_univ w⟩
    exact ⟨hcard, hsub⟩
  have hbound : r * (k - 1) ≤ n - 1 := by
    let u₀ : Fin n := ⟨0, hn⟩
    obtain ⟨hcard, hsub⟩ := hnbhd u₀
    have hle := card_le_card hsub
    rw [hcard, card_erase_of_mem (mem_univ u₀), card_univ, Fintype.card_fin] at hle
    exact hle
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq u v huv
    obtain ⟨hcard, hsub⟩ := hnbhd u
    have hcard_univ : (Finset.univ.erase u : Finset (Fin n)).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
    have hfull : (E.filter (fun e => u ∈ e)).biUnion (fun e => e.erase u) = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_univ, heq])
    have hv_mem : v ∈ (E.filter (fun e => u ∈ e)).biUnion (fun e => e.erase u) := by
      rw [hfull]
      exact mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    rw [mem_biUnion] at hv_mem
    obtain ⟨e, heSu, hve⟩ := hv_mem
    simp only [mem_filter] at heSu
    simp only [mem_erase] at hve
    refine ⟨e, ⟨heSu.1, heSu.2, hve.2⟩, ?_⟩
    rintro e' ⟨he'E, hue', hve'⟩
    by_contra hne
    have hsub2 : ({u, v} : Finset (Fin n)) ⊆ e' ∩ e := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨hue', heSu.2⟩
      · exact mem_inter.mpr ⟨hve', hve.2⟩
    have hcard2 : 2 ≤ (e' ∩ e).card := by
      rw [← card_pair huv]
      exact card_le_card hsub2
    have hcard1 := hlin e' he'E e heSu.1 hne
    omega
  · intro hall
    let u₀ : Fin n := ⟨0, hn⟩
    obtain ⟨hcard, hsub⟩ := hnbhd u₀
    have hsup : Finset.univ.erase u₀ ⊆ (E.filter (fun e => u₀ ∈ e)).biUnion (fun e => e.erase u₀) := by
      intro v hv
      rw [mem_erase] at hv
      obtain ⟨e, ⟨heE, hu₀e, hve⟩, _⟩ := hall u₀ v hv.1.symm
      rw [mem_biUnion]
      exact ⟨e, mem_filter.mpr ⟨heE, hu₀e⟩, mem_erase.mpr ⟨hv.1, hve⟩⟩
    have hge := card_le_card hsup
    rw [hcard, card_erase_of_mem (mem_univ u₀), card_univ, Fintype.card_fin] at hge
    omega

theorem OMA.solution : type_of% @OMA.S_mo_282789_c2.main :=
  ⟨part1, part2, part3, part4⟩
