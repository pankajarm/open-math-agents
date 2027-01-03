import OMAStatements.S_oeis_a342676_c2
import Mathlib

/-!
# Proof of A342676 (Corrected Edition): base-b lunar prime density and k-digit asymptotics

Credits: @pankajarm (corrected edition oeis-a342676-c2), extending @ComblocMarket (parent
statement PR 61903 and first proof PR 88934) and @Interne52105110 (current proof on main,
PR 176557, whose Shitov-style Chernoff sumset bound and block-counting framework are
generalized below from base 10 to arbitrary base b >= 2 via Bernoulli(q) weights with
q = (b / 2) / b in [1/3, 1/2]).
-/

namespace A342676C2Proof

open Finset Filter Topology
open OMA.S_oeis_a342676_c2

/-! ### Part 1: Weighted Bernoulli(q) Chernoff and sumset bounds -/

private noncomputable def wt (q : ℝ) (V S : Finset ℕ) : ℝ :=
  q ^ S.card * (1 - q) ^ (V.card - S.card)

private lemma wt_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (V S : Finset ℕ) :
    0 ≤ wt q V S := by
  unfold wt
  have : 0 ≤ 1 - q := by linarith
  positivity

private lemma wt_union (q : ℝ) {U V R S' : Finset ℕ} (hUV : U ⊆ V) (hR : R ⊆ U)
    (hS' : S' ⊆ V \ U) :
    wt q V (R ∪ S') = wt q U R * wt q (V \ U) S' := by
  have hd : Disjoint R S' := by
    rw [Finset.disjoint_left]
    intro y hyR hyS'
    exact (mem_sdiff.1 (hS' hyS')).2 (hR hyR)
  have hcard : (R ∪ S').card = R.card + S'.card := card_union_of_disjoint hd
  have hUVc : U.card + (V \ U).card = V.card := by
    rw [card_sdiff_of_subset hUV]
    have := card_le_card hUV
    omega
  have hRc : R.card ≤ U.card := card_le_card hR
  have hSc : S'.card ≤ (V \ U).card := card_le_card hS'
  have hdiff : V.card - (R ∪ S').card = (U.card - R.card) + ((V \ U).card - S'.card) := by
    omega
  unfold wt
  rw [hdiff, hcard, pow_add, pow_add]
  ring

private lemma sum_wt_mul_pow (q t : ℝ) (U : Finset ℕ) :
    ∑ R ∈ U.powerset, wt q U R * t ^ R.card = (1 - q + q * t) ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp [wt]
  | insert a s ha ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      · have h1 : ∑ R ∈ s.powerset, wt q (insert a s) R * t ^ R.card =
            (1 - q) * ∑ R ∈ s.powerset, wt q s R * t ^ R.card := by
          rw [mul_sum]
          refine sum_congr rfl fun R hR => ?_
          have hRs : R.card ≤ s.card := card_le_card (mem_powerset.1 hR)
          unfold wt
          rw [card_insert_of_notMem ha, show s.card + 1 - R.card = (s.card - R.card) + 1 by omega,
            pow_succ]
          ring
        have h2 : ∑ R ∈ s.powerset, wt q (insert a s) (insert a R) * t ^ (insert a R).card =
            (q * t) * ∑ R ∈ s.powerset, wt q s R * t ^ R.card := by
          rw [mul_sum]
          refine sum_congr rfl fun R hR => ?_
          have haR : a ∉ R := fun h => ha (mem_powerset.1 hR h)
          unfold wt
          rw [card_insert_of_notMem ha, card_insert_of_notMem haR,
            Nat.add_sub_add_right, pow_succ, pow_succ]
          ring
        rw [h1, h2, ih, card_insert_of_notMem ha, pow_succ]
        ring
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (mem_powerset.1 hx h)
        have hay : a ∉ y := fun h => ha (mem_powerset.1 hy h)
        have := congrArg (fun u => u.erase a) hxy
        simpa [erase_insert hax, erase_insert hay] using this
    · rw [disjoint_left]
      intro R hR hR'
      rw [mem_image] at hR'
      obtain ⟨R0, _, rfl⟩ := hR'
      exact ha (mem_powerset.1 hR (mem_insert_self a R0))

private lemma sum_wt_powerset (q : ℝ) (U : Finset ℕ) :
    ∑ R ∈ U.powerset, wt q U R = 1 := by
  have h := sum_wt_mul_pow q 1 U
  simpa using h

private lemma sum_powerset_split (U V : Finset ℕ) (hUV : U ⊆ V) (F : Finset ℕ → ℝ) :
    ∑ S ∈ V.powerset, F S = ∑ R ∈ U.powerset, ∑ S' ∈ (V \ U).powerset, F (R ∪ S') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun x _ => x.1 ∪ x.2) (fun S _ => (S ∩ U, S \ U)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_powerset] at hx ⊢
    exact union_subset (hx.1.trans hUV) (hx.2.trans sdiff_subset)
  · intro S hS
    simp only [mem_product, mem_powerset] at hS ⊢
    exact ⟨inter_subset_right, sdiff_subset_sdiff hS subset_rfl⟩
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    obtain ⟨h1, h2⟩ := hx
    ext1
    · ext y; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact h
        · exact absurd hy (mem_sdiff.1 (h2 h)).2
      · intro h; exact ⟨Or.inl h, h1 h⟩
    · ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact absurd (h1 h) hy
        · exact h
      · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.1 (h2 h)).2⟩
  · intro S hS
    simp only [mem_powerset] at hS
    ext y
    by_cases hy : y ∈ U <;> simp [hy]
  · intro x _; rfl

private lemma FL_w (q : ℝ) (U : ℕ → Finset ℕ) (g : ℕ → Finset ℕ → ℝ) (P : Finset ℕ) :
    ∀ V : Finset ℕ, (∀ b ∈ P, U b ⊆ V) → (P : Set ℕ).PairwiseDisjoint U →
    ∑ S ∈ V.powerset, wt q V S * ∏ b ∈ P, g b (S ∩ U b) =
      ∏ b ∈ P, ∑ R ∈ (U b).powerset, wt q (U b) R * g b R := by
  induction P using Finset.induction_on with
  | empty => intro V _ _; simp [sum_wt_powerset]
  | insert j P hj ih =>
    intro V hV hdis
    have hUj : U j ⊆ V := hV j (mem_insert_self _ _)
    have hdis' : (P : Set ℕ).PairwiseDisjoint U := hdis.subset (by simp)
    have hP : ∀ i ∈ P, U i ⊆ V \ U j := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hd : Disjoint (U i) (U j) := hdis (by simp [hi]) (by simp) hne
      intro y hy
      exact mem_sdiff.2 ⟨hV i (mem_insert_of_mem hi) hy, fun h => Finset.disjoint_left.mp hd hy h⟩
    rw [sum_powerset_split (U j) V hUj]
    have step : ∀ R ∈ (U j).powerset,
        ∑ S' ∈ (V \ U j).powerset,
          wt q V (R ∪ S') * ∏ b ∈ insert j P, g b ((R ∪ S') ∩ U b) =
        (wt q (U j) R * g j R) *
          ∑ S' ∈ (V \ U j).powerset, wt q (V \ U j) S' * ∏ b ∈ P, g b (S' ∩ U b) := by
      intro R hR
      rw [mem_powerset] at hR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [mem_powerset] at hS'
      rw [wt_union q hUj hR hS', prod_insert hj]
      have e1 : (R ∪ S') ∩ U j = R := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact h
          · exact absurd hy (mem_sdiff.1 (hS' h)).2
        · intro h; exact ⟨Or.inl h, hR h⟩
      have e2 : ∀ i ∈ P, (R ∪ S') ∩ U i = S' ∩ U i := by
        intro i hi
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        have hd : Disjoint (U i) (U j) := hdis (by simp [hi]) (by simp) hne
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact absurd (hR h) (fun h' => Finset.disjoint_left.mp hd hy h')
          · exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; exact ⟨Or.inr h, hy⟩
      rw [e1, Finset.prod_congr rfl fun i hi => by rw [e2 i hi]]
      ring
    rw [Finset.sum_congr rfl step, ← Finset.sum_mul, ih (V \ U j) hP hdis', prod_insert hj]

private def blk (T : Finset ℕ) (b : ℕ) : Finset ℕ := T.image (fun t => b + t)

private def cntP (T P S : Finset ℕ) : ℕ := (P.filter (fun b => blk T b ⊆ S)).card

private lemma card_blk (T : Finset ℕ) (b : ℕ) : (blk T b).card = T.card :=
  Finset.card_image_of_injective _ (fun x y h => by simpa using h)

private lemma sum_ite_sub_w (q : ℝ) (U : Finset ℕ) (θ : ℝ) :
    ∑ R ∈ U.powerset, wt q U R * (if U ⊆ R then θ else (1 : ℝ)) =
      1 + (θ - 1) * q ^ U.card := by
  have h1 : ∀ R ∈ U.powerset, wt q U R * (if U ⊆ R then θ else (1 : ℝ)) =
      wt q U R + (θ - 1) * (if R = U then wt q U R else 0) := by
    intro R hR
    rw [mem_powerset] at hR
    by_cases h : R = U
    · subst h; simp; ring
    · have : ¬ U ⊆ R := fun h' => h (subset_antisymm hR h')
      simp [h, this]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_wt_powerset]
  have hU : U ∈ U.powerset := mem_powerset.2 subset_rfl
  rw [Finset.sum_ite_eq' _ U (fun R => wt q U R), if_pos hU]
  simp [wt]

private lemma mgf_class_w (q : ℝ) (T P : Finset ℕ) (M : ℕ) (θ : ℝ)
    (hsep : ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t')
    (hP : ∀ b ∈ P, ∀ t ∈ T, b + t < M) :
    ∑ S ∈ (range M).powerset, wt q (range M) S * θ ^ cntP T P S =
      (1 + (θ - 1) * q ^ T.card) ^ P.card := by
  have h1 : ∀ S ∈ (range M).powerset, wt q (range M) S * θ ^ cntP T P S =
      wt q (range M) S * ∏ b ∈ P, (fun b R => if blk T b ⊆ R then θ else (1 : ℝ)) b (S ∩ blk T b) := by
    intro S _
    congr 1
    simp only [cntP]
    have e : ∀ b ∈ P, (if blk T b ⊆ S ∩ blk T b then θ else (1 : ℝ)) =
        if blk T b ⊆ S then θ else 1 := by
      intro b _; simp [subset_inter_iff]
    rw [Finset.prod_congr rfl e, Finset.prod_ite]
    simp
  rw [Finset.sum_congr rfl h1]
  have hdis : (P : Set ℕ).PairwiseDisjoint (blk T) := by
    intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [blk, mem_image] at hy hy'
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨t', ht', h'⟩ := hy'
    exact hsep b hb b' hb' hne t ht t' ht' h'.symm
  have hsub : ∀ b ∈ P, blk T b ⊆ range M := by
    intro b hb y hy
    simp only [blk, mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact mem_range.2 (hP b hb t ht)
  rw [FL_w q (blk T) (fun b R => if blk T b ⊆ R then θ else (1 : ℝ)) P (range M) hsub hdis]
  simp only [sum_ite_sub_w, card_blk, Finset.prod_const]

private lemma color_exists (T : Finset ℕ) (N : ℕ) :
    ∃ col : ℕ → ℕ, (∀ b, col b < T.card * T.card + 1) ∧
      ∀ b < N, ∀ b' < N, b ≠ b' → col b = col b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t' := by
  induction N with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.succ_pos _, fun b hb => by omega⟩
  | succ N ih =>
    obtain ⟨col, hcol, hprop⟩ := ih
    set F : Finset ℕ := (T ×ˢ T).image (fun p => col (N + p.1 - p.2)) with hF
    have hFc : F.card < (range (T.card * T.card + 1)).card := by
      rw [card_range]
      calc F.card ≤ (T ×ˢ T).card := Finset.card_image_le
        _ = T.card * T.card := by rw [Finset.card_product]
        _ < _ := by omega
    obtain ⟨c, hc, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFc
    rw [mem_range] at hc
    refine ⟨Function.update col N c, ?_, ?_⟩
    · intro b
      by_cases h : b = N
      · subst h; simpa using hc
      · rw [Function.update_of_ne h]; exact hcol b
    · intro b hb b' hb' hne hcc t ht t' ht'
      by_cases h1 : b = N
      · subst h1
        rw [Function.update_self, Function.update_of_ne (by omega)] at hcc
        intro heq
        apply hcF
        rw [hF, mem_image]
        refine ⟨(t, t'), mem_product.2 ⟨ht, ht'⟩, ?_⟩
        simp only
        have : b + t - t' = b' := by omega
        rw [this, hcc]
      · by_cases h2 : b' = N
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1] at hcc
          intro heq
          apply hcF
          rw [hF, mem_image]
          refine ⟨(t', t), mem_product.2 ⟨ht', ht⟩, ?_⟩
          simp only
          have : b' + t' - t = b := by omega
          rw [this, hcc]
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hcc
          exact hprop b (by omega) b' (by omega) hne hcc t ht t' ht'

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) f hf]

private def Nc (T : Finset ℕ) (M : ℕ) (S : Finset ℕ) : ℕ :=
  ((range M).filter (fun b => blk T b ⊆ S)).card

private lemma chernoff_w (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset ℕ) (M a v g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (_hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) * q ^ T.card ≤ z ^ a) :
    ∑ S ∈ (range M).powerset.filter (fun S => M ≤ v * Nc T M S), wt q (range M) S ≤
      ((T.card * T.card + 1 : ℕ) : ℝ) / z ^ (g * M / (v * (T.card * T.card + 1))) := by
  set D := T.card * T.card + 1 with hD
  obtain ⟨col, hcolD, hcol⟩ := color_exists T M
  set P : ℕ → Finset ℕ := fun c => (range M).filter (fun b => col b = c ∧ ∀ t ∈ T, b + t < M)
    with hPdef
  set e := g * M / (v * D) with he
  have hDpos : 0 < D := Nat.succ_pos _
  have hN : ∀ S ∈ (range M).powerset, Nc T M S = ∑ c ∈ range D, cntP T (P c) S := by
    intro S hS
    rw [mem_powerset] at hS
    unfold Nc
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      unfold cntP
      congr 1
      ext b
      simp only [mem_filter, hPdef, mem_range]
      constructor
      · rintro ⟨⟨hb, hs⟩, hc⟩
        refine ⟨⟨hb, hc, ?_⟩, hs⟩
        intro t ht
        exact mem_range.1 (hS (hs (mem_image.2 ⟨t, ht, rfl⟩)))
      · rintro ⟨⟨hb, hc, _⟩, hs⟩
        exact ⟨⟨hb, hs⟩, hc⟩
    · intro b _
      exact mem_range.2 (hcolD b)
  have hsum : ∑ c ∈ range D, (P c).card ≤ M := by
    have h1 : (range M).card = ∑ c ∈ range D, ((range M).filter (fun b => col b = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)
        (fun b _ => mem_range.2 (hcolD b))
    rw [card_range] at h1
    rw [h1]
    refine Finset.sum_le_sum fun c _ => Finset.card_le_card fun b hb => ?_
    simp only [hPdef, mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  have hsub : ((range M).powerset.filter (fun S => M ≤ v * Nc T M S)) ⊆
      (range D).biUnion (fun c => (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)) := by
    intro S hS
    rw [mem_filter] at hS
    by_contra hcon
    simp only [mem_biUnion, mem_filter, not_exists, not_and, not_le, mem_range] at hcon
    have hc : ∀ c ∈ range D, (a * v + g) * cntP T (P c) S + 1 ≤ a * (P c).card + e := fun c hc =>
      hcon c (mem_range.1 hc) hS.1
    have h2 := Finset.sum_le_sum hc
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hN S hS.1] at h2
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
    have h3 : (a * v + g) * M ≤ v * ((a * v + g) * Nc T M S) := by
      calc (a * v + g) * M ≤ (a * v + g) * (v * Nc T M S) := Nat.mul_le_mul_left _ hS.2
        _ = v * ((a * v + g) * Nc T M S) := by ring
    have h4 : e * (v * D) ≤ g * M := Nat.div_mul_le_self _ _
    have h5 : v * (a * M + D * e) ≤ v * ((a * v + g) * Nc T M S) := by
      calc v * (a * M + D * e) = a * v * M + e * (v * D) := by ring
        _ ≤ a * v * M + g * M := by omega
        _ = (a * v + g) * M := by ring
        _ ≤ _ := h3
    have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
    have h7 : a * ∑ c ∈ range D, (P c).card ≤ a * M := Nat.mul_le_mul_left _ hsum
    omega
  have hclass : ∀ c ∈ range D,
      ∑ S ∈ (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S), wt q (range M) S ≤
        1 / z ^ e := by
    intro c _
    have hm := mgf_class_w q T (P c) M (z ^ (a * v + g))
      (fun b hb b' hb' hne t ht t' ht' => by
        simp only [hPdef, mem_filter] at hb hb'
        exact hcol b (mem_range.1 hb.1) b' (mem_range.1 hb'.1) hne
          (hb.2.1.trans hb'.2.1.symm) t ht t' ht')
      (fun b hb t ht => by
        simp only [hPdef, mem_filter] at hb
        exact hb.2.2 t ht)
    set n := (P c).card
    set BadC := (range M).powerset.filter (fun S => a * n + e ≤ (a * v + g) * cntP T (P c) S)
    have h1 : (∑ S ∈ BadC, wt q (range M) S) * z ^ (a * n + e) ≤
        ∑ S ∈ (range M).powerset, wt q (range M) S * (z ^ (a * v + g)) ^ cntP T (P c) S := by
      rw [Finset.sum_mul]
      calc ∑ S ∈ BadC, wt q (range M) S * z ^ (a * n + e)
          ≤ ∑ S ∈ BadC, wt q (range M) S * (z ^ (a * v + g)) ^ cntP T (P c) S := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [mem_filter] at hS
            rw [← pow_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hS.2) (wt_nonneg hq0 hq1 _ _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun S _ _ => mul_nonneg (wt_nonneg hq0 hq1 _ _) (by positivity))
    rw [hm] at h1
    have hq_nonneg : 0 ≤ 1 + (z ^ (a * v + g) - 1) * q ^ T.card := by
      have : 1 ≤ z ^ (a * v + g) := one_le_pow₀ hz1
      have : 0 ≤ (z ^ (a * v + g) - 1) * q ^ T.card := mul_nonneg (by linarith) (by positivity)
      linarith
    have h2 : (1 + (z ^ (a * v + g) - 1) * q ^ T.card) ^ n ≤ (z ^ a) ^ n :=
      pow_le_pow_left₀ hq_nonneg hz n
    have h3 : (∑ S ∈ BadC, wt q (range M) S) * z ^ (a * n + e) ≤ (z ^ a) ^ n := h1.trans h2
    have hzn : (0 : ℝ) < z ^ e := by positivity
    rw [le_div_iff₀ hzn]
    have : z ^ (a * n + e) = (z ^ a) ^ n * z ^ e := by rw [pow_add, pow_mul]
    rw [this] at h3
    have hpos : (0 : ℝ) < (z ^ a) ^ n := by positivity
    nlinarith
  calc ∑ S ∈ (range M).powerset.filter (fun S => M ≤ v * Nc T M S), wt q (range M) S
      ≤ ∑ S ∈ (range D).biUnion (fun c => (range M).powerset.filter
          (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)), wt q (range M) S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => wt_nonneg hq0 hq1 _ _)
    _ ≤ ∑ c ∈ range D, ∑ S ∈ (range M).powerset.filter
          (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S), wt q (range M) S :=
        sum_biUnion_le_of_nonneg _ _ _ (fun S => wt_nonneg hq0 hq1 _ S)
    _ ≤ ∑ c ∈ range D, (1 / z ^ e : ℝ) := Finset.sum_le_sum hclass
    _ = _ := by simp [div_eq_mul_inv]

private noncomputable def rho (x : ℝ) (v : ℕ) : ℝ := (1 + x) / x ^ ((v : ℝ)⁻¹)

private lemma rho_pow (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) :
    (rho x v) ^ v = (1 + x) ^ v / x := by
  unfold rho
  rw [div_pow, Real.rpow_inv_natCast_pow hx.le (by omega)]

private lemma rho_lt (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) (c : ℝ) (hc : 0 < c)
    (h : (1 + x) ^ v < c ^ v * x) : rho x v < c := by
  have h1 : (rho x v) ^ v < c ^ v := by
    rw [rho_pow x v hx hv, div_lt_iff₀ hx]; exact h
  have h0 : 0 ≤ rho x v := by unfold rho; positivity
  exact lt_of_pow_lt_pow_left₀ v hc.le h1

private lemma small_count (M v : ℕ) (hv : 1 ≤ v) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) ≤ (rho x v) ^ M := by
  have hsum : ∑ A ∈ (range M).powerset, x ^ A.card = (1 + x) ^ M := by
    have := Finset.sum_pow_mul_eq_add_pow x 1 (range M)
    simpa [add_comm] using this
  have h1 : (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) *
      x ^ ((M : ℝ) / v) ≤ (1 + x) ^ M := by
    calc (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) * x ^ ((M : ℝ) / v)
        = ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ ((M : ℝ) / v) := by simp
      _ ≤ ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ A.card := by
        refine Finset.sum_le_sum fun A hA => ?_
        rw [mem_filter] at hA
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
        have hv' : (0 : ℝ) < v := by exact_mod_cast hv
        rw [le_div_iff₀ hv']
        have : ((v * A.card : ℕ) : ℝ) ≤ M := by exact_mod_cast hA.2
        push_cast at this; linarith [mul_comm (A.card : ℝ) (v : ℝ)]
      _ ≤ ∑ A ∈ (range M).powerset, x ^ A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := hsum
  have hpos : 0 < x ^ ((M : ℝ) / v) := Real.rpow_pos_of_pos hx0 _
  have : (rho x v) ^ M = (1 + x) ^ M / x ^ ((M : ℝ) / v) := by
    unfold rho
    rw [div_pow, ← Real.rpow_natCast (x ^ ((v : ℝ)⁻¹)), ← Real.rpow_mul hx0.le]
    congr 2
    rw [div_eq_inv_mul]
  rw [this, le_div_iff₀ hpos]
  exact h1

private def BadS (M k v : ℕ) : Finset (Finset ℕ) :=
  (range M).powerset.filter (fun S => ∃ T ∈ powersetCard k (range M), M ≤ v * Nc T M S)

private lemma bad_card_w (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (M k v a g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) * q ^ k ≤ z ^ a) :
    ∑ S ∈ BadS M k v, wt q (range M) S ≤
      (M.choose k : ℝ) * (((k * k + 1 : ℕ) : ℝ) / z ^ (g * M / (v * (k * k + 1)))) := by
  have hsub : BadS M k v ⊆ (powersetCard k (range M)).biUnion
      (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S)) := by
    intro S hS
    simp only [BadS, mem_filter] at hS
    obtain ⟨h1, T, hT, hM⟩ := hS
    simp only [mem_biUnion, mem_filter]
    exact ⟨T, hT, h1, hM⟩
  calc ∑ S ∈ BadS M k v, wt q (range M) S
      ≤ ∑ S ∈ (powersetCard k (range M)).biUnion
          (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S)), wt q (range M) S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => wt_nonneg hq0 hq1 _ _)
    _ ≤ ∑ T ∈ powersetCard k (range M),
          ∑ S ∈ (range M).powerset.filter (fun S => M ≤ v * Nc T M S), wt q (range M) S :=
        sum_biUnion_le_of_nonneg _ _ _ (fun S => wt_nonneg hq0 hq1 _ S)
    _ ≤ ∑ T ∈ powersetCard k (range M),
          (((k * k + 1 : ℕ) : ℝ) / z ^ (g * M / (v * (k * k + 1)))) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTk : T.card = k := (mem_powersetCard.1 hT).2
        have := chernoff_w q hq0 hq1 T M a v g z hz1 hv hg (by rw [hTk]; exact hz)
        rw [hTk] at this
        exact this
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, card_range]; simp

private def IsSum (S : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, 0 ∈ A ∧ 0 ∈ B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ S = Finset.image₂ (· + ·) A B

private lemma sub_of_sum {S A B : Finset ℕ} (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hS : S = Finset.image₂ (· + ·) A B) : A ⊆ S ∧ B ⊆ S := by
  subst hS
  constructor
  · intro a ha
    have := Finset.mem_image₂_of_mem (f := (· + ·)) ha h0B
    simpa using this
  · intro b hb
    have := Finset.mem_image₂_of_mem (f := (· + ·)) h0A hb
    simpa using this

private lemma sizes {S A B : Finset ℕ} {M k v : ℕ} (hS : S ∈ (range M).powerset)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B) (hSum : S = Finset.image₂ (· + ·) A B)
    (hA : k ≤ A.card) (hnb : S ∉ BadS M k v) : v * B.card < M := by
  obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
  have hSr : S ⊆ range M := mem_powerset.1 hS
  obtain ⟨T, hTA, hTk⟩ := Finset.exists_subset_card_eq hA
  have hT : T ∈ powersetCard k (range M) :=
    mem_powersetCard.2 ⟨(hTA.trans hAS).trans hSr, hTk⟩
  have hlt : ¬ M ≤ v * Nc T M S := fun h =>
    hnb (by simp only [BadS, mem_filter]; exact ⟨hS, T, hT, h⟩)
  have hB : B.card ≤ Nc T M S := by
    unfold Nc
    apply Finset.card_le_card
    intro b hb
    rw [mem_filter]
    refine ⟨mem_range.2 (mem_range.1 (hSr (hBS hb))), ?_⟩
    intro y hy
    simp only [blk, mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hSum]
    have := Finset.mem_image₂_of_mem (f := (· + ·)) (hTA ht) hb
    rw [add_comm]; exact this
  have : v * B.card ≤ v * Nc T M S := Nat.mul_le_mul_left _ hB
  omega

private lemma small3_card (M : ℕ) (hM : 1 ≤ M) :
    ((range M).powerset.filter (fun A => A.card ≤ 3)).card ≤ 4 * M ^ 3 := by
  have hsub : (range M).powerset.filter (fun A => A.card ≤ 3) ⊆
      (range 4).biUnion (fun i => powersetCard i (range M)) := by
    intro A hA
    rw [mem_filter, mem_powerset] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨A.card, by omega, hA.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [card_powersetCard, card_range, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : M.choose 0 = 1 := by simp
  have h1 : M.choose 1 ≤ M ^ 3 := (Nat.choose_le_pow M 1).trans (Nat.pow_le_pow_right hM (by omega))
  have h2 : M.choose 2 ≤ M ^ 3 := (Nat.choose_le_pow M 2).trans (Nat.pow_le_pow_right hM (by omega))
  have h3 : M.choose 3 ≤ M ^ 3 := Nat.choose_le_pow M 3
  have h4 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

open Classical in
private noncomputable def SumSets (M : ℕ) : Finset (Finset ℕ) :=
  (range M).powerset.filter IsSum

private lemma small_S_w (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (M c d : ℕ) (hd : 0 < d) :
    ∑ S ∈ (range M).powerset.filter (fun S => d * S.card < c * M), wt q (range M) S ≤
      ((1 - q + q * t) / t ^ ((c : ℝ) / d)) ^ M := by
  have hpos : 0 < t ^ ((c : ℝ) / d * M) := Real.rpow_pos_of_pos ht0 _
  have h1 : (∑ S ∈ (range M).powerset.filter (fun S => d * S.card < c * M), wt q (range M) S) *
      t ^ ((c : ℝ) / d * M) ≤ (1 - q + q * t) ^ M := by
    rw [Finset.sum_mul]
    calc ∑ S ∈ (range M).powerset.filter (fun S => d * S.card < c * M),
            wt q (range M) S * t ^ ((c : ℝ) / d * M)
        ≤ ∑ S ∈ (range M).powerset.filter (fun S => d * S.card < c * M),
            wt q (range M) S * t ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [mem_filter] at hS
          refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg hq0 hq1 _ _)
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1
          have hd' : (0 : ℝ) < d := by exact_mod_cast hd
          rw [div_mul_eq_mul_div, le_div_iff₀ hd']
          have : ((d * S.card : ℕ) : ℝ) ≤ ((c * M : ℕ) : ℝ) := by exact_mod_cast hS.2.le
          push_cast at this; linarith
      _ ≤ ∑ S ∈ (range M).powerset, wt q (range M) S * t ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun S _ _ => mul_nonneg (wt_nonneg hq0 hq1 _ _) (by positivity))
      _ = (1 - q + q * t) ^ M := by rw [sum_wt_mul_pow, card_range]
  have hpow : ((1 - q + q * t) / t ^ ((c : ℝ) / d)) ^ M =
      (1 - q + q * t) ^ M / t ^ ((c : ℝ) / d * M) := by
    rw [div_pow, ← Real.rpow_natCast (t ^ ((c : ℝ) / d)), ← Real.rpow_mul ht0.le]
  rw [hpow, le_div_iff₀ hpos]
  exact h1

private lemma wt_le_amgm (q : ℝ) (hq0 : 0 < q) (hq2 : q ≤ 1 / 2)
    (M c d : ℕ) (hc : 0 < c) (hcd : c < d) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ((c : ℝ) / d) ^ c * (((d - c : ℕ) : ℝ) / d) ^ (d - c) ≤ C ^ d)
    (S : Finset ℕ) (hS : S ⊆ range M) (hcard : c * M ≤ d * S.card) :
    wt q (range M) S ≤ C ^ M := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1q : 0 < 1 - q := by linarith
  have hrat_pos : 0 < q / (1 - q) := div_pos hq0 h1q
  have hrat_le : q / (1 - q) ≤ 1 := by rw [div_le_one h1q]; linarith
  have hSM : S.card ≤ M := by simpa [card_range] using card_le_card hS
  have hwt_eq : wt q (range M) S = (1 - q) ^ M * (q / (1 - q)) ^ S.card := by
    unfold wt
    rw [card_range, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ h1q.ne')]
    have : (1 - q) ^ (M - S.card) * (1 - q) ^ S.card = (1 - q) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hSM]
    calc q ^ S.card * (1 - q) ^ (M - S.card) * (1 - q) ^ S.card
        = q ^ S.card * ((1 - q) ^ (M - S.card) * (1 - q) ^ S.card) := by ring
      _ = (1 - q) ^ M * q ^ S.card := by rw [this]; ring
  set w1 : ℝ := (c : ℝ) / d
  set w2 : ℝ := ((d - c : ℕ) : ℝ) / d
  have hw1_pos : 0 < w1 := by positivity
  have hw2_pos : 0 < w2 := by
    have : 0 < d - c := by omega
    positivity
  have hw_sum : w1 + w2 = 1 := by
    dsimp [w1, w2]
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hcd.le, div_self hd.ne']
  have hexp : w1 * M ≤ (S.card : ℝ) := by
    dsimp [w1]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have : ((c * M : ℕ) : ℝ) ≤ ((d * S.card : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at this; linarith
  have hstep1 : wt q (range M) S ≤ (q ^ w1 * (1 - q) ^ w2) ^ M := by
    rw [hwt_eq]
    have hrpow : (q / (1 - q)) ^ S.card ≤ (q / (1 - q)) ^ (w1 * M) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le hexp
    have hmul := mul_le_mul_of_nonneg_left hrpow (pow_nonneg h1q.le M)
    refine hmul.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (q ^ w1), ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast ((1 - q) ^ w2), ← Real.rpow_mul h1q.le,
      Real.div_rpow hq0.le h1q.le, mul_div_assoc', div_eq_iff (Real.rpow_pos_of_pos h1q _).ne']
    rw [← Real.rpow_natCast (1 - q)]
    have heq : w2 * M + w1 * M = (M : ℝ) := by
      rw [← add_mul, add_comm, hw_sum, one_mul]
    rw [mul_assoc, ← Real.rpow_add h1q, heq]
    ring
  have hamgm : q ^ w1 * (1 - q) ^ w2 ≤ w1 ^ w1 * w2 ^ w2 := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
      (div_nonneg hq0.le hw1_pos.le) (div_nonneg h1q.le hw2_pos.le) hw_sum
    have hrhs : w1 * (q / w1) + w2 * ((1 - q) / w2) = 1 := by
      rw [mul_div_cancel₀ _ hw1_pos.ne', mul_div_cancel₀ _ hw2_pos.ne']; ring
    rw [hrhs, Real.div_rpow hq0.le hw1_pos.le, Real.div_rpow h1q.le hw2_pos.le,
      div_mul_div_comm, div_le_one (mul_pos (Real.rpow_pos_of_pos hw1_pos _)
        (Real.rpow_pos_of_pos hw2_pos _))] at h1
    exact h1
  have hw_le_C : w1 ^ w1 * w2 ^ w2 ≤ C := by
    have hpowd : (w1 ^ w1 * w2 ^ w2) ^ d ≤ C ^ d := by
      rw [mul_pow, ← Real.rpow_natCast (w1 ^ w1), ← Real.rpow_mul hw1_pos.le,
        ← Real.rpow_natCast (w2 ^ w2), ← Real.rpow_mul hw2_pos.le]
      have e1 : w1 * (d : ℝ) = (c : ℝ) := div_mul_cancel₀ _ hd.ne'
      have e2 : w2 * (d : ℝ) = ((d - c : ℕ) : ℝ) := div_mul_cancel₀ _ hd.ne'
      rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
      exact hC
    exact le_of_pow_le_pow_left₀ (by omega) hC0 hpowd
  exact hstep1.trans (pow_le_pow_left₀ (by positivity) (hamgm.trans hw_le_C) M)

private lemma sumsets_wt_bound (q : ℝ) (hq0 : 0 < q) (hq2 : q ≤ 1 / 2)
    (M : ℕ) (hM : 1 ≤ M) (v1 v2 c d : ℕ) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hc : 0 < c) (hcd : c < d) (x1 x2 t C : ℝ)
    (hx10 : 0 < x1) (hx11 : x1 ≤ 1) (hx20 : 0 < x2) (hx21 : x2 ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hC0 : 0 ≤ C)
    (hC : ((c : ℝ) / d) ^ c * (((d - c : ℕ) : ℝ) / d) ^ (d - c) ≤ C ^ d) :
    ∑ S ∈ SumSets M, wt q (range M) S ≤
      ((1 - q + q * t) / t ^ ((c : ℝ) / d)) ^ M +
      ∑ S ∈ BadS M 2 v1, wt q (range M) S +
      ∑ S ∈ BadS M 4 v2, wt q (range M) S +
      (8 * (M : ℝ) ^ 3 * (rho x1 v1) ^ M + ((rho x2 v2) ^ M) ^ 2) * C ^ M := by
  classical
  have hq1 : q ≤ 1 := by linarith
  set Small := (range M).powerset.filter (fun S => d * S.card < c * M)
  set X1 := (range M).powerset.filter (fun A => A.card ≤ 3)
  set Y1 := (range M).powerset.filter (fun A => v1 * A.card ≤ M)
  set Y2 := (range M).powerset.filter (fun A => v2 * A.card ≤ M)
  set Pp := X1 ×ˢ Y1 ∪ Y1 ×ˢ X1 ∪ Y2 ×ˢ Y2
  set Rest := (Pp.image (fun p => Finset.image₂ (· + ·) p.1 p.2)).filter
    (fun S => S ⊆ range M ∧ c * M ≤ d * S.card)
  have hsub : SumSets M ⊆ Small ∪ (BadS M 2 v1 ∪ BadS M 4 v2) ∪ Rest := by
    intro S hS
    simp only [SumSets, mem_filter] at hS
    obtain ⟨hS1, A, B, h0A, h0B, hA, hB, hSum⟩ := hS
    by_cases hsm : d * S.card < c * M
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hS1, hsm⟩))
    by_cases hb1 : S ∈ BadS M 2 v1
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hb1))
    by_cases hb2 : S ∈ BadS M 4 v2
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hb2))
    apply mem_union_right
    refine mem_filter.2 ⟨?_, mem_powerset.1 hS1, by omega⟩
    obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
    have hSr : S ⊆ range M := mem_powerset.1 hS1
    have hSum' : S = Finset.image₂ (· + ·) B A := by
      rw [hSum]; exact Finset.image₂_comm (fun a b => add_comm a b)
    have hAm : A ∈ (range M).powerset := mem_powerset.2 (hAS.trans hSr)
    have hBm : B ∈ (range M).powerset := mem_powerset.2 (hBS.trans hSr)
    rw [mem_image]
    refine ⟨(A, B), ?_, hSum.symm⟩
    by_cases hA3 : A.card ≤ 3
    · have := sizes hS1 h0A h0B hSum hA hb1
      exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨hAm, hA3⟩,
        mem_filter.2 ⟨hBm, by dsimp; omega⟩⟩))
    · by_cases hB3 : B.card ≤ 3
      · have := sizes hS1 h0B h0A hSum' hB hb1
        exact mem_union_left _ (mem_union_right _ (mem_product.2 ⟨mem_filter.2 ⟨hAm, by dsimp; omega⟩,
          mem_filter.2 ⟨hBm, hB3⟩⟩))
      · have h1 := sizes hS1 h0A h0B hSum (by omega) hb2
        have h2 := sizes hS1 h0B h0A hSum' (by omega) hb2
        exact mem_union_right _ (mem_product.2 ⟨mem_filter.2 ⟨hAm, by dsimp; omega⟩,
          mem_filter.2 ⟨hBm, by dsimp; omega⟩⟩)
  have hrest_wt : ∑ S ∈ Rest, wt q (range M) S ≤ (Rest.card : ℝ) * C ^ M := by
    calc ∑ S ∈ Rest, wt q (range M) S
        ≤ ∑ _S ∈ Rest, C ^ M := Finset.sum_le_sum fun S hS => by
          rw [mem_filter] at hS
          exact wt_le_amgm q hq0 hq2 M c d hc hcd C hC0 hC S hS.2.1 hS.2.2
      _ = (Rest.card : ℝ) * C ^ M := by simp
  have hrest_card : (Rest.card : ℝ) ≤ 8 * (M : ℝ) ^ 3 * (rho x1 v1) ^ M +
      ((rho x2 v2) ^ M) ^ 2 := by
    have hc1 : Rest.card ≤ X1.card * Y1.card + Y1.card * X1.card + Y2.card * Y2.card := by
      refine (card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (by rw [card_product]))
      refine (Finset.card_union_le _ _).trans ?_
      rw [card_product, card_product]
    have hc1R : (Rest.card : ℝ) ≤ (X1.card : ℝ) * Y1.card + Y1.card * X1.card + Y2.card * Y2.card := by
      exact_mod_cast hc1
    have hX : (X1.card : ℝ) ≤ 4 * (M : ℝ) ^ 3 := by exact_mod_cast small3_card M hM
    have hY1 : (Y1.card : ℝ) ≤ (rho x1 v1) ^ M := small_count M v1 hv1 x1 hx10 hx11
    have hY2 : (Y2.card : ℝ) ≤ (rho x2 v2) ^ M := small_count M v2 hv2 x2 hx20 hx21
    have e1 : (X1.card : ℝ) * Y1.card ≤ 4 * (M : ℝ) ^ 3 * (rho x1 v1) ^ M :=
      mul_le_mul hX hY1 (by positivity) (by positivity)
    have e2 : (Y1.card : ℝ) * X1.card ≤ 4 * (M : ℝ) ^ 3 * (rho x1 v1) ^ M := by
      rw [mul_comm]; exact e1
    have e3 : (Y2.card : ℝ) * Y2.card ≤ ((rho x2 v2) ^ M) ^ 2 := by
      rw [sq]; exact mul_le_mul hY2 hY2 (by positivity) (by unfold rho; positivity)
    linarith
  have hsum_split : ∑ S ∈ SumSets M, wt q (range M) S ≤
      (∑ S ∈ Small, wt q (range M) S) + (∑ S ∈ BadS M 2 v1, wt q (range M) S) +
      (∑ S ∈ BadS M 4 v2, wt q (range M) S) + (∑ S ∈ Rest, wt q (range M) S) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => wt q (range M) S) hsub
      (fun S _ _ => wt_nonneg hq0.le hq1 _ _)
    have h1 := sum_union_le_of_nonneg (Small ∪ (BadS M 2 v1 ∪ BadS M 4 v2)) Rest
      (fun S => wt q (range M) S) (fun S => wt_nonneg hq0.le hq1 _ S)
    have h2 := sum_union_le_of_nonneg Small (BadS M 2 v1 ∪ BadS M 4 v2)
      (fun S => wt q (range M) S) (fun S => wt_nonneg hq0.le hq1 _ S)
    have h3 := sum_union_le_of_nonneg (BadS M 2 v1) (BadS M 4 v2)
      (fun S => wt q (range M) S) (fun S => wt_nonneg hq0.le hq1 _ S)
    linarith
  have hsm_b := small_S_w q hq0.le hq1 t ht0 ht1 M c d (by omega)
  have hrest_b : ∑ S ∈ Rest, wt q (range M) S ≤
      (8 * (M : ℝ) ^ 3 * (rho x1 v1) ^ M + ((rho x2 v2) ^ M) ^ 2) * C ^ M :=
    hrest_wt.trans (mul_le_mul_of_nonneg_right hrest_card (by positivity))
  linarith

private lemma tail_tendsto (k L : ℕ) (hL : 1 ≤ L) (z : ℝ) (hz : 1 < z) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ k * C / z ^ (M / L)) atTop (𝓝 0) := by
  set r : ℝ := z ^ ((L : ℝ)⁻¹)
  have hr1 : 1 < r := Real.one_lt_rpow hz (by positivity)
  have hrL : r ^ L = z := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr1).mul_const (C * z)
  rw [zero_mul] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with M; positivity
  · filter_upwards with M
    have h1 : r ^ M ≤ r ^ (L * (M / L + 1)) :=
      pow_le_pow_right₀ hr1.le (by have := Nat.lt_mul_div_succ M hL; omega)
    have h2 : r ^ (L * (M / L + 1)) = z ^ (M / L) * z := by rw [pow_mul, hrL, pow_succ]
    rw [h2] at h1
    have hzp : (0 : ℝ) < z ^ (M / L) := by positivity
    have hrp : (0 : ℝ) < r ^ M := by positivity
    rw [div_le_iff₀ hzp]
    calc (M : ℝ) ^ k * C = (M : ℝ) ^ k / r ^ M * C * r ^ M := by field_simp
      _ ≤ (M : ℝ) ^ k / r ^ M * C * (z ^ (M / L) * z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

private lemma sumsets_wt_tendsto_case1 (q : ℝ) (hq1 : 2 / 5 ≤ q) (hq2 : q ≤ 1 / 2) :
    Tendsto (fun M : ℕ => (M : ℝ) * ∑ S ∈ SumSets M, wt q (range M) S) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := by linarith
  set z : ℝ := 101 / 100
  have hz1 : 1 < z := by norm_num [z]
  have hc1 : 1 + (z ^ (2 * 3 + 1) - 1) * q ^ 2 ≤ z ^ 2 := by
    have hqsq : q ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    have hpos : 0 ≤ z ^ (2 * 3 + 1) - 1 := by norm_num [z]
    have : (z ^ (2 * 3 + 1) - 1) * q ^ 2 ≤ (z ^ (2 * 3 + 1) - 1) * (1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hqsq hpos
    norm_num [z] at this ⊢; linarith
  have hc2 : 1 + (z ^ (1 * 12 + 1) - 1) * q ^ 4 ≤ z ^ 1 := by
    have hq4 : q ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hq0.le hq2 4
    have hpos : 0 ≤ z ^ (1 * 12 + 1) - 1 := by norm_num [z]
    have : (z ^ (1 * 12 + 1) - 1) * q ^ 4 ≤ (z ^ (1 * 12 + 1) - 1) * (1 / 2) ^ 4 :=
      mul_le_mul_of_nonneg_left hq4 hpos
    norm_num [z] at this ⊢; linarith
  set s0 : ℝ := (1 - q + q * (9 / 10)) / (9 / 10 : ℝ) ^ ((19 : ℝ) / 50)
  have hs0_nonneg : 0 ≤ s0 := by dsimp [s0]; positivity
  have hs0_lt : s0 < 1 := by
    dsimp [s0]
    rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have hle : 1 - q + q * (9 / 10) ≤ 24 / 25 := by linarith
    refine lt_of_le_of_lt hle ?_
    have hpow : ((24 / 25 : ℝ) ^ 50) < ((9 / 10 : ℝ) ^ ((19 : ℝ) / 50)) ^ 50 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 50 (by positivity) hpow
  have hrho1 : rho (1 / 2) 3 < 19 / 10 :=
    rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  have hrho2' : rho (1 / 11) 12 < 137 / 100 :=
    rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  have hC : ((19 : ℝ) / 50) ^ 19 * (((50 - 19 : ℕ) : ℝ) / 50) ^ (50 - 19) ≤ (52 / 100 : ℝ) ^ 50 := by
    norm_num
  have hT0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := s0)
    (by rw [abs_of_nonneg hs0_nonneg]; exact hs0_lt)
  have hT1 := tail_tendsto 3 15 (by norm_num) z hz1 5 (by norm_num)
  have hT2 := tail_tendsto 5 204 (by norm_num) z hz1 17 (by norm_num)
  have hT3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := (988 / 1000 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul 8
  have hT4' := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (98 / 100 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsum : Tendsto (fun M : ℕ =>
      (M : ℝ) ^ 1 * s0 ^ M + (M : ℝ) ^ 3 * 5 / z ^ (M / 15) +
      (M : ℝ) ^ 5 * 17 / z ^ (M / 204) + 8 * ((M : ℝ) ^ 4 * (988 / 1000) ^ M) +
      (M : ℝ) ^ 1 * (98 / 100) ^ M) atTop (𝓝 0) := by
    simpa using (((hT0.add hT1).add hT2).add hT3).add hT4'
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with M
    exact mul_nonneg (Nat.cast_nonneg M)
      (Finset.sum_nonneg fun S _ => wt_nonneg hq0.le hq_le1 _ _)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hs := sumsets_wt_bound q hq0 hq2 M hM 3 12 19 50 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1 / 2) (1 / 11) (9 / 10) (52 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hC
    have b1 := bad_card_w q hq0.le hq_le1 M 2 3 2 1 z hz1.le (by norm_num) (by norm_num) hc1
    have b2 := bad_card_w q hq0.le hq_le1 M 4 12 1 1 z hz1.le (by norm_num) (by norm_num) hc2
    have e1 : 1 * M / (3 * (2 * 2 + 1)) = M / 15 := by omega
    have e2 : 1 * M / (12 * (4 * 4 + 1)) = M / 204 := by omega
    rw [e1] at b1; rw [e2] at b2
    have hch1 : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow M 2
    have hch2 : (M.choose 4 : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow M 4
    have f1 : ∑ S ∈ BadS M 2 3, wt q (range M) S ≤ (M : ℝ) ^ 2 * 5 / z ^ (M / 15) := by
      refine b1.trans ?_; push_cast
      rw [mul_div_assoc']; gcongr
    have f2 : ∑ S ∈ BadS M 4 12, wt q (range M) S ≤ (M : ℝ) ^ 4 * 17 / z ^ (M / 204) := by
      refine b2.trans ?_; push_cast
      rw [mul_div_assoc']; gcongr
    have f3 : 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M * (52 / 100) ^ M ≤
        8 * ((M : ℝ) ^ 3 * (988 / 1000) ^ M) := by
      have h0 : 0 ≤ rho (1 / 2) 3 := by unfold rho; positivity
      have h1 : (rho (1 / 2) 3) ^ M * (52 / 100) ^ M ≤ (988 / 1000 : ℝ) ^ M := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        linarith
      calc 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M * (52 / 100) ^ M
          = 8 * (M : ℝ) ^ 3 * ((rho (1 / 2) 3) ^ M * (52 / 100) ^ M) := by ring
        _ ≤ 8 * (M : ℝ) ^ 3 * (988 / 1000) ^ M := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have f4 : ((rho (1 / 11) 12) ^ M) ^ 2 * (52 / 100) ^ M ≤ (98 / 100 : ℝ) ^ M := by
      have h0 : 0 ≤ rho (1 / 11) 12 := by unfold rho; positivity
      have h1 : (rho (1 / 11) 12) ^ 2 * (52 / 100) ≤ 98 / 100 := by nlinarith
      calc ((rho (1 / 11) 12) ^ M) ^ 2 * (52 / 100) ^ M
          = ((rho (1 / 11) 12) ^ 2 * (52 / 100)) ^ M := by rw [mul_pow]; ring
        _ ≤ (98 / 100 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) h1 M
    have hkey : ∑ S ∈ SumSets M, wt q (range M) S ≤
        s0 ^ M + (M : ℝ) ^ 2 * 5 / z ^ (M / 15) + (M : ℝ) ^ 4 * 17 / z ^ (M / 204) +
        8 * ((M : ℝ) ^ 3 * (988 / 1000) ^ M) + (98 / 100) ^ M := by
      have hs0_eq : ((1 - q + q * (9 / 10)) / (9 / 10 : ℝ) ^ (((19 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))) = s0 := by
        dsimp [s0]
      rw [hs0_eq] at hs
      have hmul_dist : (8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M + ((rho (1 / 11) 12) ^ M) ^ 2) *
          (52 / 100) ^ M =
          8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M * (52 / 100) ^ M +
          ((rho (1 / 11) 12) ^ M) ^ 2 * (52 / 100) ^ M := by ring
      linarith
    have hMr : (0 : ℝ) ≤ M := by positivity
    calc (M : ℝ) * ∑ S ∈ SumSets M, wt q (range M) S
        ≤ (M : ℝ) * (s0 ^ M + (M : ℝ) ^ 2 * 5 / z ^ (M / 15) +
            (M : ℝ) ^ 4 * 17 / z ^ (M / 204) + 8 * ((M : ℝ) ^ 3 * (988 / 1000) ^ M) +
            (98 / 100) ^ M) := mul_le_mul_of_nonneg_left hkey hMr
      _ = _ := by ring

private lemma sumsets_wt_tendsto_case2 :
    Tendsto (fun M : ℕ => (M : ℝ) * ∑ S ∈ SumSets M, wt (1 / 3) (range M) S) atTop (𝓝 0) := by
  set z : ℝ := 101 / 100
  have hz1 : 1 < z := by norm_num [z]
  have hc1 : 1 + (z ^ (1 * 4 + 1) - 1) * (1 / 3 : ℝ) ^ 2 ≤ z ^ 1 := by norm_num [z]
  have hc2 : 1 + (z ^ (1 * 14 + 1) - 1) * (1 / 3 : ℝ) ^ 4 ≤ z ^ 1 := by norm_num [z]
  set s0 : ℝ := (1 - (1 / 3 : ℝ) + (1 / 3) * (4 / 5)) / (4 / 5 : ℝ) ^ ((3 : ℝ) / 10)
  have hs0_nonneg : 0 ≤ s0 := by dsimp [s0]; positivity
  have hs0_lt : s0 < 1 := by
    dsimp [s0]
    rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have hpow : ((1 - (1 / 3 : ℝ) + (1 / 3) * (4 / 5)) ^ 10) <
        ((4 / 5 : ℝ) ^ ((3 : ℝ) / 10)) ^ 10 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow
  have hrho1 : rho (1 / 3) 4 < 176 / 100 :=
    rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  have hrho2 : rho (1 / 13) 14 < 130 / 100 :=
    rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  have hC : ((3 : ℝ) / 10) ^ 3 * (((10 - 3 : ℕ) : ℝ) / 10) ^ (10 - 3) ≤ (55 / 100 : ℝ) ^ 10 := by
    norm_num
  have hT0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := s0)
    (by rw [abs_of_nonneg hs0_nonneg]; exact hs0_lt)
  have hT1 := tail_tendsto 3 20 (by norm_num) z hz1 5 (by norm_num)
  have hT2 := tail_tendsto 5 238 (by norm_num) z hz1 17 (by norm_num)
  have hT3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := (97 / 100 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul 8
  have hT4 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (93 / 100 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsum : Tendsto (fun M : ℕ =>
      (M : ℝ) ^ 1 * s0 ^ M + (M : ℝ) ^ 3 * 5 / z ^ (M / 20) +
      (M : ℝ) ^ 5 * 17 / z ^ (M / 238) + 8 * ((M : ℝ) ^ 4 * (97 / 100) ^ M) +
      (M : ℝ) ^ 1 * (93 / 100) ^ M) atTop (𝓝 0) := by
    simpa using (((hT0.add hT1).add hT2).add hT3).add hT4
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with M
    exact mul_nonneg (Nat.cast_nonneg M)
      (Finset.sum_nonneg fun S _ => wt_nonneg (by norm_num) (by norm_num) _ _)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hs := sumsets_wt_bound (1 / 3) (by norm_num) (by norm_num) M hM 4 14 3 10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 3) (1 / 13) (4 / 5) (55 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hC
    have b1 := bad_card_w (1 / 3) (by norm_num) (by norm_num) M 2 4 1 1 z hz1.le
      (by norm_num) (by norm_num) hc1
    have b2 := bad_card_w (1 / 3) (by norm_num) (by norm_num) M 4 14 1 1 z hz1.le
      (by norm_num) (by norm_num) hc2
    have e1 : 1 * M / (4 * (2 * 2 + 1)) = M / 20 := by omega
    have e2 : 1 * M / (14 * (4 * 4 + 1)) = M / 238 := by omega
    rw [e1] at b1; rw [e2] at b2
    have hch1 : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow M 2
    have hch2 : (M.choose 4 : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow M 4
    have f1 : ∑ S ∈ BadS M 2 4, wt (1 / 3) (range M) S ≤ (M : ℝ) ^ 2 * 5 / z ^ (M / 20) := by
      refine b1.trans ?_; push_cast
      rw [mul_div_assoc']; gcongr
    have f2 : ∑ S ∈ BadS M 4 14, wt (1 / 3) (range M) S ≤ (M : ℝ) ^ 4 * 17 / z ^ (M / 238) := by
      refine b2.trans ?_; push_cast
      rw [mul_div_assoc']; gcongr
    have f3 : 8 * (M : ℝ) ^ 3 * (rho (1 / 3) 4) ^ M * (55 / 100) ^ M ≤
        8 * ((M : ℝ) ^ 3 * (97 / 100) ^ M) := by
      have h0 : 0 ≤ rho (1 / 3) 4 := by unfold rho; positivity
      have h1 : (rho (1 / 3) 4) ^ M * (55 / 100) ^ M ≤ (97 / 100 : ℝ) ^ M := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        linarith
      calc 8 * (M : ℝ) ^ 3 * (rho (1 / 3) 4) ^ M * (55 / 100) ^ M
          = 8 * (M : ℝ) ^ 3 * ((rho (1 / 3) 4) ^ M * (55 / 100) ^ M) := by ring
        _ ≤ 8 * (M : ℝ) ^ 3 * (97 / 100) ^ M := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have f4 : ((rho (1 / 13) 14) ^ M) ^ 2 * (55 / 100) ^ M ≤ (93 / 100 : ℝ) ^ M := by
      have h0 : 0 ≤ rho (1 / 13) 14 := by unfold rho; positivity
      have h1 : (rho (1 / 13) 14) ^ 2 * (55 / 100) ≤ 93 / 100 := by nlinarith
      calc ((rho (1 / 13) 14) ^ M) ^ 2 * (55 / 100) ^ M
          = ((rho (1 / 13) 14) ^ 2 * (55 / 100)) ^ M := by rw [mul_pow]; ring
        _ ≤ (93 / 100 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) h1 M
    have hkey : ∑ S ∈ SumSets M, wt (1 / 3) (range M) S ≤
        s0 ^ M + (M : ℝ) ^ 2 * 5 / z ^ (M / 20) + (M : ℝ) ^ 4 * 17 / z ^ (M / 238) +
        8 * ((M : ℝ) ^ 3 * (97 / 100) ^ M) + (93 / 100) ^ M := by
      have hs0_eq : ((1 - (1 / 3 : ℝ) + (1 / 3) * (4 / 5)) /
          (4 / 5 : ℝ) ^ (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) = s0 := by
        dsimp [s0]
      rw [hs0_eq] at hs
      have hmul_dist : (8 * (M : ℝ) ^ 3 * (rho (1 / 3) 4) ^ M + ((rho (1 / 13) 14) ^ M) ^ 2) *
          (55 / 100) ^ M =
          8 * (M : ℝ) ^ 3 * (rho (1 / 3) 4) ^ M * (55 / 100) ^ M +
          ((rho (1 / 13) 14) ^ M) ^ 2 * (55 / 100) ^ M := by ring
      linarith
    have hMr : (0 : ℝ) ≤ M := by positivity
    calc (M : ℝ) * ∑ S ∈ SumSets M, wt (1 / 3) (range M) S
        ≤ (M : ℝ) * (s0 ^ M + (M : ℝ) ^ 2 * 5 / z ^ (M / 20) +
            (M : ℝ) ^ 4 * 17 / z ^ (M / 238) + 8 * ((M : ℝ) ^ 3 * (97 / 100) ^ M) +
            (93 / 100) ^ M) := mul_le_mul_of_nonneg_left hkey hMr
      _ = _ := by ring

private lemma sumsets_wt_tendsto_base (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun M : ℕ => (M : ℝ) * ∑ S ∈ SumSets M, wt ((b / 2 : ℕ) / (b : ℝ)) (range M) S)
      atTop (𝓝 0) := by
  by_cases hb3 : b = 3
  · subst hb3
    have hq : ((3 / 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    simpa only [hq] using sumsets_wt_tendsto_case2
  · apply sumsets_wt_tendsto_case1
    · have h25 : 2 * b ≤ 5 * (b / 2) := by omega
      have h25R : (2 : ℝ) * (b : ℝ) ≤ 5 * ((b / 2 : ℕ) : ℝ) := by exact_mod_cast h25
      have hb0 : (0 : ℝ) < b := by positivity
      rw [div_le_div_iff₀ (by norm_num) hb0]
      linarith
    · have h12 : 2 * (b / 2) ≤ b := by omega
      have h12R : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h12
      have hb0 : (0 : ℝ) < b := by positivity
      rw [div_le_div_iff₀ hb0 (by norm_num)]
      linarith

/-! ### Part 2: Base-`b` digit arithmetic and lunar multiplication -/

private def Db (b n p : ℕ) : ℕ := n / b ^ p % b

private lemma Db_lt {b : ℕ} (hb : 2 ≤ b) (n p : ℕ) : Db b n p < b :=
  Nat.mod_lt _ (by omega)

private lemma getD_eq_b {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) :
    (Nat.digits b n).getD i 0 = Db b n i :=
  Nat.getD_digits n i hb

private lemma Db_div (b n k j : ℕ) : Db b (n / b ^ k) j = Db b n (j + k) := by
  unfold Db; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

private lemma Db_mod {b : ℕ} (_hb : 2 ≤ b) (n k j : ℕ) (h : j < k) :
    Db b (n % b ^ k) j = Db b n j := by
  unfold Db
  have e : b ^ k = b ^ j * b ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))

private lemma Db_zero (b n : ℕ) : Db b n 0 = n % b := by simp [Db]

private lemma Db_succ (b n p : ℕ) : Db b n (p + 1) = Db b (n / b) p := by
  rw [show n / b = n / b ^ 1 by simp, Db_div]

private lemma Db_eq_zero {b n M p : ℕ} (hb : 2 ≤ b) (hn : n < b ^ M) (hp : M ≤ p) :
    Db b n p = 0 := by
  unfold Db
  have : n < b ^ p := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hp)
  rw [Nat.div_eq_of_lt this]
  simp

private lemma ext_Db {b : ℕ} (hb : 2 ≤ b) {x y : ℕ} (h : ∀ p, Db b x p = Db b y p) : x = y := by
  induction hs : x + y using Nat.strong_induction_on generalizing x y with
  | _ s ih =>
    by_cases h0 : x = 0 ∧ y = 0
    · omega
    · have h1 := h 0
      rw [Db_zero, Db_zero] at h1
      have hlt : x / b + y / b < x + y := by
        have hx : x / b ≤ x := Nat.div_le_self x b
        have hy : y / b ≤ y := Nat.div_le_self y b
        by_cases hx0 : x = 0
        · have hypos : 0 < y := by omega
          have : y / b < y := Nat.div_lt_self hypos (by omega)
          omega
        · have : x / b < x := Nat.div_lt_self (by omega) (by omega)
          omega
      have h2 : x / b = y / b := by
        refine ih (x / b + y / b) (by omega) (fun p => ?_) rfl
        rw [← Db_succ, ← Db_succ]; exact h _
      rw [← Nat.div_add_mod x b, ← Nat.div_add_mod y b, h1, h2]

private lemma Db_add {b : ℕ} (hb : 2 ≤ b) (c X : ℕ) (hc : c < b) (p : ℕ) :
    Db b (c + b * X) p = if p = 0 then c else Db b X (p - 1) := by
  cases p with
  | zero =>
    simp only [Db_zero, ↓reduceIte]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  | succ p =>
    rw [Db_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

private lemma Db_sum {b : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ) (hc : ∀ k, c k < b) (L p : ℕ) :
    Db b (∑ k ∈ range L, c k * b ^ k) p = if p < L then c p else 0 := by
  induction L generalizing c p with
  | zero => simp [Db]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have : ∑ k ∈ range L, c (k + 1) * b ^ (k + 1) + c 0 * b ^ 0 =
        c 0 + b * ∑ k ∈ range L, c (k + 1) * b ^ k := by
      rw [Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [this, Db_add hb _ _ (hc 0)]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · omega
    · rw [ih (fun k => c (k + 1)) (fun k => hc _), if_pos (by omega)]
      congr 1; omega
    · rw [ih (fun k => c (k + 1)) (fun k => hc _), if_neg (by omega)]

private lemma lunarDigitBase_lt {b : ℕ} (hb : 2 ≤ b) (r s k : ℕ) :
    lunarDigitBase b r s k < b := by
  unfold lunarDigitBase
  have : (Finset.range (k + 1)).sup (fun i =>
      min ((Nat.digits b r).getD i 0) ((Nat.digits b s).getD (k - i) 0)) ≤ b - 1 := by
    apply Finset.sup_le
    intro i _
    rw [getD_eq_b hb]
    have := Db_lt hb r i
    omega
  omega

private lemma Db_eq_zero_of_log {b r i : ℕ} (hb : 2 ≤ b) (h : Nat.log b r < i) :
    Db b r i = 0 := by
  have : r < b ^ (Nat.log b r + 1) := Nat.lt_pow_succ_log_self (by omega) r
  exact Db_eq_zero hb this (by omega)

private lemma lunarDigitBase_eq_zero {b : ℕ} (hb : 2 ≤ b) (r s k : ℕ)
    (hk : Nat.log b r + Nat.log b s + 2 ≤ k) : lunarDigitBase b r s k = 0 := by
  unfold lunarDigitBase
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  rw [getD_eq_b hb, getD_eq_b hb]
  by_cases h : Nat.log b r < i
  · rw [Db_eq_zero_of_log hb h]; simp
  · rw [Db_eq_zero_of_log hb (show Nat.log b s < k - i by omega)]; simp

private lemma Db_mul {b : ℕ} (hb : 2 ≤ b) (r s p : ℕ) :
    Db b (lunarMulBase b r s) p = lunarDigitBase b r s p := by
  unfold lunarMulBase
  rw [Db_sum hb _ (lunarDigitBase_lt hb r s)]
  split_ifs with h
  · rfl
  · rw [lunarDigitBase_eq_zero hb]; omega

private lemma ge_lunarDigitBase {b : ℕ} (hb : 2 ≤ b) (r s p t : ℕ) (ht : 1 ≤ t) :
    t ≤ lunarDigitBase b r s p ↔ ∃ i j, i + j = p ∧ t ≤ Db b r i ∧ t ≤ Db b s j := by
  unfold lunarDigitBase
  rw [Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega)]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [getD_eq_b hb, getD_eq_b hb, le_min_iff] at h
    exact ⟨i, p - i, by rw [mem_range] at hi; omega, h.1, h.2⟩
  · rintro ⟨i, j, hij, h1, h2⟩
    refine ⟨i, mem_range.2 (by omega), ?_⟩
    rw [getD_eq_b hb, getD_eq_b hb, le_min_iff]
    exact ⟨h1, by rw [show p - i = j by omega]; exact h2⟩

private lemma char_mul_b {b : ℕ} (hb : 2 ≤ b) (r s t : ℕ) (ht : 1 ≤ t) (p : ℕ) :
    t ≤ Db b (lunarMulBase b r s) p ↔ ∃ i j, i + j = p ∧ t ≤ Db b r i ∧ t ≤ Db b s j := by
  rw [Db_mul hb]; exact ge_lunarDigitBase hb r s p t ht

private lemma Db_unit_mul_b {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    Db b ((b - 1) * b) i = if i = 1 then b - 1 else 0 := by
  have h1 : (b - 1) * b = 0 + b * (b - 1) := by ring
  rw [h1, Db_add hb 0 (b - 1) (by omega) i]
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Db_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [if_neg (by omega)]
      exact Db_eq_zero hb (M := 1) (by simpa using (by omega : b - 1 < b)) (by omega)

private lemma lunarMulBase_shift {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    lunarMulBase b ((b - 1) * b) m = b * m := by
  apply ext_Db hb
  intro p
  rw [Db_mul hb]
  have hb_m : Db b (b * m) p = if p = 0 then 0 else Db b m (p - 1) := by
    have := Db_add hb 0 m (by omega) p; simpa using this
  rw [hb_m]
  apply le_antisymm
  · unfold lunarDigitBase
    apply Finset.sup_le
    intro i hi
    rw [mem_range] at hi
    rw [getD_eq_b hb, getD_eq_b hb, Db_unit_mul_b hb]
    split_ifs with h1 h2
    · omega
    · subst h1; exact min_le_right _ _
    · simp
    · simp
  · split_ifs with h0
    · exact Nat.zero_le _
    · unfold lunarDigitBase
      have hle := Finset.le_sup (f := fun i =>
        min ((Nat.digits b ((b - 1) * b)).getD i 0) ((Nat.digits b m).getD (p - i) 0))
        (mem_range.2 (show 1 < p + 1 by omega))
      rw [getD_eq_b hb, getD_eq_b hb, Db_unit_mul_b hb, if_pos rfl] at hle
      have := Db_lt hb m (p - 1)
      refine le_trans ?_ hle
      omega

private lemma lunarMulBase_const {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) (hm : m < b)
    (hmax : ∀ p, Db b n p ≤ m) : lunarMulBase b m n = n := by
  apply ext_Db hb
  intro p
  rw [Db_mul hb]
  have hDm : ∀ i, Db b m i = if i = 0 then m else 0 := by
    intro i
    cases i with
    | zero => simp [Db_zero, Nat.mod_eq_of_lt hm]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact Db_eq_zero hb (M := 1) (by simpa using hm) (by omega)
  apply le_antisymm
  · unfold lunarDigitBase
    apply Finset.sup_le
    intro i _
    rw [getD_eq_b hb, getD_eq_b hb, hDm]
    split_ifs with hi
    · subst hi; simp
    · simp
  · unfold lunarDigitBase
    have hle := Finset.le_sup (f := fun i =>
      min ((Nat.digits b m).getD i 0) ((Nat.digits b n).getD (p - i) 0))
      (mem_range.2 (Nat.succ_pos p))
    rw [getD_eq_b hb, getD_eq_b hb, hDm, if_pos rfl, Nat.sub_zero] at hle
    have := hmax p
    exact le_trans (by omega) hle

/-! ### Part 3: Necessary conditions for base-`b` lunar primes -/

private theorem necessary_conditions (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hp : IsLunarPrimeBase b n) :
    (b - 1) ∈ Nat.digits b n ∧ (b ^ 2 ≤ n → n % b ≠ 0) := by
  obtain ⟨hn1, hnb1, hfac⟩ := hp
  constructor
  · by_cases hn0 : n = 0
    · exfalso
      subst hn0
      have h0 := hfac 0 (mem_range.2 (by omega)) 0 (mem_range.2 (by omega))
        (by
          apply ext_Db hb; intro p; rw [Db_mul hb]
          simp only [Db, Nat.zero_div, Nat.zero_mod]
          unfold lunarDigitBase; apply Nat.eq_zero_of_le_zero
          apply Finset.sup_le; intro i _; simp)
      omega
    · by_contra hmem
      have hle : ∀ p, Db b n p ≤ b - 2 := by
        intro p
        have hlt := Db_lt hb n p
        by_contra hge
        have heq : Db b n p = b - 1 := by omega
        have hp_lt : p < (Nat.digits b n).length := by
          by_contra hge_len
          have hget : (Nat.digits b n).getD p 0 = 0 := List.getD_eq_default _ _ (by omega)
          rw [getD_eq_b hb] at hget
          omega
        have hget : (Nat.digits b n)[p]'hp_lt = b - 1 := by
          rw [← List.getD_eq_getElem _ 0 hp_lt, getD_eq_b hb, heq]
        exact hmem (hget ▸ List.getElem_mem hp_lt)
      have hb3 : 3 ≤ b := by
        have hpos : 0 < n := by omega
        have htop := hle (Nat.log b n)
        have htop_pos : 1 ≤ Db b n (Nat.log b n) := by
          unfold Db
          have h1 : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn0
          have h2 : n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self (by omega) n
          have h3 : 1 ≤ n / b ^ Nat.log b n := Nat.div_pos h1 (by positivity)
          have h4 : n / b ^ Nat.log b n < b := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact h2
          rw [Nat.mod_eq_of_lt h4]; exact h3
        omega
      have hmul := lunarMulBase_const hb (b - 2) n (by omega) hle
      have hbn : b - 2 < b * n + 1 := by
        have h1 : b ≤ b * n := Nat.le_mul_of_pos_right b (by omega)
        omega
      have hnn : n < b * n + 1 := by nlinarith
      have := hfac (b - 2) (mem_range.2 hbn) n (mem_range.2 hnn) hmul
      omega
  · intro hge hmod
    have hmul : lunarMulBase b ((b - 1) * b) (n / b) = n := by
      rw [lunarMulBase_shift hb, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    have hr_lt : (b - 1) * b < b * n + 1 := by
      zify [(by omega : 1 ≤ b)] at hge ⊢; nlinarith
    have hs_lt : n / b < b * n + 1 := by
      have : n / b ≤ n := Nat.div_le_self n b
      nlinarith
    have hres := hfac ((b - 1) * b) (mem_range.2 hr_lt) (n / b) (mem_range.2 hs_lt) hmul
    have hnb : b ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    rcases hres with h1 | h2
    · zify [(by omega : 1 ≤ b)] at h1; nlinarith
    · omega

/-! ### Part 4: Counting and block bounds in arbitrary base `b >= 2` -/

private lemma count_chunks (B : ℕ) (hB : 0 < B) (L : ℕ) :
    ∀ (G : ℕ → Finset ℕ) (c : ℕ), (∀ m, (G m).card ≤ c) →
    ((range (B ^ L)).filter (fun n => ∀ m < L, n / B ^ m % B ∈ G m)).card ≤ c ^ L := by
  induction L with
  | zero =>
    intro G c _
    simp only [pow_zero]
    exact (card_filter_le _ _).trans (by simp)
  | succ L ih =>
    intro G c hG
    have hsub := ih (fun m => G (m + 1)) c (fun m => hG _)
    calc _ ≤ (G 0 ×ˢ (range (B ^ L)).filter (fun n => ∀ m < L, n / B ^ m % B ∈ G (m + 1))).card := by
          apply Finset.card_le_card_of_injOn (fun n => (n % B, n / B))
          · intro n hn
            simp only [mem_coe, mem_filter, mem_range, mem_product] at hn ⊢
            obtain ⟨hn1, hn2⟩ := hn
            refine ⟨by simpa using hn2 0 (by omega), ?_, ?_⟩
            · rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact hn1
            · intro m hm
              have := hn2 (m + 1) (by omega)
              rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact this
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            rw [← Nat.mod_add_div x B, ← Nat.mod_add_div y B, hxy.1, hxy.2]
      _ = (G 0).card * _ := card_product _ _
      _ ≤ c * c ^ L := Nat.mul_le_mul (hG 0) hsub
      _ = c ^ (L + 1) := by ring

private lemma card_split_b (b : ℕ) (hb : 2 ≤ b) (M k : ℕ) (hk : k ≤ M)
    (Q P1 P2 : ℕ → Prop) [DecidablePred Q] [DecidablePred P1] [DecidablePred P2]
    (h : ∀ n < b ^ M, Q n → P1 (n % b ^ k) ∧ P2 (n / b ^ k)) :
    ((range (b ^ M)).filter Q).card ≤
      ((range (b ^ k)).filter P1).card * ((range (b ^ (M - k))).filter P2).card := by
  have hb0 : 0 < b := by omega
  rw [← card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n % b ^ k, n / b ^ k))
  · intro n hn
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hn ⊢
    obtain ⟨h1, h2⟩ := h n hn.1 hn.2
    refine ⟨⟨Nat.mod_lt _ (by positivity), h1⟩, ⟨?_, h2⟩⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact hn.1
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.mod_add_div x (b ^ k), ← Nat.mod_add_div y (b ^ k), hxy.1, hxy.2]

private lemma count_no_top (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    ((range (b ^ M)).filter (fun n => ∀ p < M, Db b n p ≠ b - 1)).card ≤ (b - 1) ^ M := by
  have hcard : ((range b).erase (b - 1)).card = b - 1 := by
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range]
  have := count_chunks b (by omega) M (fun _ => (range b).erase (b - 1)) (b - 1) (fun _ => hcard.le)
  refine le_trans (Finset.card_le_card ?_) this
  intro n hn
  simp only [mem_filter, mem_range, mem_erase] at hn ⊢
  exact ⟨hn.1, fun m hm => ⟨hn.2 m hm, Nat.mod_lt _ (by omega)⟩⟩

private def Tb (b M n : ℕ) : Finset ℕ := (range M).filter (fun p => b - b / 2 ≤ Db b n p)

private lemma mem_Tb {b M n p : ℕ} : p ∈ Tb b M n ↔ p < M ∧ b - b / 2 ≤ Db b n p := by
  simp [Tb]

private lemma count_fiber_b_nat (b : ℕ) (hb : 2 ≤ b) :
    ∀ (M : ℕ) (S : Finset ℕ), S ⊆ range M →
    ((range (b ^ M)).filter (fun n => Tb b M n = S)).card ≤
      (b / 2) ^ S.card * (b - b / 2) ^ (M - S.card) := by
  intro M
  induction M with
  | zero =>
    intro S hS
    have hSe : S = ∅ := subset_empty.1 (by simpa using hS)
    subst hSe
    simp only [pow_zero, card_empty, Nat.sub_zero, mul_one]
    exact (card_filter_le _ _).trans (by simp)
  | succ M ih =>
    intro S hS
    let t := b - b / 2
    let S' : Finset ℕ := (S.erase 0).image (· - 1)
    have hS' : S' ⊆ range M := by
      intro x hx
      simp only [S', mem_image, mem_erase] at hx
      obtain ⟨y, ⟨hy0, hyS⟩, rfl⟩ := hx
      have hyM : y < M + 1 := mem_range.1 (hS hyS)
      exact mem_range.2 (by omega)
    have hcardS' : S'.card = (S.erase 0).card := by
      refine card_image_of_injOn fun x hx y hy hxy => ?_
      simp only [mem_coe, mem_erase] at hx hy
      omega
    let G0 : Finset ℕ := (range b).filter (fun d => t ≤ d ↔ 0 ∈ S)
    have hsub : ((range (b ^ (M + 1))).filter (fun n => Tb b (M + 1) n = S)).card ≤
        (G0 ×ˢ ((range (b ^ M)).filter (fun m => Tb b M m = S'))).card := by
      apply Finset.card_le_card_of_injOn (fun n => (n % b, n / b))
      · intro n hn
        simp only [mem_coe, G0, mem_filter, mem_range, mem_product] at hn ⊢
        obtain ⟨hn1, hn2⟩ := hn
        refine ⟨⟨Nat.mod_lt _ (by omega), ?_⟩, ?_, ?_⟩
        · rw [← hn2, mem_Tb, Db_zero]
          simp [t]
        · rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hn1
        · ext p
          simp only [mem_Tb, S', mem_image, mem_erase]
          rw [← Db_succ]
          constructor
          · rintro ⟨hpM, hdp⟩
            refine ⟨p + 1, ⟨by omega, ?_⟩, by omega⟩
            rw [← hn2, mem_Tb]
            exact ⟨by omega, hdp⟩
          · rintro ⟨y, ⟨hy0, hyS⟩, rfl⟩
            rw [← hn2, mem_Tb] at hyS
            refine ⟨by omega, ?_⟩
            simpa [show y - 1 + 1 = y by omega] using hyS.2
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        rw [← Nat.mod_add_div x b, ← Nat.mod_add_div y b, hxy.1, hxy.2]
    rw [card_product] at hsub
    have hih := ih S' hS'
    have hSM : S.card ≤ M + 1 := by simpa [card_range] using card_le_card hS
    by_cases h0 : 0 ∈ S
    · have hG0 : G0.card = b / 2 := by
        have heq : G0 = Finset.Ico (b - b / 2) b := by
          ext d; simp only [G0, mem_filter, mem_range, mem_Ico, h0, iff_true, t]; omega
        rw [heq, Nat.card_Ico]; omega
      have hSc : S'.card + 1 = S.card := by
        rw [hcardS', card_erase_add_one h0]
      calc _ ≤ G0.card * ((range (b ^ M)).filter (fun m => Tb b M m = S')).card := hsub
        _ ≤ (b / 2) * ((b / 2) ^ S'.card * (b - b / 2) ^ (M - S'.card)) :=
          Nat.mul_le_mul hG0.le hih
        _ = (b / 2) ^ S.card * (b - b / 2) ^ (M + 1 - S.card) := by
          rw [show S.card = S'.card + 1 by omega, show M + 1 - (S'.card + 1) = M - S'.card by omega,
            pow_succ]; ring
    · have hG0 : G0.card = b - b / 2 := by
        have heq : G0 = range (b - b / 2) := by
          ext d; simp only [G0, mem_filter, mem_range, h0, iff_false, not_le, t]; omega
        rw [heq, card_range]
      have hSc : S'.card = S.card := by
        rw [hcardS', erase_eq_of_notMem h0]
      have hS'M : S'.card ≤ M := by simpa [card_range] using card_le_card hS'
      calc _ ≤ G0.card * ((range (b ^ M)).filter (fun m => Tb b M m = S')).card := hsub
        _ ≤ (b - b / 2) * ((b / 2) ^ S'.card * (b - b / 2) ^ (M - S'.card)) :=
          Nat.mul_le_mul hG0.le hih
        _ = (b / 2) ^ S.card * (b - b / 2) ^ (M + 1 - S.card) := by
          rw [hSc, show M + 1 - S.card = (M - S.card) + 1 by omega, pow_succ]; ring

private lemma count_fiber_b (b : ℕ) (hb : 2 ≤ b) (M : ℕ) (S : Finset ℕ) :
    (((range (b ^ M)).filter (fun n => Tb b M n = S)).card : ℝ) ≤
      if S ⊆ range M then (b : ℝ) ^ M * wt ((b / 2 : ℕ) / (b : ℝ)) (range M) S else 0 := by
  split_ifs with hS
  · have hnat := count_fiber_b_nat b hb M S hS
    have hR : (((range (b ^ M)).filter (fun n => Tb b M n = S)).card : ℝ) ≤
        ((b / 2 : ℕ) : ℝ) ^ S.card * ((b - b / 2 : ℕ) : ℝ) ^ (M - S.card) := by
      exact_mod_cast hnat
    refine hR.trans (le_of_eq ?_)
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hSM : S.card ≤ M := by simpa [card_range] using card_le_card hS
    have h1q : (1 : ℝ) - ((b / 2 : ℕ) : ℝ) / (b : ℝ) = ((b - b / 2 : ℕ) : ℝ) / (b : ℝ) := by
      have hle : b / 2 ≤ b := Nat.div_le_self b 2
      rw [Nat.cast_sub hle]; field_simp
    unfold wt
    rw [card_range, h1q, div_pow, div_pow]
    have hpow : (b : ℝ) ^ S.card * (b : ℝ) ^ (M - S.card) = (b : ℝ) ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hSM]
    field_simp
    rw [mul_assoc, hpow]
  · have hemp : (range (b ^ M)).filter (fun n => Tb b M n = S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro n _ hEq
      apply hS
      rw [← hEq]
      exact filter_subset _ _
    simp [hemp]

private lemma count_small_b (b : ℕ) (hb : 2 ≤ b) (d : ℕ) :
    ((range (b ^ d)).filter (fun x => ∀ j < d, Db b x j < b - b / 2)).card ≤ (b - b / 2) ^ d := by
  have := count_chunks b (by omega) d (fun _ => range (b - b / 2)) (b - b / 2) (fun _ => by simp)
  refine le_trans (Finset.card_le_card ?_) this
  intro n hn
  simp only [mem_filter, mem_range] at hn ⊢
  exact ⟨hn.1, hn.2⟩

private def Ppb (b M d n : ℕ) : Prop :=
  ∀ p < M, b - b / 2 ≤ Db b n p → p + d < M ∧ 1 ≤ Db b n (p + d)

private def Pmb (b M d n : ℕ) : Prop :=
  ∀ p < M, b - b / 2 ≤ Db b n p → d ≤ p ∧ 1 ≤ Db b n (p - d)

open Classical in
private lemma Ppb_small (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : d ≤ M) :
    ((range (b ^ M)).filter (Ppb b M d)).card ≤ b ^ (M - d) * (b - b / 2) ^ d := by
  have h := card_split_b b hb M (M - d) (by omega) (Ppb b M d) (fun _ => True)
    (fun y => ∀ j < d, Db b y j < b - b / 2) ?_
  · refine h.trans (Nat.mul_le_mul ?_ ?_)
    · exact (card_filter_le _ _).trans (by simp)
    · rw [show M - (M - d) = d by omega]; exact count_small_b b hb d
  · intro n _ hP
    refine ⟨trivial, fun j hj => ?_⟩
    rw [Db_div]
    by_contra hc
    have := (hP (j + (M - d)) (by omega) (by omega)).1
    omega

open Classical in
private lemma Pmb_small (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : d ≤ M) :
    ((range (b ^ M)).filter (Pmb b M d)).card ≤ (b - b / 2) ^ d * b ^ (M - d) := by
  have h := card_split_b b hb M d hd (Pmb b M d) (fun y => ∀ j < d, Db b y j < b - b / 2)
    (fun _ => True) ?_
  · refine h.trans (Nat.mul_le_mul ?_ ?_)
    · exact count_small_b b hb d
    · exact (card_filter_le _ _).trans (by simp)
  · intro n hn hP
    refine ⟨fun j hj => ?_, trivial⟩
    rw [Db_mod hb _ _ _ hj]
    by_contra hc
    have := (hP j (by omega) (by omega)).1
    omega

private lemma count_block_b (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (c : ℕ)
    (hc : ((range b ×ˢ range b).filter (fun x => P x.1 x.2)).card ≤ c) :
    ((range (b ^ (d + 1))).filter (fun x => P (Db b x 0) (Db b x d))).card ≤ c * b ^ (d - 1) := by
  have hb0 : 0 < b := by omega
  have hbd : b * b ^ (d - 1) = b ^ d := by rw [← pow_succ']; congr 1; omega
  calc _ ≤ (((range b ×ˢ range b).filter (fun x => P x.1 x.2)) ×ˢ range (b ^ (d - 1))).card := by
        apply Finset.card_le_card_of_injOn (fun x => ((x % b, x / b ^ d), x / b % b ^ (d - 1)))
        · intro x hx
          simp only [mem_coe, mem_filter, mem_range, mem_product] at hx ⊢
          have htop : x / b ^ d < b := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx.1
          have hD0 : Db b x 0 = x % b := Db_zero b x
          have hDd : Db b x d = x / b ^ d := by unfold Db; exact Nat.mod_eq_of_lt htop
          rw [hD0, hDd] at hx
          exact ⟨⟨⟨Nat.mod_lt _ hb0, htop⟩, hx.2⟩, Nat.mod_lt _ (by positivity)⟩
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
          have e : ∀ z, z = z % b + b * (z / b % b ^ (d - 1) + b ^ (d - 1) * (z / b ^ d)) := by
            intro z
            have e1 : z / b / b ^ (d - 1) = z / b ^ d := by
              rw [Nat.div_div_eq_div_mul, hbd]
            rw [← e1, Nat.mod_add_div, Nat.mod_add_div]
          rw [e x, e y, h1, h2, h3]
    _ = _ := by rw [card_product, card_range]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private lemma chunk_Db {b : ℕ} (hb : 2 ≤ b) (y w m j : ℕ) (hj : j < w) :
    Db b (y / (b ^ w) ^ m % b ^ w) j = Db b y (j + w * m) := by
  rw [Db_mod hb _ _ _ hj, ← pow_mul, Db_div]

private lemma blocks_gen_b (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : 1 ≤ d)
    (Q : ℕ → Prop) [DecidablePred Q] (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hP : ((range b ×ˢ range b).filter (fun x => P x.1 x.2)).card ≤ b ^ 2 - b / 2)
    (hQ : ∀ n < b ^ M, Q n → ∀ m, (d + 1) * (m + 1) ≤ M →
      P (Db b n ((d + 1) * m)) (Db b n (d + (d + 1) * m))) :
    (b ^ 2) ^ (M / (d + 1)) * ((range (b ^ M)).filter Q).card ≤
      (b ^ 2 - b / 2) ^ (M / (d + 1)) * b ^ M := by
  have hb0 : 0 < b := by omega
  set w := d + 1 with hw
  set K := M / w with hK
  have hkM : w * K ≤ M := Nat.mul_div_le M w
  set G := (range (b ^ w)).filter (fun x => P (Db b x 0) (Db b x d)) with hG
  have hGc : G.card ≤ (b ^ 2 - b / 2) * b ^ (d - 1) := count_block_b b hb d hd P _ hP
  have h := card_split_b b hb M (w * K) hkM Q
    (fun x => ∀ m < K, x / (b ^ w) ^ m % b ^ w ∈ G) (fun _ => True) ?_
  · have h1 : ((range (b ^ (w * K))).filter
        (fun x => ∀ m < K, x / (b ^ w) ^ m % b ^ w ∈ G)).card ≤
        ((b ^ 2 - b / 2) * b ^ (d - 1)) ^ K := by
      rw [pow_mul]
      exact count_chunks (b ^ w) (by positivity) K (fun _ => G) _ (fun _ => hGc)
    have h2 : ((range (b ^ (M - w * K))).filter (fun _ => True)).card ≤ b ^ (M - w * K) :=
      (card_filter_le _ _).trans (by simp)
    have h3 := h.trans (Nat.mul_le_mul h1 h2)
    calc (b ^ 2) ^ K * ((range (b ^ M)).filter Q).card
        ≤ (b ^ 2) ^ K * (((b ^ 2 - b / 2) * b ^ (d - 1)) ^ K * b ^ (M - w * K)) :=
          Nat.mul_le_mul_left _ h3
      _ = (b ^ 2 - b / 2) ^ K * b ^ M := by
        have e1 : b ^ 2 * ((b ^ 2 - b / 2) * b ^ (d - 1)) = (b ^ 2 - b / 2) * b ^ w := by
          rw [hw, show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
        rw [← mul_assoc, ← mul_pow, e1, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hkM]
  · intro n hn hQn
    refine ⟨fun m hm => ?_, trivial⟩
    have hmK : w * (m + 1) ≤ w * K := Nat.mul_le_mul_left _ hm
    have hm1 : w * (m + 1) = w * m + w := by ring
    rw [hG, mem_filter]
    refine ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [chunk_Db hb _ _ _ _ (by omega), chunk_Db hb _ _ _ _ (by omega),
      Db_mod hb _ _ _ (by omega), Db_mod hb _ _ _ (by omega)]
    have := hQ n hn hQn m (by omega)
    simpa using this

private lemma hP_plus_b (b : ℕ) (hb : 2 ≤ b) :
    ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => b - b / 2 ≤ x.1 → 1 ≤ x.2)).card ≤
      b ^ 2 - b / 2 := by
  have hcomp : ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => b - b / 2 ≤ x.1 → 1 ≤ x.2)).card +
      ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => ¬ (b - b / 2 ≤ x.1 → 1 ≤ x.2))).card =
      (range b ×ˢ range b).card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => ¬ (b - b / 2 ≤ x.1 → 1 ≤ x.2))) =
      (Finset.Ico (b - b / 2) b) ×ˢ {0} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_range, mem_Ico, mem_singleton]
    omega
  rw [hbad, card_product, Nat.card_Ico, card_singleton, mul_one, card_product, card_range] at hcomp
  rw [sq]
  omega

private lemma hP_minus_b (b : ℕ) (hb : 2 ≤ b) :
    ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => b - b / 2 ≤ x.2 → 1 ≤ x.1)).card ≤
      b ^ 2 - b / 2 := by
  have hcomp : ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => b - b / 2 ≤ x.2 → 1 ≤ x.1)).card +
      ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => ¬ (b - b / 2 ≤ x.2 → 1 ≤ x.1))).card =
      (range b ×ˢ range b).card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : ((range b ×ˢ range b).filter (fun x : ℕ × ℕ => ¬ (b - b / 2 ≤ x.2 → 1 ≤ x.1))) =
      {0} ×ˢ (Finset.Ico (b - b / 2) b) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_range, mem_Ico, mem_singleton]
    omega
  rw [hbad, card_product, Nat.card_Ico, card_singleton, one_mul, card_product, card_range] at hcomp
  rw [sq]
  omega

open Classical in
private lemma Ppb_blocks (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : 1 ≤ d) :
    (b ^ 2) ^ (M / (d + 1)) * ((range (b ^ M)).filter (Ppb b M d)).card ≤
      (b ^ 2 - b / 2) ^ (M / (d + 1)) * b ^ M := by
  refine blocks_gen_b b hb M d hd (Ppb b M d) (fun x y => b - b / 2 ≤ x → 1 ≤ y)
    (hP_plus_b b hb) ?_
  intro n _ hQ m hm ha
  have e : (d + 1) * (m + 1) = (d + 1) * m + (d + 1) := by ring
  have := (hQ ((d + 1) * m) (by omega) ha).2
  rwa [add_comm] at this

open Classical in
private lemma Pmb_blocks (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : 1 ≤ d) :
    (b ^ 2) ^ (M / (d + 1)) * ((range (b ^ M)).filter (Pmb b M d)).card ≤
      (b ^ 2 - b / 2) ^ (M / (d + 1)) * b ^ M := by
  refine blocks_gen_b b hb M d hd (Pmb b M d) (fun x y => b - b / 2 ≤ y → 1 ≤ x)
    (hP_minus_b b hb) ?_
  intro n _ hQ m hm hb'
  have e : (d + 1) * (m + 1) = (d + 1) * m + (d + 1) := by ring
  have := (hQ (d + (d + 1) * m) (by omega) hb').2
  rwa [Nat.add_sub_cancel_left] at this

private lemma pos_lt_b {b M n q : ℕ} (hb : 2 ≤ b) (hn : n < b ^ M) (h : 1 ≤ Db b n q) :
    q < M := by
  by_contra hq
  have := Db_eq_zero hb hn (show M ≤ q by omega)
  omega

private lemma caseB_b (b : ℕ) (hb : 2 ≤ b) (M n r s : ℕ) (hn : n < b ^ M)
    (hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ Db b n p ↔ ∃ i j, i + j = p ∧ t ≤ Db b r i ∧ t ≤ Db b s j)
    (hr : r ≠ b - 1) (h0 : 1 ≤ Db b n 0) (i0 : ℕ) (hi0 : b - 1 ≤ Db b r i0)
    (k0 : ℕ) (hk0 : b - b / 2 ≤ Db b s k0)
    (huniq : ∀ i, b - b / 2 ≤ Db b r i → i = i0) :
    ∃ d ∈ Ico 1 M, Ppb b M d n ∨ Pmb b M d n := by
  have ht1 : 1 ≤ b - b / 2 := by omega
  have hj : ∃ j, j ≠ i0 ∧ 1 ≤ Db b r j := by
    by_contra hall
    push Not at hall
    rcases Nat.eq_zero_or_pos i0 with hz | hz
    · apply hr
      apply ext_Db hb
      intro p
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp; subst hz
        have := Db_lt hb r 0
        have hb1 : Db b (b - 1) 0 = b - 1 := by simp [Db_zero, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
        omega
      · have h1 := hall p (by omega)
        have h2 : Db b (b - 1) p = 0 :=
          Db_eq_zero hb (M := 1) (by simpa using (by omega : b - 1 < b)) (by omega)
        omega
    · obtain ⟨i, j, hij, h1, _⟩ := (hchar 1 le_rfl 0).1 h0
      have := hall i (by omega)
      omega
  obtain ⟨j, hji, hj1⟩ := hj
  have key : ∀ p, b - b / 2 ≤ Db b n p → i0 ≤ p ∧ 1 ≤ Db b n (j + (p - i0)) := by
    intro p hp
    obtain ⟨i, k, hik, h1, h2⟩ := (hchar (b - b / 2) ht1 p).1 hp
    have := huniq i h1
    subst this
    refine ⟨by omega, (hchar 1 le_rfl _).2 ⟨j, k, by omega, hj1, by omega⟩⟩
  have hp0 : b - b / 2 ≤ Db b n (i0 + k0) :=
    (hchar (b - b / 2) ht1 _).2 ⟨i0, k0, rfl, by omega, hk0⟩
  have hq0 := (key _ hp0).2
  have hq0M := pos_lt_b hb hn hq0
  have hp0M := pos_lt_b hb hn (show 1 ≤ Db b n (i0 + k0) by omega)
  rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
  · refine ⟨i0 - j, mem_Ico.2 ⟨by omega, by omega⟩, Or.inr ?_⟩
    intro p _ hp
    obtain ⟨h1, h2⟩ := key p hp
    refine ⟨by omega, ?_⟩
    rw [show p - (i0 - j) = j + (p - i0) by omega]; exact h2
  · refine ⟨j - i0, mem_Ico.2 ⟨by omega, by omega⟩, Or.inl ?_⟩
    intro p _ hp
    obtain ⟨h1, h2⟩ := key p hp
    rw [show p + (j - i0) = j + (p - i0) by omega]
    exact ⟨pos_lt_b hb hn h2, h2⟩

private lemma caseA_b (b : ℕ) (hb : 2 ≤ b) (M n r s : ℕ) (hn : n < b ^ M)
    (hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ Db b n p ↔ ∃ i j, i + j = p ∧ t ≤ Db b r i ∧ t ≤ Db b s j)
    (i0 i1 j0 j1 : ℕ) (hi : i0 ≠ i1) (hj : j0 ≠ j1)
    (hi0 : b - b / 2 ≤ Db b r i0) (hi1 : b - b / 2 ≤ Db b r i1)
    (hj0 : b - b / 2 ≤ Db b s j0) (hj1 : b - b / 2 ≤ Db b s j1) :
    ∃ c < M, ∃ S ∈ SumSets M, Tb b M n = S.image (· + c) := by
  have ht1 : 1 ≤ b - b / 2 := by omega
  have hsum : ∀ i j, b - b / 2 ≤ Db b r i → b - b / 2 ≤ Db b s j →
      i + j < M ∧ b - b / 2 ≤ Db b n (i + j) := by
    intro i j h1 h2
    have := (hchar (b - b / 2) ht1 (i + j)).2 ⟨i, j, rfl, h1, h2⟩
    exact ⟨pos_lt_b hb hn (by omega), this⟩
  set Tr := (range M).filter (fun i => b - b / 2 ≤ Db b r i)
  set Ts := (range M).filter (fun j => b - b / 2 ≤ Db b s j)
  have mTr : ∀ {i}, i ∈ Tr ↔ i < M ∧ b - b / 2 ≤ Db b r i := by intro i; simp [Tr]
  have mTs : ∀ {j}, j ∈ Ts ↔ j < M ∧ b - b / 2 ≤ Db b s j := by intro j; simp [Ts]
  have hTrne : Tr.Nonempty := ⟨i0, mTr.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hi0⟩⟩
  have hTsne : Ts.Nonempty := ⟨j0, mTs.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hj0⟩⟩
  set a0 := Tr.min' hTrne
  set b0 := Ts.min' hTsne
  have haT : a0 ∈ Tr := Tr.min'_mem hTrne
  have hbT : b0 ∈ Ts := Ts.min'_mem hTsne
  have hale : ∀ i ∈ Tr, a0 ≤ i := fun i hi => Tr.min'_le i hi
  have hble : ∀ j ∈ Ts, b0 ≤ j := fun j hj => Ts.min'_le j hj
  set A := Tr.image (· - a0)
  set B := Ts.image (· - b0)
  set S := Finset.image₂ (· + ·) A B
  have hmemS : ∀ x, x ∈ S ↔ ∃ i ∈ Tr, ∃ j ∈ Ts, x = (i - a0) + (j - b0) := by
    intro x
    simp only [S, A, B, mem_image₂, mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  have hab := hsum a0 b0 (mTr.1 haT).2 (mTs.1 hbT).2
  refine ⟨a0 + b0, hab.1, S, ?_, ?_⟩
  · simp only [SumSets, mem_filter, mem_powerset]
    refine ⟨?_, A, B, ?_, ?_, ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨i, hi, j, hj, rfl⟩ := (hmemS x).1 hx
      have := hsum i j (mTr.1 hi).2 (mTs.1 hj).2
      exact mem_range.2 (by omega)
    · exact mem_image.2 ⟨a0, haT, by simp⟩
    · exact mem_image.2 ⟨b0, hbT, by simp⟩
    · have m0 : i0 ∈ Tr := mTr.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hi0⟩
      have m1 : i1 ∈ Tr := mTr.2 ⟨by have := (hsum i1 j0 hi1 hj0).1; omega, hi1⟩
      have := hale _ m0; have := hale _ m1
      exact Finset.one_lt_card.2 ⟨i0 - a0, mem_image.2 ⟨i0, m0, rfl⟩,
        i1 - a0, mem_image.2 ⟨i1, m1, rfl⟩, by omega⟩
    · have m0 : j0 ∈ Ts := mTs.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hj0⟩
      have m1 : j1 ∈ Ts := mTs.2 ⟨by have := (hsum i0 j1 hi0 hj1).1; omega, hj1⟩
      have := hble _ m0; have := hble _ m1
      exact Finset.one_lt_card.2 ⟨j0 - b0, mem_image.2 ⟨j0, m0, rfl⟩,
        j1 - b0, mem_image.2 ⟨j1, m1, rfl⟩, by omega⟩
  · ext p
    rw [mem_Tb, mem_image]
    constructor
    · rintro ⟨hpM, hp⟩
      obtain ⟨i, j, hij, h1, h2⟩ := (hchar (b - b / 2) ht1 p).1 hp
      have hiT : i ∈ Tr := mTr.2 ⟨by omega, h1⟩
      have hjT : j ∈ Ts := mTs.2 ⟨by omega, h2⟩
      have := hale i hiT; have := hble j hjT
      exact ⟨(i - a0) + (j - b0), (hmemS _).2 ⟨i, hiT, j, hjT, rfl⟩, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, j, hj, rfl⟩ := (hmemS x).1 hx
      have := hale i hi; have := hble j hj
      have h := hsum i j (mTr.1 hi).2 (mTs.1 hj).2
      rw [show i - a0 + (j - b0) + (a0 + b0) = i + j by omega]
      exact h

private lemma comp_bad_b (b : ℕ) (hb : 2 ≤ b) (M n r s : ℕ) (hn : n < b ^ M)
    (hrs : lunarMulBase b r s = n) (hr : r ≠ b - 1) (hs : s ≠ b - 1) (h0 : n % b ≠ 0) :
    (∀ p < M, Db b n p ≠ b - 1) ∨
    (∃ c < M, ∃ S ∈ SumSets M, Tb b M n = S.image (· + c)) ∨
    (∃ d ∈ Ico 1 M, Ppb b M d n ∨ Pmb b M d n) := by
  have hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ Db b n p ↔ ∃ i j, i + j = p ∧ t ≤ Db b r i ∧ t ≤ Db b s j := by
    intro t ht p; rw [← hrs]; exact char_mul_b hb r s t ht p
  have hchar' : ∀ t, 1 ≤ t → ∀ p, t ≤ Db b n p ↔ ∃ i j, i + j = p ∧ t ≤ Db b s i ∧ t ≤ Db b r j := by
    intro t ht p
    rw [hchar t ht p]
    exact ⟨fun ⟨i, j, h, h1, h2⟩ => ⟨j, i, by omega, h2, h1⟩,
           fun ⟨i, j, h, h1, h2⟩ => ⟨j, i, by omega, h2, h1⟩⟩
  have hD0 : 1 ≤ Db b n 0 := by rw [Db_zero]; omega
  by_cases htop : ∀ p < M, Db b n p ≠ b - 1
  · exact Or.inl htop
  push Not at htop
  obtain ⟨p0, _, hp0⟩ := htop
  obtain ⟨i0, j0, _, hi0, hj0⟩ := (hchar (b - 1) (by omega) p0).1 (by omega)
  right
  by_cases hu : ∀ i, b - b / 2 ≤ Db b r i → i = i0
  · exact Or.inr (caseB_b b hb M n r s hn hchar hr hD0 i0 hi0 j0 (by omega) hu)
  by_cases hv : ∀ j, b - b / 2 ≤ Db b s j → j = j0
  · exact Or.inr (caseB_b b hb M n s r hn hchar' hs hD0 j0 hj0 i0 (by omega) hv)
  push Not at hu hv
  obtain ⟨i1, hi1, hi1'⟩ := hu
  obtain ⟨j1, hj1, hj1'⟩ := hv
  exact Or.inl (caseA_b b hb M n r s hn hchar i0 i1 j0 j1 (Ne.symm hi1') (Ne.symm hj1')
    (by omega) hi1 (by omega) hj1)

/-! ### Part 5: Base-`b` bad-set density and main asymptotic theorems -/

private lemma sqrt_bound_b (b : ℕ) (hb : 2 ≤ b) (M d : ℕ) (hd : 1 ≤ d) (hdM : d < M) (c : ℕ)
    (h1 : c ≤ b ^ (M - d) * (b - b / 2) ^ d)
    (h2 : (b ^ 2) ^ (M / (d + 1)) * c ≤ (b ^ 2 - b / 2) ^ (M / (d + 1)) * b ^ M) :
    (c : ℝ) ≤ (b : ℝ) ^ M * (((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)) ^ (Nat.sqrt M) := by
  set r : ℝ := ((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le (b ^ 2) (b / 2)
  set s := Nat.sqrt M
  by_cases hsd : s ≤ d
  · have h1R : (c : ℝ) ≤ (b : ℝ) ^ M * (((b - b / 2 : ℕ) : ℝ) / (b : ℝ)) ^ d := by
      have h1' : (c : ℝ) ≤ (b : ℝ) ^ (M - d) * ((b - b / 2 : ℕ) : ℝ) ^ d := by exact_mod_cast h1
      refine h1'.trans (le_of_eq ?_)
      have hb0 : (b : ℝ) ≠ 0 := by positivity
      have e : (b : ℝ) ^ M = (b : ℝ) ^ (M - d) * (b : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hdM.le]
      rw [e, div_pow]; field_simp
    refine h1R.trans ?_
    gcongr (b : ℝ) ^ M * ?_
    have hq_le : ((b - b / 2 : ℕ) : ℝ) / (b : ℝ) ≤ r := by
      dsimp [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : (b - b / 2) * b ^ 2 ≤ (b ^ 2 - b / 2) * b := by
        have hle1 : b / 2 ≤ b := Nat.div_le_self b 2
        have hle2 : b / 2 ≤ b ^ 2 := by nlinarith
        have hpos : 1 ≤ b / 2 := by omega
        generalize b / 2 = h at hle1 hle2 hpos ⊢
        zify [hle1, hle2] at *
        have hdiff : (0 : ℤ) ≤ (h : ℤ) * ((b : ℤ) ^ 2 - (b : ℤ)) :=
          mul_nonneg (by omega) (by nlinarith)
        linarith
      exact_mod_cast hnat
    have hq1 : ((b - b / 2 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le b (b / 2)
    calc (((b - b / 2 : ℕ) : ℝ) / (b : ℝ)) ^ d
        ≤ (((b - b / 2 : ℕ) : ℝ) / (b : ℝ)) ^ s := pow_le_pow_of_le_one (by positivity) hq1 hsd
      _ ≤ r ^ s := pow_le_pow_left₀ (by positivity) hq_le s
  · have h2R : (c : ℝ) ≤ (b : ℝ) ^ M * r ^ (M / (d + 1)) := by
      have h2' : ((b ^ 2 : ℕ) : ℝ) ^ (M / (d + 1)) * (c : ℝ) ≤
          ((b ^ 2 - b / 2 : ℕ) : ℝ) ^ (M / (d + 1)) * (b : ℝ) ^ M := by exact_mod_cast h2
      have hpos : (0 : ℝ) < ((b ^ 2 : ℕ) : ℝ) ^ (M / (d + 1)) := by positivity
      dsimp [r]
      rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
      linarith
    refine h2R.trans ?_
    gcongr (b : ℝ) ^ M * ?_
    apply pow_le_pow_of_le_one hr0 hr1
    have hs1 : 0 < s := by omega
    have hss : s * s ≤ M := Nat.sqrt_le M
    calc s ≤ M / s := (Nat.le_div_iff_mul_le hs1).2 hss
      _ ≤ M / (d + 1) := Nat.div_le_div_left (by omega) (by omega)

open Classical in
private noncomputable def BadB (b M : ℕ) : Finset ℕ :=
  (range (b ^ M)).filter (fun n =>
    (∀ p < M, Db b n p ≠ b - 1) ∨
    (∃ c < M, ∃ S ∈ SumSets M, Tb b M n = S.image (· + c)) ∨
    (∃ d ∈ Ico 1 M, Ppb b M d n ∨ Pmb b M d n))

private noncomputable def betaB (b M : ℕ) : ℝ :=
  (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ M +
  (M : ℝ) * ∑ S ∈ SumSets M, wt ((b / 2 : ℕ) / (b : ℝ)) (range M) S +
  2 * (M : ℝ) * (((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)) ^ (Nat.sqrt M)

open Classical in
private lemma badB_beta (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    ((BadB b M).card : ℝ) ≤ betaB b M * (b : ℝ) ^ M := by
  set q : ℝ := ((b / 2 : ℕ) : ℝ) / (b : ℝ)
  set r : ℝ := ((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)
  set F1 := (range (b ^ M)).filter (fun n => ∀ p < M, Db b n p ≠ b - 1)
  set F2 := (range M ×ˢ SumSets M).biUnion
    (fun cs => (range (b ^ M)).filter (fun n => Tb b M n = cs.2.image (· + cs.1)))
  set F3 := (Ico 1 M).biUnion (fun d => (range (b ^ M)).filter (Ppb b M d) ∪
    (range (b ^ M)).filter (Pmb b M d))
  have hsub : BadB b M ⊆ F1 ∪ F2 ∪ F3 := by
    intro n hn
    simp only [BadB, mem_filter, mem_range] at hn
    obtain ⟨hn, h | ⟨c, hc, S, hS, hT⟩ | ⟨d, hd, h⟩⟩ := hn
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_range.2 hn, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2
        ⟨(c, S), mem_product.2 ⟨mem_range.2 hc, hS⟩, mem_filter.2 ⟨mem_range.2 hn, hT⟩⟩))
    · refine mem_union_right _ (mem_biUnion.2 ⟨d, hd, ?_⟩)
      rcases h with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 hn, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 hn, h⟩)
  have c1 : (F1.card : ℝ) ≤ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ M * (b : ℝ) ^ M := by
    have h1 : (F1.card : ℝ) ≤ ((b - 1 : ℕ) : ℝ) ^ M := by exact_mod_cast count_no_top b hb M
    refine h1.trans (le_of_eq ?_)
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp
  have c2 : (F2.card : ℝ) ≤ (M : ℝ) * (∑ S ∈ SumSets M, wt q (range M) S) * (b : ℝ) ^ M := by
    have h1 : (F2.card : ℝ) ≤ ∑ cs ∈ range M ×ˢ SumSets M,
        (((range (b ^ M)).filter (fun n => Tb b M n = cs.2.image (· + cs.1))).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ?_
    have h2 : ∀ cs ∈ range M ×ˢ SumSets M,
        (((range (b ^ M)).filter (fun n => Tb b M n = cs.2.image (· + cs.1))).card : ℝ) ≤
          (b : ℝ) ^ M * wt q (range M) cs.2 := by
      intro cs _
      have hfib := count_fiber_b b hb M (cs.2.image (· + cs.1))
      refine hfib.trans ?_
      split_ifs with hsubS
      · apply le_of_eq
        congr 1
        unfold wt
        rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
      · exact mul_nonneg (by positivity)
          (wt_nonneg (by positivity) (by
            dsimp [q]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.div_le_self b 2) _ _)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
    exact le_of_eq (by ring)
  have c3 : (F3.card : ℝ) ≤ 2 * (M : ℝ) * r ^ (Nat.sqrt M) * (b : ℝ) ^ M := by
    have h1 : (F3.card : ℝ) ≤ ∑ d ∈ Ico 1 M, ((((range (b ^ M)).filter (Ppb b M d)).card : ℝ) +
        (((range (b ^ M)).filter (Pmb b M d)).card : ℝ)) := by
      have : F3.card ≤ ∑ d ∈ Ico 1 M, (((range (b ^ M)).filter (Ppb b M d)).card +
          ((range (b ^ M)).filter (Pmb b M d)).card) :=
        card_biUnion_le.trans (Finset.sum_le_sum fun d _ => card_union_le _ _)
      exact_mod_cast this
    refine h1.trans ?_
    have h2 : ∀ d ∈ Ico 1 M,
        ((((range (b ^ M)).filter (Ppb b M d)).card : ℝ) +
          (((range (b ^ M)).filter (Pmb b M d)).card : ℝ)) ≤
        2 * ((b : ℝ) ^ M * r ^ (Nat.sqrt M)) := by
      intro d hd
      rw [mem_Ico] at hd
      have a1 := sqrt_bound_b b hb M d hd.1 hd.2 _ (Ppb_small b hb M d hd.2.le)
        (Ppb_blocks b hb M d hd.1)
      have a2 := sqrt_bound_b b hb M d hd.1 hd.2 _
        (by rw [mul_comm]; exact Pmb_small b hb M d hd.2.le) (Pmb_blocks b hb M d hd.1)
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
    have hpos : (0 : ℝ) ≤ (b : ℝ) ^ M * r ^ (Nat.sqrt M) := by positivity
    nlinarith
  have htot : ((BadB b M).card : ℝ) ≤ (F1.card : ℝ) + F2.card + F3.card := by
    have hle := (card_le_card hsub).trans
      ((card_union_le (F1 ∪ F2) F3).trans (Nat.add_le_add_right (card_union_le F1 F2) _))
    exact_mod_cast hle
  unfold betaB
  linarith

private lemma sqrt_term_small_b (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun M : ℕ => 2 * (M : ℝ) *
      (((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)) ^ (Nat.sqrt M)) atTop (𝓝 0) := by
  set r : ℝ := ((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    have : b ^ 2 - b / 2 < b ^ 2 := by
      have h1 : 1 ≤ b / 2 := by omega
      have h2 : b / 2 ≤ b := Nat.div_le_self b 2
      have h3 : b / 2 ≤ b ^ 2 := by nlinarith
      omega
    exact_mod_cast this
  have hrabs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have g2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hrabs
  have g1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hrabs
  have g0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hrabs
  have g : Tendsto (fun s : ℕ => 2 * ((s : ℝ) ^ 2 * r ^ s) + 4 * ((s : ℝ) ^ 1 * r ^ s) +
      2 * ((s : ℝ) ^ 0 * r ^ s)) atTop (𝓝 0) := by
    simpa using ((g2.const_mul 2).add (g1.const_mul 4)).add (g0.const_mul 2)
  have hs : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun k => ⟨k * k, fun n hn => Nat.le_sqrt.2 hn⟩
  refine squeeze_zero' ?_ ?_ (g.comp hs)
  · filter_upwards with M; positivity
  · filter_upwards with M
    simp only [Function.comp]
    have h1 : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
    have h2 : (M : ℝ) ≤ ((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1) := by exact_mod_cast h1.le
    have h3 : 0 ≤ r ^ (Nat.sqrt M) := by positivity
    have e : 2 * ((Nat.sqrt M : ℝ) ^ 2 * r ^ Nat.sqrt M) +
        4 * ((Nat.sqrt M : ℝ) ^ 1 * r ^ Nat.sqrt M) +
        2 * ((Nat.sqrt M : ℝ) ^ 0 * r ^ Nat.sqrt M) =
        2 * (((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1)) * r ^ Nat.sqrt M := by ring
    rw [e]
    gcongr

private lemma betaB_tendsto (b : ℕ) (hb : 2 ≤ b) : Tendsto (betaB b) atTop (𝓝 0) := by
  unfold betaB
  have h1 : Tendsto (fun M : ℕ => (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : b - 1 < b))
  have h := (h1.add (sumsets_wt_tendsto_base b hb)).add (sqrt_term_small_b b hb)
  simpa only [zero_add] using h

private lemma count_nz_b (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    ((range n).filter (fun m => m % b ≠ 0)).card = n - (n + (b - 1)) / b := by
  induction n with
  | zero =>
    simp only [range_zero, filter_empty, card_empty, zero_add, Nat.zero_sub]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % b ≠ 0
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]
      have hlt : n % b < b := Nat.mod_lt n (by omega)
      have hpos : 1 ≤ n % b := by omega
      have h1 : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
      have h2 : n + (b - 1) = (n % b - 1) + b * (n / b + 1) := by
        zify [hpos, (by omega : 1 ≤ b)] at h1 ⊢; linarith
      have h3 : n + 1 + (b - 1) = n % b + b * (n / b + 1) := by
        zify [(by omega : 1 ≤ b)] at h1 ⊢; linarith
      have hdiv1 : (n + (b - 1)) / b = n / b + 1 := by
        rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : n % b - 1 < b),
          zero_add]
      have hdiv2 : (n + 1 + (b - 1)) / b = n / b + 1 := by
        rw [h3, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this; simp at h
      have hdiv_lt : n / b < n := Nat.div_lt_self hn_pos (by omega)
      rw [hdiv1, hdiv2]
      omega
    · rw [if_neg h, ih]
      have hm0 : n % b = 0 := by omega
      have h1 : n = b * (n / b) := by have := Nat.div_add_mod n b; omega
      have h2 : n + (b - 1) = (b - 1) + b * (n / b) := by omega
      have h3 : n + 1 + (b - 1) = 0 + b * (n / b + 1) := by
        zify [(by omega : 1 ≤ b)] at h1 ⊢; linarith
      have hdiv1 : (n + (b - 1)) / b = n / b := by
        rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : b - 1 < b),
          zero_add]
      have hdiv2 : (n + 1 + (b - 1)) / b = n / b + 1 := by
        rw [h3, Nat.add_mul_div_left _ _ (by omega), Nat.zero_div, zero_add]
      rw [hdiv1, hdiv2]
      omega

private lemma not_prime_mul_b (b : ℕ) (hb : 2 ≤ b) (n : ℕ)
    (h0 : n % b = 0) (hn0 : n ≠ 0) (hnu : n ≠ (b - 1) * b) : ¬ IsLunarPrimeBase b n := by
  rintro ⟨_, _, h⟩
  have hnb : b ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have hmul : lunarMulBase b ((b - 1) * b) (n / b) = n := by
    rw [lunarMulBase_shift hb, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]
  have hr : (b - 1) * b < b * n + 1 := by
    zify [(by omega : 1 ≤ b)] at hnb ⊢; nlinarith
  have hs : n / b < b * n + 1 := by
    have := Nat.div_le_self n b; nlinarith
  have hres := h ((b - 1) * b) (mem_range.2 hr) (n / b) (mem_range.2 hs) hmul
  rcases hres with h1 | h2
  · zify [(by omega : 1 ≤ b)] at h1; nlinarith
  · apply hnu
    have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
    rw [h2] at this
    linarith

private lemma aBase_upper (b : ℕ) (hb : 2 ≤ b) (N : ℕ) :
    (aBase b N : ℝ) ≤ ((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) + 3 := by
  set NZ := (range (N + 1)).filter (fun m => m % b ≠ 0)
  have hsub : (range (N + 1)).filter (IsLunarPrimeBase b) ⊆ insert 0 (insert ((b - 1) * b) NZ) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    simp only [mem_insert, NZ, mem_filter, mem_range]
    by_contra hcon
    push Not at hcon
    exact not_prime_mul_b b hb n (by have := hcon.2.2; omega) hcon.1 hcon.2.1 hn.2
  have hNZ : NZ.card = N - N / b := by
    have c3 := count_nz_b b hb (N + 1)
    have hdiv : (N + 1 + (b - 1)) / b = N / b + 1 := by
      rw [show N + 1 + (b - 1) = N + b by omega, Nat.add_div_right _ (by omega)]
    rw [hdiv] at c3
    simpa [NZ] using c3
  have h1 : aBase b N ≤ 2 + (N - N / b) := by
    unfold aBase
    calc _ ≤ (insert 0 (insert ((b - 1) * b) NZ)).card := Finset.card_le_card hsub
      _ ≤ 2 + (N - N / b) := by
          have c1 := Finset.card_insert_le 0 (insert ((b - 1) * b) NZ)
          have c2 := Finset.card_insert_le ((b - 1) * b) NZ
          omega
  have h2 : b * (2 + (N - N / b)) ≤ (b - 1) * N + 3 * b := by
    have hdiv : b * (N / b) ≤ N := Nat.mul_div_le N b
    have hrem : N < b * (N / b) + b := by
      have := Nat.div_add_mod N b; have := Nat.mod_lt N (by omega : 0 < b); omega
    have hle : N / b ≤ N := Nat.div_le_self N b
    zify [hle, (by omega : 1 ≤ b)] at hdiv hrem ⊢
    nlinarith
  have h3 : (b : ℝ) * (aBase b N : ℝ) ≤ ((b - 1 : ℕ) : ℝ) * (N : ℝ) + 3 * (b : ℝ) := by
    have : b * aBase b N ≤ (b - 1) * N + 3 * b := by nlinarith
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by positivity
  rw [le_iff_lt_or_eq] at h3
  have h4 : (b : ℝ) * (aBase b N : ℝ) ≤ (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) + 3) := by
    have e : (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) + 3) =
        ((b - 1 : ℕ) : ℝ) * (N : ℝ) + 3 * (b : ℝ) := by field_simp
    rw [e]; rcases h3 with hlt | heq <;> linarith
  exact le_of_mul_le_mul_left h4 hb0

private lemma aBase_lower (b : ℕ) (hb : 2 ≤ b) (N M : ℕ) (hN : N < b ^ M) :
    ((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) - 3 - ((BadB b M).card : ℝ) ≤ (aBase b N : ℝ) := by
  set NZ := (range (N + 1)).filter (fun m => m % b ≠ 0)
  set Comp := NZ.filter (fun n => n ≠ 1 ∧ n ≠ b - 1 ∧ ¬ IsLunarPrimeBase b n)
  have hsub : NZ \ (insert 1 (insert (b - 1) Comp)) ⊆ (range (N + 1)).filter (IsLunarPrimeBase b) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨hnO, hnX⟩ := hn
    rw [mem_filter]
    refine ⟨(mem_filter.1 hnO).1, ?_⟩
    by_contra hnp
    apply hnX
    simp only [mem_insert]
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases hb1 : n = b - 1
      · exact Or.inr (Or.inl hb1)
      · exact Or.inr (Or.inr (mem_filter.2 ⟨hnO, h1, hb1, hnp⟩))
  have hbad : Comp ⊆ BadB b M := by
    intro n hn
    simp only [Comp, NZ, mem_filter, mem_range] at hn
    obtain ⟨⟨hnN, h0⟩, hn1, hnb1, hnp⟩ := hn
    have hcomp : ∃ r s, lunarMulBase b r s = n ∧ r ≠ b - 1 ∧ s ≠ b - 1 := by
      by_contra hcon
      apply hnp
      refine ⟨hn1, hnb1, fun r _ s _ hrs => ?_⟩
      by_contra hh
      push Not at hh
      exact hcon ⟨r, s, hrs, hh.1, hh.2⟩
    obtain ⟨r, s, hrs, hr, hs⟩ := hcomp
    have hnM : n < b ^ M := by omega
    simp only [BadB, mem_filter, mem_range]
    exact ⟨hnM, comp_bad_b b hb M n r s hnM hrs hr hs h0⟩
  have c1 : NZ.card ≤ (NZ \ (insert 1 (insert (b - 1) Comp))).card +
      (insert 1 (insert (b - 1) Comp)).card := Finset.card_le_card_sdiff_add_card
  have c2 : (insert 1 (insert (b - 1) Comp)).card ≤ Comp.card + 2 := by
    have := Finset.card_insert_le 1 (insert (b - 1) Comp)
    have := Finset.card_insert_le (b - 1) Comp
    omega
  have c3 : (NZ \ (insert 1 (insert (b - 1) Comp))).card ≤ aBase b N := Finset.card_le_card hsub
  have c4 : NZ.card = N - N / b := by
    have h := count_nz_b b hb (N + 1)
    have hdiv : (N + 1 + (b - 1)) / b = N / b + 1 := by
      rw [show N + 1 + (b - 1) = N + b by omega, Nat.add_div_right _ (by omega)]
    rw [hdiv] at h
    simpa [NZ] using h
  have c5 : Comp.card ≤ (BadB b M).card := Finset.card_le_card hbad
  have c6 : (b - 1) * N ≤ b * (aBase b N + (BadB b M).card + 3) := by
    have hdiv : b * (N / b) ≤ N := Nat.mul_div_le N b
    have hle : N / b ≤ N := Nat.div_le_self N b
    have hNZle : N - N / b ≤ aBase b N + (BadB b M).card + 2 := by omega
    zify [hle, (by omega : 1 ≤ b)] at hdiv hNZle ⊢
    nlinarith
  have c7 : ((b - 1 : ℕ) : ℝ) * (N : ℝ) ≤ (b : ℝ) * ((aBase b N : ℝ) + ((BadB b M).card : ℝ) + 3) := by
    exact_mod_cast c6
  have hb0 : (0 : ℝ) < b := by positivity
  have h8 : (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) - 3 - ((BadB b M).card : ℝ)) ≤
      (b : ℝ) * (aBase b N : ℝ) := by
    have e : (b : ℝ) * (((b - 1 : ℕ) : ℝ) * (N : ℝ) / (b : ℝ) - 3 - ((BadB b M).card : ℝ)) =
        ((b - 1 : ℕ) : ℝ) * (N : ℝ) - (b : ℝ) * (3 + ((BadB b M).card : ℝ)) := by field_simp; ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left h8 hb0

private theorem base_b_density (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => (aBase b n : ℝ) / n) atTop (𝓝 (1 - 1 / (b : ℝ))) := by
  have htarget : ((b - 1 : ℕ) : ℝ) / (b : ℝ) = 1 - 1 / (b : ℝ) := by
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; field_simp
  rw [← htarget]
  have hg : Tendsto (fun N : ℕ => Nat.log b N + 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun k => ⟨b ^ k, fun N hN => ?_⟩
    have := Nat.le_log_of_pow_le (by omega : 1 < b) hN
    omega
  have hε := (betaB_tendsto b hb).comp hg
  have h1 : Tendsto (fun N : ℕ => (3 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlow : Tendsto (fun N : ℕ => ((b - 1 : ℕ) : ℝ) / (b : ℝ) - (3 : ℝ) / N -
      (b : ℝ) * betaB b (Nat.log b N + 1)) atTop (𝓝 (((b - 1 : ℕ) : ℝ) / (b : ℝ))) := by
    simpa using ((tendsto_const_nhds (x := ((b - 1 : ℕ) : ℝ) / (b : ℝ))).sub h1).sub
      (hε.const_mul (b : ℝ))
  have hup : Tendsto (fun N : ℕ => ((b - 1 : ℕ) : ℝ) / (b : ℝ) + (3 : ℝ) / N)
      atTop (𝓝 (((b - 1 : ℕ) : ℝ) / (b : ℝ))) := by
    simpa using (tendsto_const_nhds (x := ((b - 1 : ℕ) : ℝ) / (b : ℝ))).add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set M := Nat.log b N + 1 with hM
    have hlt : N < b ^ M := Nat.lt_pow_succ_log_self (by omega) N
    have hle : b ^ M ≤ b * N := by
      have := Nat.pow_log_le_self b (by omega : N ≠ 0)
      rw [hM, pow_succ, mul_comm]; exact Nat.mul_le_mul_left b this
    have hlo := aBase_lower b hb N M hlt
    have hleR : (b : ℝ) ^ M ≤ (b : ℝ) * N := by exact_mod_cast hle
    have hb_b := badB_beta b hb M
    have hβ0 : 0 ≤ betaB b M := by
      unfold betaB
      have h1' : 0 ≤ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ M := by positivity
      have h2' : 0 ≤ (M : ℝ) * ∑ S ∈ SumSets M, wt ((b / 2 : ℕ) / (b : ℝ)) (range M) S :=
        mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun S _ =>
          wt_nonneg (by positivity) (by
            rw [div_le_one (by positivity)]; exact_mod_cast Nat.div_le_self b 2) _ _)
      have h3' : 0 ≤ 2 * (M : ℝ) * (((b ^ 2 - b / 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)) ^ (Nat.sqrt M) := by
        positivity
      linarith
    have hB : ((BadB b M).card : ℝ) ≤ (b : ℝ) * betaB b M * N := by
      calc ((BadB b M).card : ℝ) ≤ betaB b M * (b : ℝ) ^ M := hb_b
        _ ≤ betaB b M * ((b : ℝ) * N) := mul_le_mul_of_nonneg_left hleR hβ0
        _ = _ := by ring
    rw [le_div_iff₀ hNr]
    have e : (((b - 1 : ℕ) : ℝ) / (b : ℝ) - (3 : ℝ) / N - (b : ℝ) * betaB b M) * N =
        ((b - 1 : ℕ) : ℝ) * N / (b : ℝ) - 3 - (b : ℝ) * betaB b M * N := by
      field_simp
    rw [e]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNr]
    have e : (((b - 1 : ℕ) : ℝ) / (b : ℝ) + (3 : ℝ) / N) * N =
        ((b - 1 : ℕ) : ℝ) * N / (b : ℝ) + 3 := by field_simp
    rw [e]
    exact aBase_upper b hb N

private theorem base_10_density :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 10)) := by
  have h := base_b_density 10 (by norm_num)
  have ha : a = aBase 10 := rfl
  rw [ha]
  convert h using 2
  norm_num

private lemma lunarPrimesDigits_eq_sub (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k) :
    lunarPrimesDigits b k = aBase b (b ^ k - 1) - aBase b (b ^ (k - 1) - 1) := by
  have hpow1 : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow2 : b ^ (k - 1) ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : b ^ (k - 1) - 1 + 1 = b ^ (k - 1) := by omega
  have h2 : b ^ k - 1 + 1 = b ^ k := by omega
  unfold lunarPrimesDigits aBase
  rw [h1, h2]
  have hdisj : Disjoint ((range (b ^ (k - 1))).filter (IsLunarPrimeBase b))
      ((Ico (b ^ (k - 1)) (b ^ k)).filter (IsLunarPrimeBase b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_range, mem_Ico] at hx1 hx2
    omega
  have hunion : (range (b ^ (k - 1))).filter (IsLunarPrimeBase b) ∪
      (Ico (b ^ (k - 1)) (b ^ k)).filter (IsLunarPrimeBase b) =
      (range (b ^ k)).filter (IsLunarPrimeBase b) := by
    ext x
    simp only [mem_union, mem_filter, mem_range, mem_Ico]
    by_cases hx : IsLunarPrimeBase b x
    · simp only [hx, and_true]; omega
    · simp [hx]
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj] at hcard
  omega

private theorem k_digit_asymptotic (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun k : ℕ => (lunarPrimesDigits b k : ℝ) /
      (((b - 1 : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ (k - 2))) atTop (𝓝 1) := by
  have hdens := base_b_density b hb
  have hpow_top : Tendsto (fun k : ℕ => b ^ k - 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun N => ⟨N + 1, fun k hk => ?_⟩
    have h1 : k < b ^ k := Nat.lt_pow_self (by omega : 1 < b)
    omega
  have hpow_top' : Tendsto (fun k : ℕ => b ^ (k - 1) - 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun N => ⟨N + 2, fun k hk => ?_⟩
    have h1 : k - 1 < b ^ (k - 1) := Nat.lt_pow_self (by omega : 1 < b)
    omega
  have hL1 := hdens.comp hpow_top
  have hL2 := hdens.comp hpow_top'
  have hrat1 : Tendsto (fun k : ℕ => ((b ^ k - 1 : ℕ) : ℝ) / (b : ℝ) ^ k) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) - (1 / (b : ℝ)) ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < b)))
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1]; push_cast; rw [one_div, inv_pow]
    have hpos : (b : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hrat2 : Tendsto (fun k : ℕ => ((b ^ (k - 1) - 1 : ℕ) : ℝ) / (b : ℝ) ^ k)
      atTop (𝓝 (1 / (b : ℝ))) := by
    have hshift : Tendsto (fun k : ℕ => ((b ^ (k - 1) - 1 : ℕ) : ℝ) / (b : ℝ) ^ (k - 1))
        atTop (𝓝 1) :=
      hrat1.comp (tendsto_atTop_atTop.2 fun N => ⟨N + 1, fun k hk => by omega⟩)
    have hmul := hshift.mul_const (1 / (b : ℝ))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have e : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1) * (b : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [e]; field_simp
  have hA1 : Tendsto (fun k : ℕ => (aBase b (b ^ k - 1) : ℝ) / (b : ℝ) ^ k)
      atTop (𝓝 (1 - 1 / (b : ℝ))) := by
    have h := hL1.mul hrat1
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp]
    have hpos : ((b ^ k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 < b ^ k := Nat.one_lt_pow (by omega) (by omega)
      exact_mod_cast (by omega : b ^ k - 1 ≠ 0)
    field_simp
  have hA2 : Tendsto (fun k : ℕ => (aBase b (b ^ (k - 1) - 1) : ℝ) / (b : ℝ) ^ k)
      atTop (𝓝 ((1 - 1 / (b : ℝ)) * (1 / (b : ℝ)))) := by
    have h := hL2.mul hrat2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [Function.comp]
    have hpos : ((b ^ (k - 1) - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 < b ^ (k - 1) := Nat.one_lt_pow (by omega) (by omega)
      exact_mod_cast (by omega : b ^ (k - 1) - 1 ≠ 0)
    field_simp
  have hdiff := (hA1.sub hA2).mul_const (((b : ℝ) ^ 2) / (((b - 1 : ℕ) : ℝ) ^ 2))
  have hlim : ((1 - 1 / (b : ℝ)) - (1 - 1 / (b : ℝ)) * (1 / (b : ℝ))) *
      ((b : ℝ) ^ 2 / ((b - 1 : ℕ) : ℝ) ^ 2) = 1 := by
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hb1 : ((b - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < b - 1 := by omega
      positivity
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at hb1 ⊢
    push_cast at hb1 ⊢
    field_simp
  rw [hlim] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hmono : aBase b (b ^ (k - 1) - 1) ≤ aBase b (b ^ k - 1) := by
    unfold aBase
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.range_subset_range.2
    have hpow2 : b ^ (k - 1) ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.add_le_add_right (Nat.sub_le_sub_right hpow2 1) 1
  rw [lunarPrimesDigits_eq_sub b hb k hk, Nat.cast_sub hmono]
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb1 : ((b - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < b - 1 := by omega
    positivity
  have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 2) * (b : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]
  field_simp

end A342676C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a342676_c2.main :=
  ⟨A342676C2Proof.base_10_density, A342676C2Proof.base_b_density,
   A342676C2Proof.k_digit_asymptotic, A342676C2Proof.necessary_conditions⟩
