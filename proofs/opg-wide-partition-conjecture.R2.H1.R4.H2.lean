import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R4

/-!
# Latin tableaux with two repeated row lengths

Credit: @pankajarm (Codex). Reduction by @MBimrose following @Air-crypto,
statement by @ishaanzee. Known result of Chow, Fan, Goemans and Vondrák,
Wide partitions, Latin tableaux, and Rota's basis conjecture, Theorem 3.
https://arxiv.org/abs/math/0205288
See also @zepedroc's broader result for at most three part sizes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b7da81fbfa3850412ed1d5ae24dc2c9a9d97d3a/proofs/opg-wide-partition-conjecture.R1.H3.lean (via LTS Wiki)

This proof uses a different construction. Reserve cyclic matchings for
the short rows. Wideness supplies the cut bound for a rational matrix on
the remaining cells. To round it, give each cell an auxiliary vertex and
each column and symbol one copy per long row. A supported permutation
yields a simple regular bipartite graph. Its perfect matchings give the
long rows.
-/

open Finset
namespace TwoSizeLatin
open OMA.S_opg_wide_partition_conjecture

private theorem sorted_blocks {a b i l : ℕ} (hba : b < a) :
    sortedParts (Multiset.replicate i a + Multiset.replicate l b) =
      List.replicate i a ++ List.replicate l b := by
  rw [sortedParts, ← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_add,
    Multiset.coe_sort]
  apply List.mergeSort_eq_self (r := (· ≥ ·))
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate_of_refl, List.pairwise_replicate_of_refl, ?_⟩
  intro x hx y hy
  exact (List.mem_replicate.mp hx).2 ▸ (List.mem_replicate.mp hy).2 ▸ hba.le

lemma wide_rows {a b i l : ℕ} (hba : b < a) (r : ℕ) :
    rowLen (Multiset.replicate i a + Multiset.replicate l b) r =
      if r < i then a else if r < i+l then b else 0 := by
  rw [rowLen, sorted_blocks hba]
  by_cases hr : r < i
  · rw [if_pos hr, List.getD_append _ _ _ _ (by simpa using hr)]
    exact List.getD_replicate a hr
  rw [if_neg hr, List.getD_append_right _ _ _ _ (by simpa using le_of_not_gt hr),
    List.length_replicate]
  split
  · exact List.getD_replicate b (by omega)
  · exact List.getD_eq_default _ _ (by rw [List.length_replicate]; omega)

/-- Up to column b every column meets all the rows. -/
private theorem block_cut {a b i l k : ℕ} (hba : b < a) (hk : k ≤ b)
    (hd : ∀ n : ℕ, ((conjugate (Multiset.replicate i a + Multiset.replicate l b)).take n).sum ≤
      ((sortedParts (Multiset.replicate i a + Multiset.replicate l b)).take n).sum) :
    k * (i + l) ≤ min k i * a + min (k-i) l * b := by
  let m := Multiset.replicate i a + Multiset.replicate l b
  by_cases hn : i+l = 0
  · simp [hn]
  have hs : k ≤ m.sup := by
    by_cases hi : i = 0
    · exact hk.trans (Multiset.le_sup (show b ∈ m by
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    · exact (hk.trans hba.le).trans (Multiset.le_sup (show a ∈ m by
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr ⟨hi, rfl⟩))))
  have hcol : (conjugate m).take k = List.replicate k (i+l) := by
    rw [conjugate, ← List.map_take, List.take_range, min_eq_left hs]
    have h : (List.range k).map (fun _ => i+l) = List.replicate k (i+l) := by
      rw [List.map_const', List.length_range]
    rw [← h]
    apply List.map_congr_left
    intro j hj
    have hjk := List.mem_range.mp hj
    rw [Multiset.countP_eq_card.mpr]
    · simp [m]
    · intro p hp
      simp only [m, Multiset.mem_add, Multiset.mem_replicate] at hp
      omega
  have h := hd k
  rw [hcol, sorted_blocks hba, List.take_append, List.length_replicate, List.take_replicate,
    List.take_replicate, List.sum_append] at h
  simpa only [List.sum_replicate_nat] using h

theorem wide_bounds {a b i l : ℕ} (hb : 0 < b) (hba : b < a) (hi : 0 < i)
    (hw : IsWide (Multiset.replicate i a + Multiset.replicate l b)) :
    l ≤ b ∧ i+l ≤ a ∧ i*b+b*l ≤ i*(a-b)+b*b := by
  have hs := block_cut (i := 0) (l := l) hba (show 1 ≤ b from hb) (hw _ (by simp))
  have hl : l ≤ b := by
    by_cases h : l = 0
    · omega
    simpa [min_eq_left (show 1 ≤ l by omega)] using hs
  have hrows : i+l ≤ a := by
    have h := block_cut hba (show 1 ≤ b from hb) (hw _ le_rfl)
    simpa [min_eq_left (show 1 ≤ i from hi), Nat.sub_eq_zero_of_le hi] using h
  refine ⟨hl, hrows, ?_⟩
  rcases le_total i b with h | h
  · have hcut := block_cut hba (le_refl b) (hw _ le_rfl)
    rw [min_eq_right h] at hcut
    have hmin := Nat.mul_le_mul_right b (min_le_left (b-i) l)
    nlinarith [Nat.sub_add_cancel h, Nat.sub_add_cancel hba.le]
  · nlinarith [Nat.mul_le_mul_left b hrows, Nat.mul_le_mul_right (a-b) h,
      Nat.sub_add_cancel hba.le]

/-- A block of capacity zero also has load zero. -/
private theorem blockLoad {u v : ℚ} (hu : 0 ≤ u) (hv : u ≤ v) :
    u / v ∈ Set.Icc (0 : ℚ) 1 ∧ v * (u / v) = u := by
  rcases eq_or_lt_of_le (hu.trans hv) with e | h
  · have : u = 0 := by linarith
    simp [this]
  · exact ⟨⟨div_nonneg hu h.le, (div_le_one h).mpr hv⟩, by field_simp⟩

/-- Put a total mass s across each off-diagonal block and distribute the rest
uniformly among the available cells of the diagonal blocks. -/
private theorem blockValues {B D I L : ℚ} (hb : 0 < B) (hd : 0 < D)
    (hi : 0 < I) (hl : 0 ≤ L) (hlb : L ≤ B)
    (hrows : I+L ≤ B+D) (hcut : I*B+B*L ≤ I*D+B*B) :
    ∃ a c t : ℚ, a ∈ Set.Icc (0 : ℚ) 1 ∧ c ∈ Set.Icc (0 : ℚ) 1 ∧
      t ∈ Set.Icc (0 : ℚ) 1 ∧ (B-L)*a+D*c=I ∧ B*c+D*t=I := by
  let s := min (I*B) (min (I*D) (B*D))
  have hs : 0 ≤ s := by unfold s; positivity
  have hsB : s ≤ I*B := min_le_left _ _
  have hsD : s ≤ I*D := (min_le_right _ _).trans (min_le_left _ _)
  have hsC : s ≤ B*D := (min_le_right _ _).trans (min_le_right _ _)
  have hB : I*B - s ≤ B*(B-L) := by
    rw [sub_le_comm]
    refine le_min ?_ (le_min ?_ ?_)
    · exact sub_le_self _ (mul_nonneg hb.le (sub_nonneg.mpr hlb))
    · linarith
    · nlinarith
  have hD : I*D - s ≤ D*D := by
    rw [sub_le_comm]
    refine le_min ?_ (le_min ?_ ?_)
    · rcases le_total I D with h | h
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) hb.le,
          mul_le_mul_of_nonneg_right (show I-D ≤ B by linarith) hd.le]
    · exact sub_le_self _ (mul_self_nonneg D)
    · nlinarith
  obtain ⟨ha, ea⟩ := blockLoad (sub_nonneg.mpr hsB) hB
  obtain ⟨hc, ec⟩ := blockLoad hs hsC
  obtain ⟨ht, et⟩ := blockLoad (sub_nonneg.mpr hsD) hD
  refine ⟨_, _, _, ha, hc, ht, ?_, ?_⟩
  · apply mul_left_cancel₀ hb.ne'
    linear_combination ea + ec
  · apply mul_left_cancel₀ hd.ne'
    linear_combination ec + et

private theorem allowedSum {b l : ℕ} [NeZero b] (S : Finset (Fin b)) (hS : S.card = l)
    (x : Fin b) (a : ℚ) :
    (∑ y : Fin b, if x+y ∈ S then 0 else a) = ((b : ℚ) - l) * a := by
  calc
    _ = ∑ t : Fin b, if t ∈ S then 0 else a :=
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    _ = (∑ _ : Fin b, a) - ∑ t : Fin b, if t ∈ S then a else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S <;> simp [ht]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun t => t ∈ S) = S by ext; simp]
      simp [sum_const, hS, sub_mul]

theorem weights {b d i l : ℕ} (hb : 0 < b) (hd : 0 < d) (hi : 0 < i)
    (hl : l ≤ b) (hrows : i+l ≤ b+d) (hcut : i*b+b*l ≤ i*d+b*b) :
    ∃ (G : Fin l → Equiv.Perm (Fin b)) (w : (Fin b ⊕ Fin d) → (Fin b ⊕ Fin d) → ℚ),
      (∀ x, Function.Injective (fun r => G r x)) ∧
      (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y ≤ 1) ∧
      (∀ x, ∑ y, w x y = i) ∧ (∀ y, ∑ x, w x y = i) ∧
      ∀ r x, w (.inl x) (.inl (G r x)) = 0 := by
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨a,c,t,ha,hc,ht,hbRow,hdRow⟩ := blockValues
    (B := b) (D := d) (I := i) (L := l) (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hl) (by exact_mod_cast hrows)
    (by exact_mod_cast hcut)
  let S := univ.image (Fin.castLE hl)
  have hS : S.card = l := by
    rw [show S = univ.image (Fin.castLE hl) by rfl,
      card_image_of_injective _ (Fin.castLE_injective hl), card_univ, Fintype.card_fin]
  let G : Fin l → Equiv.Perm (Fin b) := fun r => Equiv.subLeft (Fin.castLE hl r)
  let w : (Fin b ⊕ Fin d) → (Fin b ⊕ Fin d) → ℚ
    | .inl x, .inl y => if x+y ∈ S then 0 else a
    | .inl _, .inr _ => c
    | .inr _, .inl _ => c
    | .inr _, .inr _ => t
  have hw : ∀ x y, w x y ∈ Set.Icc (0 : ℚ) 1 := by
    rintro (x|x) (y|y) <;> simp only [w]
    · split
      · simp
      · exact ha
    · exact hc
    · exact hc
    · exact ht
  have symm : ∀ x y, w x y = w y x := by
    rintro (x|x) (y|y) <;> simp [w,add_comm]
  have rows : ∀ x, ∑ y, w x y = i := by
    rintro (x|x) <;> rw [Fintype.sum_sum_type]
    · simp only [w, allowedSum S hS, sum_const, card_univ, Fintype.card_fin]
      exact hbRow
    · simp only [w, sum_const, card_univ, Fintype.card_fin]
      exact hdRow
  refine ⟨G, w, ?_, fun x y => (hw x y).1, fun x y => (hw x y).2, rows, ?_, ?_⟩
  · intro x r s hrs
    apply Fin.castLE_injective hl
    change Fin.castLE hl r - x = Fin.castLE hl s - x at hrs
    simpa only [sub_add_cancel] using congrArg (· + x) hrs
  · intro y
    exact (sum_congr rfl (fun x _ => symm x y)).trans (rows y)
  · intro r x
    have h : x + G r x ∈ S := by
      rw [show G r x = Fin.castLE hl r - x from rfl, add_sub_cancel]
      exact mem_image_of_mem _ (mem_univ r)
    simp [w, h]


-- Clone each vertex i times and give each edge its own auxiliary vertex.
-- The auxiliary vertex is fixed by the matching exactly when the edge is unused.
theorem roundMat {α : Type} [Fintype α] [DecidableEq α] {i : ℕ} (hi : 0 < i)
    (w : α → α → ℚ) (wn : ∀ x y, 0 ≤ w x y) (wu : ∀ x y, w x y ≤ 1)
    (hr : ∀ x, ∑ y, w x y = i) (hc : ∀ y, ∑ x, w x y = i) :
    ∃ M : α → Finset α, (∀ x, (M x).card = i) ∧
      (∀ y, (univ.filter fun x => y ∈ M x).card = i) ∧
      ∀ x y, y ∈ M x → 0 < w x y := by
  let T := (α × Fin i) ⊕ (α × α)
  let D : Matrix T T ℚ := Matrix.of fun a b =>
    match a, b with
    | .inl _, .inl _ => 0
    | .inl u, .inr e => if u.1 = e.1 then w e.1 e.2 / i else 0
    | .inr e, .inl v => if v.1 = e.2 then w e.1 e.2 / i else 0
    | .inr e, .inr f => if e = f then 1 - w e.1 e.2 else 0
  have hip : (0 : ℚ) < i := by exact_mod_cast hi
  have hD : D ∈ doublyStochastic ℚ T := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · rintro (u | e) (v | f) <;> simp only [D, Matrix.of_apply]
      · exact le_rfl
      · split; exact div_nonneg (wn _ _) hip.le; exact le_rfl
      · split; exact div_nonneg (wn _ _) hip.le; exact le_rfl
      · split; exact sub_nonneg.mpr (wu _ _); exact le_rfl
    · rintro (u | e)
      · rw [Fintype.sum_sum_type]
        simp [D]
        rw [Fintype.sum_prod_type_right]
        simp [← Finset.sum_div, hr, hip.ne']
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
        simp [D, mul_div_cancel₀ _ hip.ne']
    · rintro (v | f)
      · rw [Fintype.sum_sum_type]
        simp [D]
        rw [Fintype.sum_prod_type]
        simp [← Finset.sum_div, hc, hip.ne']
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
        simp [D, mul_div_cancel₀ _ hip.ne']
  obtain ⟨c, cn, cs, cd⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  have ex : ∃ τ, 0 < c τ := by
    by_contra! h
    have hsum := sum_nonpos (s := univ) (fun τ _ => h τ)
    rw [cs] at hsum
    norm_num at hsum
  obtain ⟨σ, hσ⟩ := ex
  have good (a : T) : 0 < D a (σ a) := by
    rw [← cd, Matrix.sum_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum ?_ (mem_univ σ))
    · simpa [Equiv.toPEquiv_apply] using hσ
    · exact fun τ _ => mul_nonneg (cn τ) (nonneg_of_mem_doublyStochastic
        (permMatrix_mem_doublyStochastic (σ := τ)))
  have back (a : T) : 0 < D (σ.symm a) a := by simpa using good (σ.symm a)
  -- For either direction, count the moved edge vertices by the clones.
  have deg (P : Equiv.Perm T) (x : α) (g : α → α × α) (hg : Function.Injective g)
      (hout : ∀ k, ∃ y, P (.inl (x,k)) = .inr (g y))
      (hin : ∀ y, P (.inr (g y)) ≠ .inr (g y) → ∃ k, P.symm (.inr (g y)) = .inl (x,k)) :
      (univ.filter fun y => P (.inr (g y)) ≠ .inr (g y)).card = i := by
    choose f hf using hout
    have fi : Function.Injective f := by
      intro k l h
      have hkl := hf k
      rw [h, ← hf l] at hkl
      exact (Prod.mk.inj (Sum.inl.inj (P.injective hkl))).2
    suffices (univ.filter fun y => P (.inr (g y)) ≠ .inr (g y)) = univ.image f by
      rw [this, card_image_of_injective _ fi, card_univ, Fintype.card_fin]
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hm
      obtain ⟨k, hk⟩ := hin y hm
      exact ⟨k, hg (Sum.inr.inj ((hf k).symm.trans (P.symm_apply_eq.mp hk).symm))⟩
    · rintro ⟨k, rfl⟩ h
      exact Sum.inl_ne_inr (P.injective ((hf k).trans h.symm))
  have move (x y : α) (hm : σ (.inr (x,y)) ≠ .inr (x,y)) :
      ∃ k, σ (.inr (x,y)) = .inl (y,k) ∧ 0 < w x y := by
    have h := good (.inr (x,y))
    rcases hs : σ (.inr (x,y)) with ⟨a,k⟩ | e
    · have ha : a = y := by by_contra hn; simp [hs, D, hn] at h
      subst a
      refine ⟨k, rfl, ?_⟩
      simp [hs, D] at h
      exact (div_pos_iff_of_pos_right hip).mp h
    · have he : (x,y) ≠ e := by rintro rfl; exact hm hs
      simp [hs, D, he] at h
  let M (x : α) := univ.filter fun y => σ (.inr (x,y)) ≠ .inr (x,y)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x
    apply deg σ x (fun y => (x,y)) (by intros a b h; simpa using h)
    · intro k
      have h := good (.inl (x,k))
      rcases hs : σ (.inl (x,k)) with u | ⟨a,b⟩
      · simp [hs, D] at h
      · have ha : x = a := by by_contra hn; simp [hs, D, hn] at h
        exact ⟨b, by rw [ha]⟩
    · intro y hm
      have h := back (.inr (x,y))
      rcases hs : σ.symm (.inr (x,y)) with ⟨a,k⟩ | e
      · have ha : a = x := by by_contra hn; simp [hs, D, hn] at h
        exact ⟨k, by rw [ha]⟩
      · have he : e ≠ (x,y) := by
          rintro rfl
          exact hm ((σ.symm_apply_eq.mp hs).symm)
        simp [hs, D, he] at h
  · intro y
    have hy := deg σ.symm y (fun x => (x,y)) (by intros a b h; simpa using h)
    have hout : ∀ k, ∃ x, σ.symm (.inl (y,k)) = .inr (x,y) := by
      intro k
      have h := back (.inl (y,k))
      rcases hs : σ.symm (.inl (y,k)) with u | ⟨a,b⟩
      · simp [hs, D] at h
      · have hb : y = b := by by_contra hn; simp [hs, D, hn] at h
        exact ⟨a, by rw [hb]⟩
    have hin : ∀ x, σ.symm (.inr (x,y)) ≠ .inr (x,y) → ∃ k, σ (.inr (x,y)) = .inl (y,k) := by
      intro x hm
      obtain ⟨k,hk,_⟩ := move x y (fun h => hm (σ.symm_apply_eq.mpr h.symm))
      exact ⟨k,hk⟩
    simpa [M, σ.symm_apply_eq, eq_comm] using hy hout hin
  · intro x y hy
    obtain ⟨_,_,h⟩ := move x y (mem_filter.mp hy).2
    exact h


/-- A regular bipartite relation of positive degree satisfies Hall's condition
by counting the edges from a set of rows into their union of neighbours. -/
private theorem regularPerm {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
    (hd : 0 < d) (M : α → Finset α) (hr : ∀ x, (M x).card = d)
    (hc : ∀ y, (univ.filter fun x => y ∈ M x).card = d) :
    ∃ e : Equiv.Perm α, ∀ x, e x ∈ M x := by
  classical
  have hall (s : Finset α) : s.card ≤ (s.biUnion M).card := by
    let rel := fun x y : α => y ∈ M x
    have above (x : α) (hx : x ∈ s) : (s.biUnion M).bipartiteAbove rel x = M x := by
      ext y
      simp only [mem_bipartiteAbove, rel]
      exact and_iff_right_of_imp (fun hy => mem_biUnion.mpr ⟨x,hx,hy⟩)
    have below (y : α) : s.bipartiteBelow rel y ⊆ univ.filter (fun x => y ∈ M x) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have edges := card_mul_le_card_mul (s := s) (t := s.biUnion M) rel
      (m := d) (n := d) (fun x hx => by rw [above x hx, hr])
      (fun y _ => (card_le_card (below y)).trans (hc y).le)
    exact Nat.le_of_mul_le_mul_right edges hd
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hmem⟩

/-- A regular bipartite relation decomposes into disjoint permutations. -/
theorem decompose {α : Type} [Fintype α] [DecidableEq α] {i : ℕ}
    (M : α → Finset α) (hr : ∀ x, (M x).card = i)
    (hc : ∀ y, (univ.filter fun x => y ∈ M x).card = i) :
    ∃ F : Fin i → Equiv.Perm α, (∀ r x, F r x ∈ M x) ∧
      ∀ x, Function.Injective (fun r => F r x) := by
  classical
  induction i generalizing M with
  | zero => exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun _ => isEmptyElim⟩
  | succ i ih =>
    obtain ⟨e, he⟩ := regularPerm (Nat.succ_pos i) M hr hc
    let M' := fun x => (M x).erase (e x)
    have hrow (x : α) : (M' x).card = i := by
      simp [M', card_erase_of_mem (he x), hr]
    have hcol (y : α) : (univ.filter fun x => y ∈ M' x).card = i := by
      have filt : (univ.filter fun x => y ∈ M' x) =
          (univ.filter fun x => y ∈ M x).erase (e.symm y) := by
        ext x
        simp [M', e.eq_symm_apply, eq_comm]
      have hin : e.symm y ∈ univ.filter (fun x => y ∈ M x) := by
        simpa using he (e.symm y)
      rw [filt, card_erase_of_mem hin, hc]
      omega
    obtain ⟨F,hF,inj⟩ := ih M' hrow hcol
    let G : Fin (i+1) → Equiv.Perm α := Fin.cons e F
    refine ⟨G, ?_, ?_⟩
    · intro r x
      refine Fin.cases (he x) (fun j => ?_) r
      exact mem_of_mem_erase (hF j x)
    · intro x
      have hcons : (fun r => G r x) = (Fin.cons (e x) (fun r => F r x) : Fin (i+1) → α) := by
        funext r
        exact Fin.cases rfl (fun _ => rfl) r
      rw [hcons]
      apply Fin.cons_injective_of_injective _ (inj x)
      rintro ⟨j, hj⟩
      exact (mem_erase.mp (hF j x)).1 hj

open OMA.S_opg_wide_partition_conjecture

/-- Decode disjoint perfect matchings on the large square.  A short row
only uses the first b columns and the first b symbols. -/
theorem fit {b d i l : ℕ} (m : Multiset ℕ)
    (hlen : ∀ r, rowLen m r = if r < i then b+d else if r < i+l then b else 0)
    (G : Fin l → Equiv.Perm (Fin b))
    (F : Fin i → Equiv.Perm (Fin b ⊕ Fin d))
    (hg : ∀ x, Function.Injective fun r => G r x)
    (hf : ∀ x, Function.Injective fun r => F r x)
    (hx : ∀ r s x, F r (.inl x) ≠ .inl (G s x)) : IsLatin m := by
  let e : (Fin b ⊕ Fin d) ≃ Fin (b+d) := finSumFinEquiv
  let L (r : Fin i) : Equiv.Perm (Fin (b+d)) := e.symm.trans ((F r).trans e)
  have avoid (r : Fin i) (s : Fin l) (x : Fin b) :
      ((L r) (Fin.castAdd d x)).val ≠ (G s x).val := by
    intro h
    have eq : L r (Fin.castAdd d x) = Fin.castAdd d (G s x) := Fin.ext h
    change e (F r (e.symm (e (.inl x)))) = e (.inl (G s x)) at eq
    rw [Equiv.symm_apply_apply] at eq
    exact hx r s x (e.injective eq)
  let T (r j : ℕ) :=
    if h : r < i then
      if k : j < b+d then (L ⟨r,h⟩ ⟨j,k⟩).val + 1 else 0
    else if h' : r-i < l then
      if k : j < b then (G ⟨r-i,h'⟩ ⟨j,k⟩).val + 1 else 0
    else 0
  have long {r j : ℕ} (h : r < i) (k : j < b+d) :
      T r j = (L ⟨r,h⟩ ⟨j,k⟩).val + 1 := by simp [T,h,k]
  have short {r j : ℕ} (h : i ≤ r) (hr : r-i < l) (k : j < b) :
      T r j = (G ⟨r-i,hr⟩ ⟨j,k⟩).val + 1 := by simp [T,not_lt.mpr h,hr,k]
  refine ⟨T, ?_, ?_⟩
  · intro r
    rw [hlen]
    split
    · rename_i hr
      constructor
      · intro j hj
        rw [long hr hj, mem_Icc]
        exact ⟨by omega, (L ⟨r,hr⟩ ⟨j,hj⟩).isLt⟩
      · intro x hxa y hya h
        rw [long hr hxa, long hr hya] at h
        exact congrArg Fin.val ((L ⟨r,hr⟩).injective (Fin.ext (Nat.succ.inj h)))
    · rename_i hr
      split
      · rename_i hrl
        have hi : i ≤ r := by omega
        have hl : r-i < l := by omega
        constructor
        · intro j hj
          rw [short hi hl hj, mem_Icc]
          exact ⟨by omega, (G ⟨r-i,hl⟩ ⟨j,hj⟩).isLt⟩
        · intro x hxa y hya h
          rw [short hi hl hxa, short hi hl hya] at h
          exact congrArg Fin.val ((G ⟨r-i,hl⟩).injective (Fin.ext (Nat.succ.inj h)))
      · simp
  · intro r s j hrs hr hs
    rw [hlen] at hr hs
    wlog ord : r < s generalizing r s
    · exact (this s r (Ne.symm hrs) hs hr (by omega)).symm
    by_cases h : s < i
    · have h' : r < i := by omega
      simp only [if_pos h', if_pos h] at hr hs
      rw [long h' hr, long h hs]
      intro he
      have hl : L ⟨r,h'⟩ ⟨j,hr⟩ = L ⟨s,h⟩ ⟨j,hs⟩ := Fin.ext (Nat.succ.inj he)
      exact hrs (congrArg Fin.val (hf (e.symm ⟨j,hr⟩) (e.injective hl)))
    · have isi : i ≤ s := by omega
      have sl : s-i < l := by split_ifs at hs <;> omega
      have jb : j < b := by split_ifs at hs <;> omega
      rw [short isi sl jb]
      by_cases h' : r < i
      · rw [long h' (show j < b+d by omega)]
        exact fun eq => avoid ⟨r,h'⟩ ⟨s-i,sl⟩ ⟨j,jb⟩ (Nat.succ.inj eq)
      · have iri : i ≤ r := by omega
        have rl : r-i < l := by omega
        rw [short iri rl jb]
        intro eq
        have hidx : (⟨r-i,rl⟩ : Fin l) = ⟨s-i,sl⟩ := hg ⟨j,jb⟩ (Fin.ext (Nat.succ.inj eq))
        have sub : r-i = s-i := congrArg Fin.val hidx
        omega

theorem tableau {a b i l : ℕ} (hb : 0 < b) (hba : b < a) (hi : 0 < i)
    (hw : IsWide (Multiset.replicate i a + Multiset.replicate l b)) :
    IsLatin (Multiset.replicate i a + Multiset.replicate l b) := by
  obtain ⟨hl, hrows, cut⟩ := wide_bounds hb hba hi hw
  let d := a-b
  have hd : 0 < d := by unfold d; omega
  have ha : a = b+d := by unfold d; omega
  obtain ⟨G, w, hg, hn, hu, hr, hc, hz⟩ :=
    weights hb hd hi hl (hrows.trans_eq ha) cut
  obtain ⟨M, hmr, hmc, hm⟩ := roundMat hi w hn hu hr hc
  obtain ⟨F,hf,hinj⟩ := decompose M hmr hmc
  refine fit _ (fun r => ?_) G F hg hinj ?_
  · rw [wide_rows hba r, ← ha]
  · intro r s x he
    have hpos := hm _ _ (hf r (.inl x))
    rw [he,hz] at hpos
    exact lt_irrefl _ hpos

end TwoSizeLatin

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H1_R4.H2 := by
  intro n lam h hw
  obtain ⟨a,b,i,l,hi,hl,hba,hm⟩ := h
  have hb : 0 < b := lam.parts_pos (by
    rw [hm]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  rw [hm] at hw ⊢
  exact TwoSizeLatin.tableau hb hba (by omega) hw
