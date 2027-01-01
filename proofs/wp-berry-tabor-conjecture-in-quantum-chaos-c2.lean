import OMAStatements.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2

open OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2 Finset

private theorem tie_count (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    l.length = ties l + l.toFinset.card := by
  induction l with
  | nil => simp [ties]
  | cons x xs ih =>
    cases xs with
    | nil => simp [ties]
    | cons y t =>
      obtain ⟨hx,hy⟩ := List.pairwise_cons.mp h
      specialize ih hy
      have hxy : x ≤ y := hx y (by simp)
      rw [List.length_cons, ties, List.toFinset_cons]
      by_cases he : x = y
      · rw [if_pos he, insert_eq_of_mem (by simp [he])]
        omega
      · have hh : x ∉ (y :: t).toFinset := by
          simp only [List.mem_toFinset, List.mem_cons, not_or]
          exact ⟨he, fun hm => he (le_antisymm hxy ((List.pairwise_cons.mp hy).1 x hm))⟩
        rw [if_neg he, card_insert_of_notMem hh]
        omega

private def mirror (z : Mode) : Mode := (-z.1, -z.2)
private def rightHalf (z : Mode) : Prop := 0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)

private theorem parity (a b : ℕ) (S : Finset Mode)
    (hs : ∀ z ∈ S, mirror z ∈ S) (hz : ((0,0) : Mode) ∈ S) :
    2 * (S.image (energy a b)).card ≤ S.card + 1 := by
  classical
  let P := S.filter rightHalf
  let Q := P.image mirror
  have hfin : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z hp hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hw).2
    unfold rightHalf mirror at h₁
    unfold rightHalf at h₂
    dsimp at h₁
    omega
  have h0 : ((0,0) : Mode) ∉ P ∪ Q := by
    intro h
    rcases mem_union.mp h with h|h
    · simpa [rightHalf] using (mem_filter.mp h).2
    · obtain ⟨w,hw,e⟩ := mem_image.mp h
      have hr := (mem_filter.mp hw).2
      simp [mirror, Prod.mk.injEq] at e
      simp [rightHalf,e.1,e.2] at hr
  have hsub : insert ((0,0) : Mode) (P ∪ Q) ⊆ S := by
    intro z he
    rcases mem_insert.mp he with rfl|h
    · exact hz
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact hs _ (mem_filter.mp hw).1
  have hc := card_le_card hsub
  have hcq : Q.card = P.card := by
    apply card_image_of_injective
    intro u v h
    simpa [mirror] using congrArg mirror h
  rw [card_insert_of_notMem h0, card_union_of_disjoint hfin, hcq] at hc
  have hcover : S.image (energy a b) ⊆ insert 0 (P.image (energy a b)) := by
    intro r hr
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hr
    by_cases he : z = (0,0)
    · simp [he,energy]
    apply mem_insert_of_mem
    by_cases h : rightHalf z
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hz',h⟩)
    · refine mem_image.mpr ⟨mirror z,mem_filter.mpr ⟨hs _ hz',?_⟩,by simp [energy,mirror]⟩
      simp only [rightHalf,mirror] at h ⊢
      rw [Prod.ext_iff] at he
      dsimp at he
      omega
  have hbound := (card_le_card hcover).trans (card_insert_le _ _)
  have hi : (P.image (energy a b)).card ≤ P.card := card_image_le
  omega

theorem OMA.solution : type_of% @OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2.main := by
  intro a b ha hb H
  have mem (z : Mode) : z ∈ modes a b H ↔ energy a b z ≤ H := by
    simp only [modes, mem_filter, mem_product, mem_Icc]
    refine and_iff_right_of_imp ?_
    intro he
    have bound (c k : ℕ) (hc : 0 < c) : k ≤ c*k^2 := by
      have hx : k ≤ k^2 := Nat.le_self_pow (by decide) _
      exact hx.trans (Nat.le_mul_of_pos_left _ hc)
    have h₁ := bound a z.1.natAbs ha
    have h₂ := bound b z.2.natAbs hb
    unfold energy at he
    omega
  have hlen : (levels a b H).length = (modes a b H).card := by
    simp [levels]
  refine ⟨mem, ?_, ?_⟩
  · intro N hN
    let f : ℕ → Mode := fun j => (j,0)
    have hf : Function.Injective f := by
      intro i j hij
      simpa [f] using congrArg Prod.fst hij
    have hsub : (range (N+1)).image f ⊆ modes a b H := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      apply (mem _).mpr
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      simpa [f,energy] using (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hi' 2)).trans hN
    rw [hlen]
    simpa [card_image_of_injective _ hf] using card_le_card hsub
  · have hs : ∀ z ∈ modes a b H, mirror z ∈ modes a b H := by
      intro z hz
      apply (mem _).mpr
      simpa [energy,mirror] using (mem z).mp hz
    have hcard := parity a b _ hs ((mem _).mpr (by simp [energy]))
    have ht := tie_count (levels a b H) (Multiset.pairwise_sort _ _)
    have he : (levels a b H).toFinset = (modes a b H).image (energy a b) := by
      ext x
      simp [levels]
    rw [he] at ht
    omega
