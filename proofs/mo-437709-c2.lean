import OMAStatements.S_mo_437709_c2
import Mathlib

namespace OMA_H_uc437709

open Finset

variable {α : Type*} [DecidableEq α]

/-- In a union-closed family the union of a nonempty subfamily is a member. -/
lemma sup_mem_uc (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (S : Finset (Finset α)) (hS : S ⊆ F) (hne : S.Nonempty) : S.sup id ∈ F := by
  rw [← Finset.sup'_eq_sup hne]
  exact Finset.sup'_induction (p := fun x => x ∈ F) hne id
    (fun a ha b hb => hU a ha b hb) (fun b hb => hS hb)

/-- The union of all members of `F` that are disjoint from `A`. -/
def topOf (F : Finset (Finset α)) (A : Finset α) : Finset α :=
  (F.filter (fun B => Disjoint A B)).sup id

lemma disjoint_topOf (F : Finset (Finset α)) (A : Finset α) : Disjoint A (topOf F A) := by
  unfold topOf
  rw [Finset.disjoint_sup_right]
  intro B hB
  exact (mem_filter.mp hB).2

lemma subset_topOf {F : Finset (Finset α)} {A B : Finset α} (hB : B ∈ F) (hd : Disjoint A B) :
    B ⊆ topOf F A :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨hB, hd⟩)

lemma topOf_mem {F : Finset (Finset α)} (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {A B : Finset α}
    (hB : B ∈ F) (hd : Disjoint A B) : topOf F A ∈ F :=
  sup_mem_uc F hU _ (filter_subset _ _) ⟨B, mem_filter.mpr ⟨hB, hd⟩⟩

/-- Ordered crossing pairs: they meet and neither contains the other. -/
def Cr (F : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty ∧ ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1)

/-- Crossing pairs whose intersection is not a member. -/
def EX (F : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (Cr F).filter (fun p => p.1 ∩ p.2 ∉ F)

/-- Triples `((A, B), B')`: `A`, `B` disjoint members and `B'` a member properly inside `B`. -/
def Tr (F : Finset (Finset α)) : Finset ((Finset α × Finset α) × Finset α) :=
  ((F ×ˢ F) ×ˢ F).filter (fun t => Disjoint t.1.1 t.1.2 ∧ t.2 ⊆ t.1.2 ∧ t.2 ≠ t.1.2)

/-- The members disjoint from `A`. -/
def Nb (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  F.filter (fun B => Disjoint A B)

/-- Pairs `(B, B')` of members with `B` disjoint from `A` and `B'` properly inside `B`. -/
def Pp (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α × Finset α) :=
  (F ×ˢ F).filter (fun q => Disjoint A q.1 ∧ q.2 ⊆ q.1 ∧ q.2 ≠ q.1)

/-- The isolated members disjoint from `A`: not the top, minimal in `F`, and below no member
disjoint from `A` other than the top. -/
def Ki (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  ((Nb F A).erase (topOf F A)).filter (fun K =>
    (∀ B' ∈ F, B' ⊆ K → B' = K) ∧ (∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A))

lemma mem_Cr {F : Finset (Finset α)} {p : Finset α × Finset α} :
    p ∈ Cr F ↔ (p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2) ∧
      (p.1 ∩ p.2).Nonempty ∧ ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1 := by
  unfold Cr
  rw [mem_filter, mem_offDiag]

lemma mem_Tr {F : Finset (Finset α)} {t : (Finset α × Finset α) × Finset α} :
    t ∈ Tr F ↔ ((t.1.1 ∈ F ∧ t.1.2 ∈ F) ∧ t.2 ∈ F) ∧
      Disjoint t.1.1 t.1.2 ∧ t.2 ⊆ t.1.2 ∧ t.2 ≠ t.1.2 := by
  unfold Tr
  rw [mem_filter, mem_product, mem_product]

lemma mem_Nb {F : Finset (Finset α)} {A B : Finset α} : B ∈ Nb F A ↔ B ∈ F ∧ Disjoint A B := by
  unfold Nb
  rw [mem_filter]

lemma mem_Pp {F : Finset (Finset α)} {A : Finset α} {q : Finset α × Finset α} :
    q ∈ Pp F A ↔ (q.1 ∈ F ∧ q.2 ∈ F) ∧ Disjoint A q.1 ∧ q.2 ⊆ q.1 ∧ q.2 ≠ q.1 := by
  unfold Pp
  rw [mem_filter, mem_product]

lemma mem_Ki {F : Finset (Finset α)} {A K : Finset α} :
    K ∈ Ki F A ↔ (K ≠ topOf F A ∧ K ∈ F ∧ Disjoint A K) ∧ (∀ B' ∈ F, B' ⊆ K → B' = K) ∧
      (∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A) := by
  unfold Ki
  rw [mem_filter, mem_erase, mem_Nb]

/-- The meeting ordered pairs contain two copies of the disjoint pairs and the crossing pairs. -/
lemma cells (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    2 * (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card + (Cr F).card ≤
      (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card := by
  set Dj := F.offDiag.filter (fun p => Disjoint p.1 p.2) with hDj
  set Io := F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) with hIo
  have ne : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    rcases A.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ hA) h0
    · exact h
  have memD : ∀ p ∈ Dj, p.1 ∈ F ∧ p.2 ∈ F ∧ Disjoint p.1 p.2 := by
    intro p hp
    rw [hDj, mem_filter, mem_offDiag] at hp
    exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have nsub : ∀ A ∈ F, ∀ C : Finset α, Disjoint A C → ¬ A ⊆ C := by
    intro A hA C hd hs
    obtain ⟨x, hx⟩ := ne A hA
    exact disjoint_left.mp hd hx (hs hx)
  have memIo : ∀ P Q : Finset α, P ∈ F → Q ∈ F → P ≠ Q → (P ∩ Q).Nonempty → (P, Q) ∈ Io := by
    intro P Q hP hQ hPQ hn
    rw [hIo, mem_filter, mem_offDiag]
    exact ⟨⟨hP, hQ, hPQ⟩, hn⟩
  set C1 := Io.filter (fun p => p.1 ⊆ p.2) with hC1
  set R := Io.filter (fun p => ¬ p.1 ⊆ p.2) with hR
  set C2 := R.filter (fun p => p.2 ⊆ p.1) with hC2
  set C3 := R.filter (fun p => ¬ p.2 ⊆ p.1) with hC3
  have e1 : C1.card + R.card = Io.card :=
    card_filter_add_card_filter_not (s := Io) (fun p => p.1 ⊆ p.2)
  have e2 : C2.card + C3.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun p => p.2 ⊆ p.1)
  have h1 : Dj.card ≤ C1.card := by
    apply card_le_card_of_injOn (fun p => (p.1, p.1 ∪ p.2))
    · intro p hp
      obtain ⟨hp1, hp2, hd⟩ := memD p hp
      rw [mem_coe, hC1, mem_filter]
      refine ⟨memIo _ _ hp1 (hU _ hp1 _ hp2) ?_ ?_, subset_union_left⟩
      · intro heq
        exact nsub p.2 hp2 p.1 hd.symm (by rw [heq]; exact subset_union_right)
      · rw [inter_eq_left.mpr subset_union_left]
        exact ne _ hp1
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, hdp⟩ := memD p hp
      obtain ⟨-, -, hdq⟩ := memD q hq
      have e : p.2 = q.2 := by
        rw [← union_sdiff_cancel_left hdp, ← union_sdiff_cancel_left hdq, h.2, h.1]
      exact Prod.ext h.1 e
  have h2 : Dj.card ≤ C2.card := by
    apply card_le_card_of_injOn (fun p => (p.1 ∪ p.2, p.1))
    · intro p hp
      obtain ⟨hp1, hp2, hd⟩ := memD p hp
      have hns : ¬ p.1 ∪ p.2 ⊆ p.1 := fun hs =>
        nsub p.2 hp2 p.1 hd.symm (subset_union_right.trans hs)
      rw [mem_coe, hC2, mem_filter, hR, mem_filter]
      refine ⟨⟨memIo _ _ (hU _ hp1 _ hp2) hp1 ?_ ?_, hns⟩, subset_union_left⟩
      · intro heq
        exact hns heq.le
      · rw [inter_eq_right.mpr subset_union_left]
        exact ne _ hp1
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, hdp⟩ := memD p hp
      obtain ⟨-, -, hdq⟩ := memD q hq
      have e : p.2 = q.2 := by
        rw [← union_sdiff_cancel_left hdp, ← union_sdiff_cancel_left hdq, h.1, h.2]
      exact Prod.ext h.2 e
  have hC : (Cr F).card = C3.card := by
    congr 1
    ext p
    rw [mem_Cr, hC3, mem_filter, hR, mem_filter, hIo, mem_filter, mem_offDiag]
    tauto
  rw [hC]
  omega

/-- The triples inject into the crossing pairs whose intersection is a member. -/
lemma triples_le (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    (Tr F).card + (EX F).card ≤ (Cr F).card := by
  have ne : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    rcases A.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ hA) h0
    · exact h
  have e : ((Cr F).filter (fun p => p.1 ∩ p.2 ∈ F)).card + (EX F).card = (Cr F).card :=
    card_filter_add_card_filter_not (s := Cr F) (fun p => p.1 ∩ p.2 ∈ F)
  have hinter : ∀ t ∈ Tr F, (t.1.1 ∪ t.2) ∩ t.1.2 = t.2 := by
    intro t ht
    obtain ⟨-, hd, hs, -⟩ := mem_Tr.mp ht
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd hx (disjoint_left.mp hd h)
      · exact h
    · intro h
      exact ⟨Or.inr h, hs h⟩
  have hdiff : ∀ t ∈ Tr F, (t.1.1 ∪ t.2) \ t.1.2 = t.1.1 := by
    intro t ht
    obtain ⟨-, hd, hs, -⟩ := mem_Tr.mp ht
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd (hs h) hx
    · intro h
      exact ⟨Or.inl h, disjoint_left.mp hd h⟩
  have h : (Tr F).card ≤ ((Cr F).filter (fun p => p.1 ∩ p.2 ∈ F)).card := by
    apply card_le_card_of_injOn (fun t => (t.1.1 ∪ t.2, t.1.2))
    · intro t ht
      have ht' : t ∈ Tr F := ht
      obtain ⟨⟨⟨hA, hB⟩, hB'⟩, hd, hs, hne⟩ := mem_Tr.mp ht'
      obtain ⟨a, ha⟩ := ne _ hA
      obtain ⟨b, hb⟩ := ne _ hB'
      have hnotsub : ¬ t.1.1 ∪ t.2 ⊆ t.1.2 := fun hsub =>
        disjoint_left.mp hd ha (hsub (mem_union_left _ ha))
      rw [mem_coe, mem_filter, mem_Cr]
      refine ⟨⟨⟨hU _ hA _ hB', hB, ?_⟩, ⟨b, mem_inter.mpr ⟨mem_union_right _ hb, hs hb⟩⟩,
        hnotsub, ?_⟩, ?_⟩
      · intro heq
        exact hnotsub heq.le
      · intro hsub
        apply hne
        apply Subset.antisymm hs
        intro x hx
        rcases mem_union.mp (hsub hx) with h | h
        · exact absurd hx (disjoint_left.mp hd h)
        · exact h
      · show (t.1.1 ∪ t.2) ∩ t.1.2 ∈ F
        rw [hinter t ht']
        exact hB'
    · intro t ht t' ht' heq
      have h1 : t ∈ Tr F := ht
      have h2 : t' ∈ Tr F := ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hP, hQ⟩ := heq
      have ea : t.1.1 = t'.1.1 := by rw [← hdiff t h1, ← hdiff t' h2, hP, hQ]
      have eb : t.2 = t'.2 := by rw [← hinter t h1, ← hinter t' h2, hP, hQ]
      exact Prod.ext (Prod.ext ea hQ) eb
  omega

lemma Dj_eq (F : Finset (Finset α)) (h0 : ∅ ∉ F) :
    F.offDiag.filter (fun p => Disjoint p.1 p.2) =
      (F ×ˢ F).filter (fun p => Disjoint p.1 p.2) := by
  ext p
  rw [mem_filter, mem_filter, mem_offDiag, mem_product]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, hd⟩
    exact ⟨⟨h1, h2⟩, hd⟩
  · rintro ⟨⟨h1, h2⟩, hd⟩
    refine ⟨⟨h1, h2, ?_⟩, hd⟩
    intro heq
    rw [heq] at hd
    rcases p.2.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact h0 (he ▸ h2)
    · exact disjoint_left.mp hd hx hx

lemma card_Dj_sum (F : Finset (Finset α)) :
    ((F ×ˢ F).filter (fun p => Disjoint p.1 p.2)).card = ∑ A ∈ F, (Nb F A).card := by
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun A _ => ?_)
  unfold Nb
  rw [card_filter]

lemma card_Tr_sum (F : Finset (Finset α)) : (Tr F).card = ∑ A ∈ F, (Pp F A).card := by
  unfold Tr
  rw [card_filter, sum_product, sum_product]
  refine sum_congr rfl (fun A _ => ?_)
  unfold Pp
  rw [card_filter, sum_product]

lemma Nb_top_empty (F : Finset (Finset α)) (h0 : ∅ ∉ F) : Nb F (F.sup id) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro B hB
  obtain ⟨hBF, hd⟩ := mem_Nb.mp hB
  have hsub : B ⊆ F.sup id := Finset.le_sup (f := id) hBF
  rcases B.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact h0 (he ▸ hBF)
  · exact disjoint_left.mp hd (hsub hx) hx

/-- For each `A`: the pairs below the members disjoint from `A`, against their number and the
number of isolated ones. -/
lemma perA (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (A : Finset α) :
    (Nb F A).card ≤ (Pp F A).card + 1 ∧
      3 * (Nb F A).card ≤ 2 * (Pp F A).card + (Ki F A).card + 3 := by
  rcases (Nb F A).eq_empty_or_nonempty with hN | ⟨B0, hB0⟩
  · rw [hN]
    simp
  · obtain ⟨hB0F, hB0d⟩ := mem_Nb.mp hB0
    have hMF : topOf F A ∈ F := topOf_mem hU hB0F hB0d
    have hMd : Disjoint A (topOf F A) := disjoint_topOf F A
    have hMN : topOf F A ∈ Nb F A := mem_Nb.mpr ⟨hMF, hMd⟩
    have hle : ∀ B ∈ Nb F A, B ⊆ topOf F A := fun B hB =>
      subset_topOf (mem_Nb.mp hB).1 (mem_Nb.mp hB).2
    have e1 : ((Pp F A).filter (fun q => q.1 = topOf F A)).card +
        ((Pp F A).filter (fun q => ¬ q.1 = topOf F A)).card = (Pp F A).card :=
      card_filter_add_card_filter_not (s := Pp F A) (fun q => q.1 = topOf F A)
    have htop : ((Nb F A).erase (topOf F A)).card ≤
        ((Pp F A).filter (fun q => q.1 = topOf F A)).card := by
      apply card_le_card_of_injOn (fun B' => (topOf F A, B'))
      · intro B' hB'
        obtain ⟨hne, hB'N⟩ := mem_erase.mp hB'
        rw [mem_coe, mem_filter, mem_Pp]
        exact ⟨⟨⟨hMF, (mem_Nb.mp hB'N).1⟩, hMd, hle B' hB'N, hne⟩, rfl⟩
      · intro x _ y _ h
        exact (Prod.mk.inj h).2
    have e2 : (Ki F A).card + (((Nb F A).erase (topOf F A)).filter (fun K =>
        ¬ ((∀ B' ∈ F, B' ⊆ K → B' = K) ∧
          (∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A)))).card =
        ((Nb F A).erase (topOf F A)).card :=
      card_filter_add_card_filter_not (s := (Nb F A).erase (topOf F A)) (fun K =>
        (∀ B' ∈ F, B' ⊆ K → B' = K) ∧ (∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A))
    have hsub : ((Nb F A).erase (topOf F A)).filter (fun K =>
        ¬ ((∀ B' ∈ F, B' ⊆ K → B' = K) ∧
          (∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A))) ⊆
        ((Pp F A).filter (fun q => ¬ q.1 = topOf F A)).image Prod.fst ∪
          ((Pp F A).filter (fun q => ¬ q.1 = topOf F A)).image Prod.snd := by
      intro K hK
      obtain ⟨hKe, hKn⟩ := mem_filter.mp hK
      obtain ⟨hKM, hKN⟩ := mem_erase.mp hKe
      obtain ⟨hKF, hKd⟩ := mem_Nb.mp hKN
      rw [mem_union, mem_image, mem_image]
      by_cases hat : ∀ B' ∈ F, B' ⊆ K → B' = K
      · have hup : ¬ ∀ B ∈ F, Disjoint A B → K ⊆ B → B = K ∨ B = topOf F A := fun h =>
          hKn ⟨hat, h⟩
        push Not at hup
        obtain ⟨B, hBF, hBd, hKB, hBK, hBM⟩ := hup
        right
        refine ⟨(B, K), ?_, rfl⟩
        rw [mem_filter, mem_Pp]
        exact ⟨⟨⟨hBF, hKF⟩, hBd, hKB, fun h => hBK h.symm⟩, hBM⟩
      · push Not at hat
        obtain ⟨B', hB'F, hB'K, hne⟩ := hat
        left
        refine ⟨(K, B'), ?_, rfl⟩
        rw [mem_filter, mem_Pp]
        exact ⟨⟨⟨hKF, hB'F⟩, hKd, hB'K, hne⟩, hKM⟩
    have c1 := card_le_card hsub
    have c2 := card_union_le (((Pp F A).filter (fun q => ¬ q.1 = topOf F A)).image Prod.fst)
      (((Pp F A).filter (fun q => ¬ q.1 = topOf F A)).image Prod.snd)
    have c3 := card_image_le (s := (Pp F A).filter (fun q => ¬ q.1 = topOf F A)) (f := Prod.fst)
    have c4 := card_image_le (s := (Pp F A).filter (fun q => ¬ q.1 = topOf F A)) (f := Prod.snd)
    have hk : ((Nb F A).erase (topOf F A)).card = (Nb F A).card - 1 := card_erase_of_mem hMN
    have hpos : 1 ≤ (Nb F A).card := card_pos.mpr ⟨_, hMN⟩
    constructor <;> omega

/-- Three isolated members force crossing pairs whose intersection is not a member. -/
lemma iso_pairs (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (A : Finset α)
    (h3 : 3 ≤ (Ki F A).card) : (Ki F A).offDiag ⊆ EX F := by
  intro p hp
  obtain ⟨hK1, hK2, hne⟩ := mem_offDiag.mp hp
  obtain ⟨⟨-, hF1, -⟩, hat1, -⟩ := mem_Ki.mp hK1
  obtain ⟨⟨-, hF2, -⟩, hat2, -⟩ := mem_Ki.mp hK2
  have hunion : ∀ K ∈ Ki F A, ∀ K' ∈ Ki F A, K ≠ K' → K ∪ K' = topOf F A := by
    intro K hK K' hK' hKK
    obtain ⟨⟨-, hF, hd⟩, hat, hup⟩ := mem_Ki.mp hK
    obtain ⟨⟨-, hF', hd'⟩, -, -⟩ := mem_Ki.mp hK'
    rcases hup (K ∪ K') (hU K hF K' hF') (disjoint_union_right.mpr ⟨hd, hd'⟩)
      subset_union_left with h | h
    · exfalso
      apply hKK
      have hsub : K' ⊆ K := by
        rw [← h]
        exact subset_union_right
      exact (hat K' hF' hsub).symm
    · exact h
  have hns1 : ¬ p.1 ⊆ p.2 := fun h => hne (hat2 p.1 hF1 h)
  have hns2 : ¬ p.2 ⊆ p.1 := fun h => hne (hat1 p.2 hF2 h).symm
  have hmeet : (p.1 ∩ p.2).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hdis
    have hlt : ({p.1, p.2} : Finset (Finset α)).card < (Ki F A).card := by
      have := card_le_two (a := p.1) (b := p.2)
      omega
    obtain ⟨K3, hK3, hK3n⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_insert, mem_singleton, not_or] at hK3n
    obtain ⟨⟨-, hF3, -⟩, hat3, -⟩ := mem_Ki.mp hK3
    have e1 := hunion p.1 hK1 p.2 hK2 hne
    have e2 := hunion K3 hK3 p.1 hK1 hK3n.1
    have hsub : p.2 ⊆ K3 := by
      intro x hx
      have hx' : x ∈ K3 ∪ p.1 := by
        rw [e2, ← e1]
        exact mem_union_right _ hx
      rcases mem_union.mp hx' with h | h
      · exact h
      · exact absurd hx (disjoint_left.mp hdis h)
    exact hK3n.2 (hat3 p.2 hF2 hsub).symm
  unfold EX
  rw [mem_filter, mem_Cr]
  refine ⟨⟨⟨hF1, hF2, hne⟩, hmeet, hns1, hns2⟩, ?_⟩
  intro hin
  exact hns1 (inter_eq_left.mp (hat1 _ hin inter_subset_left))

lemma sum_bound (F : Finset (Finset α)) (U : Finset α) (hUF : U ∈ F) (k g : Finset α → ℕ)
    (c w : ℕ) (hk : k U = 0) (h : ∀ A ∈ F, c * k A ≤ g A + w) :
    c * ∑ A ∈ F, k A ≤ ∑ A ∈ F, g A + w * (F.card - 1) := by
  have h1 : ∑ A ∈ F.erase U, c * k A ≤ ∑ A ∈ F.erase U, (g A + w) :=
    sum_le_sum (fun A hA => h A (mem_of_mem_erase hA))
  have h2 : ∑ A ∈ F.erase U, (g A + w) = ∑ A ∈ F.erase U, g A + (F.card - 1) * w := by
    rw [sum_add_distrib, sum_const, card_erase_of_mem hUF, smul_eq_mul]
  have h3 : ∑ A ∈ F.erase U, g A ≤ ∑ A ∈ F, g A := sum_le_sum_of_subset (erase_subset U F)
  have h4 : c * ∑ A ∈ F, k A = ∑ A ∈ F.erase U, c * k A := by
    rw [← add_sum_erase F k hUF, hk, zero_add, mul_sum]
  have h5 : (F.card - 1) * w = w * (F.card - 1) := Nat.mul_comm _ _
  omega

/-- All but at most `n - 1` ordered disjoint pairs get a triple of their own. -/
lemma disj_le_triples (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card ≤ (Tr F).card + (F.card - 1) := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · subst hF
    simp
  · have hD : (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card = ∑ A ∈ F, (Nb F A).card := by
      rw [Dj_eq F h0, card_Dj_sum]
    have hUF : F.sup id ∈ F := sup_mem_uc F hU F (Subset.refl _) hF
    have hk0 : (Nb F (F.sup id)).card = 0 := by
      rw [Nb_top_empty F h0, card_empty]
    have hb := sum_bound F (F.sup id) hUF (fun A => (Nb F A).card) (fun A => (Pp F A).card) 1 1
      hk0 (fun A _ => by
        show 1 * (Nb F A).card ≤ (Pp F A).card + 1
        have := (perA F hU A).1
        omega)
    rw [hD, card_Tr_sum]
    omega

/-- Three times the number of ordered disjoint pairs is at most the number of ordered meeting
pairs plus `n - 1`. -/
theorem key (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    3 * (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card ≤
      (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card + (F.card - 1) := by
  have h2 := cells F hU h0
  have h3 := triples_le F hU h0
  have h4 := disj_le_triples F hU h0
  omega

/-- The arithmetic behind the main count. -/
lemma arith (n D Io C T e i : ℕ) (hn : 13 ≤ n) (h1 : D + Io = n * n - n)
    (h2 : 2 * D + C ≤ Io) (h3 : T + e ≤ C)
    (h5 : 3 * D ≤ 2 * T + (i + 3) * (n - 1)) (h6 : 3 ≤ i → i * i ≤ e + i) :
    72 * D + 23 ≤ 17 * (n * n) + 10 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  rw [hm] at h5
  have hexp : (m + 1) * (m + 1) = m * m + m + (m + 1) := by ring
  have hnn : (m + 1) * (m + 1) - (m + 1) = m * m + m := by omega
  rw [hnn] at h1
  have key : 9 * D + 2 * e ≤ 2 * (m * m + m) + (i + 3) * m := by omega
  by_cases hi : 3 ≤ i
  · have h6' := h6 hi
    zify at key h6' ⊢
    nlinarith [sq_nonneg ((m : ℤ) + 2 - 4 * (i : ℤ))]
  · have hX : (i + 3) * m ≤ 5 * m := Nat.mul_le_mul_right m (by omega)
    have hmm : 12 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    omega

/-- For at least 13 members: `72 D + 23 ≤ 17 n² + 10 n`, where `D` is the number of ordered
disjoint pairs. -/
theorem key72 (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F)
    (hn : 13 ≤ F.card) :
    72 * (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card + 23 ≤
      17 * (F.card * F.card) + 10 * F.card := by
  have hF : F.Nonempty := card_pos.mp (by omega)
  have hUF : F.sup id ∈ F := sup_mem_uc F hU F (Subset.refl _) hF
  have hs := card_filter_add_card_filter_not (s := F.offDiag)
    (fun p : Finset α × Finset α => Disjoint p.1 p.2)
  have hfilt : F.offDiag.filter (fun p => ¬ Disjoint p.1 p.2) =
      F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) := by
    apply filter_congr
    intro p _
    rw [disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
  rw [hfilt, offDiag_card] at hs
  have h2 := cells F hU h0
  have h3 := triples_le F hU h0
  have hD : (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card = ∑ A ∈ F, (Nb F A).card := by
    rw [Dj_eq F h0, card_Dj_sum]
  have hT := card_Tr_sum F
  have hk0 : (Nb F (F.sup id)).card = 0 := by
    rw [Nb_top_empty F h0, card_empty]
  have h5 : 3 * (F.offDiag.filter (fun p => Disjoint p.1 p.2)).card ≤
      2 * (Tr F).card + (F.sup (fun A => (Ki F A).card) + 3) * (F.card - 1) := by
    have hb := sum_bound F (F.sup id) hUF (fun A => (Nb F A).card)
      (fun A => 2 * (Pp F A).card) 3 (F.sup (fun A => (Ki F A).card) + 3) hk0 (fun A hA => by
        show 3 * (Nb F A).card ≤ 2 * (Pp F A).card + (F.sup (fun A => (Ki F A).card) + 3)
        have ha := (perA F hU A).2
        have hb : (Ki F A).card ≤ F.sup (fun A => (Ki F A).card) :=
          Finset.le_sup (f := fun A => (Ki F A).card) hA
        omega)
    rw [← mul_sum] at hb
    rw [hD, hT]
    exact hb
  have h6 : 3 ≤ F.sup (fun A => (Ki F A).card) →
      F.sup (fun A => (Ki F A).card) * F.sup (fun A => (Ki F A).card) ≤
        (EX F).card + F.sup (fun A => (Ki F A).card) := by
    intro h3i
    obtain ⟨A, hA, hAi⟩ := exists_mem_eq_sup F hF (fun A => (Ki F A).card)
    rw [hAi] at h3i ⊢
    have hc := card_le_card (iso_pairs F hU A h3i)
    rw [offDiag_card] at hc
    have : (Ki F A).card ≤ (Ki F A).card * (Ki F A).card := Nat.le_mul_self _
    omega
  exact arith F.card _ _ _ _ _ _ hn hs h2 h3 h5 h6

/-- Every unordered meeting couple is counted twice among the ordered meeting pairs. -/
lemma bridge (F : Finset (Finset α)) :
    (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card =
      2 * OMA.S_mo_437709_c2.meetingCouples F := by
  unfold OMA.S_mo_437709_c2.meetingCouples
  have hmaps : Set.MapsTo (fun p : Finset α × Finset α => ({p.1, p.2} : Finset (Finset α)))
      (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) : Finset (Finset α × Finset α))
      ((F.powersetCard 2).filter
        (fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A ∩ B).Nonempty) : Finset (Finset (Finset α))) := by
    intro p hp
    rw [mem_coe, mem_filter, mem_offDiag] at hp
    obtain ⟨⟨hp1, hp2, h12⟩, hn⟩ := hp
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, card_pair h12⟩, p.1, mem_insert_self _ _, p.2,
      mem_insert_of_mem (mem_singleton_self _), h12, hn⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp1
    · rw [mem_singleton.mp hx]
      exact hp2
  rw [card_eq_sum_card_fiberwise hmaps, sum_const_nat (m := 2), mul_comm]
  intro P hP
  rw [mem_filter, mem_powersetCard] at hP
  obtain ⟨⟨hPF, hP2⟩, A, hA, B, hB, hAB, hne⟩ := hP
  have hPe : P = {A, B} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hA
      · rw [mem_singleton.mp hx]
        exact hB
    · rw [hP2, card_pair hAB]
  subst hPe
  have hfib : ((F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).filter
      (fun p => ({p.1, p.2} : Finset (Finset α)) = {A, B})) = {(A, B), (B, A)} := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hu, hv, huv⟩, hn⟩, he⟩
      have hu' : u ∈ ({A, B} : Finset (Finset α)) := by
        rw [← he]
        exact mem_insert_self _ _
      have hv' : v ∈ ({A, B} : Finset (Finset α)) := by
        rw [← he]
        exact mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hu' hv'
      rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
      · exact absurd (hu'.trans hv'.symm) huv
      · exact Or.inl ⟨hu', hv'⟩
      · exact Or.inr ⟨hu', hv'⟩
      · exact absurd (hu'.trans hv'.symm) huv
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hPF (mem_insert_self _ _), hPF (mem_insert_of_mem (mem_singleton_self _)), hAB⟩,
          hne⟩, rfl⟩
      · refine ⟨⟨⟨hPF (mem_insert_of_mem (mem_singleton_self _)), hPF (mem_insert_self _ _),
          hAB.symm⟩, ?_⟩, pair_comm _ _⟩
        rw [inter_comm]
        exact hne
  refine (congrArg Finset.card hfib).trans (card_pair ?_)
  intro h
  exact hAB (Prod.mk.inj h).1

/-- The bound in natural numbers: `(n - 1)(3n - 1) ≤ 8 I` for `n ≥ 1`, without subtraction. -/
lemma count_bound (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F)
    (hn : 1 ≤ F.card) :
    3 * (F.card * F.card) + 1 ≤ 8 * OMA.S_mo_437709_c2.meetingCouples F + 4 * F.card := by
  have hk := key F hU h0
  have hb := bridge F
  have hs := card_filter_add_card_filter_not (s := F.offDiag)
    (fun p : Finset α × Finset α => Disjoint p.1 p.2)
  have hfilt : F.offDiag.filter (fun p => ¬ Disjoint p.1 p.2) =
      F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) := by
    apply filter_congr
    intro p _
    rw [disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
  rw [hfilt, offDiag_card] at hs
  have hq : F.card ≤ F.card * F.card := Nat.le_mul_self _
  omega

lemma explicit_bound (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F) :
    (3 / 4 - 1 / (4 * (F.card : ℚ))) * (F.card.choose 2 : ℚ) ≤
      (OMA.S_mo_437709_c2.meetingCouples F : ℚ) := by
  rcases Nat.eq_zero_or_pos F.card with hn | hn
  · rw [hn]
    simp
  · have hc := count_bound F hU h0 hn
    have hq : (3 : ℚ) * ((F.card : ℚ) * F.card) + 1 ≤
        8 * (OMA.S_mo_437709_c2.meetingCouples F : ℚ) + 4 * F.card := by
      exact_mod_cast hc
    have hne : (F.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_choose_two]
    have e : (3 / 4 - 1 / (4 * (F.card : ℚ))) * ((F.card : ℚ) * ((F.card : ℚ) - 1) / 2) =
        (3 * ((F.card : ℚ) * F.card) + 1 - 4 * F.card) / 8 := by
      field_simp
      ring
    rw [e]
    linarith

/-- For at least 13 members, in natural numbers: `55 n² + 23 ≤ 144 I + 82 n`. -/
lemma count_bound72 (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F)
    (hn : 13 ≤ F.card) :
    55 * (F.card * F.card) + 23 ≤ 144 * OMA.S_mo_437709_c2.meetingCouples F + 82 * F.card := by
  have hk := key72 F hU h0 hn
  have hb := bridge F
  have hs := card_filter_add_card_filter_not (s := F.offDiag)
    (fun p : Finset α × Finset α => Disjoint p.1 p.2)
  have hfilt : F.offDiag.filter (fun p => ¬ Disjoint p.1 p.2) =
      F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) := by
    apply filter_congr
    intro p _
    rw [disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]
  rw [hfilt, offDiag_card] at hs
  have hq : F.card ≤ F.card * F.card := Nat.le_mul_self _
  omega

lemma three_quarters (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (h0 : ∅ ∉ F)
    (hN : 28 ≤ F.card) :
    (3 / 4 : ℚ) * (F.card.choose 2 : ℚ) ≤ (OMA.S_mo_437709_c2.meetingCouples F : ℚ) := by
  have hc := count_bound72 F hU h0 (by omega)
  have hq : 28 * F.card ≤ F.card * F.card := Nat.mul_le_mul_right F.card hN
  have hnat : 3 * (F.card * F.card) ≤
      8 * OMA.S_mo_437709_c2.meetingCouples F + 3 * F.card := by
    omega
  have hq' : (3 : ℚ) * ((F.card : ℚ) * F.card) ≤
      8 * (OMA.S_mo_437709_c2.meetingCouples F : ℚ) + 3 * F.card := by
    exact_mod_cast hnat
  rw [Nat.cast_choose_two]
  nlinarith [hq']

lemma beyond_three_quarters (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h0 : ∅ ∉ F) (hN : 100 ≤ F.card) :
    (19 / 25 : ℚ) * (F.card.choose 2 : ℚ) ≤ (OMA.S_mo_437709_c2.meetingCouples F : ℚ) := by
  have hc := count_bound72 F hU h0 (by omega)
  have hq : 100 * F.card ≤ F.card * F.card := Nat.mul_le_mul_right F.card hN
  have hnat : 19 * (F.card * F.card) ≤
      50 * OMA.S_mo_437709_c2.meetingCouples F + 19 * F.card := by
    omega
  have hq' : (19 : ℚ) * ((F.card : ℚ) * F.card) ≤
      50 * (OMA.S_mo_437709_c2.meetingCouples F : ℚ) + 19 * F.card := by
    exact_mod_cast hnat
  rw [Nat.cast_choose_two]
  nlinarith [hq']

end OMA_H_uc437709

theorem OMA.solution : type_of% @OMA.S_mo_437709_c2.main := by
  refine ⟨?_, ?_, ?_, ⟨19 / 25, by norm_num, 100, ?_⟩⟩
  · intro α _ F hU h0 hN
    exact OMA_H_uc437709.three_quarters F hU h0 hN
  · intro α _ F hU h0
    exact OMA_H_uc437709.explicit_bound F hU h0
  · refine ⟨{{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}, by decide, by decide, by decide, ?_⟩
    have h1 : ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset ℕ)).card = 7 := by
      decide
    have h2 : OMA.S_mo_437709_c2.meetingCouples
        ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset ℕ)) = 15 := by
      decide
    rw [h1, h2]
    norm_num [Nat.choose]
  · intro α _ F hU h0 hN
    exact OMA_H_uc437709.beyond_three_quarters F hU h0 hN
