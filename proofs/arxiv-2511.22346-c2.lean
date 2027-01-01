import OMAStatements.S_arxiv_2511_22346_c2
import Mathlib

namespace SwRook
open OMA.S_arxiv_2511_22346_c2

lemma sw_images {P : Finset (ℕ × ℕ)} {k : ℕ} {p q : Placement P k} (h : Switch P k p q) :
    p.1.image Prod.fst = q.1.image Prod.fst ∧ p.1.image Prod.snd = q.1.image Prod.snd := by
  obtain ⟨a, ha, b, hb, hab, -, hq⟩ := h
  have hp : p.1 = insert a (insert b ((p.1.erase a).erase b)) := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.insert_erase ha]
  constructor
  · rw [hq]; conv_lhs => rw [hp]
    simp only [Finset.image_insert]
  · rw [hq]; conv_lhs => rw [hp]
    simp only [Finset.image_insert]
    rw [Finset.insert_comm]

lemma eqv_images {P : Finset (ℕ × ℕ)} {k : ℕ} {p q : Placement P k} (h : Relation.EqvGen (Switch P k) p q) :
    p.1.image Prod.fst = q.1.image Prod.fst ∧ p.1.image Prod.snd = q.1.image Prod.snd := by
  induction h with
  | rel _ _ h => exact sw_images h
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩

lemma desc_inj {p : Finset (ℕ × ℕ)} (h : IsDescending p) :
    Set.InjOn Prod.fst (p : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (p : Set (ℕ × ℕ)) := by
  constructor
  · intro a ha b hb hab
    by_contra hne
    have := h a ha b hb hne
    omega
  · intro a ha b hb hab
    by_contra hne
    have := h a ha b hb hne
    omega

lemma count {p : Finset (ℕ × ℕ)} (h : IsDescending p) {a : ℕ × ℕ} (ha : a ∈ p) :
    ((p.image Prod.snd).filter (fun x => a.2 < x)).card = ((p.image Prod.fst).filter (fun x => x < a.1)).card := by
  rw [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    by_cases hxa : x = a
    · subst hxa; simp
    · have := h x hx a ha hxa
      omega
  · exact (desc_inj h).1.mono (fun x hx => (Finset.mem_filter.1 hx).1)
  · exact (desc_inj h).2.mono (fun x hx => (Finset.mem_filter.1 hx).1)

lemma desc_sub {p q : Finset (ℕ × ℕ)} (hp : IsDescending p) (hq : IsDescending q)
    (h1 : p.image Prod.fst = q.image Prod.fst) (h2 : p.image Prod.snd = q.image Prod.snd) : p ⊆ q := by
  intro a ha
  have : a.1 ∈ q.image Prod.fst := h1 ▸ Finset.mem_image_of_mem _ ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 this
  have hc := count hp ha
  have hc' := count hq hb
  rw [h1, h2, ← hba, ← hc'] at hc
  have ha2 : a.2 ∈ q.image Prod.snd := h2 ▸ Finset.mem_image_of_mem _ ha
  have hb2 : b.2 ∈ q.image Prod.snd := Finset.mem_image_of_mem _ hb
  have key : a.2 = b.2 := by
    rcases lt_trichotomy a.2 b.2 with hlt | heq | hlt
    · exfalso
      refine absurd hc (ne_of_gt (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hlt.trans hx.2⟩
      · have : b.2 ∈ (q.image Prod.snd).filter (fun x => b.2 < x) := by
          rw [he]; exact Finset.mem_filter.2 ⟨hb2, hlt⟩
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
    · exact heq
    · exfalso
      refine absurd hc (ne_of_lt (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hlt.trans hx.2⟩
      · have : a.2 ∈ (q.image Prod.snd).filter (fun x => a.2 < x) := by
          rw [he]; exact Finset.mem_filter.2 ⟨ha2, hlt⟩
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
  have : a = b := Prod.ext hba.symm key
  exact this ▸ hb

lemma exists_desc (μ : YoungDiagram) (k : ℕ) : ∀ (N : ℕ) (p : Placement μ.cells k), ∑ x ∈ p.1, x.1 * x.2 = N →
    ∃ q : Placement μ.cells k, Relation.EqvGen (Switch μ.cells k) p q ∧ IsDescending q.1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN
  by_cases hd : IsDescending p.1
  · exact ⟨p, .refl _, hd⟩
  obtain ⟨a, ha, b, hb, h1, h2⟩ : ∃ a ∈ p.1, ∃ b ∈ p.1, a.1 < b.1 ∧ a.2 < b.2 := by
    unfold IsDescending at hd
    push Not at hd
    obtain ⟨a, ha, b, hb, hne, h1, h2⟩ := hd
    have e1 : a.1 ≠ b.1 := fun h => hne (p.2.2.2.1 ha hb h)
    have e2 : a.2 ≠ b.2 := fun h => hne (p.2.2.2.2 ha hb h)
    rcases lt_or_gt_of_ne e1 with h | h
    · exact ⟨a, ha, b, hb, h, lt_of_le_of_ne (h1 h) e2⟩
    · exact ⟨b, hb, a, ha, h, lt_of_le_of_ne (h2 h) e2.symm⟩
  have hab : a ≠ b := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  obtain ⟨hsub, hcard, hi1, hi2⟩ := p.2
  set r := (p.1.erase a).erase b with hr
  have hbr : b ∈ p.1.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hp : p.1 = insert a (insert b r) := by
    rw [hr, Finset.insert_erase hbr, Finset.insert_erase ha]
  have hrp : ∀ x ∈ r, x ∈ p.1 ∧ x ≠ a ∧ x ≠ b := by
    intro x hx
    simp only [hr, Finset.mem_erase] at hx
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  have hra : ∀ x ∈ r, x.1 ≠ a.1 ∧ x.2 ≠ a.2 ∧ x.1 ≠ b.1 ∧ x.2 ≠ b.2 := by
    intro x hx
    obtain ⟨h, h', h''⟩ := hrp x hx
    exact ⟨fun e => h' (hi1 h ha e), fun e => h' (hi2 h ha e), fun e => h'' (hi1 h hb e), fun e => h'' (hi2 h hb e)⟩
  have hn2 : (b.1, a.2) ∉ r := fun h => (hra _ h).2.2.1 rfl
  have hn1 : (a.1, b.2) ∉ insert (b.1, a.2) r := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · have := congrArg Prod.fst h; simp only at this; omega
    · exact (hra _ h).1 rfl
  have hm1 : b ∉ r := by simp [hr]
  have hm2 : a ∉ insert b r := by simp [hr, hab]
  have hbμ : b ∈ μ.cells := hsub hb
  have hrect : ∀ x y, x ≤ b.1 → y ≤ b.2 → (x, y) ∈ μ.cells := fun x y hx hy =>
    μ.isLowerSet (show (x, y) ≤ b from ⟨hx, hy⟩) hbμ
  let q : Placement μ.cells k := ⟨insert (a.1, b.2) (insert (b.1, a.2) r), by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact hrect _ _ h1.le le_rfl
      · exact hrect _ _ le_rfl h2.le
      · exact hsub (hrp x hx).1
    · rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, ← hcard, hp,
        Finset.card_insert_of_notMem hm2, Finset.card_insert_of_notMem hm1]
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · rfl
      · simp only at hxy; omega
      · exact absurd hxy.symm (hra _ hy).1
      · simp only at hxy; omega
      · rfl
      · exact absurd hxy.symm (hra _ hy).2.2.1
      · exact absurd hxy (hra _ hx).1
      · exact absurd hxy (hra _ hx).2.2.1
      · exact hi1 (hrp x hx).1 (hrp y hy).1 hxy
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · rfl
      · simp only at hxy; omega
      · exact absurd hxy.symm (hra _ hy).2.2.2
      · simp only at hxy; omega
      · rfl
      · exact absurd hxy.symm (hra _ hy).2.1
      · exact absurd hxy (hra _ hx).2.2.2
      · exact absurd hxy (hra _ hx).2.1
      · exact hi2 (hrp x hx).1 (hrp y hy).1 hxy⟩
  have hsw : Switch μ.cells k p q := by
    refine ⟨a, ha, b, hb, hab, ?_, rfl⟩
    rintro ⟨x, y⟩ hx
    rw [Finset.mem_product, Finset.uIcc_of_le h1.le, Finset.uIcc_of_le h2.le] at hx
    exact hrect x y (Finset.mem_Icc.1 hx.1).2 (Finset.mem_Icc.1 hx.2).2
  have hlt : ∑ x ∈ q.1, x.1 * x.2 < N := by
    rw [← hN, hp, Finset.sum_insert hm2, Finset.sum_insert hm1]
    change ∑ x ∈ insert (a.1, b.2) (insert (b.1, a.2) r), x.1 * x.2 < _
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2]
    simp only
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h2
    rw [hc, he]
    nlinarith [Nat.zero_le (c * e), Nat.zero_le c, Nat.zero_le e]
  obtain ⟨q', hq', hd'⟩ := ih _ hlt q rfl
  exact ⟨q', .trans _ _ _ (.rel _ _ hsw) hq', hd'⟩

lemma desc_eq {P : Finset (ℕ × ℕ)} {k : ℕ} {p q : Placement P k} (hp : IsDescending p.1) (hq : IsDescending q.1)
    (h : p.1.image Prod.fst = q.1.image Prod.fst ∧ p.1.image Prod.snd = q.1.image Prod.snd) : p = q :=
  Subtype.ext ((desc_sub hp hq h.1 h.2).antisymm (desc_sub hq hp h.1.symm h.2.symm))

end SwRook

open OMA.S_arxiv_2511_22346_c2 SwRook in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_22346_c2.main := by
  intro μ k
  refine ⟨fun p q => ⟨eqv_images, fun h => ?_⟩, fun p => ?_, ?_⟩
  · obtain ⟨p', hp, hpd⟩ := exists_desc μ k _ p rfl
    obtain ⟨q', hq, hqd⟩ := exists_desc μ k _ q rfl
    have h1 := eqv_images hp
    have h2 := eqv_images hq
    have : p' = q' := desc_eq hpd hqd
      ⟨h1.1.symm.trans (h.1.trans h2.1), h1.2.symm.trans (h.2.trans h2.2)⟩
    subst this
    exact .trans _ _ _ hp (.symm _ _ hq)
  · obtain ⟨q, hq, hqd⟩ := exists_desc μ k _ p rfl
    refine ⟨q, ⟨hq, hqd⟩, fun q' ⟨hq', hqd'⟩ => ?_⟩
    have h1 := eqv_images hq
    have h2 := eqv_images hq'
    exact desc_eq hqd' hqd ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
  · unfold switchingRookNumber
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun s => Quot.mk _ (⟨s.1, s.2.1, s.2.2.1, (desc_inj s.2.2.2).1, (desc_inj s.2.2.2).2⟩ : Placement μ.cells k)) ⟨?_, ?_⟩)
    · intro s t hst
      have := desc_eq (p := (⟨s.1, s.2.1, s.2.2.1, (desc_inj s.2.2.2).1, (desc_inj s.2.2.2).2⟩ : Placement μ.cells k))
        (q := ⟨t.1, t.2.1, t.2.2.1, (desc_inj t.2.2.2).1, (desc_inj t.2.2.2).2⟩) s.2.2.2 t.2.2.2
        (eqv_images (Quot.eqvGen_exact hst))
      exact Subtype.ext (congrArg (fun q : Placement μ.cells k => q.1) this)
    · intro x
      induction x using Quot.ind with
      | mk p =>
        obtain ⟨q, hq, hqd⟩ := exists_desc μ k _ p rfl
        exact ⟨⟨q.1, q.2.1, q.2.2.1, hqd⟩, (Quot.eqvGen_sound hq).symm⟩
