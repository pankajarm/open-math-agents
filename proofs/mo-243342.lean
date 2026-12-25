import OMAStatements.S_mo_243342
import Mathlib
namespace OMA_H_S
open OMA.S_mo_243342

theorem mem_lim (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) (A : Set (ℕ × ℕ)) :
    A ∈ lim U V ↔ {i | {n | (i, n) ∈ A} ∈ V i} ∈ U := Iff.rfl

theorem down (P : Type) [PartialOrder P] (X Y : Type) (f : X → Y) (U : Ultrafilter X)
    (h : Preserves P U) : Preserves P (U.map f) := by
  intro x p
  obtain ⟨q, hq, A, hA, hd⟩ := h (fun a => x (f a)) p
  refine ⟨q, hq, f '' A, ?_, ?_⟩
  · exact Ultrafilter.mem_map.2 (Filter.mem_of_superset hA (Set.subset_preimage_image f A))
  · rcases hd with hd | hd
    · left
      rintro _ ⟨a, ha, rfl⟩
      exact hd a ha
    · right
      rintro _ ⟨a, ha, rfl⟩
      exact hd a ha

theorem up (P : Type) [PartialOrder P] (hF : FiniteCovering P)
    (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ)
    (hU : Preserves P U) (hV : ∀ i, Preserves P (V i)) : Preserves P (lim U V) := by
  classical
  intro x p
  let D : ℕ → P → Set ℕ → Bool → Prop := fun i y A b =>
    A ∈ V i ∧ (b = true → ∀ n ∈ A, Forces y (x (i, n))) ∧
      (b = false → ∀ n ∈ A, ForcesNot y (x (i, n)))
  have hM : ∀ i, ∃ M : Set P, (∀ y ∈ M, ∃ A b, D i y A b) ∧
      (∀ y ∈ M, ∀ y' ∈ M, ∀ r, r ≤ y → r ≤ y' → y = y') ∧
      (∀ p, ∃ q ≤ p, ∃ y ∈ M, q ≤ y) := by
    intro i
    let S : Set (Set P) := {M | (∀ y ∈ M, ∃ A b, D i y A b) ∧
      (∀ y ∈ M, ∀ y' ∈ M, ∀ r, r ≤ y → r ≤ y' → y = y')}
    obtain ⟨M, hM⟩ : ∃ M, Maximal (· ∈ S) M := by
      apply zorn_subset
      intro c hc hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro y ⟨s, hs, hy⟩
        exact (hc hs).1 y hy
      · rintro y ⟨s, hs, hy⟩ y' ⟨s', hs', hy'⟩ r h1 h2
        rcases hch.total hs hs' with h | h
        · exact (hc hs').2 y (h hy) y' hy' r h1 h2
        · exact (hc hs).2 y hy y' (h hy') r h1 h2
    refine ⟨M, hM.1.1, hM.1.2, fun p => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, A, hA, hd⟩ := hV i (fun n => x (i, n)) p
    have hD : ∃ A b, D i q A b := by
      rcases hd with hd | hd
      · exact ⟨A, true, hA, fun _ => hd, fun h => by simp at h⟩
      · exact ⟨A, false, hA, fun h => by simp at h, fun _ => hd⟩
    have hins : insert q M ∈ S := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Set.mem_insert_iff.1 hy with rfl | hy
        · exact hD
        · exact hM.1.1 y hy
      · intro y hy y' hy' r h1 h2
        rcases Set.mem_insert_iff.1 hy with e | hyM
        · rcases Set.mem_insert_iff.1 hy' with e' | hyM'
          · rw [e, e']
          · rw [e] at h1
            exact absurd h2 (hcon r (h1.trans hq) y' hyM')
        · rcases Set.mem_insert_iff.1 hy' with e' | hyM'
          · rw [e'] at h2
            exact absurd h1 (hcon r (h2.trans hq) y hyM)
          · exact hM.1.2 y hyM y' hyM' r h1 h2
    have hqM : q ∈ M := hM.2 hins (Set.subset_insert q M) (Set.mem_insert q M)
    exact hcon q hq q hqM le_rfl
  choose M hMD hMa hMd using hM
  let g : ℕ → P → LowerSet P := fun i y =>
    ⟨{r | y ∈ M i ∧ r ≤ y}, fun a b hab h => ⟨h.1, hab.trans h.2⟩⟩
  obtain ⟨q, hq, F, hFq⟩ := hF P g
    (fun i y y' r h h' => hMa i y h.1 y' h'.1 r h.2 h'.2)
    (fun i p => by
      obtain ⟨q, hq, y, hy, hqy⟩ := hMd i p
      exact ⟨q, hq, y, hy, hqy⟩) p
  have hch : ∀ i y, ∃ A b, y ∈ M i → D i y A b := by
    intro i y
    by_cases h : y ∈ M i
    · obtain ⟨A, b, hd⟩ := hMD i y h
      exact ⟨A, b, fun _ => hd⟩
    · exact ⟨∅, true, fun h' => absurd h' h⟩
  choose A b hAb using hch
  let B : ℕ → Set ℕ := fun i => ⋂ y ∈ {y | y ∈ F i ∧ y ∈ M i}, A i y
  have hB : ∀ i, B i ∈ V i := by
    intro i
    have hfin : {y | y ∈ F i ∧ y ∈ M i}.Finite := (F i).finite_toSet.subset (fun y hy => hy.1)
    exact (Filter.biInter_mem hfin).2 (fun y hy => (hAb i y hy.2).1)
  let z : ℕ → LowerSet P := fun i =>
    ⟨{r | ∃ y ∈ F i, y ∈ M i ∧ r ≤ y ∧ b i y = true}, fun a c hab ⟨y, h1, h2, h3, h4⟩ =>
      ⟨y, h1, h2, hab.trans h3, h4⟩⟩
  obtain ⟨q', hq', C, hC, hd⟩ := hU z q
  refine ⟨q', hq'.trans hq, {a | a.1 ∈ C ∧ a.2 ∈ B a.1}, ?_, ?_⟩
  · rw [mem_lim]
    refine Filter.mem_of_superset hC (fun i hi => ?_)
    exact Filter.mem_of_superset (hB i) (fun n hn => ⟨hi, hn⟩)
  have hBA : ∀ i n y, n ∈ B i → y ∈ F i → y ∈ M i → n ∈ A i y := by
    intro i n y hn h1 h2
    exact Set.mem_iInter₂.1 hn y ⟨h1, h2⟩
  rcases hd with hd | hd
  · left
    rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr
    obtain ⟨s, hs, y, h1, h2, h3, h4⟩ := hd i hi r hr
    obtain ⟨t, ht, htx⟩ := (hAb i y h2).2.1 h4 n (hBA i n y hn h1 h2) s h3
    exact ⟨t, ht.trans hs, htx⟩
  · right
    rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr hrx
    obtain ⟨s, hs, y, h1, h2, h3⟩ := hFq i r (hr.trans hq')
    have hsx : s ∈ x (i, n) := (x (i, n)).lower hs hrx
    cases hb : b i y
    · exact (hAb i y h2).2.2 hb n (hBA i n y hn h1 h2) s h3 hsx
    · exact hd i hi s (hs.trans hr) ⟨y, h1, h2, h3, hb⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_243342.main := by
  classical
  open OMA.S_mo_243342 in
  refine ⟨fun P _ X Y f U h => OMA_H_S.down P X Y f U h,
    fun P _ hF U V hU hV => OMA_H_S.up P hF U V hU hV, ?_, ?_, ?_⟩
  · intro P _ hF U V
    constructor
    · intro h
      have h1 : (OMA.S_mo_243342.lim U fun _ => V).map Prod.fst = U := by
        refine Ultrafilter.coe_le_coe.1 (fun s hs => ?_)
        change {i | {n : ℕ | i ∈ s} ∈ V} ∈ U
        refine Filter.mem_of_superset hs (fun i hi => ?_)
        exact Filter.univ_mem' (fun _ => hi)
      have h2 : (OMA.S_mo_243342.lim U fun _ => V).map Prod.snd = V := by
        refine Ultrafilter.coe_le_coe.1 (fun s hs => ?_)
        change {i : ℕ | {n : ℕ | n ∈ s} ∈ V} ∈ U
        exact Filter.univ_mem' (fun _ => hs)
      have a := OMA_H_S.down P _ _ Prod.fst _ h
      have b := OMA_H_S.down P _ _ Prod.snd _ h
      rw [h1] at a
      rw [h2] at b
      exact ⟨a, b⟩
    · intro h
      exact OMA_H_S.up P hF U _ h.1 (fun _ => h.2)
  · intro U V hU hV
    constructor
    · rintro ⟨a, c⟩ h
      rw [OMA_H_S.mem_lim] at h
      apply hU a
      refine Filter.mem_of_superset h (fun i hi => ?_)
      obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem hi
      exact (Prod.ext_iff.1 (Set.mem_singleton_iff.1 hn)).1
    · intro h
      obtain ⟨A, hA, hc | hf⟩ := h Prod.fst
      · obtain ⟨c, hc⟩ := hc
        rw [OMA_H_S.mem_lim] at hA
        apply hU c
        refine Filter.mem_of_superset hA (fun i hi => ?_)
        obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem hi
        exact hc _ hn
      · rw [OMA_H_S.mem_lim] at hA
        obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hA
        have hfin : {n | (i, n) ∈ A}.Finite := by
          refine ((hf i).image Prod.snd).subset (fun n hn => ?_)
          exact ⟨(i, n), ⟨hn, rfl⟩, rfl⟩
        obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hi
        apply hV i a
        rw [ha]
        exact rfl
  · intro U hU h
    let x : ℕ → LowerSet OMA.S_mo_243342.Cohen := fun n =>
      ⟨{p | (n, true) ∈ OrderDual.ofDual p.1}, fun a c hab ha => by
        have : OrderDual.ofDual a.1 ⊆ OrderDual.ofDual c.1 := hab
        exact this ha⟩
    let e : OMA.S_mo_243342.Cohen := ⟨OrderDual.toDual ∅, fun n h => by simp at h⟩
    obtain ⟨q, _, A, hA, hd⟩ := h x e
    have hinf : A.Infinite := by
      intro hfin
      obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hA
      apply hU a
      rw [ha]
      exact rfl
    obtain ⟨n, hn, hnq⟩ := hinf.exists_notMem_finset ((OrderDual.ofDual q.1).image Prod.fst)
    have hq : ∀ b, (n, b) ∉ OrderDual.ofDual q.1 := fun b hb =>
      hnq (Finset.mem_image.2 ⟨(n, b), hb, rfl⟩)
    have ext : ∀ b : Bool, ∃ r ≤ q, (n, b) ∈ OrderDual.ofDual r.1 := by
      intro b
      refine ⟨⟨OrderDual.toDual (insert (n, b) (OrderDual.ofDual q.1)), fun m hm => ?_⟩, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hm
        change (m, true) ∈ insert (n, b) (OrderDual.ofDual q.1) at h1
        change (m, false) ∈ insert (n, b) (OrderDual.ofDual q.1) at h2
        rw [Finset.mem_insert, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, hb⟩ | h1
        · rcases h2 with ⟨_, hb'⟩ | h2
          · rw [← hb] at hb'
            exact Bool.noConfusion hb'
          · exact hq _ h2
        · rcases h2 with ⟨rfl, _⟩ | h2
          · exact hq _ h1
          · exact q.2 m ⟨h1, h2⟩
      · change OrderDual.ofDual q.1 ⊆ insert (n, b) (OrderDual.ofDual q.1)
        exact Finset.subset_insert _ _
      · exact Finset.mem_insert_self _ _
    rcases hd with hd | hd
    · obtain ⟨r, hr, hrn⟩ := ext false
      obtain ⟨s, hs, hsx⟩ := hd n hn r hr
      have : OrderDual.ofDual r.1 ⊆ OrderDual.ofDual s.1 := hs
      exact s.2 n ⟨hsx, this hrn⟩
    · obtain ⟨r, hr, hrn⟩ := ext true
      exact hd n hn r hr hrn
