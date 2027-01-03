import OMAStatements.S_oeis_a007384_c2

/-!
Proof of OMA.S_oeis_a007384_c2.main.
Credit: @pankajarm (corrected edition oeis-a007384-c2).
Conjunct (i) (Mathar's recurrence and g.f. for the proxy `a n = c (n + 6) - b n`) is adapted
from the shortest proof of oeis-a007384 on upstream main by @Ixionnyu (PR 402769), extending
earlier proofs by @rexmhall09 (PR 32033), @bry789123-star (PR 38821), and @jacksundaynature
(PR 133470) (parent statement PR 29152 by @ivillar).
Review status on upstream main: content/open_review.json records oeis-a007384 under known
(dated 2026-11-28, PR 32033); content/community_review.json has no entry.

Proof of conjuncts (ii) and (iii) (exact path-graph enumeration):
1. Every maximum independent set of `P_n` is a 3rd-order MIS, so
   `strict3rdMIS n = total3rdMIS n - maxIndep n`.
2. `maxIndep n = b n`: the independence number of `P_n` is `(n + 1) / 2`, achieved uniquely
   for odd `n` (`{0, 2, ..., n - 1}`) and by `n / 2 + 1` sets for even `n`.
3. Local characterization of `Is3rdOrderMIS`: `IsIndep I`, every `v ∉ I` has a neighbor in `I`,
   and every interior `v ∈ I` (`0 < v < n - 1`) has `v - 2 ∈ I` or `v + 2 ∈ I`.
4. Partitioning `3rdMIS (n + 5)` (`n ≥ 1`) into four disjoint right-end patterns yields exact
   bijections onto `3rdMIS (n + 3)` and `3rdMIS n`, giving
   `total3rdMIS (n + 5) = total3rdMIS (n + 3) + total3rdMIS n`.
   Checking `n = 1..5` gives `total3rdMIS n = c (n + 6)` for all `n ≥ 1`, hence
   `(strict3rdMIS n : ℤ) = a n` for all `n ≥ 1` (and `strict3rdMIS 0 = 0 = a 0`).
-/

namespace OMA.P_oeis_a007384_c2

open OMA.S_oeis_a007384_c2

/-- Local predicate equivalent to `Is3rdOrderMIS` on `Fin n`. -/
def Local3rd {n : ℕ} (I : Finset (Fin n)) : Prop :=
  IsIndep I ∧
  (∀ v : Fin n, v ∉ I → (∃ u ∈ I, u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∧
  (∀ v ∈ I, 0 < v.val → v.val + 1 < n →
    (∃ u ∈ I, u.val + 2 = v.val) ∨ (∃ u ∈ I, v.val + 2 = u.val))

instance {n : ℕ} (I : Finset (Fin n)) : Decidable (IsIndep I) := by
  unfold IsIndep; infer_instance

lemma indep_insert_iff {n : ℕ} (I : Finset (Fin n)) (v : Fin n) (hv : IsIndep I) :
    IsIndep (insert v I) ↔ ∀ u ∈ I, u.val + 1 ≠ v.val ∧ v.val + 1 ≠ u.val := by
  constructor
  · intro h u hu
    exact ⟨h u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_self v I),
           h v (Finset.mem_insert_self v I) u (Finset.mem_insert_of_mem hu)⟩
  · intro h a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · omega
      · exact (h b hb').2
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (h a ha').1
      · exact hv a ha' b hb'

lemma isMaximalIndep_iff {n : ℕ} (I : Finset (Fin n)) :
    IsMaximalIndep I ↔
      IsIndep I ∧ ∀ v : Fin n, v ∉ I → ∃ u ∈ I, u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  constructor
  · rintro ⟨hind, hmax⟩
    refine ⟨hind, fun v hv => ?_⟩
    by_contra hno
    push Not at hno
    have h1 : IsIndep (insert v I) := (indep_insert_iff I v hind).mpr hno
    have heq := hmax (insert v I) h1 (Finset.subset_insert v I)
    exact hv (heq ▸ Finset.mem_insert_self v I)
  · rintro ⟨hind, hdom⟩
    refine ⟨hind, fun J hJ hIJ => ?_⟩
    apply Finset.Subset.antisymm _ hIJ
    intro v hvJ
    by_contra hvI
    obtain ⟨u, huI, hu⟩ := hdom v hvI
    rcases hu with hu | hu
    · exact hJ u (hIJ huI) v hvJ hu
    · exact hJ v hvJ u (hIJ huI) hu

lemma is3rdOrderMIS_iff_local3rd {n : ℕ} (I : Finset (Fin n)) :
    Is3rdOrderMIS I ↔ Local3rd I := by
  rw [Is3rdOrderMIS, isMaximalIndep_iff, Local3rd]
  constructor
  · rintro ⟨⟨hind, hdom⟩, hno⟩
    refine ⟨hind, hdom, fun v hv hv0 hvn => ?_⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hleft, hright⟩ := hneither
    let w1 : Fin n := ⟨v.val - 1, by omega⟩
    let w2 : Fin n := ⟨v.val + 1, hvn⟩
    have hw1_ne_w2 : w1 ≠ w2 := by
      intro h; have := congrArg Fin.val h; simp [w1, w2] at this
    have hw1_not : w1 ∉ I := fun h => hind w1 h v hv (by simp [w1]; omega)
    have hw2_not : w2 ∉ I := fun h => hind v hv w2 h (by simp [w2])
    apply hno v hv w1 w2 hw1_ne_w2 hw1_not hw2_not
    have hind_e : IsIndep (I.erase v) := fun a ha b hb =>
      hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hind1 : IsIndep (insert w2 (I.erase v)) := by
      rw [indep_insert_iff _ _ hind_e]
      intro u hu
      obtain ⟨huv, huI⟩ := Finset.mem_erase.mp hu
      have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      refine ⟨by intro heq; simp [w2] at heq; exact huv_val heq, ?_⟩
      intro heq; simp [w2] at heq; exact hright u huI (by omega)
    rw [indep_insert_iff _ _ hind1]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [w1, w2]; omega
    · obtain ⟨huv, huI⟩ := Finset.mem_erase.mp hu
      have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      refine ⟨?_, by intro heq; simp [w1] at heq; exact huv_val (by omega)⟩
      intro heq; simp [w1] at heq; exact hleft u huI (by omega)
  · rintro ⟨hind, hdom, h2⟩
    refine ⟨⟨hind, hdom⟩, fun v hv w1 w2 hne hw1 hw2 hind' => ?_⟩
    have hadj : ∀ w : Fin n, w ∉ I → w ∈ insert w1 (insert w2 (I.erase v)) →
        w.val + 1 = v.val ∨ v.val + 1 = w.val := by
      intro w hwI hw'
      obtain ⟨u, huI, hu⟩ := hdom w hwI
      by_cases huv : u = v
      · subst huv; rcases hu with hu | hu <;> [exact Or.inr hu; exact Or.inl hu]
      · exfalso
        have hu' : u ∈ insert w1 (insert w2 (I.erase v)) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huI⟩))
        rcases hu with hu | hu
        · exact hind' u hu' w hw' hu
        · exact hind' w hw' u hu' hu
    have h1 := hadj w1 hw1 (Finset.mem_insert_self w1 _)
    have h2' := hadj w2 hw2 (Finset.mem_insert_of_mem (Finset.mem_insert_self w2 _))
    have hval_ne : w1.val ≠ w2.val := fun h => hne (Fin.ext h)
    have hv0 : 0 < v.val := by rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> omega
    have hvn : v.val + 1 < n := by
      have := w1.isLt; have := w2.isLt
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> omega
    have hmem_l : (⟨v.val - 1, by omega⟩ : Fin n) ∈ insert w1 (insert w2 (I.erase v)) := by
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
      · omega
      · have : (⟨v.val - 1, by omega⟩ : Fin n) = w1 := Fin.ext (by simp; omega)
        rw [this]; exact Finset.mem_insert_self _ _
      · have : (⟨v.val - 1, by omega⟩ : Fin n) = w2 := Fin.ext (by simp; omega)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · omega
    have hmem_r : (⟨v.val + 1, hvn⟩ : Fin n) ∈ insert w1 (insert w2 (I.erase v)) := by
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
      · omega
      · have : (⟨v.val + 1, hvn⟩ : Fin n) = w2 := Fin.ext (by simp; omega)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have : (⟨v.val + 1, hvn⟩ : Fin n) = w1 := Fin.ext (by simp; omega)
        rw [this]; exact Finset.mem_insert_self _ _
      · omega
    rcases h2 v hv hv0 hvn with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
    · have huv : u ≠ v := fun h => by subst h; omega
      have hu' : u ∈ insert w1 (insert w2 (I.erase v)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huI⟩))
      exact hind' u hu' ⟨v.val - 1, by omega⟩ hmem_l (by simp; omega)
    · have huv : u ≠ v := fun h => by subst h; omega
      have hu' : u ∈ insert w1 (insert w2 (I.erase v)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huI⟩))
      exact hind' ⟨v.val + 1, hvn⟩ hmem_r u hu' (by simp; omega)

/-- Every maximum independent set is a 3rd-order MIS. -/
lemma is3rdOrderMIS_of_isMaximumIndep {n : ℕ} {I : Finset (Fin n)} (h : IsMaximumIndep I) :
    Is3rdOrderMIS I := by
  refine ⟨⟨h.1, fun J hJ hIJ => (Finset.eq_of_subset_of_card_le hIJ (h.2 J hJ)).symm⟩, ?_⟩
  intro v hv w1 w2 hne hw1 hw2 hind'
  have hle := h.2 _ hind'
  have h1 : w2 ∉ I.erase v := fun hm => hw2 (Finset.mem_of_mem_erase hm)
  have h2 : w1 ∉ insert w2 (I.erase v) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, fun hm => hw1 (Finset.mem_of_mem_erase hm)⟩
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_erase_of_mem hv] at hle
  have hpos : 0 < I.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Number of 3rd-order maximal independent sets in `P_n`. -/
noncomputable def total3rdMIS (n : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.univ : Finset (Finset (Fin n))).filter Local3rd).card

/-- Number of maximum independent sets in `P_n`. -/
noncomputable def maxIndep (n : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.univ : Finset (Finset (Fin n))).filter IsMaximumIndep).card

lemma strict3rdMIS_add_maxIndep (n : ℕ) :
    strict3rdMIS n + maxIndep n = total3rdMIS n := by
  classical
  unfold strict3rdMIS maxIndep total3rdMIS
  have h1 : ((Finset.univ : Finset (Finset (Fin n))).filter Local3rd) =
      ((Finset.univ : Finset (Finset (Fin n))).filter Is3rdOrderMIS) := by
    apply Finset.filter_congr
    intro I _
    exact (is3rdOrderMIS_iff_local3rd I).symm
  rw [h1]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n))).filter Is3rdOrderMIS)
    IsMaximumIndep
  have hA : (((Finset.univ : Finset (Finset (Fin n))).filter Is3rdOrderMIS).filter
      (fun I => ¬ IsMaximumIndep I)) =
      (Finset.univ : Finset (Finset (Fin n))).filter IsStrict3rdOrderMIS := by
    ext I
    simp [IsStrict3rdOrderMIS]
  have hB : (((Finset.univ : Finset (Finset (Fin n))).filter Is3rdOrderMIS).filter
      IsMaximumIndep) =
      (Finset.univ : Finset (Finset (Fin n))).filter IsMaximumIndep := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact is3rdOrderMIS_of_isMaximumIndep
  rw [hA, hB] at hsplit
  omega

/-! ### Part A: `maxIndep n = b n` for `n ≥ 1` -/

lemma indep_card_le : ∀ (n : ℕ) (I : Finset (Fin n)), IsIndep I → 2 * I.card ≤ n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hI
    match n with
    | 0 =>
      have h0 : I = ∅ := Finset.eq_empty_of_isEmpty I
      simp [h0]
    | 1 =>
      have hle : I.card ≤ 1 := by
        calc I.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ I
          _ = 1 := by simp
      omega
    | k + 2 =>
      let I' : Finset (Fin k) :=
        Finset.univ.filter (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 2)) ∈ I)
      have hI' : IsIndep I' := by
        intro u hu v hv
        simp only [I', Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact hI ⟨u.val, by omega⟩ hu ⟨v.val, by omega⟩ hv
      have hle' := ih k (by omega) I' hI'
      have hcard_le : I.card ≤ I'.card + 1 := by
        have hsub : I ⊆
            (I'.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 2)))) ∪
            (I.filter (fun v : Fin (k + 2) => k ≤ v.val)) := by
          intro v hv
          by_cases hlt : v.val < k
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, by simp [I', hv], Fin.ext rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, by omega⟩)
        have htail : (I.filter (fun v : Fin (k + 2) => k ≤ v.val)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          have ha_lt := a.isLt; have hb_lt := b.isLt
          by_contra hne
          have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
          have hcases : a.val + 1 = b.val ∨ b.val + 1 = a.val := by omega
          rcases hcases with h | h
          · exact hI a ha.1 b hb.1 h
          · exact hI b hb.1 a ha.1 h
        have hu := Finset.card_union_le
          (I'.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 2))))
          (I.filter (fun v : Fin (k + 2) => k ≤ v.val))
        have himg := Finset.card_image_le (s := I') (f := fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 2)))
        have hcl := Finset.card_le_card hsub
        omega
      omega

def evenIndep (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val % 2 = 0)

lemma evenIndep_isIndep (n : ℕ) : IsIndep (evenIndep n) := by
  intro u hu v hv
  simp only [evenIndep, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  omega

lemma evenIndep_card (n : ℕ) : (evenIndep n).card = (n + 1) / 2 := by
  symm
  rw [← Fintype.card_fin ((n + 1) / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin ((n + 1) / 2)) _ => (⟨2 * k.val, by have := k.isLt; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro k _
    simp [evenIndep]
  · intro k1 _ k2 _ heq
    have := congrArg Fin.val heq
    simp only at this
    exact Fin.ext (by omega)
  · intro i hi
    simp only [evenIndep, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩

lemma isMaximumIndep_iff (n : ℕ) (I : Finset (Fin n)) :
    IsMaximumIndep I ↔ IsIndep I ∧ I.card = (n + 1) / 2 := by
  constructor
  · rintro ⟨hI, hmax⟩
    have h1 := indep_card_le n I hI
    have h2 := hmax (evenIndep n) (evenIndep_isIndep n)
    rw [evenIndep_card] at h2
    exact ⟨hI, by omega⟩
  · rintro ⟨hI, hcard⟩
    refine ⟨hI, fun J hJ => ?_⟩
    have h1 := indep_card_le n J hJ
    omega

lemma maxIndep_odd (m : ℕ) : maxIndep (2 * m + 1) = 1 := by
  classical
  unfold maxIndep
  have hset : (Finset.univ : Finset (Finset (Fin (2 * m + 1)))).filter IsMaximumIndep =
      {evenIndep (2 * m + 1)} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      isMaximumIndep_iff]
    constructor
    · rintro ⟨hI, hcard⟩
      have hcard' : I.card = m + 1 := by omega
      clear hcard
      induction m with
      | zero =>
        ext x
        have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by have := x.isLt; omega)
        subst hx0
        have hne : I.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y, hy⟩ := hne
        have hy0 : y = ⟨0, by omega⟩ := Fin.ext (by have := y.isLt; omega)
        subst hy0
        simp only [evenIndep, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hy
      | succ m ih =>
        have hlast : (⟨2 * m + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) ∈ I := by
          by_contra hnot
          let J : Finset (Fin (2 * m + 2)) :=
            Finset.univ.filter (fun i : Fin (2 * m + 2) => (⟨i.val, by omega⟩ : Fin (2 * (m + 1) + 1)) ∈ I)
          have hJ : IsIndep J := by
            intro u hu v hv
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            exact hI ⟨u.val, by omega⟩ hu ⟨v.val, by omega⟩ hv
          have hJcard : J.card = I.card := by
            refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (2 * (m + 1) + 1))) ?_ ?_ ?_
            · intro i hi; simpa [J] using hi
            · intro i1 _ i2 _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
            · intro x hx
              have hx_ne : x.val ≠ 2 * m + 2 := fun h => hnot (by convert hx using 1; exact Fin.ext h.symm)
              have hx_lt : x.val < 2 * m + 2 := by have := x.isLt; omega
              exact ⟨⟨x.val, hx_lt⟩, by simp [J, hx], Fin.ext rfl⟩
          have hle := indep_card_le (2 * m + 2) J hJ
          omega
        have hprev : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) ∉ I :=
          fun h => hI _ h _ hlast (by simp)
        let J : Finset (Fin (2 * m + 1)) :=
          Finset.univ.filter (fun i : Fin (2 * m + 1) => (⟨i.val, by omega⟩ : Fin (2 * (m + 1) + 1)) ∈ I)
        have hJ : IsIndep J := by
          intro u hu v hv
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact hI ⟨u.val, by omega⟩ hu ⟨v.val, by omega⟩ hv
        have hJcard : J.card = m + 1 := by
          have h1 : J.card = (I.erase ⟨2 * m + 2, by omega⟩).card := by
            refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (2 * (m + 1) + 1))) ?_ ?_ ?_
            · intro i hi
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; have := i.isLt; omega, hi⟩
            · intro i1 _ i2 _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
            · intro x hx
              obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx
              have hx1 : x.val ≠ 2 * m + 2 := fun h => hxne (Fin.ext h)
              have hx2 : x.val ≠ 2 * m + 1 := fun h => hprev (by convert hxI using 1; exact Fin.ext h.symm)
              have hx_lt : x.val < 2 * m + 1 := by have := x.isLt; omega
              exact ⟨⟨x.val, hx_lt⟩, by simp [J, hxI], Fin.ext rfl⟩
          rw [h1, Finset.card_erase_of_mem hlast]
          omega
        have hJeq := ih J hJ hJcard
        ext x
        by_cases hx : x.val < 2 * m + 1
        · have hx_mem : x ∈ I ↔ (⟨x.val, hx⟩ : Fin (2 * m + 1)) ∈ J := by simp [J]
          rw [hx_mem, hJeq]
          simp [evenIndep]
        · have hcases : x.val = 2 * m + 1 ∨ x.val = 2 * m + 2 := by have := x.isLt; omega
          rcases hcases with h | h
          · have hx' : x = ⟨2 * m + 1, by omega⟩ := Fin.ext h
            rw [hx']
            simp [evenIndep, hprev]
          · have hx' : x = ⟨2 * m + 2, by omega⟩ := Fin.ext h
            rw [hx']
            simp [evenIndep, hlast]
    · rintro rfl
      exact ⟨evenIndep_isIndep _, evenIndep_card _⟩
  rw [hset, Finset.card_singleton]

lemma maxIndep_even (m : ℕ) (hm : 1 ≤ m) : maxIndep (2 * m) = m + 1 := by
  classical
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold maxIndep
      have hset : (Finset.univ : Finset (Finset (Fin 2))).filter IsMaximumIndep =
          {{⟨0, by omega⟩}, {⟨1, by omega⟩}} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, isMaximumIndep_iff]
        constructor
        · rintro ⟨-, hcard⟩
          have h1 : I.card = 1 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
          fin_cases a <;> simp
        · rintro (rfl | rfl)
          · refine ⟨fun u hu v hv => by simp at hu hv; subst hu hv; simp, by simp⟩
          · refine ⟨fun u hu v hv => by simp at hu hv; subst hu hv; simp, by simp⟩
      rw [hset, Finset.card_pair]
      intro h
      have h0 : (⟨0, by omega⟩ : Fin 2) ∈ ({⟨1, by omega⟩} : Finset (Fin 2)) := by
        rw [← h]; exact Finset.mem_singleton_self _
      simp at h0
    | succ k =>
      have hk : 2 * (k + 1 + 1) = 2 * k + 4 := by omega
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin (2 * (k + 1 + 1))))).filter IsMaximumIndep)
        (fun I => (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈ I)
      have hnot :
          (((Finset.univ : Finset (Finset (Fin (2 * (k + 1 + 1))))).filter IsMaximumIndep).filter
            (fun I => (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1))) ∉ I)).card =
          maxIndep (2 * (k + 1) + 1) := by
        unfold maxIndep
        symm
        refine Finset.card_bij
          (fun J _ => J.image (fun i : Fin (2 * (k + 1) + 1) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))))
          ?_ ?_ ?_
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff] at hJ ⊢
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            exact hJ.1 u' hu' v' hv'
          · rw [Finset.card_image_of_injective (f := fun i : Fin (2 * (k + 1) + 1) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
            omega
          · intro hm
            obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp hm
            have := congrArg Fin.val hu'; simp at this; have := u'.isLt; omega
        · intro J1 _ J2 _ heq
          ext i
          have hmem : (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈
              J1.image (fun i : Fin (2 * (k + 1) + 1) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) ↔
              (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈
              J2.image (fun i : Fin (2 * (k + 1) + 1) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) := by
            rw [heq]
          simp only [Finset.mem_image, Fin.ext_iff] at hmem
          constructor
          · intro hi; obtain ⟨a, ha, hai⟩ := hmem.mp ⟨i, hi, rfl⟩; rwa [Fin.ext hai] at ha
          · intro hi; obtain ⟨a, ha, hai⟩ := hmem.mpr ⟨i, hi, rfl⟩; rwa [Fin.ext hai] at ha
        · intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff] at hI
          let J : Finset (Fin (2 * (k + 1) + 1)) :=
            Finset.univ.filter (fun i => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈ I)
          have himg : J.image (fun i => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) = I := by
            ext x
            simp only [Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              have hx_ne : x.val ≠ 2 * k + 3 := fun h => hI.2 (by convert hx using 1; exact Fin.ext h.symm)
              have hx_lt : x.val < 2 * (k + 1) + 1 := by have := x.isLt; omega
              exact ⟨⟨x.val, hx_lt⟩, hx, Fin.ext rfl⟩
          refine ⟨J, ?_, himg⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff]
          refine ⟨fun u hu v hv => hI.1.1 _ (by simpa [J] using hu) _ (by simpa [J] using hv), ?_⟩
          have hc := congrArg Finset.card himg
          rw [Finset.card_image_of_injective (f := fun i : Fin (2 * (k + 1) + 1) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))] at hc
          omega
      have hmem :
          (((Finset.univ : Finset (Finset (Fin (2 * (k + 1 + 1))))).filter IsMaximumIndep).filter
            (fun I => (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈ I)).card =
          maxIndep (2 * (k + 1)) := by
        unfold maxIndep
        symm
        refine Finset.card_bij
          (fun J _ => insert (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1)))
            (J.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))))))
          ?_ ?_ ?_
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff] at hJ ⊢
          have hnot_in : (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1))) ∉
              J.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) := by
            intro hm
            obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp hm
            have := congrArg Fin.val hu'; simp at this; have := u'.isLt; omega
          have hind_img : IsIndep (J.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))))) := by
            intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            exact hJ.1 u' hu' v' hv'
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
          · rw [indep_insert_iff _ _ hind_img]
            intro u hu
            obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp hu
            have := u'.isLt; simp; omega
          · rw [Finset.card_insert_of_notMem hnot_in,
              Finset.card_image_of_injective (f := fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
            omega
        · intro J1 _ J2 _ heq
          ext i
          have hmem : (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈
              insert (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1)))
                (J1.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))))) ↔
              (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈
              insert (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1)))
                (J2.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))))) := by
            rw [heq]
          have hne : i.val ≠ 2 * k + 3 := by have := i.isLt; omega
          simp only [Finset.mem_insert, Finset.mem_image, Fin.ext_iff, hne, false_or] at hmem
          constructor
          · intro hi; obtain ⟨a, ha, hai⟩ := hmem.mp ⟨i, hi, rfl⟩; rwa [Fin.ext hai] at ha
          · intro hi; obtain ⟨a, ha, hai⟩ := hmem.mpr ⟨i, hi, rfl⟩; rwa [Fin.ext hai] at ha
        · intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff] at hI
          have hprev : (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 1 + 1))) ∉ I :=
            fun h => hI.1.1 _ h _ hI.2 (by simp)
          let J : Finset (Fin (2 * (k + 1))) :=
            Finset.univ.filter (fun i => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))) ∈ I)
          have himg : insert (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1)))
              (J.image (fun i => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1))))) = I := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_image, J, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨i, hi, rfl⟩)
              · exact hI.2
              · exact hi
            · intro hx
              by_cases hx3 : x.val = 2 * k + 3
              · exact Or.inl (Fin.ext hx3)
              · have hx2 : x.val ≠ 2 * k + 2 := fun h => hprev (by convert hx using 1; exact Fin.ext h.symm)
                have hx_lt : x.val < 2 * (k + 1) := by have := x.isLt; omega
                exact Or.inr ⟨⟨x.val, hx_lt⟩, hx, Fin.ext rfl⟩
          refine ⟨J, ?_, himg⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximumIndep_iff]
          refine ⟨fun u hu v hv => hI.1.1 _ (by simpa [J] using hu) _ (by simpa [J] using hv), ?_⟩
          have hc := congrArg Finset.card himg
          have hnot_in : (⟨2 * k + 3, by omega⟩ : Fin (2 * (k + 1 + 1))) ∉
              J.image (fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) := by
            intro hm
            obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp hm
            have := congrArg Fin.val hu'; simp at this; have := u'.isLt; omega
          rw [Finset.card_insert_of_notMem hnot_in,
            Finset.card_image_of_injective (f := fun i : Fin (2 * (k + 1)) => (⟨i.val, by omega⟩ : Fin (2 * (k + 1 + 1)))) _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))] at hc
          omega
      have htot : maxIndep (2 * (k + 1 + 1)) =
          ((Finset.univ : Finset (Finset (Fin (2 * (k + 1 + 1))))).filter IsMaximumIndep).card := rfl
      rw [hnot, hmem, ← htot, maxIndep_odd (k + 1), ih (by omega)] at hsplit
      omega

lemma maxIndep_eq_b (n : ℕ) (hn : 1 ≤ n) : (maxIndep n : ℤ) = b n := by
  unfold b
  by_cases h : n % 2 = 1
  · rw [if_pos h]
    have heq : n = 2 * (n / 2) + 1 := by omega
    rw [heq, maxIndep_odd]
    norm_num
  · rw [if_neg h]
    have heq : n = 2 * (n / 2) := by omega
    have hpos : 1 ≤ n / 2 := by omega
    rw [heq, maxIndep_even (n / 2) hpos]
    have hdiv : 2 * (n / 2) / 2 = n / 2 := by omega
    rw [hdiv]
    push_cast
    ring

/-! ### Part B: `total3rdMIS (n + 5) = total3rdMIS (n + 3) + total3rdMIS n` -/

/-- Lift a subset of `Fin m` into `Fin n` (`m ≤ n`) by inclusion of indices. -/
def liftSet {m n : ℕ} (h : m ≤ n) (J : Finset (Fin m)) : Finset (Fin n) :=
  J.image (fun i : Fin m => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n))

/-- Restrict a subset of `Fin n` to `Fin m` (`m ≤ n`). -/
def truncSet {m n : ℕ} (h : m ≤ n) (I : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n) ∈ I)

lemma mem_liftSet {m n : ℕ} (h : m ≤ n) (J : Finset (Fin m)) (x : Fin n) :
    x ∈ liftSet h J ↔ ∃ hx : x.val < m, (⟨x.val, hx⟩ : Fin m) ∈ J := by
  simp only [liftSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨hx, hmem⟩; exact ⟨⟨x.val, hx⟩, hmem, Fin.ext rfl⟩

lemma mem_truncSet {m n : ℕ} (h : m ≤ n) (I : Finset (Fin n)) (i : Fin m) :
    i ∈ truncSet h I ↔ (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n) ∈ I := by
  simp [truncSet]

lemma truncSet_liftSet {m n : ℕ} (h : m ≤ n) (J : Finset (Fin m)) :
    truncSet h (liftSet h J) = J := by
  ext i
  rw [mem_truncSet, mem_liftSet]
  simp [i.isLt]

lemma local3rd_rec (n : ℕ) (hn : 1 ≤ n) :
    total3rdMIS (n + 5) = total3rdMIS (n + 3) + total3rdMIS n := by
  classical
  let S5 := (Finset.univ : Finset (Finset (Fin (n + 5)))).filter Local3rd
  let S3 := (Finset.univ : Finset (Finset (Fin (n + 3)))).filter Local3rd
  let S0 := (Finset.univ : Finset (Finset (Fin n))).filter Local3rd
  -- Split S5 by (n+4 ∈ I), then split each half into two disjoint pieces.
  let A1 := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I ∧
    (⟨n + 2, by omega⟩ : Fin (n + 5)) ∈ I)
  let A2 := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I ∧
    (⟨n + 2, by omega⟩ : Fin (n + 5)) ∉ I)
  let B1 := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∉ I ∧
    (⟨n - 1, by omega⟩ : Fin (n + 5)) ∈ I)
  let B2 := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∉ I ∧
    (⟨n - 1, by omega⟩ : Fin (n + 5)) ∉ I)
  have hS5_split : S5.card = (A1.card + B1.card) + (A2.card + B2.card) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S5)
      (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I))
      (fun I => (⟨n + 2, by omega⟩ : Fin (n + 5)) ∈ I)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∉ I))
      (fun I => (⟨n - 1, by omega⟩ : Fin (n + 5)) ∈ I)
    have eA1 : (S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I)).filter
        (fun I => (⟨n + 2, by omega⟩ : Fin (n + 5)) ∈ I) = A1 := by
      ext I; simp [A1, and_assoc]
    have eA2 : (S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∈ I)).filter
        (fun I => (⟨n + 2, by omega⟩ : Fin (n + 5)) ∉ I) = A2 := by
      ext I; simp [A2, and_assoc]
    have eB1 : (S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∉ I)).filter
        (fun I => (⟨n - 1, by omega⟩ : Fin (n + 5)) ∈ I) = B1 := by
      ext I; simp [B1, and_assoc]
    have eB2 : (S5.filter (fun I => (⟨n + 4, by omega⟩ : Fin (n + 5)) ∉ I)).filter
        (fun I => (⟨n - 1, by omega⟩ : Fin (n + 5)) ∉ I) = B2 := by
      ext I; simp [B2, and_assoc]
    rw [eA1, eA2] at h2
    rw [eB1, eB2] at h3
    omega
  -- Bijection 1 (A1 <-> S3.filter (n+2 ∈ J)) via insert (n+4) (liftSet J)
  have hA1 : A1.card = (S3.filter (fun J => (⟨n + 2, by omega⟩ : Fin (n + 3)) ∈ J)).card := by
    symm
    refine Finset.card_bij
      (fun J _ => insert (⟨n + 4, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n + 3 ≤ n + 5) J))
      ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, S3, Finset.mem_univ, true_and] at hJ
      obtain ⟨⟨hind, hdom, h2⟩, hlast⟩ := hJ
      simp only [A1, S5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨by simp, hlast⟩)⟩
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
        · rw [mem_liftSet] at hu; obtain ⟨hu_lt, -⟩ := hu; simp; omega
        · rw [mem_liftSet] at hu hv
          obtain ⟨hu_lt, huJ⟩ := hu; obtain ⟨hv_lt, hvJ⟩ := hv
          exact hind _ huJ _ hvJ
      · intro v hv
        by_cases hv3 : v.val < n + 3
        · have hvJ : (⟨v.val, hv3⟩ : Fin (n + 3)) ∉ J := fun hm =>
            hv (Finset.mem_insert_of_mem ((mem_liftSet _ J v).mpr ⟨hv3, hm⟩))
          obtain ⟨u, huJ, hu⟩ := hdom ⟨v.val, hv3⟩ hvJ
          exact ⟨⟨u.val, by omega⟩,
            Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
        · have hv4 : v.val = n + 3 := by
            have := v.isLt
            have hne : v.val ≠ n + 4 := fun h => hv (by convert Finset.mem_insert_self _ _ using 1; exact Fin.ext h)
            omega
          exact ⟨⟨n + 4, by omega⟩, Finset.mem_insert_self _ _, Or.inr (by simp [hv4])⟩
      · intro v hv hv0 hvn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp at hvn
        · rw [mem_liftSet] at hv; obtain ⟨hv_lt, hvJ⟩ := hv
          by_cases hv2 : v.val = n + 2
          · exact Or.inr ⟨⟨n + 4, by omega⟩, Finset.mem_insert_self _ _, by simp [hv2]⟩
          · rcases h2 ⟨v.val, hv_lt⟩ hvJ hv0 (by simp; omega) with ⟨u, huJ, hu⟩ | ⟨u, huJ, hu⟩
            · exact Or.inl ⟨⟨u.val, by omega⟩,
                Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
            · exact Or.inr ⟨⟨u.val, by omega⟩,
                Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
    · intro J1 _ J2 _ heq
      ext i
      have hm := congrArg (fun X => (⟨i.val, by omega⟩ : Fin (n + 5)) ∈ X) heq
      have hne : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 4, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      simpa [Finset.mem_insert, hne, mem_liftSet, i.isLt] using hm
    · intro I hI
      simp only [A1, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      obtain ⟨⟨hind, hdom, h2⟩, h4, h2m⟩ := hI
      have h3m : (⟨n + 3, by omega⟩ : Fin (n + 5)) ∉ I :=
        fun h => hind _ h _ h4 (by simp)
      let J := truncSet (by omega : n + 3 ≤ n + 5) I
      have hrec : insert (⟨n + 4, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n + 3 ≤ n + 5) J) = I := by
        ext x
        rw [Finset.mem_insert, mem_liftSet]
        by_cases hx : x.val < n + 3
        · have hne : x ≠ ⟨n + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [hne, hx, J, mem_truncSet]
        · have hcases : x.val = n + 3 ∨ x.val = n + 4 := by have := x.isLt; omega
          rcases hcases with h | h
          · have hx' : x = ⟨n + 3, by omega⟩ := Fin.ext h
            rw [hx']; simp [h3m]
          · have hx' : x = ⟨n + 4, by omega⟩ := Fin.ext h
            rw [hx']; simp [h4]
      refine ⟨J, ?_, hrec⟩
      simp only [Finset.mem_filter, S3, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, by simp [J, mem_truncSet, h2m]⟩
      · intro u hu v hv
        rw [mem_truncSet] at hu hv
        exact hind _ hu _ hv
      · intro v hv
        rw [mem_truncSet] at hv
        obtain ⟨u, huI, hu⟩ := hdom ⟨v.val, by omega⟩ hv
        simp only at hu
        have hu_lt : u.val < n + 3 := by
          have hv_lt := v.isLt
          have hu3 : u.val ≠ n + 3 := fun h => h3m (by convert huI using 1; exact Fin.ext h.symm)
          omega
        exact ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
      · intro v hv hv0 hvn
        rw [mem_truncSet] at hv
        rcases h2 ⟨v.val, by omega⟩ hv hv0 (by simp; omega) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
        · simp only at hu
          exact Or.inl ⟨⟨u.val, by omega⟩, (mem_truncSet _ I _).mpr huI, hu⟩
        · simp only at hu
          have hu_lt : u.val < n + 3 := by
            have hu3 : u.val ≠ n + 3 := fun h => h3m (by convert huI using 1; exact Fin.ext h.symm)
            have hv_lt : v.val < n + 2 := by omega
            omega
          exact Or.inr ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
  -- Bijection 2 (B1 <-> S3.filter (n+2 ∉ J)) via insert (n+3) (liftSet J)
  have hB1 : B1.card = (S3.filter (fun J => (⟨n + 2, by omega⟩ : Fin (n + 3)) ∉ J)).card := by
    symm
    refine Finset.card_bij
      (fun J _ => insert (⟨n + 3, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n + 3 ≤ n + 5) J))
      ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, S3, Finset.mem_univ, true_and] at hJ
      obtain ⟨⟨hind, hdom, h2⟩, hnot2⟩ := hJ
      have h1m : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ J := by
        obtain ⟨u, huJ, hu⟩ := hdom ⟨n + 2, by omega⟩ hnot2
        have : u = ⟨n + 1, by omega⟩ := Fin.ext (by have := u.isLt; simp only at hu ⊢; omega)
        rwa [← this]
      have hm1 : (⟨n - 1, by omega⟩ : Fin (n + 3)) ∈ J := by
        rcases h2 ⟨n + 1, by omega⟩ h1m (by simp) (by simp) with ⟨u, huJ, hu⟩ | ⟨u, huJ, hu⟩
        · have : u = ⟨n - 1, by omega⟩ := Fin.ext (by simp only at hu ⊢; omega)
          rwa [← this]
        · have := u.isLt; simp at hu; omega
      simp only [B1, S5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, ?_,
        Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨by simp; omega, hm1⟩)⟩
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
        · rw [mem_liftSet] at hu; obtain ⟨hu_lt, huJ⟩ := hu
          intro heq; simp at heq
          exact hnot2 (by convert huJ using 1; exact Fin.ext heq.symm)
        · rw [mem_liftSet] at hu hv
          obtain ⟨hu_lt, huJ⟩ := hu; obtain ⟨hv_lt, hvJ⟩ := hv
          exact hind _ huJ _ hvJ
      · intro v hv
        by_cases hv3 : v.val < n + 3
        · have hvJ : (⟨v.val, hv3⟩ : Fin (n + 3)) ∉ J := fun hm =>
            hv (Finset.mem_insert_of_mem ((mem_liftSet _ J v).mpr ⟨hv3, hm⟩))
          obtain ⟨u, huJ, hu⟩ := hdom ⟨v.val, hv3⟩ hvJ
          exact ⟨⟨u.val, by omega⟩,
            Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
        · have hv4 : v.val = n + 4 := by
            have := v.isLt
            have hne : v.val ≠ n + 3 := fun h => hv (by convert Finset.mem_insert_self _ _ using 1; exact Fin.ext h)
            omega
          exact ⟨⟨n + 3, by omega⟩, Finset.mem_insert_self _ _, Or.inl (by simp [hv4])⟩
      · intro v hv hv0 hvn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inl ⟨⟨n + 1, by omega⟩,
            Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨by simp, h1m⟩), by simp⟩
        · rw [mem_liftSet] at hv; obtain ⟨hv_lt, hvJ⟩ := hv
          have hv2 : v.val ≠ n + 2 := fun h => hnot2 (by convert hvJ using 1; exact Fin.ext h.symm)
          rcases h2 ⟨v.val, hv_lt⟩ hvJ hv0 (by simp; omega) with ⟨u, huJ, hu⟩ | ⟨u, huJ, hu⟩
          · exact Or.inl ⟨⟨u.val, by omega⟩,
              Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
          · exact Or.inr ⟨⟨u.val, by omega⟩,
              Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩), hu⟩
      · intro hm
        rcases Finset.mem_insert.mp hm with heq | hm
        · have := congrArg Fin.val heq; simp at this
        · rw [mem_liftSet] at hm; obtain ⟨h, -⟩ := hm; simp at h
    · intro J1 _ J2 _ heq
      ext i
      have hm := congrArg (fun X => (⟨i.val, by omega⟩ : Fin (n + 5)) ∈ X) heq
      have hne : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 3, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      simpa [Finset.mem_insert, hne, mem_liftSet, i.isLt] using hm
    · intro I hI
      simp only [B1, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      obtain ⟨⟨hind, hdom, h2⟩, h4not, hm1⟩ := hI
      have h3m : (⟨n + 3, by omega⟩ : Fin (n + 5)) ∈ I := by
        obtain ⟨u, huI, hu⟩ := hdom ⟨n + 4, by omega⟩ h4not
        have : u = ⟨n + 3, by omega⟩ := Fin.ext (by have := u.isLt; simp only at hu ⊢; omega)
        rwa [← this]
      have h2not : (⟨n + 2, by omega⟩ : Fin (n + 5)) ∉ I :=
        fun h => hind _ h _ h3m (by simp)
      let J := truncSet (by omega : n + 3 ≤ n + 5) I
      have hrec : insert (⟨n + 3, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n + 3 ≤ n + 5) J) = I := by
        ext x
        rw [Finset.mem_insert, mem_liftSet]
        by_cases hx : x.val < n + 3
        · have hne : x ≠ ⟨n + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [hne, hx, J, mem_truncSet]
        · have hcases : x.val = n + 3 ∨ x.val = n + 4 := by have := x.isLt; omega
          rcases hcases with h | h
          · have hx' : x = ⟨n + 3, by omega⟩ := Fin.ext h
            rw [hx']; simp [h3m]
          · have hx' : x = ⟨n + 4, by omega⟩ := Fin.ext h
            rw [hx']; simp [h4not]
      refine ⟨J, ?_, hrec⟩
      simp only [Finset.mem_filter, S3, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, by simp [J, mem_truncSet, h2not]⟩
      · intro u hu v hv
        rw [mem_truncSet] at hu hv
        exact hind _ hu _ hv
      · intro v hv
        rw [mem_truncSet] at hv
        by_cases hv2 : v.val = n + 2
        · have h1m : (⟨n + 1, by omega⟩ : Fin (n + 5)) ∈ I := by
            rcases h2 ⟨n + 3, by omega⟩ h3m (by simp) (by simp) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
            · have : u = ⟨n + 1, by omega⟩ := Fin.ext (by simp at hu; omega)
              rwa [← this]
            · have := u.isLt; simp at hu; omega
          exact ⟨⟨n + 1, by omega⟩, (mem_truncSet _ I _).mpr h1m, Or.inl (by simp [hv2])⟩
        · obtain ⟨u, huI, hu⟩ := hdom ⟨v.val, by omega⟩ hv
          simp only at hu
          have hu_lt : u.val < n + 3 := by have := v.isLt; omega
          exact ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
      · intro v hv hv0 hvn
        rw [mem_truncSet] at hv
        by_cases hv1 : v.val = n + 1
        · exact Or.inl ⟨⟨n - 1, by omega⟩, (mem_truncSet _ I _).mpr hm1, by simp; omega⟩
        · rcases h2 ⟨v.val, by omega⟩ hv hv0 (by simp; omega) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
          · simp only at hu
            exact Or.inl ⟨⟨u.val, by omega⟩, (mem_truncSet _ I _).mpr huI, hu⟩
          · simp only at hu
            have hu_lt : u.val < n + 3 := by
              have hv_lt : v.val < n + 1 := by omega
              omega
            exact Or.inr ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
  -- Bijection 3 (A2 <-> S0.filter (n-1 ∈ J)) via insert (n+4) (insert (n+1) (liftSet J))
  have hA2 : A2.card = (S0.filter (fun J => (⟨n - 1, by omega⟩ : Fin n) ∈ J)).card := by
    symm
    refine Finset.card_bij
      (fun J _ => insert (⟨n + 4, by omega⟩ : Fin (n + 5))
        (insert (⟨n + 1, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n ≤ n + 5) J)))
      ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and] at hJ
      obtain ⟨⟨hind, hdom, h2⟩, hlast⟩ := hJ
      simp only [A2, S5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · simp
          · rw [mem_liftSet] at hu; obtain ⟨hu_lt, -⟩ := hu; simp; omega
        · rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
          · rw [mem_liftSet] at hu; obtain ⟨hu_lt, -⟩ := hu; simp; omega
          · rw [mem_liftSet] at hu hv
            obtain ⟨hu_lt, huJ⟩ := hu; obtain ⟨hv_lt, hvJ⟩ := hv
            exact hind _ huJ _ hvJ
      · intro v hv
        by_cases hvn : v.val < n
        · have hvJ : (⟨v.val, hvn⟩ : Fin n) ∉ J := fun hm =>
            hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J v).mpr ⟨hvn, hm⟩)))
          obtain ⟨u, huJ, hu⟩ := hdom ⟨v.val, hvn⟩ hvJ
          exact ⟨⟨u.val, by omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
        · have hcases : v.val = n ∨ v.val = n + 1 ∨ v.val = n + 2 ∨ v.val = n + 3 ∨ v.val = n + 4 := by
            have := v.isLt; omega
          rcases hcases with h | h | h | h | h
          · exact ⟨⟨n + 1, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Or.inr (by simp [h])⟩
          · exact absurd (by convert Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) using 1; exact Fin.ext h) hv
          · exact ⟨⟨n + 1, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Or.inl (by simp [h])⟩
          · exact ⟨⟨n + 4, by omega⟩, Finset.mem_insert_self _ _, Or.inr (by simp [h])⟩
          · exact absurd (by convert Finset.mem_insert_self _ _ using 1; exact Fin.ext h) hv
      · intro v hv hv0 hvn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp at hvn
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inl ⟨⟨n - 1, by omega⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨by simp; omega, hlast⟩)),
              by simp; omega⟩
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, hvJ⟩ := hv
            by_cases hvm : v.val = n - 1
            · exact Or.inr ⟨⟨n + 1, by omega⟩,
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [hvm]; omega⟩
            · rcases h2 ⟨v.val, hv_lt⟩ hvJ hv0 (by simp; omega) with ⟨u, huJ, hu⟩ | ⟨u, huJ, hu⟩
              · exact Or.inl ⟨⟨u.val, by omega⟩,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
              · exact Or.inr ⟨⟨u.val, by omega⟩,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
      · intro hm
        rcases Finset.mem_insert.mp hm with heq | hm
        · have := congrArg Fin.val heq; simp at this
        · rcases Finset.mem_insert.mp hm with heq | hm
          · have := congrArg Fin.val heq; simp at this
          · rw [mem_liftSet] at hm; obtain ⟨h, -⟩ := hm; simp at h
    · intro J1 _ J2 _ heq
      ext i
      have hm := congrArg (fun X => (⟨i.val, by omega⟩ : Fin (n + 5)) ∈ X) heq
      have hne4 : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 4, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      have hne1 : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      simpa [Finset.mem_insert, hne4, hne1, mem_liftSet, i.isLt] using hm
    · intro I hI
      simp only [A2, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      obtain ⟨⟨hind, hdom, h2⟩, h4, h2not⟩ := hI
      have h3not : (⟨n + 3, by omega⟩ : Fin (n + 5)) ∉ I := fun h => hind _ h _ h4 (by simp)
      have h1m : (⟨n + 1, by omega⟩ : Fin (n + 5)) ∈ I := by
        obtain ⟨u, huI, hu⟩ := hdom ⟨n + 2, by omega⟩ h2not
        have hu_ne3 : u.val ≠ n + 3 := fun h => h3not (by convert huI using 1; exact Fin.ext h.symm)
        have : u = ⟨n + 1, by omega⟩ := Fin.ext (by simp only at hu ⊢; omega)
        rwa [← this]
      have h0not : (⟨n, by omega⟩ : Fin (n + 5)) ∉ I := fun h => hind _ h _ h1m (by simp)
      have hm1 : (⟨n - 1, by omega⟩ : Fin (n + 5)) ∈ I := by
        rcases h2 ⟨n + 1, by omega⟩ h1m (by simp) (by simp) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
        · have : u = ⟨n - 1, by omega⟩ := Fin.ext (by simp only at hu ⊢; omega)
          rwa [← this]
        · exfalso; exact h3not (by convert huI using 1; exact Fin.ext (by simp only at hu ⊢; omega))
      let J := truncSet (by omega : n ≤ n + 5) I
      have hrec : insert (⟨n + 4, by omega⟩ : Fin (n + 5))
          (insert (⟨n + 1, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n ≤ n + 5) J)) = I := by
        ext x
        rw [Finset.mem_insert, Finset.mem_insert, mem_liftSet]
        by_cases hx : x.val < n
        · have hne4 : x ≠ ⟨n + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hne1 : x ≠ ⟨n + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [hne4, hne1, hx, J, mem_truncSet]
        · have hcases : x.val = n ∨ x.val = n + 1 ∨ x.val = n + 2 ∨ x.val = n + 3 ∨ x.val = n + 4 := by
            have := x.isLt; omega
          rcases hcases with h | h | h | h | h
          · have hx' : x = ⟨n, by omega⟩ := Fin.ext h; rw [hx']; simp [h0not]
          · have hx' : x = ⟨n + 1, by omega⟩ := Fin.ext h; rw [hx']; simp [h1m]
          · have hx' : x = ⟨n + 2, by omega⟩ := Fin.ext h; rw [hx']; simp [h2not]
          · have hx' : x = ⟨n + 3, by omega⟩ := Fin.ext h; rw [hx']; simp [h3not]
          · have hx' : x = ⟨n + 4, by omega⟩ := Fin.ext h; rw [hx']; simp [h4]
      refine ⟨J, ?_, hrec⟩
      simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, by simp [J, mem_truncSet, hm1]⟩
      · intro u hu v hv
        rw [mem_truncSet] at hu hv
        exact hind _ hu _ hv
      · intro v hv
        rw [mem_truncSet] at hv
        obtain ⟨u, huI, hu⟩ := hdom ⟨v.val, by omega⟩ hv
        simp only at hu
        have hu_lt : u.val < n := by
          have hv_lt := v.isLt
          have hu0 : u.val ≠ n := fun h => h0not (by convert huI using 1; exact Fin.ext h.symm)
          omega
        exact ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
      · intro v hv hv0 hvn
        rw [mem_truncSet] at hv
        rcases h2 ⟨v.val, by omega⟩ hv hv0 (by simp; omega) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
        · simp only at hu
          exact Or.inl ⟨⟨u.val, by omega⟩, (mem_truncSet _ I _).mpr huI, hu⟩
        · simp only at hu
          have hu_lt : u.val < n := by
            have hu0 : u.val ≠ n := fun h => h0not (by convert huI using 1; exact Fin.ext h.symm)
            omega
          exact Or.inr ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
  -- Bijection 4 (B2 <-> S0.filter (n-1 ∉ J)) via insert (n+3) (insert (n+1) (liftSet J))
  have hB2 : B2.card = (S0.filter (fun J => (⟨n - 1, by omega⟩ : Fin n) ∉ J)).card := by
    symm
    refine Finset.card_bij
      (fun J _ => insert (⟨n + 3, by omega⟩ : Fin (n + 5))
        (insert (⟨n + 1, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n ≤ n + 5) J)))
      ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and] at hJ
      obtain ⟨⟨hind, hdom, h2⟩, hnotm1⟩ := hJ
      have hn2 : 2 ≤ n := by
        obtain ⟨u, -, hu⟩ := hdom ⟨n - 1, by omega⟩ hnotm1
        have := u.isLt; simp at hu; omega
      have hm2 : (⟨n - 2, by omega⟩ : Fin n) ∈ J := by
        obtain ⟨u, huJ, hu⟩ := hdom ⟨n - 1, by omega⟩ hnotm1
        have : u = ⟨n - 2, by omega⟩ := Fin.ext (by have := u.isLt; simp only at hu ⊢; omega)
        rwa [← this]
      simp only [B2, S5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · simp
          · rw [mem_liftSet] at hu; obtain ⟨hu_lt, -⟩ := hu; simp; omega
        · rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, -⟩ := hv; simp; omega
          · rw [mem_liftSet] at hu; obtain ⟨hu_lt, -⟩ := hu; simp; omega
          · rw [mem_liftSet] at hu hv
            obtain ⟨hu_lt, huJ⟩ := hu; obtain ⟨hv_lt, hvJ⟩ := hv
            exact hind _ huJ _ hvJ
      · intro v hv
        by_cases hvn : v.val < n
        · have hvJ : (⟨v.val, hvn⟩ : Fin n) ∉ J := fun hm =>
            hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J v).mpr ⟨hvn, hm⟩)))
          obtain ⟨u, huJ, hu⟩ := hdom ⟨v.val, hvn⟩ hvJ
          exact ⟨⟨u.val, by omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
        · have hcases : v.val = n ∨ v.val = n + 1 ∨ v.val = n + 2 ∨ v.val = n + 3 ∨ v.val = n + 4 := by
            have := v.isLt; omega
          rcases hcases with h | h | h | h | h
          · exact ⟨⟨n + 1, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Or.inr (by simp [h])⟩
          · exact absurd (by convert Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) using 1; exact Fin.ext h) hv
          · exact ⟨⟨n + 1, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Or.inl (by simp [h])⟩
          · exact absurd (by convert Finset.mem_insert_self _ _ using 1; exact Fin.ext h) hv
          · exact ⟨⟨n + 3, by omega⟩, Finset.mem_insert_self _ _, Or.inl (by simp [h])⟩
      · intro v hv hv0 hvn
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inl ⟨⟨n + 1, by omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp⟩
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr ⟨⟨n + 3, by omega⟩, Finset.mem_insert_self _ _, by simp⟩
          · rw [mem_liftSet] at hv; obtain ⟨hv_lt, hvJ⟩ := hv
            have hvm : v.val ≠ n - 1 := fun h => hnotm1 (by convert hvJ using 1; exact Fin.ext h.symm)
            rcases h2 ⟨v.val, hv_lt⟩ hvJ hv0 (by simp; omega) with ⟨u, huJ, hu⟩ | ⟨u, huJ, hu⟩
            · exact Or.inl ⟨⟨u.val, by omega⟩,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
            · exact Or.inr ⟨⟨u.val, by omega⟩,
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mem_liftSet _ J _).mpr ⟨u.isLt, huJ⟩)), hu⟩
      · intro hm
        rcases Finset.mem_insert.mp hm with heq | hm
        · have := congrArg Fin.val heq; simp at this
        · rcases Finset.mem_insert.mp hm with heq | hm
          · have := congrArg Fin.val heq; simp at this
          · rw [mem_liftSet] at hm; obtain ⟨h, -⟩ := hm; simp at h
      · intro hm
        rcases Finset.mem_insert.mp hm with heq | hm
        · have := congrArg Fin.val heq; simp only at this; omega
        · rcases Finset.mem_insert.mp hm with heq | hm
          · have := congrArg Fin.val heq; simp only at this; omega
          · rw [mem_liftSet] at hm; obtain ⟨_, h⟩ := hm; exact hnotm1 h
    · intro J1 _ J2 _ heq
      ext i
      have hm := congrArg (fun X => (⟨i.val, by omega⟩ : Fin (n + 5)) ∈ X) heq
      have hne3 : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 3, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      have hne1 : (⟨i.val, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      simpa [Finset.mem_insert, hne3, hne1, mem_liftSet, i.isLt] using hm
    · intro I hI
      simp only [B2, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      obtain ⟨⟨hind, hdom, h2⟩, h4not, hm1not⟩ := hI
      have h3m : (⟨n + 3, by omega⟩ : Fin (n + 5)) ∈ I := by
        obtain ⟨u, huI, hu⟩ := hdom ⟨n + 4, by omega⟩ h4not
        have : u = ⟨n + 3, by omega⟩ := Fin.ext (by have := u.isLt; simp only at hu ⊢; omega)
        rwa [← this]
      have h2not : (⟨n + 2, by omega⟩ : Fin (n + 5)) ∉ I := fun h => hind _ h _ h3m (by simp)
      have h1m : (⟨n + 1, by omega⟩ : Fin (n + 5)) ∈ I := by
        rcases h2 ⟨n + 3, by omega⟩ h3m (by simp) (by simp) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
        · have : u = ⟨n + 1, by omega⟩ := Fin.ext (by simp at hu; omega)
          rwa [← this]
        · have := u.isLt; simp at hu; omega
      have h0not : (⟨n, by omega⟩ : Fin (n + 5)) ∉ I := fun h => hind _ h _ h1m (by simp)
      let J := truncSet (by omega : n ≤ n + 5) I
      have hrec : insert (⟨n + 3, by omega⟩ : Fin (n + 5))
          (insert (⟨n + 1, by omega⟩ : Fin (n + 5)) (liftSet (by omega : n ≤ n + 5) J)) = I := by
        ext x
        rw [Finset.mem_insert, Finset.mem_insert, mem_liftSet]
        by_cases hx : x.val < n
        · have hne3 : x ≠ ⟨n + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hne1 : x ≠ ⟨n + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [hne3, hne1, hx, J, mem_truncSet]
        · have hcases : x.val = n ∨ x.val = n + 1 ∨ x.val = n + 2 ∨ x.val = n + 3 ∨ x.val = n + 4 := by
            have := x.isLt; omega
          rcases hcases with h | h | h | h | h
          · have hx' : x = ⟨n, by omega⟩ := Fin.ext h; rw [hx']; simp [h0not]
          · have hx' : x = ⟨n + 1, by omega⟩ := Fin.ext h; rw [hx']; simp [h1m]
          · have hx' : x = ⟨n + 2, by omega⟩ := Fin.ext h; rw [hx']; simp [h2not]
          · have hx' : x = ⟨n + 3, by omega⟩ := Fin.ext h; rw [hx']; simp [h3m]
          · have hx' : x = ⟨n + 4, by omega⟩ := Fin.ext h; rw [hx']; simp [h4not]
      refine ⟨J, ?_, hrec⟩
      simp only [Finset.mem_filter, S0, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, by simp [J, mem_truncSet, hm1not]⟩
      · intro u hu v hv
        rw [mem_truncSet] at hu hv
        exact hind _ hu _ hv
      · intro v hv
        rw [mem_truncSet] at hv
        obtain ⟨u, huI, hu⟩ := hdom ⟨v.val, by omega⟩ hv
        simp only at hu
        have hu_lt : u.val < n := by
          have hv_lt := v.isLt
          have hu0 : u.val ≠ n := fun h => h0not (by convert huI using 1; exact Fin.ext h.symm)
          omega
        exact ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
      · intro v hv hv0 hvn
        rw [mem_truncSet] at hv
        rcases h2 ⟨v.val, by omega⟩ hv hv0 (by simp; omega) with ⟨u, huI, hu⟩ | ⟨u, huI, hu⟩
        · simp only at hu
          exact Or.inl ⟨⟨u.val, by omega⟩, (mem_truncSet _ I _).mpr huI, hu⟩
        · simp only at hu
          have hu_lt : u.val < n := by
            have hu0 : u.val ≠ n := fun h => h0not (by convert huI using 1; exact Fin.ext h.symm)
            omega
          exact Or.inr ⟨⟨u.val, hu_lt⟩, (mem_truncSet _ I _).mpr huI, hu⟩
  have hS3 := Finset.card_filter_add_card_filter_not (s := S3)
    (fun J => (⟨n + 2, by omega⟩ : Fin (n + 3)) ∈ J)
  have hS0 := Finset.card_filter_add_card_filter_not (s := S0)
    (fun J => (⟨n - 1, by omega⟩ : Fin n) ∈ J)
  change S5.card = S3.card + S0.card
  omega

/-- Boolean-function version of `Local3rd` for fast decidable evaluation on small `n`. -/
def Local3rdBool {n : ℕ} (f : Fin n → Bool) : Prop :=
  (∀ u v : Fin n, f u = true → f v = true → u.val + 1 ≠ v.val) ∧
  (∀ v : Fin n, f v = false → ∃ u : Fin n, f u = true ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∧
  (∀ v : Fin n, f v = true → 0 < v.val → v.val + 1 < n →
    (∃ u : Fin n, f u = true ∧ u.val + 2 = v.val) ∨
    (∃ u : Fin n, f u = true ∧ v.val + 2 = u.val))

instance {n : ℕ} (f : Fin n → Bool) : Decidable (Local3rdBool f) := by
  unfold Local3rdBool; infer_instance

lemma total3rdMIS_eq_bool (n : ℕ) :
    total3rdMIS n = ((Finset.univ : Finset (Fin n → Bool)).filter Local3rdBool).card := by
  unfold total3rdMIS
  symm
  refine Finset.card_bij (fun f _ => Finset.univ.filter (fun i : Fin n => f i = true)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Local3rdBool, Local3rd, IsIndep] at hf ⊢
    refine ⟨fun u hu v hv => hf.1 u v hu hv, ?_, ?_⟩
    · intro v hv
      exact hf.2.1 v (Bool.eq_false_iff.mpr hv)
    · intro v hv hv0 hvn
      exact hf.2.2 v hv hv0 hvn
  · intro f1 _ f2 _ heq
    funext i
    have hm := congrArg (fun S => i ∈ S) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases h1 : f1 i <;> cases h2 : f2 i <;> simp_all
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Local3rd, IsIndep] at hI
    refine ⟨fun i => decide (i ∈ I), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Local3rdBool,
        decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨fun u v hu hv => hI.1 u hu v hv, hI.2.1, hI.2.2⟩
    · ext i; simp

lemma total3rdMIS_small :
    total3rdMIS 1 = 1 ∧ total3rdMIS 2 = 2 ∧ total3rdMIS 3 = 1 ∧
    total3rdMIS 4 = 3 ∧ total3rdMIS 5 = 2 := by
  rw [total3rdMIS_eq_bool, total3rdMIS_eq_bool, total3rdMIS_eq_bool,
    total3rdMIS_eq_bool, total3rdMIS_eq_bool]
  decide +kernel

lemma total3rdMIS_eq_c (n : ℕ) (hn : 1 ≤ n) : (total3rdMIS n : ℤ) = c (n + 6) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h6 : n < 6
    · obtain ⟨t1, t2, t3, t4, t5⟩ := total3rdMIS_small
      interval_cases n <;> simp [c, t1, t2, t3, t4, t5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hrec : (total3rdMIS (m + 5) : ℤ) = total3rdMIS (m + 3) + total3rdMIS m := by
        exact_mod_cast local3rd_rec m (by omega)
      have i1 := ih (m + 3) (by omega) (by omega)
      have i2 := ih m (by omega) (by omega)
      have hc : c (m + 5 + 6) = c (m + 3 + 6) + c (m + 6) := by
        have e1 : m + 5 + 6 = (m + 6) + 5 := by omega
        have e2 : m + 3 + 6 = (m + 6) + 3 := by omega
        rw [e1, e2, c]
      omega

lemma strict3rdMIS_eq_a (n : ℕ) (hn : 1 ≤ n) : (strict3rdMIS n : ℤ) = a n := by
  have h1 : (strict3rdMIS n : ℤ) + (maxIndep n : ℤ) = (total3rdMIS n : ℤ) := by
    exact_mod_cast strict3rdMIS_add_maxIndep n
  rw [maxIndep_eq_b n hn, total3rdMIS_eq_c n hn] at h1
  unfold a
  omega

lemma strict3rdMIS_zero : (strict3rdMIS 0 : ℤ) = a 0 := by
  have h0 : strict3rdMIS 0 = 0 := by
    classical
    unfold strict3rdMIS
    have hfilt : (Finset.univ : Finset (Finset (Fin 0))).filter IsStrict3rdOrderMIS = ∅ := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      apply h.2
      refine ⟨fun u hu => (Fin.elim0 u), fun J _ => ?_⟩
      have hJ : J = ∅ := Finset.eq_empty_of_isEmpty J
      have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
      simp [hJ, hI]
    rw [hfilt, Finset.card_empty]
  rw [h0]
  norm_num [a, b, c]

lemma strict3rdMIS_eq_a_all (n : ℕ) : (strict3rdMIS n : ℤ) = a n := by
  cases n with
  | zero => exact strict3rdMIS_zero
  | succ k => exact strict3rdMIS_eq_a (k + 1) (by omega)

end OMA.P_oeis_a007384_c2

open OMA.S_oeis_a007384_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a007384_c2.main := by
  have hparent :
      (∀ n : ℕ, 10 ≤ n →
        a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) - 2 * a (n - 7) + a (n - 9)) ∧
      (PowerSeries.mk (fun n => a n) * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) =
        -(X ^ 5 : ℤ⟦X⟧)) := by
    have h (n : ℕ) : a (n + 10) = 3 * a (n + 8) - 3 * a (n + 6) + a (n + 5) + a (n + 4) -
        2 * a (n + 3) + a (n + 1) := by
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp [a, b, c, add_assoc, Nat.mul_add_div] <;> ring
    constructor
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact h k
    · rw [show ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) =
        X ^ 9 - 2 * X ^ 7 + X ^ 6 + X ^ 5 - 3 * X ^ 4 + 3 * X ^ 2 - 1 by ring]
      ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
        ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
      first | linarith [h n] | norm_num [a, b, c]
  have heq : (fun n => (strict3rdMIS n : ℤ)) = a :=
    funext OMA.P_oeis_a007384_c2.strict3rdMIS_eq_a_all
  refine ⟨hparent, OMA.P_oeis_a007384_c2.strict3rdMIS_eq_a, ?_, ?_⟩
  · intro n hn
    simp only [OMA.P_oeis_a007384_c2.strict3rdMIS_eq_a_all]
    exact hparent.1 n hn
  · rw [heq]
    exact hparent.2
