import OMAStatements.S_oeis_a212344_c2
import Mathlib

/-!
Proof of oeis-a212344-c2.

Lists: a list of numbers avoiding 132 splits at its maximum into a left part whose entries all
exceed those of the right part, which gives the Catalan recurrence for the number of
132-avoiding arrangements of any finite set of numbers (`card_AvF`).
Bridge: permutations of `Fin N` correspond to arrangements of `range N`; a permutation of
`3 + n` points has `n` positions with three larger values to their left exactly when the three
largest values come first (`mmp_iff`), so the count is 5 times the Catalan number (`a_eq`).
Series: the two continued fractions are compared level by level with an explicit solution
(the Catalan series, respectively ratios of the normalised tails of the Catalan series).
-/

namespace OMA.P_oeis_a212344_c2
open OMA.S_oeis_a212344_c2

section lists
open Finset

namespace A212
open Classical List

/-- a list of numbers avoids the pattern 132 -/
def Av (l : List ℕ) : Prop := ∀ a b c, [a, b, c] <+ l → ¬ (a < c ∧ c < b)

lemma Av_sub {l l' : List ℕ} (h : l <+ l') (ha : Av l') : Av l :=
  fun a b c s => ha a b c (s.trans h)

lemma Av_append {A B : List ℕ} (hAB : ∀ a ∈ A, ∀ b ∈ B, b < a) :
    Av (A ++ B) ↔ Av A ∧ Av B := by
  constructor
  · intro h
    exact ⟨Av_sub (List.sublist_append_left A B) h, Av_sub (List.sublist_append_right A B) h⟩
  · rintro ⟨hA, hB⟩ a b c s ⟨h1, h2⟩
    obtain ⟨x, y, e, sx, sy⟩ := List.sublist_append_iff.1 s
    rcases x with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩
    · simp only [List.nil_append] at e
      subst e
      exact hB a b c sy ⟨h1, h2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ha : a ∈ A := sx.subset (by simp)
      have hc : c ∈ B := sy.subset (by simp)
      have := hAB a ha c hc
      omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a ∈ A := sx.subset (by simp)
      have hc : c ∈ B := sy.subset (by simp)
      have := hAB a ha c hc
      omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, e4⟩ := e
      have hy : y = [] := by simpa using e4.symm
      exact hA a b c sx ⟨h1, h2⟩
    · simp at e

lemma Av_max {L R : List ℕ} {m : ℕ} (hL : ∀ a ∈ L, a < m) (hR : ∀ b ∈ R, b < m)
    (hne : ∀ a ∈ L, ∀ b ∈ R, a ≠ b) :
    Av (L ++ m :: R) ↔ Av L ∧ Av R ∧ ∀ a ∈ L, ∀ b ∈ R, b < a := by
  constructor
  · intro h
    refine ⟨Av_sub (List.sublist_append_left L _) h,
      Av_sub ((List.sublist_cons_self m R).trans (List.sublist_append_right L _)) h, ?_⟩
    intro a ha b hb
    have s : [a, m, b] <+ L ++ m :: R :=
      List.Sublist.append (List.singleton_sublist.2 ha) ((List.singleton_sublist.2 hb).cons_cons m)
    have := h a m b s
    have := hR b hb
    have := hne a ha b hb
    omega
  · rintro ⟨hA, hB, hAB⟩ a b c s ⟨h1, h2⟩
    obtain ⟨x, y, e, sx, sy⟩ := List.sublist_append_iff.1 s
    -- the last entry of the pattern, if it lies in `m :: R`, lies in `R`
    have key : ∀ z : List ℕ, z <+ m :: R → c ∈ z → c ∈ R ∨ c = m := by
      intro z hz hc
      have := hz.subset hc
      simp only [List.mem_cons] at this
      tauto
    rcases x with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩
    · simp only [List.nil_append] at e
      subst e
      cases sy with
      | cons _ h' => exact hB a b c h' ⟨h1, h2⟩
      | cons_cons _ h' =>
        have hc : c ∈ R := h'.subset (by simp)
        have := hR c hc
        omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have ha : a ∈ L := sx.subset (by simp)
      have hb : b ∈ m :: R := sy.subset (by simp)
      have hbm : b ≤ m := by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact le_rfl
        · exact (hR b hb).le
      rcases key _ sy (by simp) with hc | hc
      · have := hAB a ha c hc
        omega
      · omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a ∈ L := sx.subset (by simp)
      have hb : b ∈ L := sx.subset (by simp)
      have := hL b hb
      rcases key _ sy (by simp) with hc | hc
      · have := hAB a ha c hc
        omega
      · omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, e4⟩ := e
      exact hA a b c sx ⟨h1, h2⟩
    · simp at e

/-- all arrangements of a finite set of numbers as lists -/
noncomputable def permsF (S : Finset ℕ) : Finset (List ℕ) := S.toList.permutations.toFinset

lemma mem_permsF {S : Finset ℕ} {l : List ℕ} : l ∈ permsF S ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  rw [permsF, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 S.nodup_toList, fun a => by rw [h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn S.nodup_toList).2 (fun a => by rw [hm, Finset.mem_toList])

noncomputable def AvF (S : Finset ℕ) : Finset (List ℕ) := (permsF S).filter Av

lemma mem_AvF {S : Finset ℕ} {l : List ℕ} :
    l ∈ AvF S ↔ (l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S) ∧ Av l := by
  rw [AvF, Finset.mem_filter, mem_permsF]

noncomputable def Af (S : Finset ℕ) (m t : ℕ) : Finset ℕ := S.filter (fun s => t ≤ s ∧ s < m)

noncomputable def Bf (S : Finset ℕ) (t : ℕ) : Finset ℕ := S.filter (fun s => s < t)

lemma AvF_rec (S : Finset ℕ) (hS : S.Nonempty) :
    (AvF S).card = ∑ t ∈ S, (AvF (Af S (S.max' hS) t)).card * (AvF (Bf S t)).card := by
  set m := S.max' hS with hm
  have hmS : m ∈ S := S.max'_mem hS
  have hle : ∀ s ∈ S, s ≤ m := fun s hs => S.le_max' s hs
  have e : ∑ t ∈ S, (AvF (Af S m t)).card * (AvF (Bf S t)).card =
      (S.sigma (fun t => AvF (Af S m t) ×ˢ AvF (Bf S t))).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun t _ => (Finset.card_product _ _).symm)
  rw [e]
  symm
  refine Finset.card_bij (fun x _ => x.2.1 ++ m :: x.2.2) ?_ ?_ ?_
  · rintro ⟨t, L, R⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, mem_AvF] at hx
    obtain ⟨ht, ⟨⟨hLn, hLm⟩, hLa⟩, ⟨⟨hRn, hRm⟩, hRa⟩⟩ := hx
    simp only [Af, Bf, Finset.mem_filter] at hLm hRm
    rw [mem_AvF]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hLn, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun h => ?_, hRn⟩
        have := ((hRm m).1 h).2
        have := ((hRm m).1 h).1
        have := hle t ht
        omega
      · intro a ha b hb
        simp only [List.mem_cons] at hb
        have h1 := (hLm a).1 ha
        rcases hb with rfl | hb
        · omega
        · have h2 := (hRm b).1 hb
          omega
    · intro a
      simp only [List.mem_append, List.mem_cons, hLm, hRm]
      constructor
      · rintro (h | rfl | h)
        · exact h.1
        · exact hmS
        · exact h.1
      · intro ha
        have := hle a ha
        by_cases h1 : a < t
        · right; right; exact ⟨ha, h1⟩
        · by_cases h2 : a = m
          · right; left; exact h2
          · left; exact ⟨ha, by omega, by omega⟩
    · rw [Av_max]
      · refine ⟨hLa, hRa, ?_⟩
        intro a ha b hb
        have h1 := (hLm a).1 ha
        have h2 := (hRm b).1 hb
        omega
      · intro a ha; exact ((hLm a).1 ha).2.2
      · intro b hb
        have h2 := (hRm b).1 hb
        have := hle t ht
        omega
      · intro a ha b hb
        have h1 := (hLm a).1 ha
        have h2 := (hRm b).1 hb
        omega
  · rintro ⟨t, L, R⟩ hx ⟨t', L', R'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_product, mem_AvF] at hx hx'
    obtain ⟨ht, ⟨⟨hLn, hLm⟩, hLa⟩, ⟨⟨hRn, hRm⟩, hRa⟩⟩ := hx
    obtain ⟨ht', ⟨⟨hLn', hLm'⟩, hLa'⟩, ⟨⟨hRn', hRm'⟩, hRa'⟩⟩ := hx'
    simp only [Af, Bf, Finset.mem_filter] at hLm hRm hLm' hRm'
    have n1 : m ∉ L := fun h => by have := ((hLm m).1 h).2.2; omega
    have n2 : m ∉ R := fun h => by
      have := ((hRm m).1 h).2
      have := hle t ht
      omega
    have heq' : L ++ m :: R = L' ++ m :: R' := heq
    obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem n1 n2).1 heq'
    have : t = t' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : t ∈ R := (hRm' t).2 ⟨ht, h⟩
        have := ((hRm t).1 h1).2
        omega
      · have h1 : t' ∈ R := (hRm t').2 ⟨ht', h⟩
        have := ((hRm' t').1 h1).2
        omega
    subst this
    rfl
  · intro l hl
    rw [mem_AvF] at hl
    obtain ⟨⟨hn, hmem⟩, ha⟩ := hl
    obtain ⟨L, R, rfl⟩ := List.append_of_mem ((hmem m).2 hmS)
    rw [List.nodup_append] at hn
    obtain ⟨hLn, hmR, hdis⟩ := hn
    rw [List.nodup_cons] at hmR
    obtain ⟨hmR, hRn⟩ := hmR
    have hLS : ∀ a ∈ L, a ∈ S ∧ a < m := by
      intro a ha'
      have h1 : a ∈ S := (hmem a).1 (by simp [ha'])
      have h2 : a ≠ m := hdis a ha' m (by simp)
      have := hle a h1
      exact ⟨h1, by omega⟩
    have hRS : ∀ b ∈ R, b ∈ S ∧ b < m := by
      intro b hb
      have h1 : b ∈ S := (hmem b).1 (by simp [hb])
      have h2 : b ≠ m := fun h => hmR (h ▸ hb)
      have := hle b h1
      exact ⟨h1, by omega⟩
    have hne : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := fun a ha' b hb => hdis a ha' b (by simp [hb])
    rw [Av_max (fun a h => (hLS a h).2) (fun b h => (hRS b h).2) hne] at ha
    obtain ⟨hLa, hRa, hLR⟩ := ha
    -- the threshold is the least element of S outside R
    have hne' : (S.filter (fun s => s ∉ R)).Nonempty := ⟨m, by simp [hmS, hmR]⟩
    set t := (S.filter (fun s => s ∉ R)).min' hne' with ht
    have htm := (S.filter (fun s => s ∉ R)).min'_mem hne'
    rw [← ht, Finset.mem_filter] at htm
    have htmin : ∀ s ∈ S, s ∉ R → t ≤ s := fun s hs hsR =>
      (S.filter (fun s => s ∉ R)).min'_le s (by simp [hs, hsR])
    have hSmem : ∀ s ∈ S, s ∈ L ∨ s = m ∨ s ∈ R := by
      intro s hs
      have := (hmem s).2 hs
      simpa using this
    have hRlt : ∀ b ∈ R, b < t := by
      intro b hb
      rcases hSmem t htm.1 with h | h | h
      · exact hLR t h b hb
      · rw [h]; exact (hRS b hb).2
      · exact absurd h htm.2
    refine ⟨⟨t, L, R⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_product, mem_AvF, Af, Bf, Finset.mem_filter]
    refine ⟨htm.1, ⟨⟨hLn, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, hLa⟩, ⟨⟨hRn, fun b => ⟨fun h => ?_, fun h => ?_⟩⟩, hRa⟩⟩
    · exact ⟨(hLS a h).1, htmin a (hLS a h).1 (fun hR => hne a h a hR rfl), (hLS a h).2⟩
    · rcases hSmem a h.1 with h' | h' | h'
      · exact h'
      · omega
      · have := hRlt a h'; omega
    · exact ⟨(hRS b h).1, hRlt b h⟩
    · by_contra hb
      have := htmin b h.1 hb
      omega

theorem card_AvF (S : Finset ℕ) : (AvF S).card = catalan S.card := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [card_empty] at hn
    subst hn
    have : AvF ∅ = {[]} := by
      ext l
      rw [mem_AvF, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨-, h⟩, -⟩
        exact List.eq_nil_iff_forall_not_mem.2 (fun a ha => by simpa using (h a).1 ha)
      · rintro rfl
        exact ⟨⟨List.nodup_nil, by simp⟩, fun a b c s => by cases s⟩
    rw [this, card_singleton, catalan_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hS.card_pos; omega⟩
    set m := S.max' hS with hm
    have hmS : m ∈ S := S.max'_mem hS
    have hle : ∀ s ∈ S, s ≤ m := fun s hs => S.le_max' s hs
    -- rank of an element
    let r : ℕ → ℕ := fun t => (Bf S t).card
    have hsplit : ∀ t ∈ S, (Af S m t).card + r t = k := by
      intro t ht
      have hd : Disjoint (Af S m t) (Bf S t) := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Af, Bf, Finset.mem_filter] at h1 h2
        omega
      have hu : Af S m t ∪ Bf S t = S.erase m := by
        ext s
        simp only [Af, Bf, mem_union, Finset.mem_filter, mem_erase]
        constructor
        · rintro (h | h)
          · exact ⟨by omega, h.1⟩
          · have := hle t ht
            exact ⟨by omega, h.1⟩
        · rintro ⟨h1, h2⟩
          have := hle s h2
          by_cases h3 : s < t
          · right; exact ⟨h2, h3⟩
          · left; exact ⟨h2, by omega, by omega⟩
      have := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_erase_of_mem hmS, hn] at this
      show (Af S m t).card + (Bf S t).card = k
      omega
    have hr_lt : ∀ t ∈ S, r t < k + 1 := by
      intro t ht
      have := hsplit t ht
      omega
    have hr_inj : Set.InjOn r S := by
      intro t ht t' ht' heq
      by_contra hne
      have aux : ∀ u v, u ∈ S → v ∈ S → u < v → r u < r v := by
        intro u v hu hv huv
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨u, by simp [Bf, hu, huv], by simp [Bf]⟩
        · intro s hs
          simp only [Bf, Finset.mem_filter] at hs ⊢
          exact ⟨hs.1, by omega⟩
      rcases lt_or_gt_of_ne hne with h | h
      · have := aux t t' ht ht' h; omega
      · have := aux t' t ht' ht h; omega
    have himg : S.image r = Finset.range (k + 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hr_lt t ht)
      · rw [Finset.card_image_of_injOn hr_inj, hn, Finset.card_range]
    rw [AvF_rec S hS, catalan_succ, ← Finset.sum_range (fun i => catalan i * catalan (k - i)), ← himg,
      Finset.sum_image hr_inj]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := hsplit t ht
    have h2 := hr_lt t ht
    rw [ih _ (by omega) (Af S m t) rfl, ih _ (by omega) (Bf S t) rfl]
    show catalan (Af S m t).card * catalan (r t) = catalan (r t) * catalan (k - r t)
    rw [show (Af S m t).card = k - r t by omega, mul_comm]

end A212

end lists

section bridge
open Finset
open Classical

/-- the list of values of a permutation -/
def toL {N : ℕ} (σ : Equiv.Perm (Fin N)) : List ℕ := List.ofFn (fun i => ((σ i : Fin N) : ℕ))

lemma toL_mem {N : ℕ} (σ : Equiv.Perm (Fin N)) : toL σ ∈ A212.permsF (range N) := by
  rw [A212.mem_permsF]
  constructor
  · rw [toL, List.nodup_ofFn]
    intro i j h
    exact σ.injective (Fin.ext h)
  · intro a
    rw [toL, List.mem_ofFn, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ i).isLt
    · intro h
      exact ⟨σ.symm ⟨a, h⟩, by simp⟩

lemma toL_inj {N : ℕ} : Function.Injective (toL : Equiv.Perm (Fin N) → List ℕ) := by
  intro σ τ h
  have h2 := List.ofFn_injective h
  ext i
  exact congrFun h2 i

lemma toL_surj {N : ℕ} (l : List ℕ) (hl : l ∈ A212.permsF (range N)) : ∃ σ : Equiv.Perm (Fin N), toL σ = l := by
  rw [A212.mem_permsF] at hl
  obtain ⟨hn, hm⟩ := hl
  have hlen : l.length = N := by
    have : l.toFinset = range N := by
      ext a
      rw [List.mem_toFinset, hm]
    rw [← List.toFinset_card_of_nodup hn, this, card_range]
  subst hlen
  have hlt : ∀ i : Fin l.length, l.get i < l.length := fun i =>
    mem_range.1 ((hm _).1 (List.get_mem l i))
  let f : Fin l.length → Fin l.length := fun i => ⟨l.get i, hlt i⟩
  have hf : Function.Injective f := by
    intro i j h
    have : l.get i = l.get j := congrArg Fin.val h
    exact (List.nodup_iff_injective_get.1 hn) this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  have : (fun i => (((Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)) i : Fin _) : ℕ)) = l.get := rfl
  rw [toL, this, List.ofFn_get]

lemma card_bridge {N : ℕ} (P : List ℕ → Prop) :
    Nat.card {σ : Equiv.Perm (Fin N) // P (toL σ)} = ((A212.permsF (range N)).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun σ _ => toL σ) ?_ ?_ ?_
  · intro σ h
    rw [mem_filter] at h ⊢
    exact ⟨toL_mem σ, h.2⟩
  · intro σ _ τ _ h
    exact toL_inj h
  · intro l hl
    rw [mem_filter] at hl
    obtain ⟨σ, rfl⟩ := toL_surj l hl.1
    exact ⟨σ, by simp [hl.2], rfl⟩

lemma av_toL {N : ℕ} (σ : Equiv.Perm (Fin N)) : A212.Av (toL σ) ↔ Avoids132 σ := by
  have e : toL σ = (List.finRange N).map (fun i => ((σ i : Fin N) : ℕ)) := by
    rw [toL, List.ofFn_eq_map]
  constructor
  · intro h i j k hij hjk hc
    have s : List.Sublist [i, j, k] (List.finRange N) := by
      apply List.sublist_of_subperm_of_pairwise (r := (· < ·))
      · apply List.subperm_of_subset
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          exact ⟨⟨ne_of_lt hij, ne_of_lt (hij.trans hjk)⟩, ne_of_lt hjk, not_false⟩
        · intro x _
          exact List.mem_finRange x
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨hij, hij.trans hjk⟩, hjk⟩
      · exact List.pairwise_lt_finRange N
    have s2 := s.map (fun i => ((σ i : Fin N) : ℕ))
    rw [← e] at s2
    exact h _ _ _ s2 ⟨hc.1, hc.2⟩
  · intro h a b c s hc
    rw [e, List.sublist_map_iff] at s
    obtain ⟨l', hl', hmap⟩ := s
    have pw : l'.Pairwise (· < ·) := (List.pairwise_lt_finRange N).sublist hl'
    rcases l' with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨x, xs⟩⟩⟩⟩
    · simp at hmap
    · simp at hmap
    · simp at hmap
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at pw
      exact h i j k pw.1.1 pw.2 ⟨hc.1, hc.2⟩
    · simp at hmap

lemma card_lt (N m : ℕ) (h : m ≤ N) : (univ.filter (fun i : Fin N => i.val < m)).card = m := by
  have : (univ.filter (fun i : Fin N => i.val < m)).map Fin.valEmbedding = range m := by
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro ha
      exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [← card_map, this, card_range]

lemma mmp_iff {n : ℕ} (σ : Equiv.Perm (Fin (3 + n))) :
    mmp σ = n ↔ ∀ i : Fin (3 + n), 3 ≤ i.val ↔ (σ i).val < n := by
  have cA : (univ.filter (fun i : Fin (3 + n) => 3 ≤ i.val)).card = n := by
    have h1 := card_lt (3 + n) 3 (by omega)
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (3 + n))))
      (fun i => i.val < 3)
    rw [h1, card_univ, Fintype.card_fin] at h2
    have : (univ.filter (fun i : Fin (3 + n) => 3 ≤ i.val)) =
        univ.filter (fun i : Fin (3 + n) => ¬ i.val < 3) := by
      ext i
      simp
    rw [this]
    omega
  have cB : (univ.filter (fun i : Fin (3 + n) => (σ i).val < n)).card = n := by
    have : (univ.filter (fun i : Fin (3 + n) => (σ i).val < n)) =
        (univ.filter (fun i : Fin (3 + n) => i.val < n)).map σ.symm.toEmbedding := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h
        exact ⟨σ i, h, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        simpa using hj
    rw [this, card_map, card_lt _ _ (by omega)]
  have q1 : ∀ i : Fin (3 + n), quadII σ i ≤ i.val := by
    intro i
    calc quadII σ i ≤ (Finset.Iio i).card := card_le_card (by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact Finset.mem_Iio.2 hj.1)
      _ = i.val := Fin.card_Iio i
  have q2 : ∀ i : Fin (3 + n), quadII σ i + (σ i).val + 1 ≤ 3 + n := by
    intro i
    have : quadII σ i ≤ (Finset.Ioi (σ i)).card := by
      apply card_le_card_of_injOn σ
      · intro j hj
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
        simpa using hj.2
      · exact σ.injective.injOn
    rw [Fin.card_Ioi] at this
    have := (σ i).isLt
    omega
  have QA : (univ.filter (fun i : Fin (3 + n) => 3 ≤ quadII σ i)) ⊆
      (univ.filter (fun i : Fin (3 + n) => 3 ≤ i.val)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have := q1 i
    omega
  have QB : (univ.filter (fun i : Fin (3 + n) => 3 ≤ quadII σ i)) ⊆
      (univ.filter (fun i : Fin (3 + n) => (σ i).val < n)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have := q2 i
    omega
  show (univ.filter (fun i : Fin (3 + n) => 3 ≤ quadII σ i)).card = n ↔ _
  constructor
  · intro h
    have e1 := eq_of_subset_of_card_le QA (by omega)
    have e2 := eq_of_subset_of_card_le QB (by omega)
    intro i
    have : i ∈ (univ.filter (fun i : Fin (3 + n) => 3 ≤ i.val)) ↔
        i ∈ (univ.filter (fun i : Fin (3 + n) => (σ i).val < n)) := by rw [← e1, e2]
    simpa using this
  · intro h
    have : (univ.filter (fun i : Fin (3 + n) => 3 ≤ quadII σ i)) =
        (univ.filter (fun i : Fin (3 + n) => 3 ≤ i.val)) := by
      apply Subset.antisymm QA
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      calc 3 = (univ.filter (fun j : Fin (3 + n) => j.val < 3)).card := (card_lt _ _ (by omega)).symm
        _ ≤ quadII σ i := card_le_card (by
            intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            have h1 := (h i).1 hi
            have h2 : ¬ (σ j).val < n := fun hh => by
              have := (h j).2 hh
              omega
            exact ⟨Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega)⟩)
    rw [this, cA]

/-- the three largest values come first -/
def Top (n : ℕ) (l : List ℕ) : Prop := (∀ a ∈ l.take 3, n ≤ a) ∧ (∀ a ∈ l.drop 3, a < n)

lemma toL_len {N : ℕ} (σ : Equiv.Perm (Fin N)) : (toL σ).length = N := by simp [toL]

lemma toL_get {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : ℕ) (h : i < N) (h' : i < (toL σ).length) :
    (toL σ)[i]'h' = ((σ ⟨i, h⟩ : Fin N) : ℕ) := by
  simp [toL]

lemma top_toL {n : ℕ} (σ : Equiv.Perm (Fin (3 + n))) :
    Top n (toL σ) ↔ ∀ i : Fin (3 + n), 3 ≤ i.val ↔ (σ i).val < n := by
  constructor
  · rintro ⟨h1, h2⟩ i
    constructor
    · intro hi
      apply h2
      rw [List.mem_drop_iff_getElem]
      refine ⟨i.val - 3, by rw [toL_len]; omega, ?_⟩
      rw [toL_get σ _ (by omega)]
      congr 2
      apply Fin.ext
      show 3 + (i.val - 3) = i.val
      omega
    · intro hi
      by_contra hc
      have : n ≤ (σ i).val := by
        apply h1
        rw [List.mem_take_iff_getElem]
        refine ⟨i.val, by rw [toL_len]; omega, ?_⟩
        rw [toL_get σ _ i.isLt]
      omega
  · intro h
    constructor
    · intro a ha
      rw [List.mem_take_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [toL_len] at hi
      rw [toL_get σ i (by omega)]
      have := h ⟨i, by omega⟩
      simp only at this
      omega
    · intro a ha
      rw [List.mem_drop_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [toL_len] at hi
      rw [toL_get σ (3 + i) (by omega)]
      exact (h ⟨3 + i, by omega⟩).1 (by simp)

lemma count_lists (n : ℕ) :
    ((A212.permsF (range (3 + n))).filter (fun l => A212.Av l ∧ Top n l)).card = 5 * catalan n := by
  have key : ((A212.permsF (range (3 + n))).filter (fun l => A212.Av l ∧ Top n l)).card =
      (A212.AvF (Icc n (n + 2)) ×ˢ A212.AvF (range n)).card := by
    symm
    refine Finset.card_bij (fun x _ => x.1 ++ x.2) ?_ ?_ ?_
    · rintro ⟨p, l'⟩ hx
      simp only [mem_product, A212.mem_AvF, mem_Icc, mem_range] at hx
      obtain ⟨⟨⟨hpn, hpm⟩, hpa⟩, ⟨⟨hln, hlm⟩, hla⟩⟩ := hx
      have hlen : p.length = 3 := by
        have : p.toFinset = Icc n (n + 2) := by
          ext a
          rw [List.mem_toFinset, hpm, mem_Icc]
        rw [← List.toFinset_card_of_nodup hpn, this, Nat.card_Icc]
        omega
      have hgt : ∀ a ∈ p, ∀ b ∈ l', b < a := by
        intro a ha b hb
        have := (hpm a).1 ha
        have := (hlm b).1 hb
        omega
      simp only [mem_filter, A212.mem_permsF, mem_range]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hpn, hln, ?_⟩
        intro a ha b hb
        have := hgt a ha b hb
        omega
      · intro a
        rw [List.mem_append, hpm, hlm]
        omega
      · exact (A212.Av_append hgt).2 ⟨hpa, hla⟩
      · constructor
        · rw [List.take_left' hlen]
          intro a ha
          exact ((hpm a).1 ha).1
        · rw [List.drop_left' hlen]
          intro a ha
          exact (hlm a).1 ha
    · rintro ⟨p, l'⟩ hx ⟨p', l''⟩ hx' heq
      simp only [mem_product, A212.mem_AvF, mem_Icc, mem_range] at hx hx'
      have hlen : ∀ p : List ℕ, p.Nodup → (∀ a, a ∈ p ↔ n ≤ a ∧ a ≤ n + 2) → p.length = 3 := by
        intro p hpn hpm
        have : p.toFinset = Icc n (n + 2) := by
          ext a
          rw [List.mem_toFinset, hpm, mem_Icc]
        rw [← List.toFinset_card_of_nodup hpn, this, Nat.card_Icc]
        omega
      have h1 := hlen p hx.1.1.1 hx.1.1.2
      have h2 := hlen p' hx'.1.1.1 hx'.1.1.2
      obtain ⟨e1, e2⟩ := List.append_inj heq (h1.trans h2.symm)
      simp only at e1 e2
      rw [e1, e2]
    · intro l hl
      simp only [mem_filter, A212.mem_permsF, mem_range] at hl
      obtain ⟨⟨hn, hm⟩, ha, ht1, ht2⟩ := hl
      have hsplit : l.take 3 ++ l.drop 3 = l := List.take_append_drop 3 l
      have hmem : ∀ a, a ∈ l ↔ a ∈ l.take 3 ∨ a ∈ l.drop 3 := by
        intro a
        rw [← List.mem_append, hsplit]
      refine ⟨(l.take 3, l.drop 3), ?_, hsplit⟩
      simp only [mem_product, A212.mem_AvF, mem_Icc, mem_range]
      refine ⟨⟨⟨hn.sublist (List.take_sublist 3 l), ?_⟩, A212.Av_sub (List.take_sublist 3 l) ha⟩,
        ⟨⟨hn.sublist (List.drop_sublist 3 l), ?_⟩, A212.Av_sub (List.drop_sublist 3 l) ha⟩⟩
      · intro a
        constructor
        · intro h
          have := ht1 a h
          have := (hm a).1 ((hmem a).2 (Or.inl h))
          omega
        · intro h
          rcases (hmem a).1 ((hm a).2 (by omega)) with h' | h'
          · exact h'
          · have := ht2 a h'
            omega
      · intro a
        constructor
        · intro h
          exact ht2 a h
        · intro h
          rcases (hmem a).1 ((hm a).2 (by omega)) with h' | h'
          · have := ht1 a h'
            omega
          · exact h'
  rw [key, card_product, A212.card_AvF, A212.card_AvF, Nat.card_Icc, card_range]
  have : n + 2 + 1 - n = 3 := by omega
  rw [this, catalan_three]

theorem a_eq (n : ℕ) : a (n + 3) = 5 * catalan n := by
  have e : n + 3 = 3 + n := by omega
  rw [e, ← count_lists n, a]
  refine Eq.trans ?_ ((card_bridge (N := 3 + n) (fun l => A212.Av l ∧ Top n l)).trans (by congr))
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  rw [av_toL, top_toL, ← mmp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

end bridge

section series
open PowerSeries

/-- the Catalan series over the rationals -/
noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk (fun n => (catalan n : ℚ))

lemma Cs_map : Cs = PowerSeries.map (Nat.castRingHom ℚ) catalanSeries := by
  ext n
  simp [Cs]

lemma Cs_eq : Cs = 1 + X * Cs ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  rw [← Cs_map] at h
  linear_combination -h

lemma Cs_const : constantCoeff Cs = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Cs, coeff_mk, catalan_zero]
  simp

lemma G_eq : G = C 5 * Cs := by
  ext n
  rw [G, coeff_mk, coeff_C_mul, Cs, coeff_mk, a_eq]
  push_cast
  ring

lemma cat_rec (m : ℕ) : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  have h1 := succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 := succ_mul_catalan_eq_centralBinom m
  have h3 := Nat.succ_mul_centralBinom_succ m
  have : (m + 1) * ((m + 2) * catalan (m + 1)) = (m + 1) * (2 * (2 * m + 1) * catalan m) := by
    calc (m + 1) * ((m + 2) * catalan (m + 1)) = (m + 1) * ((m + 1 + 1) * catalan (m + 1)) := by ring
      _ = (m + 1) * (m + 1).centralBinom := by rw [h1]
      _ = 2 * (2 * m + 1) * m.centralBinom := h3
      _ = 2 * (2 * m + 1) * ((m + 1) * catalan m) := by rw [h2]
      _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) this

lemma rec_claim (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℤ) - 2) * (a n : ℤ) = 2 * (2 * (n : ℤ) - 7) * (a (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 = (m + 1) + 3 := by omega
  have e2 : m + 4 - 1 = m + 3 := by omega
  rw [e2, e1, a_eq, a_eq]
  have h := cat_rec m
  have h' : ((m : ℤ) + 2) * (catalan (m + 1) : ℤ) = 2 * (2 * (m : ℤ) + 1) * (catalan m : ℤ) := by
    exact_mod_cast h
  push_cast
  linear_combination 5 * h'

/-- the square root of 1 - 4x -/
noncomputable def S0 : ℚ⟦X⟧ := 1 - C 2 * X * Cs

lemma C_num (p q : ℚ) : (C p : ℚ⟦X⟧) * C q = C (p * q) := (map_mul C p q).symm

lemma S0_sq : S0 ^ 2 = 1 - C 4 * X := by
  have h := Cs_eq
  have e2 : (C 2 : ℚ⟦X⟧) = 2 := map_ofNat C 2
  have e4 : (C 4 : ℚ⟦X⟧) = 4 := map_ofNat C 4
  rw [S0, e2, e4]
  linear_combination (-4 * X) * h

lemma S0_const : constantCoeff S0 = 1 := by
  simp [S0]

lemma sqrt_claim (S : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - C 4 * X) (h2 : constantCoeff S = 1) :
    C 2 * X * G = C 5 * (1 - S) := by
  have h3 : (S - S0) * (S + S0) = 0 := by
    linear_combination h1 - S0_sq
  have h4 : S + S0 ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_add, h2, S0_const, map_zero] at this
    norm_num at this
  have h5 : S = S0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h h4
  have e : (C 2 : ℚ⟦X⟧) * C 5 = C 5 * C 2 := by rw [C_num, C_num]; norm_num
  rw [h5, G_eq, S0]
  linear_combination (X * Cs) * e

/-! ### first continued fraction -/

lemma Cs_inv : Cs * (1 - X * Cs) = 1 := by
  linear_combination Cs_eq

lemma step1_const (t : ℚ⟦X⟧) : constantCoeff (step1 t) = 1 := by
  simp [step1]

lemma step1_mul (t : ℚ⟦X⟧) (ht : constantCoeff t = 1) : step1 t * (1 - X * t) = 1 := by
  have h1 : t * t⁻¹ = 1 := PowerSeries.mul_inv_cancel t (by rw [ht]; norm_num)
  have h2 : (X - t⁻¹) * (X - t⁻¹)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [map_sub, constantCoeff_X, constantCoeff_inv, ht]
    norm_num
  rw [step1]
  linear_combination (X * (X - t⁻¹)⁻¹) * h1 + (X * t) * h2
  
lemma step1_Cs : Cs = step1 Cs := by
  have h := step1_mul Cs Cs_const
  have h2 := Cs_inv
  have : (Cs - step1 Cs) * (1 - X * Cs) = 0 := by linear_combination h2 - h
  rcases mul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exfalso
    have := congrArg constantCoeff h'
    simp at this

lemma cf1_dvd (K : ℕ) (T : ℕ → ℚ⟦X⟧) (hT : ∀ k, k < K → T k = step1 (T (k + 1))) :
    ∀ j, 1 ≤ j → j ≤ K → X ^ j ∣ T (K - j) - Cs := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [zero_add, pow_one, X_dvd_iff, map_sub, hT (K - 1) (by omega), step1_const, Cs_const, sub_self]
    · have hk := hT (K - (j + 1)) (by omega)
      have e : K - (j + 1) + 1 = K - j := by omega
      rw [e] at hk
      have hc : constantCoeff (T (K - j)) = 1 := by
        rw [hT (K - j) (by omega), step1_const]
      have h1 := step1_mul (T (K - j)) hc
      rw [← hk] at h1
      have h2 := Cs_inv
      obtain ⟨w, hw⟩ := ih hpos (by omega)
      refine ⟨T (K - (j + 1)) * Cs * w, ?_⟩
      rw [pow_succ]
      linear_combination Cs * h1 - (T (K - (j + 1))) * h2 + (T (K - (j + 1)) * Cs * X) * hw

lemma cf1_claim (K : ℕ) (T : ℕ → ℚ⟦X⟧) (hT : ∀ k, k < K → T k = step1 (T (k + 1)))
    (n : ℕ) (hn : n < K) : coeff n (C 5 * T 0) = (a (n + 3) : ℚ) := by
  have h := cf1_dvd K T hT K (by omega) le_rfl
  rw [Nat.sub_self, X_pow_dvd_iff] at h
  have h' := h n hn
  rw [map_sub, sub_eq_zero] at h'
  rw [coeff_C_mul, h', Cs, coeff_mk, a_eq]
  push_cast
  ring

/-! ### second continued fraction -/

/-- normalised tails of the Catalan series -/
noncomputable def R (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => (catalan (k + n) : ℚ) / (catalan k : ℚ))

lemma cat_pos (k : ℕ) : (catalan k : ℚ) ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom k
  have h2 := Nat.centralBinom_pos k
  intro h0
  have : catalan k = 0 := by exact_mod_cast h0
  rw [this] at h
  omega

lemma R_const (k : ℕ) : constantCoeff (R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, R, coeff_mk, add_zero, div_self (cat_pos k)]

/-- the ratio of consecutive Catalan numbers -/
noncomputable def rho (k : ℕ) : ℚ := 2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 2)

lemma R_rel (k : ℕ) : R k = 1 + C (rho k) * X * R (k + 1) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, R_const]
    simp
  · rw [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, R, R, coeff_mk, coeff_mk, coeff_one,
      if_neg (Nat.succ_ne_zero n), zero_add, rho]
    have h := cat_rec k
    have h' : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (catalan k : ℚ) := by
      exact_mod_cast h
    have h1 := cat_pos k
    have h2 := cat_pos (k + 1)
    have h3 : (k : ℚ) + 2 ≠ 0 := by positivity
    have e : k + (n + 1) = k + 1 + n := by omega
    rw [e]
    field_simp
    linear_combination (catalan (k + 1 + n) : ℚ) * h'

lemma R_inv (k : ℕ) : R k * (R k)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [R_const]; norm_num)

/-- the tails of the second continued fraction -/
noncomputable def Ts (k : ℕ) : ℚ⟦X⟧ := C ((k : ℚ) + 2) * R k * (R (k + 1))⁻¹

lemma Ts_inv (k : ℕ) : (Ts k)⁻¹ = C (((k : ℚ) + 2)⁻¹) * R (k + 1) * (R k)⁻¹ := by
  have h3 : (k : ℚ) + 2 ≠ 0 := by positivity
  have hc : constantCoeff (Ts k) ≠ 0 := by
    rw [Ts, map_mul, map_mul, constantCoeff_C, R_const, constantCoeff_inv, R_const]
    simpa using h3
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, Ts]
  have e : (C (((k : ℚ) + 2)⁻¹) : ℚ⟦X⟧) * C ((k : ℚ) + 2) = 1 := by
    rw [C_num, inv_mul_cancel₀ h3, map_one]
  have h1 := R_inv k
  have h2 := R_inv (k + 1)
  linear_combination (R k * (R k)⁻¹ * R (k + 1) * (R (k + 1))⁻¹) * e + (R (k + 1) * (R (k + 1))⁻¹) * h1 + h2

lemma Ts_step (k : ℕ) : Ts k = step2 k (Ts (k + 1)) := by
  rw [step2, Ts_inv, Ts]
  have h3 : (k : ℚ) + 2 ≠ 0 := by positivity
  have h4 : (k : ℚ) + 3 ≠ 0 := by positivity
  have e1 : (C (2 * (2 * (k : ℚ) + 1)) : ℚ⟦X⟧) = C ((k : ℚ) + 2) * C (rho k) := by
    rw [C_num, rho]
    congr 1
    field_simp
  have e2 : (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) : ℚ⟦X⟧) * C ((((k + 1 : ℕ) : ℚ) + 2)⁻¹) =
      C ((k : ℚ) + 2) * C (rho (k + 1)) := by
    rw [C_num, C_num, rho]
    congr 1
    push_cast
    field_simp
    ring
  have r1 := R_rel k
  have r2 := R_rel (k + 1)
  have i1 := R_inv (k + 1)
  have e : k + 1 + 1 = k + 2 := rfl
  rw [e] at r2 ⊢
  rw [e1]
  linear_combination (C ((k : ℚ) + 2) * (R (k + 1))⁻¹) * r1
    - (C ((k : ℚ) + 2) * (R (k + 1))⁻¹) * r2
    + (X * R (k + 2) * (R (k + 1))⁻¹) * e2
    + (C ((k : ℚ) + 2) * C (rho k) * X + C ((k : ℚ) + 2)) * i1

lemma step2_const (k : ℕ) (t : ℚ⟦X⟧) : constantCoeff (step2 k t) = (k : ℚ) + 2 := by
  simp [step2]

lemma step2_sub (k : ℕ) (v v' : ℚ⟦X⟧) (hv : constantCoeff v ≠ 0) (hv' : constantCoeff v' ≠ 0) :
    step2 k v - step2 k v' =
      C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * v⁻¹ * v'⁻¹ * (v - v') := by
  have h1 := PowerSeries.mul_inv_cancel v hv
  have h2 := PowerSeries.mul_inv_cancel v' hv'
  rw [step2, step2]
  linear_combination (-(C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * v'⁻¹)) * h1
    + (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * v⁻¹) * h2

lemma cf2_dvd (K : ℕ) (T : ℕ → ℚ⟦X⟧) (hT : ∀ k, k < K → T k = step2 k (T (k + 1))) :
    ∀ j, 1 ≤ j → j ≤ K → X ^ j ∣ T (K - j) - Ts (K - j) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [zero_add, pow_one, X_dvd_iff, map_sub, hT (K - 1) (by omega), Ts_step (K - 1),
        step2_const, step2_const, sub_self]
    · have hk := hT (K - (j + 1)) (by omega)
      have hs := Ts_step (K - (j + 1))
      have e : K - (j + 1) + 1 = K - j := by omega
      rw [e] at hk hs
      have h3 : (((K - j : ℕ) : ℚ)) + 2 ≠ 0 := by positivity
      have hc : constantCoeff (T (K - j)) ≠ 0 := by
        rw [hT (K - j) (by omega), step2_const]
        exact h3
      have hc' : constantCoeff (Ts (K - j)) ≠ 0 := by
        rw [Ts_step (K - j), step2_const]
        exact h3
      obtain ⟨w, hw⟩ := ih hpos (by omega)
      rw [hk, hs, step2_sub _ _ _ hc hc', hw, pow_succ]
      exact ⟨C (2 * (((K - (j + 1) : ℕ) : ℚ) + 2) * (2 * ((K - (j + 1) : ℕ) : ℚ) + 3)) *
        (T (K - j))⁻¹ * (Ts (K - j))⁻¹ * w, by ring⟩

lemma R_zero : R 0 = Cs := by
  ext n
  simp [R, Cs]

lemma R_one : R 1 = Cs ^ 2 := by
  have h := R_rel 0
  rw [R_zero] at h
  have hr : rho 0 = 1 := by simp [rho]
  rw [hr, map_one, one_mul] at h
  have h2 := Cs_eq
  have : X * R (0 + 1) = X * Cs ^ 2 := by linear_combination h2 - h
  exact mul_left_cancel₀ X_ne_zero this

lemma Ts_zero_inv : C 10 * (Ts 0)⁻¹ = G := by
  rw [Ts_inv, G_eq, R_zero]
  have h : R (0 + 1) = Cs ^ 2 := R_one
  rw [h]
  have i := PowerSeries.mul_inv_cancel Cs (by rw [Cs_const]; norm_num)
  have e : (C 10 : ℚ⟦X⟧) * C (((0 : ℕ) : ℚ) + 2)⁻¹ = C 5 := by
    rw [C_num]
    congr 1
    norm_num
  linear_combination (Cs ^ 2 * Cs⁻¹) * e + (C 5 * Cs) * i

lemma cf2_claim (K : ℕ) (T : ℕ → ℚ⟦X⟧) (hT : ∀ k, k < K → T k = step2 k (T (k + 1)))
    (n : ℕ) (hn : n < K) : coeff n (C 10 * (T 0)⁻¹) = (a (n + 3) : ℚ) := by
  have h := cf2_dvd K T hT K (by omega) le_rfl
  rw [Nat.sub_self] at h
  have hc : constantCoeff (T 0) ≠ 0 := by
    rw [hT 0 (by omega), step2_const]
    norm_num
  have hc' : constantCoeff (Ts 0) ≠ 0 := by
    rw [Ts_step 0, step2_const]
    norm_num
  have h1 := PowerSeries.mul_inv_cancel _ hc
  have h2 := PowerSeries.mul_inv_cancel _ hc'
  obtain ⟨w, hw⟩ := h
  have hd : X ^ K ∣ C 10 * (T 0)⁻¹ - G := by
    refine ⟨-(C 10 * (T 0)⁻¹ * (Ts 0)⁻¹ * w), ?_⟩
    rw [← Ts_zero_inv]
    linear_combination (-(C 10 * (T 0)⁻¹ * (Ts 0)⁻¹)) * hw - (C 10 * (T 0)⁻¹) * h2 + (C 10 * (Ts 0)⁻¹) * h1
  rw [X_pow_dvd_iff] at hd
  have h' := hd n hn
  rw [map_sub, sub_eq_zero] at h'
  rw [h', G, coeff_mk]

end series

theorem main_proof :
    (∀ n : ℕ, a (n + 3) = 5 * catalan n) ∧
    (∀ n : ℕ, 4 ≤ n → ((n : ℤ) - 2) * (a n : ℤ) = 2 * (2 * (n : ℤ) - 7) * (a (n - 1) : ℤ)) ∧
    (∃ S : PowerSeries ℚ, S ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X ∧
      PowerSeries.constantCoeff S = 1) ∧
    (∀ S : PowerSeries ℚ, S ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X →
      PowerSeries.constantCoeff S = 1 →
      PowerSeries.C 2 * PowerSeries.X * G = PowerSeries.C 5 * (1 - S)) ∧
    (∃ T : ℕ → PowerSeries ℚ, ∀ k, T k = step1 (T (k + 1))) ∧
    (∀ (K : ℕ) (T : ℕ → PowerSeries ℚ), (∀ k, k < K → T k = step1 (T (k + 1))) →
      ∀ n, n < K → PowerSeries.coeff n (PowerSeries.C 5 * T 0) = (a (n + 3) : ℚ)) ∧
    (∃ T : ℕ → PowerSeries ℚ, ∀ k, T k = step2 k (T (k + 1))) ∧
    (∀ (K : ℕ) (T : ℕ → PowerSeries ℚ), (∀ k, k < K → T k = step2 k (T (k + 1))) →
      ∀ n, n < K → PowerSeries.coeff n (PowerSeries.C 10 * (T 0)⁻¹) = (a (n + 3) : ℚ)) :=
  ⟨a_eq, rec_claim, ⟨S0, S0_sq, S0_const⟩, sqrt_claim, ⟨fun _ => Cs, fun _ => step1_Cs⟩,
    cf1_claim, ⟨Ts, Ts_step⟩, cf2_claim⟩

end OMA.P_oeis_a212344_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a212344_c2.main := OMA.P_oeis_a212344_c2.main_proof
