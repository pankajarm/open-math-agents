import OMAStatements.S_oeis_a232867_c2
import Mathlib

/-!
Problem. OEIS A232867, the site problem stated on the site's own process S (positions of the
negative integers), together with the parent's statement about the round lists.
Statement. statements/oeis-a232867-c2.lean (declaration OMA.S_oeis_a232867_c2.main).
Credit. Conjunct (i) is the merged parent proof by @jleguina (PR #16161), copied unchanged
except that its `open` line names this statement's namespace and its final theorem is renamed
`A232867Proof.parent_main`. The lemma `WriterKit.nth_eq_of` is copied from the writer kit
(oeis-a195538-c2). The comparison of the process S with the rounds (namespace A232867c2Proof)
is new in this edition.
-/





/-! The list is built one distance layer at a time. The distance is the
Manhattan distance plus the number of quarter-turns needed for the quadrant. -/

namespace A232867Proof

open OMA.S_oeis_a232867_c2

def distance (z : GaussianInt) : ℤ :=
  if z.im < 0 then 3 - z.im + if z.re < 0 then -z.re else z.re
  else if z.re < 0 then 2 - z.re + z.im else if z.im = 0 then z.re else 1 + z.re + z.im

theorem mem_lst (n : ℕ) (z : GaussianInt) : z ∈ Lst n ↔ distance z ≤ n := by
  induction n generalizing z with
  | zero =>
    obtain ⟨x,y⟩ := z
    simp [Lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega
  | succ n ih =>
    simp [Lst, step, ih]
    constructor
    · rintro ⟨w, hw, h⟩
      have : distance (w+1) ≤ distance w + 1 ∧ distance (iu*w) ≤ distance w + 1 := by
        simp [distance, iu]
        split_ifs <;> omega
      rcases h with rfl | rfl | rfl <;> omega
    · intro hz
      by_cases h : distance z ≤ n
      · exact ⟨z, h, .inl rfl⟩
      obtain ⟨x,y⟩ := z
      refine ⟨if 0 < x then ⟨x-1,y⟩ else ⟨y,-x⟩, ?_⟩
      simp only [distance] at h hz ⊢
      split_ifs at h hz ⊢ <;> simp [Zsqrtd.ext_iff, iu] at * <;> omega

theorem nodup_eraseDups (l : List GaussianInt) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    simp [List.eraseDups_cons]
    exact nodup_eraseDups _
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_of_nodup (l : List GaussianInt) (h : l.Nodup) : l.eraseDups = l := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.eraseDups_cons, List.filter_eq_self.2 fun b hb => by simpa using (h b hb).symm, ih]

theorem frontier (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, Lst (t+1) = Lst t ++ [⟨t+1,0⟩, ⟨0,t⟩, ⟨1,t-1⟩] ++ ⟨1-t,0⟩ :: s := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨[], by decide⟩
  | succ t ht ih =>
    obtain ⟨s, hs⟩ := ih
    let N := fun x : GaussianInt => [x,x+1,iu*x]
    have hm (z) : z ∈ (Lst t).flatMap N ↔ distance z ≤ (t+1 : ℕ) := by
      rw [← mem_lst, ← List.mem_eraseDups]
      rfl
    have key : (List.flatMap N [⟨t+1,0⟩, ⟨0,t⟩]).removeAll (List.flatMap N (Lst t)) =
        [⟨t+1+1,0⟩, ⟨0,t+1⟩, ⟨1,t+1-1⟩, ⟨1-(t+1),0⟩] := by
      rw [show List.flatMap N [⟨t+1,0⟩, ⟨0,t⟩] =
          [⟨t+1,0⟩, ⟨t+1+1,0⟩, ⟨0,t+1⟩, ⟨0,t⟩, ⟨1,t+1-1⟩, ⟨1-(t+1),0⟩] by
        simp [N, iu, Zsqrtd.ext_iff], List.removeAll,
        List.filter_cons_of_neg, List.filter_cons_of_pos, List.filter_cons_of_pos,
        List.filter_cons_of_neg, List.filter_cons_of_pos, List.filter_cons_of_pos, List.filter_nil]
      all_goals simp [-List.mem_flatMap, hm, distance] <;> (try split_ifs) <;> omega
    rw [show Lst (t+1+1) = (List.flatMap N (Lst (t+1))).eraseDups from rfl]
    nth_rw 1 [hs]
    rw [List.append_assoc, List.flatMap_append, List.eraseDups_append,
      show [⟨t+1,0⟩, ⟨0,t⟩, ⟨1,t-1⟩] ++ ⟨1-t,0⟩ :: s = [⟨t+1,0⟩, ⟨0,t⟩] ++ ⟨1,t-1⟩ :: ⟨1-t,0⟩ :: s from rfl,
      List.flatMap_append, List.removeAll, List.filter_append, ← List.removeAll, ← List.removeAll,
      key, List.eraseDups_append, show (List.flatMap N (Lst t)).eraseDups = Lst (t+1) from rfl,
      eraseDups_of_nodup]
    · push_cast
      simp only [List.append_assoc]
      exact ⟨_, rfl⟩
    · simp [Zsqrtd.ext_iff]
      omega

theorem lst_nodup : ∀ t, (Lst t).Nodup
  | 0 => List.nodup_singleton _
  | _+1 => nodup_eraseDups _

theorem length_step (t : ℕ) (ht : 3 ≤ t) :
    (Lst (t+1)).length = (Lst t).length + (4*t-5) := by
  have key : (Lst (t+1)).toFinset \ (Lst t).toFinset = insert ⟨t+1,0⟩
      ((Finset.Icc (1-t : ℤ) (t-1)).image (fun x => (⟨x, if x < 0 then t+x-1 else t-x⟩ : GaussianInt)) ∪
       (Finset.Icc (3-t : ℤ) (t-3)).image (fun x => ⟨x, if x < 0 then 2-x-t else x+2-t⟩)) := by
    ext ⟨x,y⟩
    simp [mem_lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega
  have h := Finset.card_sdiff_add_card_eq_card
    (show (Lst t).toFinset ⊆ (Lst (t+1)).toFinset from fun z => by simp [mem_lst]; omega)
  rw [key, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective, Finset.card_image_of_injective, Int.card_Icc, Int.card_Icc,
    List.toFinset_card_of_nodup (lst_nodup _), List.toFinset_card_of_nodup (lst_nodup _)] at h
  · omega
  · exact fun _ _ h => congrArg Zsqrtd.re h
  · exact fun _ _ h => congrArg Zsqrtd.re h
  · simp [Finset.disjoint_left, Zsqrtd.ext_iff]
    intros
    split_ifs at * <;> omega
  · simp [Zsqrtd.ext_iff]

theorem formula (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = 2*n^2+n+9 := by
  have h : (Lst (n+2)).length = 2*n^2+n+5 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [length_step _ (by omega), ih, show 4*(n+2)-5 = 4*n+3 by omega]
      ring
  obtain ⟨s, hs⟩ := frontier (n+2) (by omega)
  rw [a, show (-((n+1 : ℕ) : ℤ) : GaussianInt) = ⟨1-(n+2 : ℕ),0⟩ by ext <;> simp <;> omega,
    hs, List.idxOf_append_of_notMem, List.idxOf_cons_self]
  · simp [h]
  · simp [mem_lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega

theorem aOne : a 1 = 8 := by decide

theorem closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) = 2*(n:ℤ)^2-3*n+10 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [formula m (by omega)]
  push_cast
  ring

end A232867Proof

open A232867Proof PowerSeries in
theorem A232867Proof.parent_main :
    (∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a232867_c2.a (n + 1) = 2 * n ^ 2 + n + 9) ∧
      PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a232867_c2.a n : ℤ)) * (PowerSeries.X - 1) ^ 3 =
        PowerSeries.X * (-8 + 12 * PowerSeries.X - 7 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) ∧
      ∀ n : ℕ, 5 ≤ n → (OMA.S_oeis_a232867_c2.a n : ℤ) = 3 * OMA.S_oeis_a232867_c2.a (n - 1) - 3 * OMA.S_oeis_a232867_c2.a (n - 2) + OMA.S_oeis_a232867_c2.a (n - 3) := by
  refine ⟨formula,?_,?_⟩
  · ring_nf
    ext (_|_|_|_|_|m) <;>
      simp (disch := omega) [-eq_intCast,←map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
        aOne,closed] <;> ring
  · intro n hn
    simp (disch := omega) only [closed,Nat.cast_sub,Nat.cast_one,Nat.cast_ofNat]
    ring

/-! The site's process `S` and the round lists `Lst` of the parent. -/

namespace A232867c2Proof

open OMA.S_oeis_a232867_c2 A232867Proof

/-- The two terms begotten by x. -/
def nb (x : GaussianInt) : List GaussianInt := [x + 1, iu * x]

/-- Every term at an index j > 0 is begotten by one of the terms before it. -/
def Begot (l : List GaussianInt) : Prop :=
  ∀ j (hj : j < l.length), 0 < j → l[j] ∈ (l.take j).flatMap nb

theorem ed_congr {l l' : List GaussianInt} (h : l.eraseDups = l'.eraseDups)
    (r : List GaussianInt) : (l ++ r).eraseDups = (l' ++ r).eraseDups := by
  rw [List.eraseDups_append, List.eraseDups_append, h]
  congr 2
  unfold List.removeAll
  apply List.filter_congr
  intro z _
  have : z ∈ l ↔ z ∈ l' := by rw [← List.mem_eraseDups, h, List.mem_eraseDups]
  simp [this]

theorem ed_skip {l : List GaussianInt} {x : GaussianInt} (hx : x ∈ l) (r : List GaussianInt) :
    (l ++ x :: r).eraseDups = (l ++ r).eraseDups := by
  rw [List.eraseDups_append, List.eraseDups_append]
  congr 2
  unfold List.removeAll
  simp [hx]

theorem ed_idem (l : List GaussianInt) : l.eraseDups.eraseDups = l.eraseDups :=
  eraseDups_of_nodup _ (nodup_eraseDups _)

theorem push_nodup {L : List GaussianInt} (h : L.Nodup) (z : GaussianInt) : (push L z).Nodup := by
  unfold push
  split_ifs with hz
  · exact h
  · rw [List.nodup_append]
    refine ⟨h, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp at hb
    rintro rfl
    exact hz (hb ▸ ha)

theorem push_eq {L : List GaussianInt} (h : L.Nodup) (z : GaussianInt) :
    push L z = (L ++ [z]).eraseDups := by
  rw [List.eraseDups_append, eraseDups_of_nodup _ h]
  unfold push List.removeAll
  split_ifs with hz
  · simp [hz]
  · simp [hz, List.eraseDups_cons]

theorem prefix_push (L : List GaussianInt) (z : GaussianInt) : L <+: push L z := by
  unfold push
  split_ifs
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem S_nodup : ∀ m, (S m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => push_nodup (push_nodup (S_nodup m) _) _

theorem S_succ (m : ℕ) :
    S (m + 1) = (S m ++ nb ((S m).getD m 0)).eraseDups := by
  have h1 := push_eq (S_nodup m) ((S m).getD m 0 + 1)
  show push (push (S m) _) _ = _
  rw [push_eq (push_nodup (S_nodup m) _), h1,
    ed_congr (ed_idem _), List.append_assoc]
  rfl

theorem S_prefix_succ (m : ℕ) : S m <+: S (m + 1) :=
  (prefix_push _ _).trans (prefix_push _ _)

theorem S_prefix {m M : ℕ} (h : m ≤ M) : S m <+: S M := by
  induction M, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ M _ ih => exact ih.trans (S_prefix_succ M)

theorem S_head (m : ℕ) : (S m)[0]? = some 0 := by
  have h := S_prefix (Nat.zero_le m)
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  rfl

/-- The process as one deduplication: S m = dedup(0, begotten terms of the first m terms). -/
theorem S_inv : ∀ m, (∀ k < m, k < (S k).length) →
    S m = (0 :: ((S m).take m).flatMap nb).eraseDups
  | 0, _ => rfl
  | m + 1, H => by
    have hm : m < (S m).length := H m (Nat.lt_succ_self m)
    have ih := S_inv m (fun k hk => H k (Nat.lt_succ_of_lt hk))
    have hx : (S m).getD m 0 = (S m)[m] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    have htake : (S (m + 1)).take (m + 1) = (S m).take m ++ [(S m)[m]] := by
      rw [List.take_concat_get']
      obtain ⟨t, ht⟩ := S_prefix_succ m
      rw [← ht, List.take_append_of_le_length (by omega)]
    rw [htake, S_succ, hx]
    have e : (S m).eraseDups = (0 :: List.flatMap nb (List.take m (S m))).eraseDups := by
      rw [eraseDups_of_nodup _ (S_nodup m)]
      nth_rw 1 [ih]
    rw [ed_congr e, List.flatMap_append]
    simp

theorem S_begot : ∀ m, (∀ k < m, k < (S k).length) → Begot (S m)
  | 0, _ => by
    intro j hj hj0
    simp [S] at hj
    omega
  | m + 1, H => by
    have hm : m < (S m).length := H m (Nat.lt_succ_self m)
    have ih := S_begot m (fun k hk => H k (Nat.lt_succ_of_lt hk))
    have hp := S_prefix_succ m
    intro j hj hj0
    by_cases hjm : j < (S m).length
    · have e1 : (S (m + 1))[j] = (S m)[j] := (hp.getElem hjm).symm
      have e2 : (S (m + 1)).take j = (S m).take j := by
        obtain ⟨t, ht⟩ := hp
        simp only [← ht, List.take_append_of_le_length (le_of_lt hjm)]
      rw [e1, e2]
      exact ih j hjm hj0
    · push Not at hjm
      have hmem : (S (m + 1))[j] ∈ S (m + 1) := List.getElem_mem _
      have hnot : (S (m + 1))[j] ∉ S m := by
        intro hin
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hin
        have : (S (m + 1))[i]'(by have := hp.length_le; omega) = (S (m + 1))[j] := by
          rw [← hie]; exact (hp.getElem hi).symm
        have := (S_nodup (m + 1)).getElem_inj_iff.1 this
        omega
      have hx : (S m).getD m 0 = (S m)[m] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      have hxin : (S m)[m] ∈ (S (m + 1)).take j := by
        rw [List.mem_iff_getElem]
        refine ⟨m, by simp; omega, ?_⟩
        rw [List.getElem_take]
        exact (hp.getElem hm).symm
      generalize (S (m + 1))[j] = y at hmem hnot ⊢
      rw [S_succ, List.mem_eraseDups, List.mem_append, hx] at hmem
      rcases hmem with h | h
      · exact absurd h hnot
      · exact List.mem_flatMap.2 ⟨_, hxin, h⟩

end A232867c2Proof

namespace WriterKit

-- From writer_kit/tools/nth_of_strictMono_range.lean (oeis-a195538-c2), copied unchanged.
lemma nth_eq_of {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ n, p n ↔ ∃ k, f k = n) :
    Nat.nth p = f := by
  have hset : {n | p n} = Set.range f := by ext n; simp [h n]
  have hinf : {n | p n}.Infinite := by rw [hset]; exact Set.infinite_range_of_injective hf.injective
  have hU : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite {n | p n}, n < hf.toFinset.card } :=
    fun n => fun hfin => absurd hfin hinf
  funext n
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f ?_ ?_ ?_ (hU n)).symm
  · intro x hx
    obtain ⟨k, hk⟩ := (h x).1 hx
    exact ⟨k, hU k, hk⟩
  · intro k _
    exact (h (f k)).2 ⟨k, rfl⟩
  · intro x _ y _ hxy; exact hf hxy

end WriterKit

namespace A232867c2Proof

open OMA.S_oeis_a232867_c2 A232867Proof

theorem begot_take {l : List GaussianInt} (h : Begot l) (m : ℕ) : Begot (l.take m) := by
  intro j hj hj0
  simp only [List.length_take] at hj
  rw [List.getElem_take, List.take_take, min_eq_left (by omega)]
  exact h j (by omega) hj0

/-- The process and the rounds agree: deduplicating the terms begotten by a begotten list,
behind a leading 0, is the same as one round of the parent's construction. -/
theorem lemmaA : ∀ P : List GaussianInt, P[0]? = some 0 → Begot P →
    (0 :: P.flatMap nb).eraseDups = (P.flatMap fun x => [x, x + 1, iu * x]).eraseDups := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton P' x ih =>
    intro h0 hb
    rcases List.eq_nil_or_concat' P' with hP | ⟨L, y, hL⟩
    · subst hP
      simp at h0
      subst h0
      simp [nb]
    · have hne : 0 < P'.length := by rw [hL]; simp
      have h0' : P'[0]? = some 0 := by
        rw [List.getElem?_append_left hne] at h0; exact h0
      have hbt : Begot P' := by
        have := begot_take hb P'.length
        rwa [List.take_left' rfl] at this
      have hx : x ∈ P'.flatMap nb := by
        have := hb P'.length (by simp) hne
        simpa [List.take_left' rfl] using this
      have e := ih h0' hbt
      rw [List.flatMap_append, List.flatMap_append, ← List.cons_append, ← ed_congr e]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show [x, x + 1, iu * x] = x :: nb x from rfl, ed_skip (List.mem_cons_of_mem _ hx)]

theorem Lst_length_lt (t : ℕ) : (Lst t).length < (Lst (t + 1)).length := by
  have hsub : (Lst t).toFinset ⊂ (Lst (t + 1)).toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨⟨(t + 1 : ℕ), 0⟩, ?_, ?_⟩
      · simp only [List.mem_toFinset, mem_lst, distance]
        simp
        split_ifs <;> omega
      · simp only [List.mem_toFinset, mem_lst, distance]
        simp
        split_ifs <;> omega
    · intro z; simp only [List.mem_toFinset, mem_lst]; push_cast; omega
  have := Finset.card_lt_card hsub
  rwa [List.toFinset_card_of_nodup (lst_nodup _),
    List.toFinset_card_of_nodup (lst_nodup _)] at this

theorem couple : ∀ t, (∀ k < (Lst t).length, k < (S k).length) ∧ S (Lst t).length = Lst (t + 1)
  | 0 => ⟨by intro k hk; simp [Lst] at hk; subst hk; simp [S], by decide⟩
  | t + 1 => by
    obtain ⟨H, hQ⟩ := couple t
    have hlt := Lst_length_lt t
    have H' : ∀ k < (Lst (t + 1)).length, k < (S k).length := by
      intro k hk
      by_cases hkt : k < (Lst t).length
      · exact H k hkt
      · have := (S_prefix (show (Lst t).length ≤ k by omega)).length_le
        rw [hQ] at this
        omega
    refine ⟨H', ?_⟩
    have hinv := S_inv _ H'
    have hpre : Lst (t + 1) <+: S (Lst (t + 1)).length := by
      have := S_prefix (le_of_lt hlt)
      rwa [hQ] at this
    have htake : (S (Lst (t + 1)).length).take (Lst (t + 1)).length = Lst (t + 1) :=
      (List.prefix_iff_eq_take.1 hpre).symm
    have hb : Begot (Lst (t + 1)) := htake ▸ begot_take (S_begot _ H') _
    have h0 : (Lst (t + 1))[0]? = some 0 := by rw [← hQ]; exact S_head _
    rw [hinv, htake, lemmaA _ h0 hb]
    rfl

theorem Lst_eq_S (t : ℕ) : Lst (t + 1) = S (Lst t).length := (couple t).2.symm

theorem len_mono : StrictMono fun t => (Lst t).length := strictMono_nat_of_lt_succ Lst_length_lt

theorem Lst_prefix {s T : ℕ} (h : s ≤ T) : Lst (s + 1) <+: Lst (T + 1) := by
  rw [Lst_eq_S, Lst_eq_S]
  exact S_prefix (len_mono.monotone h)

theorem pre_get {l₁ l₂ : List GaussianInt} (h : l₁ <+: l₂) {j : ℕ} {x : GaussianInt}
    (hx : l₁[j]? = some x) : l₂[j]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have hj : j < l₁.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  rw [List.getElem?_append_left hj]
  exact hx

theorem idx_of_get {l : List GaussianInt} (hl : l.Nodup) {j : ℕ} {x : GaussianInt}
    (h : l[j]? = some x) : l.idxOf x = j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hl.idxOf_getElem j hj

theorem neg_mem (n : ℕ) : (-((n : ℤ) : GaussianInt)) ∈ Lst (n + 2) := by
  rw [mem_lst]
  simp only [distance]
  split_ifs <;> simp_all <;> omega

theorem negpos_iff (p : ℕ) : IsNegPos p ↔ ∃ k, a (k + 1) = p := by
  constructor
  · rintro ⟨hp, m, n, hn, hm⟩
    refine ⟨n - 1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set T := m + k + 2
    have hmT : m ≤ (Lst T).length := by
      have := len_mono.id_le T
      simp only [id] at this
      omega
    have h1 : (Lst (T + 1))[p - 1]? = some (-(((k + 1 : ℕ) : ℤ) : GaussianInt)) := by
      rw [Lst_eq_S]; exact pre_get (S_prefix hmT) hm
    have h2 : (Lst (T + 1))[(Lst (k + 1 + 2)).idxOf (-(((k + 1 : ℕ) : ℤ) : GaussianInt))]? =
        some (-(((k + 1 : ℕ) : ℤ) : GaussianInt)) :=
      pre_get (Lst_prefix (show k + 2 ≤ T by omega)) (List.getElem?_idxOf (neg_mem _))
    have e1 := idx_of_get (lst_nodup _) h1
    have e2 := idx_of_get (lst_nodup _) h2
    unfold a
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨by unfold a; omega, (Lst (k + 2)).length, k + 1, by omega, ?_⟩
    rw [← Lst_eq_S]
    unfold a
    simp only [Nat.add_sub_cancel]
    exact List.getElem?_idxOf (neg_mem _)

theorem a_strictMono : StrictMono fun k => a (k + 1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases k with _ | k
  · show a 1 < a (1 + 1)
    rw [formula 1 le_rfl, aOne]
    norm_num
  · show a (k + 1 + 1) < a (k + 1 + 1 + 1)
    rw [formula (k + 1) (by omega), formula (k + 1 + 1) (by omega)]
    nlinarith

theorem siteA_eq (n : ℕ) (hn : 1 ≤ n) : siteA n = a n := by
  have h := WriterKit.nth_eq_of a_strictMono negpos_iff
  unfold siteA
  rw [h]
  show a (n - 1 + 1) = a n
  congr 1
  omega

end A232867c2Proof

open A232867c2Proof OMA.S_oeis_a232867_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a232867_c2.main := by
  have hpar := A232867Proof.parent_main
  refine ⟨hpar, siteA_eq, ?_, ?_, ?_⟩
  · intro n hn
    rw [siteA_eq _ (by omega)]
    exact hpar.1 n hn
  · have e : (fun n => if n = 0 then (0 : ℤ) else (siteA n : ℤ)) =
        (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) := by
      funext n
      split_ifs with h
      · rfl
      · rw [siteA_eq n (by omega)]
    rw [e]
    exact hpar.2.1
  · intro n hn
    rw [siteA_eq n (by omega), siteA_eq (n - 1) (by omega), siteA_eq (n - 2) (by omega),
      siteA_eq (n - 3) (by omega)]
    exact hpar.2.2 n hn
