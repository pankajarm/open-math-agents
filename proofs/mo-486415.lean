import OMAStatements.S_mo_486415

namespace OMA.S_mo_486415.Proof

open OMA.S_mo_486415

/-! ### Basic helpers for `IsPrefix`, `BinTree`, `dupPad` -/

private theorem pref_refl (s : List Bool) : IsPrefix s s :=
  ⟨[], by simp⟩

private theorem pref_trans {s t u : List Bool} (h1 : IsPrefix s t) (h2 : IsPrefix t u) :
    IsPrefix s u := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨a ++ b, by rw [List.append_assoc]⟩

private theorem tree_mem_of_pref {T : BinTree} {s t : List Bool}
    (hpref : IsPrefix s t) (ht : T.mem t) : T.mem s := by
  rcases hpref with ⟨u, rfl⟩
  induction u generalizing s with
  | nil => simpa using ht
  | cons b bs ih =>
    have h1 : s ++ b :: bs = (s ++ [b]) ++ bs := by simp
    rw [h1] at ht
    exact T.prefix_closed s b (ih ht)

private theorem perfect_exists_len {T : BinTree} (hT : IsPerfect T) :
    ∀ n : Nat, ∃ s : List Bool, T.mem s ∧ n ≤ s.length
  | 0 => ⟨[], T.root_mem, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨s, hs, hlen⟩ := perfect_exists_len hT n
    obtain ⟨t, ⟨u, rfl⟩, htf, _⟩ := hT s hs
    refine ⟨(s ++ u) ++ [false], htf, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem dupPad_append (s t : List Bool) :
    dupPad (s ++ t) = dupPad s ++ dupPad t := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, dupPad, ih]

private theorem dupPad_length (s : List Bool) : (dupPad s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    simp only [dupPad, List.length_cons, ih]
    omega

private theorem dupPad_getD_pair (s : List Bool) (k : Nat) (hk : k < s.length) :
    (dupPad s).getD (2 * k) false = (dupPad s).getD (2 * k + 1) false := by
  induction s generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < bs.length := by simp at hk; omega
      have h1 : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [h1]
      exact ih k hk'

private theorem getD_append_right (l1 l2 : List Bool) (k : Nat) :
    (l1 ++ l2).getD (l1.length + k) false = l2.getD k false := by
  induction l1 with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, Nat.add_right_comm]
    exact ih

private theorem getD_append_left (l1 l2 : List Bool) (k : Nat) (hk : k < l1.length) :
    (l1 ++ l2).getD k false = l1.getD k false := by
  induction l1 generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact ih k (by simp at hk; omega)

/-! ### Part 1: General Tree-Forcing Obstruction -/

private theorem part1 (P : BinTree → Prop) (hne : ∃ T, P T)
    (hperf : ∀ T, P T → IsPerfect T) (hdpb : DupPadDensePullback P)
    (D : BinTree → Prop) (hdense : IsTreeDense P D) :
    ¬ (∀ R, P R → D R → ForcesPairMismatch R) := by
  intro hforce
  obtain ⟨T, hPT⟩ := hne
  obtain ⟨Q, R, hPQ, _, hPR, hDR, hsub⟩ := hdpb T hPT D hdense
  obtain ⟨k, hk⟩ := hforce R hPR hDR
  obtain ⟨s, hsQ, hlen⟩ := perfect_exists_len (hperf Q hPQ) (k + 1)
  have huR : R.mem (dupPad s) := hsub (dupPad s) ⟨s, hsQ, pref_refl _⟩
  have hulen : 2 * k + 1 < (dupPad s).length := by
    rw [dupPad_length]; omega
  have hne_bits := hk (dupPad s) huR hulen
  have heq_bits := dupPad_getD_pair s k (by omega)
  exact hne_bits heq_bits

/-! ### Part 2: Sacks Forcing -/

private theorem fullTree_perfect : IsPerfect fullTree := by
  intro s _
  exact ⟨s, pref_refl s, trivial, trivial⟩

private def lcp : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []

private theorem lcp_pref_left (x y : List Bool) : IsPrefix (lcp x y) x := by
  induction x generalizing y with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    cases y with
    | nil => exact ⟨a :: as, rfl⟩
    | cons b bs =>
      simp only [lcp]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        obtain ⟨u, hu⟩ := ih bs
        exact ⟨u, by rw [List.cons_append, ← hu]⟩
      · simp only [hab, ite_false]
        exact ⟨a :: as, rfl⟩

private theorem lcp_pref_right (x y : List Bool) : IsPrefix (lcp x y) y := by
  induction x generalizing y with
  | nil => exact ⟨y, rfl⟩
  | cons a as ih =>
    cases y with
    | nil => exact ⟨[], rfl⟩
    | cons b bs =>
      simp only [lcp]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        obtain ⟨u, hu⟩ := ih bs
        exact ⟨u, by rw [List.cons_append, ← hu]⟩
      · simp only [hab, ite_false]
        exact ⟨b :: bs, rfl⟩

private theorem pref_lcp {u x y : List Bool} (hx : IsPrefix u x) (hy : IsPrefix u y) :
    IsPrefix u (lcp x y) := by
  induction u generalizing x y with
  | nil => exact ⟨lcp x y, rfl⟩
  | cons a as ih =>
    rcases hx with ⟨ux, rfl⟩
    rcases hy with ⟨uy, rfl⟩
    simp only [List.cons_append, lcp, ite_true]
    obtain ⟨w, hw⟩ := ih ⟨ux, rfl⟩ ⟨uy, rfl⟩
    exact ⟨w, by simp [hw]⟩

private theorem lcp_split_of_incomp {x y : List Bool} (h : Incomparable x y) :
    (IsPrefix (lcp x y ++ [false]) x ∧ IsPrefix (lcp x y ++ [true]) y) ∨
    (IsPrefix (lcp x y ++ [true]) x ∧ IsPrefix (lcp x y ++ [false]) y) := by
  induction x generalizing y with
  | nil =>
    exact absurd ⟨y, rfl⟩ h.1
  | cons a as ih =>
    cases y with
    | nil =>
      exact absurd ⟨a :: as, rfl⟩ h.2
    | cons b bs =>
      simp only [lcp]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        have h' : Incomparable as bs := by
          refine ⟨fun ⟨u, hu⟩ => h.1 ⟨u, by simp [hu]⟩, fun ⟨u, hu⟩ => h.2 ⟨u, by simp [hu]⟩⟩
        rcases ih h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          rcases h1 with ⟨u1, hu1⟩; rcases h2 with ⟨u2, hu2⟩
          exact ⟨⟨u1, by rw [List.cons_append, List.cons_append, ← hu1]⟩,
                 ⟨u2, by rw [List.cons_append, List.cons_append, ← hu2]⟩⟩
        · right
          rcases h1 with ⟨u1, hu1⟩; rcases h2 with ⟨u2, hu2⟩
          exact ⟨⟨u1, by rw [List.cons_append, List.cons_append, ← hu1]⟩,
                 ⟨u2, by rw [List.cons_append, List.cons_append, ← hu2]⟩⟩
      · simp only [hab, ite_false, List.nil_append]
        cases a <;> cases b
        · exact absurd rfl hab
        · exact Or.inl ⟨⟨as, rfl⟩, ⟨bs, rfl⟩⟩
        · exact Or.inr ⟨⟨as, rfl⟩, ⟨bs, rfl⟩⟩
        · exact absurd rfl hab

private theorem imageTree_perfect (f : List Bool → List Bool)
    (hmono : IsMonotoneTreeMap f) (hincomp : PreservesIncomp f)
    (T : BinTree) (hT : IsPerfect T) : IsPerfect (imageTree f T) := by
  intro u ⟨s, hsT, hus⟩
  obtain ⟨s', hss', hsf, hst⟩ := hT s hsT
  let x := f (s' ++ [false])
  let y := f (s' ++ [true])
  have hux : IsPrefix u x :=
    pref_trans hus (pref_trans (hmono s s' hss') (hmono s' (s' ++ [false]) ⟨[false], rfl⟩))
  have huy : IsPrefix u y :=
    pref_trans hus (pref_trans (hmono s s' hss') (hmono s' (s' ++ [true]) ⟨[true], rfl⟩))
  refine ⟨lcp x y, pref_lcp hux huy, ?_⟩
  rcases lcp_split_of_incomp (hincomp s') with ⟨hf, ht⟩ | ⟨ht, hf⟩
  · exact ⟨⟨s' ++ [false], hsf, hf⟩, ⟨s' ++ [true], hst, ht⟩⟩
  · exact ⟨⟨s' ++ [true], hst, hf⟩, ⟨s' ++ [false], hsf, ht⟩⟩

private theorem dupPad_mono : IsMonotoneTreeMap dupPad := by
  intro s t ⟨u, ht⟩
  subst ht
  exact ⟨dupPad u, dupPad_append s u⟩

private theorem dupPad_incomp : PreservesIncomp dupPad := by
  intro s
  have hne : ∀ u : List Bool, dupPad (s ++ [false]) ++ u ≠ dupPad (s ++ [true]) := by
    intro u heq
    rw [dupPad_append, dupPad_append, List.append_assoc] at heq
    have := List.append_cancel_left heq
    simp [dupPad] at this
  have hne2 : ∀ u : List Bool, dupPad (s ++ [true]) ++ u ≠ dupPad (s ++ [false]) := by
    intro u heq
    rw [dupPad_append, dupPad_append, List.append_assoc] at heq
    have := List.append_cancel_left heq
    simp [dupPad] at this
  exact ⟨fun ⟨u, hu⟩ => hne u hu.symm, fun ⟨u, hu⟩ => hne2 u hu.symm⟩

private theorem dupPad_pref_iff (s t : List Bool) :
    IsPrefix (dupPad s) (dupPad t) ↔ IsPrefix s t := by
  constructor
  · intro h
    induction s generalizing t with
    | nil => exact ⟨t, rfl⟩
    | cons a as ih =>
      cases t with
      | nil =>
        rcases h with ⟨u, hu⟩
        simp [dupPad] at hu
      | cons b bs =>
        rcases h with ⟨u, hu⟩
        simp only [dupPad, List.cons_append, List.cons.injEq] at hu
        rcases hu with ⟨rfl, _, hu'⟩
        obtain ⟨v, hv⟩ := ih bs ⟨u, hu'⟩
        exact ⟨v, by simp [hv]⟩
  · exact dupPad_mono s t

private theorem dupPad_even_pref {v s : List Bool} (hpref : IsPrefix v (dupPad s))
    (heven : v.length % 2 = 0) : ∃ t : List Bool, v = dupPad t ∧ IsPrefix t s := by
  induction s generalizing v with
  | nil =>
    rcases hpref with ⟨u, hu⟩
    cases v with
    | nil => exact ⟨[], rfl, ⟨[], rfl⟩⟩
    | cons _ _ => simp [dupPad] at hu
  | cons b bs ih =>
    cases v with
    | nil => exact ⟨[], rfl, ⟨b :: bs, rfl⟩⟩
    | cons x xs =>
      cases xs with
      | nil => simp at heven
      | cons y ys =>
        rcases hpref with ⟨u, hu⟩
        simp only [dupPad, List.cons_append, List.cons.injEq] at hu
        rcases hu with ⟨rfl, rfl, hu'⟩
        have heven' : ys.length % 2 = 0 := by simp at heven; omega
        obtain ⟨t, rfl, ht⟩ := ih ⟨u, hu'⟩ heven'
        rcases ht with ⟨w, rfl⟩
        exact ⟨b :: t, rfl, ⟨w, rfl⟩⟩

private theorem dupPad_odd_bit_forced {v s : List Bool} {b : Bool}
    (hpref : IsPrefix (v ++ [b]) (dupPad s)) (hodd : v.length % 2 = 1) :
    b = v.getD (v.length - 1) false := by
  rcases hpref with ⟨u, hu⟩
  let k := v.length / 2
  have hk : k < s.length := by
    have hl := congrArg List.length hu
    rw [dupPad_length, List.length_append, List.length_append] at hl
    simp only [List.length_cons, List.length_nil] at hl
    omega
  have hpair := dupPad_getD_pair s k hk
  rw [hu] at hpair
  have h1 : 2 * k = v.length - 1 := by omega
  have h2 : v.length - 1 + 1 = v.length := by omega
  rw [h1, h2] at hpair
  have hl1 : ((v ++ [b]) ++ u).getD (v.length - 1) false = v.getD (v.length - 1) false := by
    rw [getD_append_left (v ++ [b]) u _ (by rw [List.length_append]; simp; omega)]
    rw [getD_append_left v [b] _ (by omega)]
  have hl2 : ((v ++ [b]) ++ u).getD v.length false = b := by
    rw [getD_append_left (v ++ [b]) u _ (by rw [List.length_append]; simp)]
    exact getD_append_right v [b] 0
  rw [hl1, hl2] at hpair
  exact hpair.symm

private theorem dupPad_next_bit_forced {t s : List Bool} {b : Bool}
    (hpref : IsPrefix (dupPad t ++ [b]) (dupPad s))
    (hlen : (dupPad t ++ [b]).length < (dupPad s).length) :
    IsPrefix (dupPad (t ++ [b])) (dupPad s) := by
  rcases hpref with ⟨u, hu⟩
  cases u with
  | nil =>
    rw [List.append_nil] at hu
    rw [hu] at hlen
    omega
  | cons c cs =>
    have hodd : (dupPad t ++ [b]).length % 2 = 1 := by
      rw [List.length_append, dupPad_length]; simp
    have hpref2 : IsPrefix ((dupPad t ++ [b]) ++ [c]) (dupPad s) :=
      ⟨cs, by rw [hu]; simp [List.append_assoc]⟩
    have hc := dupPad_odd_bit_forced hpref2 hodd
    have hget : (dupPad t ++ [b]).getD ((dupPad t ++ [b]).length - 1) false = b := by
      rw [List.length_append]; simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
      exact getD_append_right (dupPad t) [b] 0
    rw [hget] at hc
    subst hc
    refine ⟨cs, ?_⟩
    rw [hu, dupPad_append]; simp [dupPad, List.append_assoc]

private theorem sacks_dupPadDensePullback : DupPadDensePullback IsPerfect := by
  intro T hT D hdense
  have himg : IsPerfect (imageTree dupPad T) :=
    imageTree_perfect dupPad dupPad_mono dupPad_incomp T hT
  obtain ⟨R, hPR, hRsub, hDR⟩ := hdense (imageTree dupPad T) himg
  let Q : BinTree :=
    { mem := fun s => T.mem s ∧ R.mem (dupPad s)
      root_mem := ⟨T.root_mem, R.root_mem⟩
      prefix_closed := fun s b ⟨hTs, hRs⟩ => by
        refine ⟨T.prefix_closed s b hTs, ?_⟩
        rw [dupPad_append] at hRs
        have h1 : R.mem ((dupPad s ++ [b]) ++ [b]) := by
          simpa [dupPad, List.append_assoc] using hRs
        exact R.prefix_closed (dupPad s) b (R.prefix_closed (dupPad s ++ [b]) b h1) }
  have hQperf : IsPerfect Q := by
    intro s ⟨_, hRs⟩
    obtain ⟨v, hvs, hvf, hvt⟩ := hPR (dupPad s) hRs
    obtain ⟨s1, hs1T, hvf_s1⟩ := hRsub (v ++ [false]) hvf
    obtain ⟨s2, hs2T, hvt_s2⟩ := hRsub (v ++ [true]) hvt
    have heven : v.length % 2 = 0 := by
      by_cases hodd : v.length % 2 = 1
      · have h1 := dupPad_odd_bit_forced hvf_s1 hodd
        have h2 := dupPad_odd_bit_forced hvt_s2 hodd
        rw [← h1] at h2
        contradiction
      · omega
    obtain ⟨t, rfl, _⟩ := dupPad_even_pref (pref_trans ⟨[false], rfl⟩ hvf_s1) heven
    have hst : IsPrefix s t := (dupPad_pref_iff s t).mp hvs
    -- Extend v ++ [false] in R to get length > v.length + 1
    obtain ⟨w1, hw1_pref, hw1f, _⟩ := hPR (dupPad t ++ [false]) hvf
    obtain ⟨r1, hr1T, hr1_pref⟩ := hRsub (w1 ++ [false]) hw1f
    have hlen1 : (dupPad t ++ [false]).length < (dupPad r1).length := by
      rcases hw1_pref with ⟨u1, rfl⟩
      rcases hr1_pref with ⟨u2, hu2⟩
      have hl := congrArg List.length hu2
      rw [List.length_append, List.length_append, List.length_append] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    have htf_r1 : IsPrefix (dupPad (t ++ [false])) (dupPad r1) :=
      dupPad_next_bit_forced (pref_trans (pref_trans hw1_pref ⟨[false], rfl⟩) hr1_pref) hlen1
    have htf_T : T.mem (t ++ [false]) :=
      tree_mem_of_pref ((dupPad_pref_iff _ _).mp htf_r1) hr1T
    have htf_R : R.mem (dupPad (t ++ [false])) := by
      have hpref_w1 : IsPrefix (dupPad (t ++ [false])) (w1 ++ [false]) := by
        rcases hw1_pref with ⟨u1, rfl⟩
        rcases htf_r1 with ⟨u3, hu3⟩
        rcases hr1_pref with ⟨u2, hu2⟩
        -- Both are prefixes of dupPad r1
        rw [dupPad_append] at hu3
        simp only [dupPad] at hu3
        have hu_eq : ((dupPad t ++ [false]) ++ u1 ++ [false]) ++ u2 = (dupPad t ++ [false]) ++ (false :: u3) := by
          rw [← hu2, hu3]; simp [List.append_assoc]
        rw [List.append_assoc, List.append_assoc] at hu_eq
        have hcancel := List.append_cancel_left hu_eq
        cases u1 with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcancel
          exact ⟨[], by rw [List.append_nil, dupPad_append]; simp [dupPad]⟩
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at hcancel
          exact ⟨cs ++ [false], by rw [dupPad_append]; simp [dupPad, hcancel.1, List.append_assoc]⟩
      exact tree_mem_of_pref hpref_w1 hw1f
    -- Same for true
    obtain ⟨w2, hw2_pref, hw2f, _⟩ := hPR (dupPad t ++ [true]) hvt
    obtain ⟨r2, hr2T, hr2_pref⟩ := hRsub (w2 ++ [false]) hw2f
    have hlen2 : (dupPad t ++ [true]).length < (dupPad r2).length := by
      rcases hw2_pref with ⟨u1, rfl⟩
      rcases hr2_pref with ⟨u2, hu2⟩
      have hl := congrArg List.length hu2
      rw [List.length_append, List.length_append, List.length_append] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    have htt_r2 : IsPrefix (dupPad (t ++ [true])) (dupPad r2) :=
      dupPad_next_bit_forced (pref_trans (pref_trans hw2_pref ⟨[false], rfl⟩) hr2_pref) hlen2
    have htt_T : T.mem (t ++ [true]) :=
      tree_mem_of_pref ((dupPad_pref_iff _ _).mp htt_r2) hr2T
    have htt_R : R.mem (dupPad (t ++ [true])) := by
      have hpref_w2 : IsPrefix (dupPad (t ++ [true])) (w2 ++ [false]) := by
        rcases hw2_pref with ⟨u1, rfl⟩
        rcases htt_r2 with ⟨u3, hu3⟩
        rcases hr2_pref with ⟨u2, hu2⟩
        rw [dupPad_append] at hu3
        simp only [dupPad] at hu3
        have hu_eq : ((dupPad t ++ [true]) ++ u1 ++ [false]) ++ u2 = (dupPad t ++ [true]) ++ (true :: u3) := by
          rw [← hu2, hu3]; simp [List.append_assoc]
        rw [List.append_assoc, List.append_assoc] at hu_eq
        have hcancel := List.append_cancel_left hu_eq
        cases u1 with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcancel
          exact ⟨[], by rw [List.append_nil, dupPad_append]; simp [dupPad, hcancel.1]⟩
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at hcancel
          exact ⟨cs ++ [false], by rw [dupPad_append]; simp [dupPad, hcancel.1, List.append_assoc]⟩
      exact tree_mem_of_pref hpref_w2 hw2f
    exact ⟨t, hst, ⟨htf_T, htf_R⟩, ⟨htt_T, htt_R⟩⟩
  refine ⟨Q, R, hQperf, fun _ h => h.1, hPR, hDR, ?_⟩
  intro u ⟨s, ⟨_, hRs⟩, hus⟩
  exact tree_mem_of_pref hus hRs

/-! ### Part 3: Silver Forcing -/

private def silverExtend (p : SilverCond) (s : List Bool) : Nat → List Bool
  | 0 => s
  | n + 1 =>
    let t := silverExtend p s n
    t ++ [(p.val t.length).getD false]

private theorem silverExtend_len (p : SilverCond) (s : List Bool) (n : Nat) :
    (silverExtend p s n).length = s.length + n := by
  induction n with
  | zero => simp [silverExtend]
  | succ n ih =>
    simp only [silverExtend, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem silverExtend_pref (p : SilverCond) (s : List Bool) (n : Nat) :
    IsPrefix s (silverExtend p s n) := by
  induction n with
  | zero => exact pref_refl s
  | succ n ih => exact pref_trans ih ⟨[_], rfl⟩

private theorem silverExtend_mem (p : SilverCond) (s : List Bool) (hs : (silverTree p).mem s) (n : Nat) :
    (silverTree p).mem (silverExtend p s n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro i b hi hp
    simp only [silverExtend] at hi ⊢
    let t := silverExtend p s n
    change i < (t ++ [(p.val t.length).getD false]).length at hi
    change (t ++ [(p.val t.length).getD false]).getD i false = b
    by_cases hlt : i < t.length
    · rw [getD_append_left t _ i hlt]
      exact ih i b hlt hp
    · have heq : i = t.length := by
        rw [List.length_append] at hi; simp at hi; omega
      subst heq
      have hget : (t ++ [(p.val t.length).getD false]).getD t.length false = (p.val t.length).getD false := by
        exact getD_append_right t [(p.val t.length).getD false] 0
      rw [hget, hp]; rfl

private theorem silverTree_perfect (p : SilverCond) : IsPerfect (silverTree p) := by
  intro s hs
  obtain ⟨m, hm_ge, hm_none⟩ := p.coinf s.length
  let t := silverExtend p s (m - s.length)
  have ht_len : t.length = m := by
    have := silverExtend_len p s (m - s.length); dsimp only [t]; omega
  have ht_mem : (silverTree p).mem t := silverExtend_mem p s hs (m - s.length)
  refine ⟨t, silverExtend_pref p s (m - s.length), ?_, ?_⟩
  · intro i b hi hp
    by_cases hlt : i < t.length
    · rw [getD_append_left t [false] i hlt]; exact ht_mem i b hlt hp
    · have heq : i = t.length := by rw [List.length_append] at hi; simp at hi; omega
      rw [heq, ht_len, hm_none] at hp; contradiction
  · intro i b hi hp
    by_cases hlt : i < t.length
    · rw [getD_append_left t [true] i hlt]; exact ht_mem i b hlt hp
    · have heq : i = t.length := by rw [List.length_append] at hi; simp at hi; omega
      rw [heq, ht_len, hm_none] at hp; contradiction

private theorem silverFlip_hom (mask : Nat → Bool) (p q : SilverCond) :
    silverFlip mask (silverFlip mask p) = p ∧
    (SilverLe p q ↔ SilverLe (silverFlip mask p) (silverFlip mask q)) := by
  have hinv : ∀ r : SilverCond, silverFlip mask (silverFlip mask r) = r := by
    intro r
    cases r with
    | mk val coinf =>
      simp only [silverFlip]
      congr 1
      funext n
      cases val n with
      | none => rfl
      | some b => cases b <;> cases mask n <;> rfl
  refine ⟨hinv p, ?_⟩
  have hmono : ∀ a b : SilverCond, SilverLe a b → SilverLe (silverFlip mask a) (silverFlip mask b) := by
    intro a b hab n c hc
    simp only [silverFlip] at hc ⊢
    cases hb : b.val n with
    | none => rw [hb] at hc; contradiction
    | some b0 =>
      rw [hb] at hc
      rw [hab n b0 hb]
      exact hc
  exact ⟨hmono p q, fun h => by
    have := hmono _ _ h
    rw [hinv p, hinv q] at this
    exact this⟩

private theorem silverDiffPair_dense : IsSilverDense SilverDiffPair := by
  intro p
  obtain ⟨m, _, hm_none⟩ := p.coinf 0
  let k := m / 2
  by_cases heven : m % 2 = 0
  · have hm : m = 2 * k := by omega
    cases h1 : p.val (2 * k + 1) with
    | none =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k then some false else if n = 2 * k + 1 then some true else p.val n
          coinf := fun n => by
            obtain ⟨r, hr_ge, hr_none⟩ := p.coinf (max n (2 * k + 2))
            refine ⟨r, by omega, ?_⟩
            have hne1 : r ≠ 2 * k := by omega
            have hne2 : r ≠ 2 * k + 1 := by omega
            simp [hne1, hne2, hr_none] }
      refine ⟨q, ?_, ⟨k, false, true, by decide, by simp [q], by simp [q]⟩⟩
      intro n b hpn
      have hne1 : n ≠ 2 * k := by intro h; subst h; rw [← hm, hm_none] at hpn; contradiction
      have hne2 : n ≠ 2 * k + 1 := by intro h; subst h; rw [h1] at hpn; contradiction
      simp [q, hne1, hne2, hpn]
    | some b1 =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k then some (!b1) else p.val n
          coinf := fun n => by
            obtain ⟨r, hr_ge, hr_none⟩ := p.coinf (max n (2 * k + 1))
            refine ⟨r, by omega, ?_⟩
            have hne1 : r ≠ 2 * k := by omega
            simp [hne1, hr_none] }
      refine ⟨q, ?_, ⟨k, !b1, b1, by cases b1 <;> decide, by simp [q], ?_⟩⟩
      · intro n b hpn
        have hne1 : n ≠ 2 * k := by intro h; subst h; rw [← hm, hm_none] at hpn; contradiction
        simp [q, hne1, hpn]
      · simp [q, h1]
  · have hm : m = 2 * k + 1 := by omega
    cases h0 : p.val (2 * k) with
    | none =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k then some false else if n = 2 * k + 1 then some true else p.val n
          coinf := fun n => by
            obtain ⟨r, hr_ge, hr_none⟩ := p.coinf (max n (2 * k + 2))
            refine ⟨r, by omega, ?_⟩
            have hne1 : r ≠ 2 * k := by omega
            have hne2 : r ≠ 2 * k + 1 := by omega
            simp [hne1, hne2, hr_none] }
      refine ⟨q, ?_, ⟨k, false, true, by decide, by simp [q], by simp [q]⟩⟩
      intro n b hpn
      have hne1 : n ≠ 2 * k := by intro h; subst h; rw [h0] at hpn; contradiction
      have hne2 : n ≠ 2 * k + 1 := by intro h; subst h; rw [← hm, hm_none] at hpn; contradiction
      simp [q, hne1, hne2, hpn]
    | some b0 =>
      let q : SilverCond :=
        { val := fun n => if n = 2 * k + 1 then some (!b0) else p.val n
          coinf := fun n => by
            obtain ⟨r, hr_ge, hr_none⟩ := p.coinf (max n (2 * k + 2))
            refine ⟨r, by omega, ?_⟩
            have hne1 : r ≠ 2 * k + 1 := by omega
            simp [hne1, hr_none] }
      refine ⟨q, ?_, ⟨k, b0, !b0, by cases b0 <;> decide, ?_, by simp [q]⟩⟩
      · intro n b hpn
        have hne1 : n ≠ 2 * k + 1 := by intro h; subst h; rw [← hm, hm_none] at hpn; contradiction
        simp [q, hne1, hpn]
      · simp [q, h0]

private theorem silverDiffPair_forces (p : SilverCond) (hp : SilverDiffPair p) :
    ForcesPairMismatch (silverTree p) := by
  rcases hp with ⟨k, b1, b2, hne, h1, h2⟩
  refine ⟨k, fun u hu hlen => ?_⟩
  rw [hu (2 * k) b1 (by omega) h1, hu (2 * k + 1) b2 hlen h2]
  exact hne

private theorem not_silver_dupPadDensePullback : ¬ DupPadDensePullback IsSilverTree := by
  intro hdpb
  let p0 : SilverCond := { val := fun _ => none, coinf := fun n => ⟨n, Nat.le_refl _, rfl⟩ }
  let D : BinTree → Prop := fun R => ∃ p : SilverCond, R = silverTree p ∧ SilverDiffPair p
  have hdense : IsTreeDense IsSilverTree D := by
    rintro T ⟨p, rfl⟩
    obtain ⟨q, hqp, hqdiff⟩ := silverDiffPair_dense p
    refine ⟨silverTree q, ⟨q, rfl⟩, ?_, ⟨q, rfl, hqdiff⟩⟩
    intro s hs i b hi hpb
    exact hs i b hi (hqp i b hpb)
  exact part1 IsSilverTree ⟨silverTree p0, ⟨p0, rfl⟩⟩
    (fun T ⟨p, hp⟩ => hp ▸ silverTree_perfect p)
    hdpb D hdense
    (fun R _ ⟨p, hp, hdiff⟩ => hp ▸ silverDiffPair_forces p hdiff)

/-! ### Part 4: Cohen Forcing -/

private theorem cohenTree_perfect (p : List Bool) : IsPerfect (cohenTree p) := by
  intro s hs
  rcases hs with hsp | hps
  · exact ⟨p, hsp, Or.inr ⟨[false], rfl⟩, Or.inr ⟨[true], rfl⟩⟩
  · exact ⟨s, pref_refl s, Or.inr (pref_trans hps ⟨[false], rfl⟩), Or.inr (pref_trans hps ⟨[true], rfl⟩)⟩

private theorem cohenFlipAux_invol (mask : Nat → Bool) (i : Nat) (p : List Bool) :
    cohenFlipAux mask i (cohenFlipAux mask i p) = p := by
  induction p generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [cohenFlipAux, ih]
    cases b <;> cases mask i <;> rfl

private theorem cohenFlipAux_append (mask : Nat → Bool) (i : Nat) (p u : List Bool) :
    cohenFlipAux mask i (p ++ u) = cohenFlipAux mask i p ++ cohenFlipAux mask (i + p.length) u := by
  induction p generalizing i with
  | nil => simp [cohenFlipAux]
  | cons b bs ih =>
    simp only [List.cons_append, cohenFlipAux, List.length_cons, ih]
    have : i + 1 + bs.length = i + (bs.length + 1) := by omega
    rw [this]

private theorem cohenFlip_hom (mask : Nat → Bool) (p q : List Bool) :
    cohenFlip mask (cohenFlip mask p) = p ∧
    (CohenLe p q ↔ CohenLe (cohenFlip mask p) (cohenFlip mask q)) := by
  have hinv : ∀ r : List Bool, cohenFlip mask (cohenFlip mask r) = r :=
    fun r => cohenFlipAux_invol mask 0 r
  refine ⟨hinv p, ?_⟩
  have hmono : ∀ a b : List Bool, CohenLe a b → CohenLe (cohenFlip mask a) (cohenFlip mask b) := by
    rintro a b ⟨u, rfl⟩
    exact ⟨cohenFlipAux mask (0 + b.length) u, cohenFlipAux_append mask 0 b u⟩
  exact ⟨hmono p q, fun h => by
    have := hmono _ _ h
    rw [hinv p, hinv q] at this
    exact this⟩

private theorem cohenDiffPair_dense : IsCohenDense CohenDiffPair := by
  intro p
  by_cases heven : p.length % 2 = 0
  · refine ⟨p ++ [false, true], ⟨[false, true], rfl⟩, ⟨p.length / 2, ?_, ?_⟩⟩
    · rw [List.length_append]; simp; omega
    · have h1 : 2 * (p.length / 2) = p.length := by omega
      rw [h1]
      have hg1 : (p ++ [false, true]).getD p.length false = false := by
        exact getD_append_right p [false, true] 0
      have hg2 : (p ++ [false, true]).getD (p.length + 1) false = true := by
        exact getD_append_right p [false, true] 1
      rw [hg1, hg2]; decide
  · refine ⟨p ++ [false, false, true], ⟨[false, false, true], rfl⟩, ⟨(p.length + 1) / 2, ?_, ?_⟩⟩
    · rw [List.length_append]; simp; omega
    · have h1 : 2 * ((p.length + 1) / 2) = p.length + 1 := by omega
      rw [h1]
      have hg1 : (p ++ [false, false, true]).getD (p.length + 1) false = false := by
        exact getD_append_right p [false, false, true] 1
      have hg2 : (p ++ [false, false, true]).getD (p.length + 1 + 1) false = true := by
        have : p.length + 1 + 1 = p.length + 2 := by omega
        rw [this]
        exact getD_append_right p [false, false, true] 2
      rw [hg1, hg2]; decide

private theorem cohenDiffPair_forces (p : List Bool) (hp : CohenDiffPair p) :
    ForcesPairMismatch (cohenTree p) := by
  rcases hp with ⟨k, hklen, hne⟩
  refine ⟨k, fun u hu hulen => ?_⟩
  rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
  · have h1 := getD_append_left u w (2 * k) (by omega)
    have h2 := getD_append_left u w (2 * k + 1) hulen
    rw [← hw] at h1 h2
    rw [← h1, ← h2]
    exact hne
  · rw [hw, getD_append_left p w (2 * k) (by omega), getD_append_left p w (2 * k + 1) hklen]
    exact hne

private theorem not_cohen_dupPadDensePullback : ¬ DupPadDensePullback IsCohenTree := by
  intro hdpb
  let D : BinTree → Prop := fun R => ∃ p : List Bool, R = cohenTree p ∧ CohenDiffPair p
  have hdense : IsTreeDense IsCohenTree D := by
    rintro T ⟨p, rfl⟩
    obtain ⟨q, hqp, hqdiff⟩ := cohenDiffPair_dense p
    refine ⟨cohenTree q, ⟨q, rfl⟩, ?_, ⟨q, rfl, hqdiff⟩⟩
    intro s hs
    rcases hs with hsq | hqs
    · -- s is a prefix of q, and p is a prefix of q => s and p are comparable
      rcases hsq with ⟨u, hu⟩
      rcases hqp with ⟨v, hv⟩
      have heq : s ++ u = p ++ v := hu.symm.trans hv
      clear hu hv hqdiff
      induction s generalizing p with
      | nil => exact Or.inl ⟨p, rfl⟩
      | cons a as ih =>
        cases p with
        | nil => exact Or.inr ⟨a :: as, rfl⟩
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, heq'⟩
          rcases ih bs heq' with ⟨w, hw⟩ | ⟨w, hw⟩
          · exact Or.inl ⟨w, by simp [hw]⟩
          · exact Or.inr ⟨w, by simp [hw]⟩
    · exact Or.inr (pref_trans hqp hqs)
  exact part1 IsCohenTree ⟨cohenTree [], ⟨[], rfl⟩⟩
    (fun T ⟨p, hp⟩ => hp ▸ cohenTree_perfect p)
    hdpb D hdense
    (fun R _ ⟨p, hp, hdiff⟩ => hp ▸ cohenDiffPair_forces p hdiff)

end OMA.S_mo_486415.Proof

theorem OMA.solution : type_of% @OMA.S_mo_486415.main := by
  open OMA.S_mo_486415 OMA.S_mo_486415.Proof in
  exact ⟨part1,
    ⟨fullTree_perfect, imageTree_perfect, sacks_dupPadDensePullback⟩,
    ⟨silverTree_perfect, silverFlip_hom, silverDiffPair_dense, silverDiffPair_forces, not_silver_dupPadDensePullback⟩,
    ⟨cohenTree_perfect, cohenFlip_hom, cohenDiffPair_dense, cohenDiffPair_forces, not_cohen_dupPadDensePullback⟩⟩
