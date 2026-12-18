import OMAStatements.S_mo_302977

namespace OMA.S_mo_302977

open Classical

/-! ### Part 1: κ-Suslin Sets & Closed-Projection Structure -/

private theorem part1_closed_equiv (κ : Type) (A : Real → Prop) :
    IsKappaSuslin κ A ↔
      ∃ F : Real → (Nat → κ) → Prop, IsClosedProd κ F ∧ ∀ x, A x ↔ ∃ f, F x f := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨IsBranch T, ?_, hT⟩
    intro x f happrox n
    obtain ⟨y, g, hfg, hbr⟩ := happrox n
    have hfun : (fun i : Fin n => (x i.val, f i.val)) = (fun i : Fin n => (y i.val, g i.val)) := by
      funext i
      exact Prod.ext (hfg i).1.symm (hfg i).2.symm
    rw [hfun]
    exact hbr n
  · rintro ⟨F, hFclosed, hFA⟩
    let T : Tree κ :=
      { mem := fun n s =>
          ∃ (y : Real) (g : Nat → κ),
            (∀ i : Fin n, y i.val = (s i).1 ∧ g i.val = (s i).2) ∧ F y g
        prefix_closed := fun n s ⟨y, g, hfg, hF⟩ =>
          ⟨y, g, fun i => hfg (Fin.castSucc i), hF⟩ }
    refine ⟨T, fun x => ?_⟩
    rw [hFA x]
    constructor
    · rintro ⟨f, hF⟩
      exact ⟨f, fun n => ⟨x, f, fun _ => ⟨rfl, rfl⟩, hF⟩⟩
    · rintro ⟨f, hbr⟩
      exact ⟨f, hFclosed x f hbr⟩

private theorem part1_retract (κ μ : Type) (ι : κ → μ) (ρ : μ → κ)
    (hret : ∀ a, ρ (ι a) = a) (A : Real → Prop) (hA : IsKappaSuslin κ A) :
    IsKappaSuslin μ A := by
  obtain ⟨T, hT⟩ := hA
  let T' : Tree μ :=
    { mem := fun n s =>
        T.mem n (fun i => ((s i).1, ρ (s i).2)) ∧ ∀ i : Fin n, ι (ρ (s i).2) = (s i).2
      prefix_closed := fun n s ⟨hm, hι⟩ =>
        ⟨T.prefix_closed n (fun i => ((s i).1, ρ (s i).2)) hm, fun i => hι (Fin.castSucc i)⟩ }
  refine ⟨T', fun x => ?_⟩
  rw [hT x]
  constructor
  · rintro ⟨f, hbr⟩
    refine ⟨fun n => ι (f n), fun n => ?_⟩
    constructor
    · have hfun : (fun i : Fin n => (x i.val, ρ (ι (f i.val)))) = (fun i : Fin n => (x i.val, f i.val)) := by
        funext i; rw [hret]
      rw [hfun]
      exact hbr n
    · intro i; rw [hret]
  · rintro ⟨g, hbr⟩
    exact ⟨fun n => ρ (g n), fun n => (hbr n).1⟩

private theorem part1_inter_union (κ1 κ2 : Type) (A B : Real → Prop)
    (hA : IsKappaSuslin κ1 A) (hB : IsKappaSuslin κ2 B) :
    IsKappaSuslin (κ1 × κ2) (fun x => A x ∧ B x) ∧
    IsKappaSuslin (Sum κ1 κ2) (fun x => A x ∨ B x) := by
  obtain ⟨T1, hT1⟩ := hA
  obtain ⟨T2, hT2⟩ := hB
  constructor
  · let T : Tree (κ1 × κ2) :=
      { mem := fun n s =>
          T1.mem n (fun i => ((s i).1, (s i).2.1)) ∧ T2.mem n (fun i => ((s i).1, (s i).2.2))
        prefix_closed := fun n s ⟨h1, h2⟩ =>
          ⟨T1.prefix_closed n (fun i => ((s i).1, (s i).2.1)) h1,
           T2.prefix_closed n (fun i => ((s i).1, (s i).2.2)) h2⟩ }
    refine ⟨T, fun x => ?_⟩
    dsimp only
    rw [hT1 x, hT2 x]
    constructor
    · rintro ⟨⟨f1, h1⟩, ⟨f2, h2⟩⟩
      exact ⟨fun n => (f1 n, f2 n), fun n => ⟨h1 n, h2 n⟩⟩
    · rintro ⟨f, hbr⟩
      exact ⟨⟨fun n => (f n).1, fun n => (hbr n).1⟩, ⟨fun n => (f n).2, fun n => (hbr n).2⟩⟩
  · let T : Tree (Sum κ1 κ2) :=
      { mem := fun n s =>
          (∃ s1 : Fin n → Nat × κ1, (∀ i, s i = ((s1 i).1, Sum.inl (s1 i).2)) ∧ T1.mem n s1) ∨
          (∃ s2 : Fin n → Nat × κ2, (∀ i, s i = ((s2 i).1, Sum.inr (s2 i).2)) ∧ T2.mem n s2)
        prefix_closed := fun n s hs => by
          rcases hs with ⟨s1, heq, h1⟩ | ⟨s2, heq, h2⟩
          · exact Or.inl ⟨fun i => s1 (Fin.castSucc i), fun i => heq (Fin.castSucc i),
              T1.prefix_closed n s1 h1⟩
          · exact Or.inr ⟨fun i => s2 (Fin.castSucc i), fun i => heq (Fin.castSucc i),
              T2.prefix_closed n s2 h2⟩ }
    refine ⟨T, fun x => ?_⟩
    dsimp only
    rw [hT1 x, hT2 x]
    constructor
    · rintro (⟨f1, h1⟩ | ⟨f2, h2⟩)
      · exact ⟨fun n => Sum.inl (f1 n), fun n => Or.inl ⟨fun i => (x i.val, f1 i.val), fun _ => rfl, h1 n⟩⟩
      · exact ⟨fun n => Sum.inr (f2 n), fun n => Or.inr ⟨fun i => (x i.val, f2 i.val), fun _ => rfl, h2 n⟩⟩
    · rintro ⟨f, hbr⟩
      cases h0 : f 0 with
      | inl a0 =>
        left
        let f1 : Nat → κ1 := fun k => match f k with | Sum.inl a => a | Sum.inr _ => a0
        refine ⟨f1, fun n => ?_⟩
        rcases hbr (n + 1) with ⟨s1, heq, h1⟩ | ⟨s2, heq, _⟩
        · have hfun : (fun i : Fin n => (x i.val, f1 i.val)) = (fun i : Fin n => s1 (Fin.castSucc i)) := by
            funext i
            have hi := heq (Fin.castSucc i)
            have h1' : x i.val = (s1 (Fin.castSucc i)).1 := congrArg Prod.fst hi
            have h2' : f i.val = Sum.inl (s1 (Fin.castSucc i)).2 := congrArg Prod.snd hi
            exact Prod.ext h1' (by dsimp only [f1]; rw [h2'])
          rw [hfun]
          exact T1.prefix_closed n s1 h1
        · have h0' := congrArg Prod.snd (heq ⟨0, Nat.zero_lt_succ n⟩)
          dsimp only at h0'
          rw [h0] at h0'
          cases h0'
      | inr b0 =>
        right
        let f2 : Nat → κ2 := fun k => match f k with | Sum.inr b => b | Sum.inl _ => b0
        refine ⟨f2, fun n => ?_⟩
        rcases hbr (n + 1) with ⟨s1, heq, _⟩ | ⟨s2, heq, h2⟩
        · have h0' := congrArg Prod.snd (heq ⟨0, Nat.zero_lt_succ n⟩)
          dsimp only at h0'
          rw [h0] at h0'
          cases h0'
        · have hfun : (fun i : Fin n => (x i.val, f2 i.val)) = (fun i : Fin n => s2 (Fin.castSucc i)) := by
            funext i
            have hi := heq (Fin.castSucc i)
            have h1' : x i.val = (s2 (Fin.castSucc i)).1 := congrArg Prod.fst hi
            have h2' : f i.val = Sum.inr (s2 (Fin.castSucc i)).2 := congrArg Prod.snd hi
            exact Prod.ext h1' (by dsimp only [f2]; rw [h2'])
          rw [hfun]
          exact T2.prefix_closed n s2 h2

private theorem part1_wo_suslin (κ : Type) (A : Real → Prop)
    (hwo : IsWellOrderedIndexed κ A) : IsKappaSuslin κ A := by
  obtain ⟨enum, henum⟩ := hwo
  let T : Tree κ :=
    { mem := fun n s => ∃ α : κ, ∀ i : Fin n, (s i).1 = enum α i.val ∧ (s i).2 = α
      prefix_closed := fun n s ⟨α, hα⟩ => ⟨α, fun i => hα (Fin.castSucc i)⟩ }
  refine ⟨T, fun x => ?_⟩
  rw [henum x]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨fun _ => α, fun _ => ⟨α, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨f, hbr⟩
    refine ⟨f 0, funext fun k => ?_⟩
    obtain ⟨α, hα⟩ := hbr (k + 1)
    have h0 : f 0 = α := (hα ⟨0, Nat.zero_lt_succ k⟩).2
    have hk : x k = enum α k := (hα ⟨k, Nat.lt_succ_self k⟩).1
    rw [h0, ← hk]

private theorem part1_surj_all_suslin (κ : Type)
    (hsurj : ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x)
    (A : Real → Prop) : IsKappaSuslin κ A := by
  obtain ⟨enum, henum⟩ := hsurj
  let T : Tree κ :=
    { mem := fun n s => ∃ α : κ, A (enum α) ∧ ∀ i : Fin n, (s i).1 = enum α i.val ∧ (s i).2 = α
      prefix_closed := fun n s ⟨α, hA, hα⟩ => ⟨α, hA, fun i => hα (Fin.castSucc i)⟩ }
  refine ⟨T, fun x => ?_⟩
  constructor
  · intro hAx
    obtain ⟨α, rfl⟩ := henum x
    exact ⟨fun _ => α, fun _ => ⟨α, hAx, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨f, hbr⟩
    obtain ⟨α0, hA0, h0⟩ := hbr 1
    have hf0 : f 0 = α0 := (h0 ⟨0, Nat.zero_lt_one⟩).2
    have hxeq : enum α0 = x := funext fun k => by
      obtain ⟨α, _, hα⟩ := hbr (k + 1)
      have h0' : f 0 = α := (hα ⟨0, Nat.zero_lt_succ k⟩).2
      have hk : x k = enum α k := (hα ⟨k, Nat.lt_succ_self k⟩).1
      rw [← hf0, h0', hk]
    rwa [hxeq] at hA0

/-! ### Part 2: Projective Hierarchy, Universal Σ^1_2 Set, Inconsistency of (*) -/

private theorem part2_sigma11_to_sigma12 (A : Real → Prop) (hA : IsSigma11 A) : IsSigma12 A := by
  obtain ⟨T, hT⟩ := hA
  let T3 : DecTree3 :=
    { mem := fun n s =>
        match n with
        | 0 => true
        | k + 1 =>
          let m := (s ⟨0, Nat.zero_lt_succ k⟩).2.2
          if hlt : m < k + 1 then
            !(T.mem m (fun i => ((s ⟨i.val, Nat.lt_trans i.isLt hlt⟩).1,
                                 (s ⟨i.val, Nat.lt_trans i.isLt hlt⟩).2.1)))
          else true
      prefix_closed := fun n s hs => by
        cases n with
        | zero => rfl
        | succ k =>
          dsimp only at hs ⊢
          split at hs
          · next hlt1 =>
            split
            · next hlt2 => exact hs
            · rfl
          · next hlt1 =>
            split
            · next hlt2 => exact absurd (Nat.lt_succ_of_lt hlt2) hlt1
            · rfl }
  refine ⟨T3, fun x => ?_⟩
  rw [hT x]
  constructor
  · rintro ⟨y, hbr⟩
    refine ⟨y, ?_⟩
    rintro ⟨z, hz⟩
    have hstep := hz (z 0 + 1)
    dsimp only [T3] at hstep
    rw [dif_pos (Nat.lt_succ_self (z 0))] at hstep
    have htrue : T.mem (z 0) (fun i => (x i.val, y i.val)) = true := hbr (z 0)
    rw [htrue] at hstep
    exact Bool.noConfusion hstep
  · rintro ⟨y, hno⟩
    refine ⟨y, fun m => ?_⟩
    exact Classical.byContradiction fun hne => hno ⟨fun _ => m, fun n => by
      cases n with
      | zero => rfl
      | succ k =>
        dsimp only [T3]
        split
        · next hlt =>
          cases hval : T.mem m (fun i => (x i.val, y i.val))
          · rfl
          · exact absurd hval hne
        · rfl⟩

private theorem part2_pi11_to_sigma12 (A : Real → Prop) (hA : IsPi11 A) : IsSigma12 A := by
  obtain ⟨B, ⟨T, hT⟩, hAB⟩ := hA
  let T3 : DecTree3 :=
    { mem := fun n s => T.mem n (fun i => ((s i).1, (s i).2.2))
      prefix_closed := fun n s hs => T.prefix_closed n (fun i => ((s i).1, (s i).2.2)) hs }
  refine ⟨T3, fun x => ?_⟩
  rw [hAB x, hT x]
  constructor
  · intro hno
    exact ⟨fun _ => 0, hno⟩
  · rintro ⟨_, hno⟩
    exact hno

/-! #### Pairing and Sequence Coding Inverses -/

private theorem pair_succ_right (a b : Nat) : pair a (b + 1) = pair (a + 1) b + 1 := by
  unfold pair
  have h : a + (b + 1) = a + 1 + b := by omega
  rw [h]
  omega

private theorem pair_succ_zero (b : Nat) : pair (b + 1) 0 = pair 0 b + 1 := by
  unfold pair
  have h1 : (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) := by
    rw [Nat.mul_comm (b + 1), Nat.succ_mul, Nat.mul_succ, Nat.mul_comm b]
    omega
  rw [Nat.add_zero, Nat.zero_add, Nat.add_zero, h1]
  have h2 : (b * (b + 1) + 2 * (b + 1)) / 2 = b * (b + 1) / 2 + (b + 1) := by
    omega
  omega

private theorem unpair_pair_aux : ∀ s b a : Nat, a + b = s → unpair (pair a b) = (a, b) := by
  intro s
  induction s with
  | zero =>
    intro b a hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ s ihs =>
    intro b
    induction b with
    | zero =>
      intro a hab
      have ha : a = s + 1 := by omega
      subst ha
      rw [pair_succ_zero]
      dsimp only [unpair]
      rw [ihs s 0 (by omega)]
    | succ b ihb =>
      intro a hab
      rw [pair_succ_right]
      dsimp only [unpair]
      rw [ihb (a + 1) (by omega)]

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_pair_aux (a + b) b a rfl

private theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

private theorem uncodeSeqAux_codeSeq : ∀ (L : List Nat) (fuel : Nat),
    codeSeq L ≤ fuel → uncodeSeqAux fuel (codeSeq L) = L := by
  intro L
  induction L with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons x xs ih =>
    intro fuel hfuel
    dsimp only [codeSeq] at hfuel ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [uncodeSeqAux]
      rw [unpair_pair]
      have hle : codeSeq xs ≤ f := by
        have := le_pair_right x (codeSeq xs)
        omega
      rw [ih f hle]

private theorem uncodeSeq_codeSeq (L : List Nat) : uncodeSeq (codeSeq L) = L :=
  uncodeSeqAux_codeSeq L (codeSeq L) (Nat.le_refl _)

private theorem codeSeq_inj {L₁ L₂ : List Nat} (h : codeSeq L₁ = codeSeq L₂) : L₁ = L₂ := by
  have := congrArg uncodeSeq h
  rwa [uncodeSeq_codeSeq, uncodeSeq_codeSeq] at this

private theorem pair_inj {a₁ b₁ a₂ b₂ : Nat} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg unpair h
  rw [unpair_pair, unpair_pair] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

private theorem codePrefix3_inj {n₁ n₂ : Nat} {s₁ : Fin n₁ → Nat × Nat × Nat}
    {s₂ : Fin n₂ → Nat × Nat × Nat}
    (h : codePrefix3 n₁ s₁ = codePrefix3 n₂ s₂) :
    ∃ hn : n₁ = n₂, ∀ i : Fin n₁, s₁ i = s₂ ⟨i.val, hn ▸ i.isLt⟩ := by
  have hlist := codeSeq_inj h
  have hlen : n₁ = n₂ := by
    have := congrArg List.length hlist
    simp at this
    exact this
  refine ⟨hlen, fun i => ?_⟩
  subst hlen
  have hi : ((List.finRange n₁).map (fun j => pair (s₁ j).1 (pair (s₁ j).2.1 (s₁ j).2.2)))[i.val]'(by simp) =
      ((List.finRange n₁).map (fun j => pair (s₂ j).1 (pair (s₂ j).2.1 (s₂ j).2.2)))[i.val]'(by simp) := by
    simp [hlist]
  simp at hi
  obtain ⟨h1, h23⟩ := pair_inj hi
  obtain ⟨h2, h3⟩ := pair_inj h23
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem part2_univ (A : Real → Prop) (hA : IsSigma12 A) :
    ∃ c : Real, ∀ x : Real, A x ↔ univSigma12 c x := by
  obtain ⟨T, hT⟩ := hA
  let c : Real := fun n =>
    if ∃ m s, codePrefix3 m s = n ∧ T.mem m s = true then 0 else 1
  have hc : ∀ m s, c (codePrefix3 m s) = 0 ↔ T.mem m s = true := by
    intro m s
    dsimp only [c]
    constructor
    · intro h
      by_cases hex : ∃ m' s', codePrefix3 m' s' = codePrefix3 m s ∧ T.mem m' s' = true
      · obtain ⟨m', s', hcode, hmem⟩ := hex
        obtain ⟨hm, hs⟩ := codePrefix3_inj hcode
        subst hm
        have hseq : s' = s := funext hs
        rwa [← hseq]
      · rw [if_neg hex] at h
        omega
    · intro hmem
      rw [if_pos ⟨m, s, rfl, hmem⟩]
  have hdec : ∀ x y z, IsDecBranch3 (decTree3OfReal c) x y z ↔ IsDecBranch3 T x y z := by
    intro x y z
    constructor
    · intro h n
      have hn := h n
      dsimp only [decTree3OfReal] at hn
      rw [List.all_eq_true] at hn
      have hlast := hn ⟨n, Nat.lt_succ_self n⟩ (List.mem_finRange _)
      simp only [decide_eq_true_eq] at hlast
      exact (hc n _).mp hlast
    · intro h n
      dsimp only [decTree3OfReal]
      rw [List.all_eq_true]
      intro k _
      simp only [decide_eq_true_eq]
      exact (hc k.val _).mpr (h k.val)
  refine ⟨c, fun x => ?_⟩
  rw [hT x]
  unfold univSigma12
  constructor
  · rintro ⟨y, hno⟩
    exact ⟨y, fun ⟨z, hz⟩ => hno ⟨z, (hdec x y z).mp hz⟩⟩
  · rintro ⟨y, hno⟩
    exact ⟨y, fun ⟨z, hz⟩ => hno ⟨z, (hdec x y z).mpr hz⟩⟩

private theorem part2_diag : ¬ IsSigma12 diagPi12 := by
  intro h
  obtain ⟨c, hc⟩ := part2_univ diagPi12 h
  have hcc := hc c
  unfold diagPi12 at hcc
  exact (fun hp => hcc.mpr hp hp) (hcc.mp (fun hp => hcc.mpr hp hp))

private theorem part2_refute_surj (κ : Type) (hstar : TheoryStar κ) :
    ¬ ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x := by
  intro hsurj
  exact part2_diag (hstar diagPi12 (part1_surj_all_suslin κ hsurj diagPi12))

private theorem part2_refute_wo (κ : Type) (hstar : TheoryStar κ)
    (A : Real → Prop) (hnot : ¬ IsSigma12 A) : ¬ IsWellOrderedIndexed κ A := by
  intro hwo
  exact hnot (hstar A (part1_wo_suslin κ A hwo))

/-! ### Part 3: Shoenfield Tree Representation via Countable Brouwer Ordinals -/

private theorem wordLt_inv {x y : WOrd} (h : WOrdLt x y) :
    match y with
    | WOrd.zero => False
    | WOrd.succ a => x = a ∨ WOrdLt x a
    | WOrd.lim f => ∃ n, x = f n ∨ WOrdLt x (f n) := by
  induction h with
  | step_succ a => exact Or.inl rfl
  | step_lim f n => exact ⟨n, Or.inl rfl⟩
  | @trans a b c h1 _ _ ih2 =>
    cases c with
    | zero => exact ih2
    | succ d =>
      rcases ih2 with rfl | hbd
      · exact Or.inr h1
      · exact Or.inr (WOrdLt.trans h1 hbd)
    | lim f =>
      rcases ih2 with ⟨n, rfl | hbf⟩
      · exact ⟨n, Or.inr h1⟩
      · exact ⟨n, Or.inr (WOrdLt.trans h1 hbf)⟩

private theorem wf_WOrdLt : WellFounded WOrdLt := by
  refine ⟨fun a => ?_⟩
  induction a with
  | zero =>
    exact Acc.intro WOrd.zero (fun b h => False.elim (wordLt_inv h))
  | succ a iha =>
    refine Acc.intro (WOrd.succ a) (fun b h => ?_)
    rcases wordLt_inv h with rfl | hba
    · exact iha
    · exact Acc.inv iha hba
  | lim f ihf =>
    refine Acc.intro (WOrd.lim f) (fun b h => ?_)
    rcases wordLt_inv h with ⟨n, rfl | hbf⟩
    · exact ihf n
    · exact Acc.inv (ihf n) hbf

private noncomputable def treeRank (T : DecTree3) (x y : Real)
    (u : List Nat) (hacc : Acc (treeStep T x y) u) : WOrd :=
  Acc.rec (motive := fun _ _ => WOrd)
    (fun u _ ih =>
      WOrd.lim (fun a =>
        if ha : treeStep T x y (u ++ [a]) u then
          ih (u ++ [a]) ha
        else WOrd.zero))
    hacc

private theorem treeRank_lt (T : DecTree3) (x y : Real)
    (hwf : WellFounded (treeStep T x y)) (u : List Nat) (a : Nat)
    (ha : treeStep T x y (u ++ [a]) u) :
    WOrdLt (treeRank T x y (u ++ [a]) (hwf.apply (u ++ [a])))
           (treeRank T x y u (hwf.apply u)) := by
  have hacc : ∀ h : Acc (treeStep T x y) u,
      WOrdLt (treeRank T x y (u ++ [a]) (hwf.apply (u ++ [a]))) (treeRank T x y u h) := by
    intro h
    cases h with
    | intro _ h' =>
      have hstep := WOrdLt.step_lim (fun b =>
        if hb : treeStep T x y (u ++ [b]) u then
          treeRank T x y (u ++ [b]) (h' (u ++ [b]) hb)
        else WOrd.zero) a
      rw [dif_pos ha] at hstep
      exact hstep
  exact hacc (hwf.apply u)

private theorem decTree3_mem_congr (T : DecTree3) {m n : Nat} (hmn : m = n)
    {s₁ : Fin m → Nat × Nat × Nat} {s₂ : Fin n → Nat × Nat × Nat}
    (hs : ∀ (k : Nat) (h1 : k < m) (h2 : k < n), s₁ ⟨k, h1⟩ = s₂ ⟨k, h2⟩) :
    T.mem m s₁ = T.mem n s₂ := by
  subst hmn
  congr 1
  funext i
  exact hs i.val i.isLt i.isLt

private theorem part3_shoenfield (T : DecTree3) (x : Real) :
    (treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y)) ∧
    (treeProj (shoenfieldTree T) x → ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 T x y z) := by
  have hequiv : treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y) := by
    constructor
    · rintro ⟨f, hbr⟩
      let y : Real := fun n => (f n).1
      let r : Nat → WOrd := fun n => (f n).2
      refine ⟨y, ?_⟩
      have hsub : ∀ v u, treeStep T x y v u → WOrdLt (r (codeSeq v)) (r (codeSeq u)) := by
        intro v u ⟨a, hv, hmem⟩
        let i := codeSeq u
        let j := codeSeq v
        let N := max (max i j) v.length + 1
        have hi : i < N := by omega
        have hj : j < N := by omega
        have hlen : (uncodeSeq j).length ≤ N := by
          rw [uncodeSeq_codeSeq]; omega
        have heq : uncodeSeq j = uncodeSeq i ++ [a] := by
          rw [uncodeSeq_codeSeq, uncodeSeq_codeSeq]; exact hv
        have hvu : uncodeSeq j = u ++ [a] := by rw [uncodeSeq_codeSeq]; exact hv
        have hmem' : T.mem (uncodeSeq j).length (fun k =>
            (x k.val, y k.val, (uncodeSeq j).get k)) = true := by
          rw [← hmem]
          refine decTree3_mem_congr T (by rw [hvu, List.length_append, List.length_singleton]) ?_
          intro k h1 h2
          exact Prod.ext rfl (Prod.ext rfl (by simp [hvu]))
        exact hbr N ⟨i, hi⟩ ⟨j, hj⟩ a heq hlen hmem'
      exact Subrelation.wf (fun {v u} h => hsub v u h) (InvImage.wf (fun u => r (codeSeq u)) wf_WOrdLt)
    · rintro ⟨y, hwf⟩
      let f : Nat → Nat × WOrd := fun n => (y n, treeRank T x y (uncodeSeq n) (hwf.apply (uncodeSeq n)))
      refine ⟨f, fun n i j a heq hlt hmem => ?_⟩
      dsimp only [f]
      have hstep : treeStep T x y (uncodeSeq i.val ++ [a]) (uncodeSeq i.val) := by
        refine ⟨a, rfl, ?_⟩
        rw [← hmem]
        refine decTree3_mem_congr T (by rw [heq, List.length_append, List.length_singleton]) ?_
        intro k h1 h2
        exact Prod.ext rfl (Prod.ext rfl (by simp [heq]))
      have hlt' := treeRank_lt T x y hwf (uncodeSeq i.val) a hstep
      simpa [heq] using hlt'
  refine ⟨hequiv, fun hproj => ?_⟩
  obtain ⟨y, hwf⟩ := hequiv.mp hproj
  refine ⟨y, ?_⟩
  rintro ⟨z, hz⟩
  let seq : Nat → List Nat := fun n => (List.finRange n).map (fun i => z i.val)
  have hstep : ∀ n, treeStep T x y (seq (n + 1)) (seq n) := by
    intro n
    have hseq_eq : seq (n + 1) = seq n ++ [z n] := by
      dsimp only [seq]
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    refine ⟨z n, hseq_eq, ?_⟩
    rw [← hz (n + 1)]
    refine decTree3_mem_congr T (by simp [seq]) ?_
    intro k h1 h2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [List.get_eq_getElem]
    simp only [← hseq_eq, seq, List.getElem_map, List.getElem_finRange]
    rfl
  have hno : ∀ u, Acc (treeStep T x y) u → ∀ n, seq n = u → False := by
    intro u hacc
    induction hacc with
    | intro u _ ih =>
      intro n hn
      subst hn
      exact ih (seq (n + 1)) (hstep n) (n + 1) rfl
  exact hno (seq 0) (hwf.apply (seq 0)) 0 rfl

/-! ### Part 4: Sharpness Across Cardinals -/

private theorem part4_dec2_sigma12 (T : DecTree2) :
    IsSigma12 (fun x => ∃ y : Real, IsDecBranch2 T x y) :=
  part2_sigma11_to_sigma12 _ ⟨T, fun _ => Iff.rfl⟩

private theorem part4_not_theoryStar_real : ¬ TheoryStar Real := by
  intro hstar
  exact part2_refute_surj Real hstar ⟨id, fun x => ⟨x, rfl⟩⟩

end OMA.S_mo_302977

theorem OMA.solution : type_of% @OMA.S_mo_302977.main :=
  ⟨⟨OMA.S_mo_302977.part1_closed_equiv,
    OMA.S_mo_302977.part1_retract,
    OMA.S_mo_302977.part1_inter_union,
    OMA.S_mo_302977.part1_wo_suslin,
    OMA.S_mo_302977.part1_surj_all_suslin⟩,
   ⟨OMA.S_mo_302977.part2_sigma11_to_sigma12,
    OMA.S_mo_302977.part2_pi11_to_sigma12,
    OMA.S_mo_302977.part2_univ,
    OMA.S_mo_302977.part2_diag,
    OMA.S_mo_302977.part2_refute_surj,
    OMA.S_mo_302977.part2_refute_wo⟩,
   ⟨OMA.S_mo_302977.wf_WOrdLt,
    OMA.S_mo_302977.part3_shoenfield⟩,
   ⟨OMA.S_mo_302977.part4_dec2_sigma12,
    OMA.S_mo_302977.part4_not_theoryStar_real⟩⟩
