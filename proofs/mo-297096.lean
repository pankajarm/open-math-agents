import OMAStatements.S_mo_297096

namespace OMA.S_mo_297096.Proof

open OMA.S_mo_297096

/-! ### Part 1: Weak ⇒ Fake & Regularity Characterization of `κ^{<κ} = κ` -/

private theorem weak_implies_fake (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord)
    (hw : IsWeakWitness O M κ lam) : IsFakeWitness O M κ lam :=
  hw.1

private theorem kappaLtKappa_iff_boundedExp (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord)
    (hreg : IsRegularIn O M κ) (P : PairingOn O κ) :
    KappaLtKappaEq O M κ ↔ BoundedExpLe O M κ := by
  constructor
  · rintro ⟨enum, henum⟩ θ α hθ hα
    refine ⟨enum, fun g hMg hg => henum θ hθ g hMg (fun x hx => O.lt_trans (hg x hx) hα)⟩
  · intro hbd
    let enumFor : O.Ord → O.Ord → O.Ord → O.Ord → O.Ord := fun θ α =>
      @dite _ (O.lt θ κ ∧ O.lt α κ) (Classical.propDecidable _)
        (fun h => Classical.choose (hbd θ α h.1 h.2))
        (fun _ => fun _ _ => O.zero)
    let enum : O.Ord → O.Ord → O.Ord := fun ξ x =>
      let θ := P.fst ξ
      let rem := P.snd ξ
      let α := P.fst rem
      let η := P.snd rem
      enumFor θ α η x
    refine ⟨enum, fun θ hθ g hMg hg => ?_⟩
    have hnotcof : ¬ IsCofinalMap O M θ κ := hreg.2 θ hθ
    have hbound : ∃ α : O.Ord, O.lt α κ ∧ ∀ x : O.Ord, O.lt x θ → O.lt (g x) α := by
      apply Classical.byContradiction
      intro hno
      apply hnotcof
      refine ⟨g, hMg, hg, fun y hy => ?_⟩
      apply Classical.byContradiction
      intro hno_x
      apply hno
      refine ⟨y, hy, fun x hx => ?_⟩
      apply Classical.byContradiction
      intro hnotlt
      exact hno_x ⟨x, hx, hnotlt⟩
    rcases hbound with ⟨α, hα, hga⟩
    have hspec := Classical.choose_spec (hbd θ α hθ hα)
    rcases hspec g hMg hga with ⟨η, hη, hηeq⟩
    refine ⟨P.pair θ (P.pair α η), P.pair_lt hθ (P.pair_lt hα hη), fun x hx => ?_⟩
    have hfst : P.fst (P.pair θ (P.pair α η)) = θ := P.fst_pair hθ (P.pair_lt hα hη)
    have hsnd : P.snd (P.pair θ (P.pair α η)) = P.pair α η := P.snd_pair hθ (P.pair_lt hα hη)
    have hα' : P.fst (P.pair α η) = α := P.fst_pair hα hη
    have hη' : P.snd (P.pair α η) = η := P.snd_pair hα hη
    change enumFor (P.fst (P.pair θ (P.pair α η)))
      (P.fst (P.snd (P.pair θ (P.pair α η))))
      (P.snd (P.snd (P.pair θ (P.pair α η)))) x = g x
    rw [hfst, hsnd, hα', hη']
    simp only [enumFor, dif_pos (And.intro hθ hα)]
    exact hηeq x hx

/-! ### Part 2: Collapse-Preserving Inner-Model Transfer -/

private theorem surjOn_mono {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {α β : O.Ord} (h : SurjOn O N α β) : SurjOn O M α β := by
  rcases h with ⟨f, hNf, hf⟩
  exact ⟨f, hsub f hNf, hf⟩

private theorem isCofinalMap_mono {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {θ κ : O.Ord} (h : IsCofinalMap O N θ κ) : IsCofinalMap O M θ κ := by
  rcases h with ⟨f, hNf, h1, h2⟩
  exact ⟨f, hsub f hNf, h1, h2⟩

private theorem part2 (O : OrdStruct) (M N : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord)
    (hsub : ∀ f, N f → M f)
    (hfake : IsFakeWitness O M κ lam)
    (hcoll : ∀ α : O.Ord, O.lt κ α → O.lt α lam → SurjOn O N κ α) :
    IsFakeWitness O N κ lam ∧
      (PairingOn O κ → BoundedExpLe O N κ → IsWeakWitness O N κ lam) := by
  have hcardN : IsCardIn O N κ :=
    ⟨hfake.1.2.1.1, fun α hα hsurj => hfake.1.2.1.2 α hα (surjOn_mono hsub hsurj)⟩
  have hregN : IsRegularIn O N κ :=
    ⟨hcardN, fun θ hθ hcof => hfake.2.2 θ hθ (isCofinalMap_mono hsub hcof)⟩
  have hfakeN : IsFakeWitness O N κ lam :=
    ⟨⟨hfake.1.1, hcardN, hcoll⟩, hregN⟩
  exact ⟨hfakeN, fun P hbd => ⟨hfakeN, (kappaLtKappa_iff_boundedExp O N κ hregN P).mpr hbd⟩⟩

/-! ### Part 3: Singular-Predecessor Dichotomy & Covering Obstruction -/

private theorem part3a (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop) (μ lam κ : O.Ord)
    (hsub : ∀ f, M f → V f)
    (hsucc : IsSuccOf O V lam μ)
    (hsing : IsSingularIn O V μ)
    (hfake : IsFakeWitness O M κ lam) :
    (κ = μ ∧ ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O V θ μ ∧ ¬ IsCofinalMap O M θ μ) ∨
    (O.lt μ κ ∧ O.lt κ lam ∧ SurjOn O V μ κ ∧ ¬ SurjOn O M μ κ) := by
  rcases O.lt_trichotomy κ μ with hlt | rfl | hgt
  · have hsurjM : SurjOn O M κ μ := hfake.1.2.2 μ hlt hsucc.2.1
    exact False.elim (hsing.1.2 κ hlt (surjOn_mono hsub hsurjM))
  · rcases hsing.2 with ⟨θ, hθ, hcofV⟩
    exact Or.inl ⟨rfl, θ, hθ, hcofV, hfake.2.2 θ hθ⟩
  · have hsurjV : SurjOn O V μ κ := hsucc.2.2.2 κ hgt hfake.1.1
    have hnsurjM : ¬ SurjOn O M μ κ := hfake.1.2.1.2 μ hgt
    exact Or.inr ⟨hgt, hfake.1.1, hsurjV, hnsurjM⟩

private theorem part3b (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop) (μ lam : O.Ord)
    (hsub : ∀ f, M f → V f)
    (hsucc : IsSuccOf O V lam μ)
    (hcofM : ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O M θ μ)
    (hcollM : ∀ α : O.Ord, O.lt μ α → O.lt α lam → SurjOn O M μ α)
    (κ : O.Ord) :
    ¬ IsFakeWitness O M κ lam ∧ ¬ IsWeakWitness O M κ lam := by
  have hnotfake : ¬ IsFakeWitness O M κ lam := by
    intro hfake
    rcases hcofM with ⟨θ, hθ, hθM⟩
    have hsingV : IsSingularIn O V μ := ⟨hsucc.2.2.1, θ, hθ, isCofinalMap_mono hsub hθM⟩
    rcases part3a O V M μ lam κ hsub hsucc hsingV hfake with
      ⟨rfl, _, _, _, _⟩ | ⟨hμκ, hκlam, _, hnsurjM⟩
    · exact hfake.2.2 θ hθ hθM
    · exact hnsurjM (hcollM κ hμκ hκlam)
  exact ⟨hnotfake, fun hw => hnotfake hw.1⟩

/-! ### Part 4: Exactness at `ω`, Concrete Non-Vacuity, and Single-Model Cantor Separation -/

private def val2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + val2 (n / 2)
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private def oddPart (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n / 2
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem val2_mul_two_pow (a b : Nat) : val2 (2 ^ a * (2 * b + 1)) = a := by
  induction a with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : 2 * b + 1 ≠ 0 := Nat.succ_ne_zero _
    have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod, ↓reduceDIte, ↓reduceIte]
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, val2]
    have hpos : 2 ^ a * (2 * b + 1) > 0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    have hne : 2 ^ a * (2 * b + 1) * 2 ≠ 0 := by omega
    have hmod : (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := by omega
    have hdiv : (2 ^ a * (2 * b + 1) * 2) / 2 = 2 ^ a * (2 * b + 1) := by omega
    simp only [hne, hmod, ↓reduceDIte, ↓reduceIte, hdiv, ih]
    omega

private theorem oddPart_mul_two_pow (a b : Nat) : oddPart (2 ^ a * (2 * b + 1)) = b := by
  induction a with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    have hne : 2 * b + 1 ≠ 0 := Nat.succ_ne_zero _
    have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod, ↓reduceDIte, ↓reduceIte]
    omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, oddPart]
    have hpos : 2 ^ a * (2 * b + 1) > 0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    have hne : 2 ^ a * (2 * b + 1) * 2 ≠ 0 := by omega
    have hmod : (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := by omega
    have hdiv : (2 ^ a * (2 * b + 1) * 2) / 2 = 2 ^ a * (2 * b + 1) := by omega
    simp only [hne, hmod, ↓reduceDIte, ↓reduceIte, hdiv, ih]

private def encodeList : List Nat → Nat
  | [] => 0
  | a :: l => 2 ^ a * (2 * encodeList l + 1)

private def decodeNth : Nat → Nat → Nat
  | c, 0 => val2 c
  | c, k + 1 => decodeNth (oddPart c) k

private theorem decodeNth_encodeList (l : List Nat) (i : Nat) (hi : i < l.length) :
    decodeNth (encodeList l) i = l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero => exact val2_mul_two_pow a (encodeList t)
    | succ k =>
      simp only [encodeList, decodeNth, oddPart_mul_two_pow]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private def finSeqToList (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f 0 :: finSeqToList (fun k => f (k + 1)) n

private theorem finSeqToList_length (f : Nat → Nat) (n : Nat) :
    (finSeqToList f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [finSeqToList, ih]

private theorem finSeqToList_get (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    (finSeqToList f n)[i]'(by rw [finSeqToList_length]; exact hi) = f i := by
  induction n generalizing f i with
  | zero => cases hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (fun j => f (j + 1)) k (Nat.lt_of_succ_lt_succ hi)

private theorem kappaLtKappa_omega (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop) :
    KappaLtKappaEq omegaPlusOmega M (Sum.inr 0) := by
  let enum : omegaPlusOmega.Ord → omegaPlusOmega.Ord → omegaPlusOmega.Ord :=
    fun ξ x =>
      match ξ, x with
      | Sum.inl c, Sum.inl i => Sum.inl (decodeNth c i)
      | _, _ => Sum.inl 0
  refine ⟨enum, fun θ hθ g _ hg => ?_⟩
  cases θ with
  | inr m => exact False.elim (Nat.not_lt_zero m hθ)
  | inl n =>
    let fNat : Nat → Nat := fun i =>
      match g (Sum.inl i) with
      | Sum.inl v => v
      | Sum.inr _ => 0
    let c := encodeList (finSeqToList fNat n)
    refine ⟨Sum.inl c, trivial, fun x hx => ?_⟩
    cases x with
    | inr _ => exact False.elim hx
    | inl i =>
      have hi : i < n := hx
      have hlen : i < (finSeqToList fNat n).length := by rw [finSeqToList_length]; exact hi
      have hdec : decodeNth c i = fNat i := by
        rw [decodeNth_encodeList (finSeqToList fNat n) i hlen]
        exact finSeqToList_get fNat n i hi
      change Sum.inl (decodeNth c i) = g (Sum.inl i)
      rw [hdec]
      have hgi : omegaPlusOmegaLt (g (Sum.inl i)) (Sum.inr 0) := hg (Sum.inl i) hi
      cases hgx : g (Sum.inl i) with
      | inl v => simp [fNat, hgx]
      | inr m =>
        rw [hgx] at hgi
        exact False.elim (Nat.not_lt_zero m hgi)

private def maxBound (f : Nat ⊕ Nat → Nat ⊕ Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := maxBound f n
    match f (Sum.inl n) with
    | Sum.inl v => if prev ≤ v then v + 1 else prev
    | Sum.inr _ => prev

private theorem lt_maxBound (f : Nat ⊕ Nat → Nat ⊕ Nat) (n i : Nat) (hi : i < n)
    (v : Nat) (hv : f (Sum.inl i) = Sum.inl v) : v < maxBound f n := by
  induction n with
  | zero => cases hi
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hprev := ih hlt
      simp only [maxBound]
      cases f (Sum.inl k) with
      | inl w =>
        by_cases hle : maxBound f k ≤ w
        · simp only [hle, ↓reduceIte]; omega
        · simp only [hle, ↓reduceIte]; exact hprev
      | inr _ => exact hprev
    · simp only [maxBound, hv]
      by_cases hle : maxBound f i ≤ v
      · simp only [hle, ↓reduceIte]; omega
      · simp only [hle, ↓reduceIte]; omega

private theorem part4b :
    IsWeakWitness omegaPlusOmega (fun _ => True) (Sum.inr 0) (Sum.inr 2) := by
  have hcard : IsCardIn omegaPlusOmega (fun _ => True) (Sum.inr 0) := by
    refine ⟨trivial, fun α hα hsurj => ?_⟩
    cases α with
    | inr m => exact False.elim (Nat.not_lt_zero m hα)
    | inl n =>
      rcases hsurj with ⟨f, _, hf⟩
      rcases hf (Sum.inl (maxBound f n)) trivial with ⟨x, hx, hfx⟩
      cases x with
      | inr _ => exact False.elim hx
      | inl i =>
        have hlt := lt_maxBound f n i hx (maxBound f n) hfx
        exact Nat.lt_irrefl _ hlt
  have hcoll : ∀ α : omegaPlusOmega.Ord,
      omegaPlusOmega.lt (Sum.inr 0) α → omegaPlusOmega.lt α (Sum.inr 2) →
      SurjOn omegaPlusOmega (fun _ => True) (Sum.inr 0) α := by
    intro α h0 h2
    cases α with
    | inl _ => exact False.elim h0
    | inr m =>
      have hm : m = 1 := by
        have h1 : 0 < m := h0
        have h2' : m < 2 := h2
        omega
      subst hm
      let f : Nat ⊕ Nat → Nat ⊕ Nat
        | Sum.inl 0 => Sum.inr 0
        | Sum.inl (k + 1) => Sum.inl k
        | Sum.inr _ => Sum.inl 0
      refine ⟨f, trivial, fun y hy => ?_⟩
      cases y with
      | inl k => exact ⟨Sum.inl (k + 1), trivial, rfl⟩
      | inr k =>
        have hk : k = 0 := by
          have hk' : k < 1 := hy
          omega
        subst hk
        exact ⟨Sum.inl 0, trivial, rfl⟩
  have hreg : IsRegularIn omegaPlusOmega (fun _ => True) (Sum.inr 0) := by
    refine ⟨hcard, fun θ hθ hcof => ?_⟩
    cases θ with
    | inr m => exact False.elim (Nat.not_lt_zero m hθ)
    | inl n =>
      rcases hcof with ⟨f, _, hlt, hup⟩
      rcases hup (Sum.inl (maxBound f n)) trivial with ⟨x, hx, hnotlt⟩
      cases x with
      | inr _ => exact False.elim hx
      | inl i =>
        have hfi : omegaPlusOmegaLt (f (Sum.inl i)) (Sum.inr 0) := hlt (Sum.inl i) hx
        cases hfx : f (Sum.inl i) with
        | inl v =>
          have hv := lt_maxBound f n i hx v hfx
          rw [hfx] at hnotlt
          exact hnotlt hv
        | inr m =>
          rw [hfx] at hfi
          exact False.elim (Nat.not_lt_zero m hfi)
  exact ⟨⟨⟨Nat.zero_lt_two, hcard, hcoll⟩, hreg⟩, kappaLtKappa_omega _⟩

private theorem part4c (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord)
    (h1lt : O.lt (O.succ O.zero) κ)
    (_hfake : IsFakeWitness O M κ lam)
    (hno : ∃ θ : O.Ord, O.lt θ κ ∧ ¬ BinSeqEnum O M θ κ) :
    ¬ IsWeakWitness O M κ lam := by
  intro hw
  rcases hw.2 with ⟨enum, henum⟩
  rcases hno with ⟨θ, hθ, hnotbin⟩
  apply hnotbin
  refine ⟨enum, fun g hMg hg => ?_⟩
  apply henum θ hθ g hMg
  intro x hx
  rcases hg x hx with h0 | h1
  · rw [h0]
    exact O.lt_trans (O.lt_succ O.zero) h1lt
  · rw [h1]
    exact h1lt

end OMA.S_mo_297096.Proof

theorem OMA.solution : type_of% @OMA.S_mo_297096.main :=
  ⟨⟨OMA.S_mo_297096.Proof.weak_implies_fake,
    OMA.S_mo_297096.Proof.kappaLtKappa_iff_boundedExp⟩,
   OMA.S_mo_297096.Proof.part2,
   ⟨OMA.S_mo_297096.Proof.part3a,
    OMA.S_mo_297096.Proof.part3b⟩,
   ⟨fun M hfake => ⟨hfake, OMA.S_mo_297096.Proof.kappaLtKappa_omega M⟩,
    OMA.S_mo_297096.Proof.part4b,
    OMA.S_mo_297096.Proof.part4c⟩⟩
