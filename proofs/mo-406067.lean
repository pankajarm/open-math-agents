import OMAStatements.S_mo_406067

namespace Mo406067Proof

open OMA.S_mo_406067

/-! ## Section 1: Part 1 — Schläfli Classification -/

theorem part1 :
    IsEuclideanTessellation 4 4 ∧ ¬ IsHyperbolicTessellation 4 4 ∧
    IsHyperbolicTessellation 5 4 ∧
    IsHyperbolicTessellation 7 3 ∧
    IsHyperbolicTessellation 8 8 := by
  unfold IsEuclideanTessellation IsHyperbolicTessellation
  omega

/-! ## Section 2: Finite Enumeration & General Word-Constraint Reduction Engine -/

def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ && finAll n (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finAll_eq_true : ∀ {n : Nat} {p : Fin n → Bool},
    finAll n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    simp only [finAll, Bool.and_eq_true, finAll_eq_true]
    constructor
    · rintro ⟨h0, hrest⟩ ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ j => exact hrest ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩

def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ || finAny n (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finAny_eq_true : ∀ {n : Nat} {p : Fin n → Bool},
    finAny n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, p => by
    simp only [finAny, Bool.or_eq_true, finAny_eq_true]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
      · exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      cases i with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, h⟩

/-- Enumerate all functions `Fin m → Fin N` as a list. -/
def allFinFuns (N : Nat) : (m : Nat) → List (Fin m → Fin N)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (List.finRange N).flatMap fun a =>
      (allFinFuns N m).map fun f => fun i =>
        match i with
        | ⟨0, _⟩ => a
        | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem mem_allFinFuns (N : Nat) : ∀ {m : Nat} (f : Fin m → Fin N), f ∈ allFinFuns N m
  | 0, f => by
    simp only [allFinFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | m + 1, f => by
    simp only [allFinFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ m⟩, List.mem_finRange _,
      fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, mem_allFinFuns N _, ?_⟩
    funext ⟨i, hi⟩
    cases i <;> rfl

/-- Evaluate a word after dropping `p` letters. -/
theorem evalWord_drop_step {k : Nat} (G : FGGenGroup k) (w : List (Fin k))
    (p : Nat) (hp : p < w.length) :
    evalWord G (w.drop p) = G.mul (G.gen (w[p]'hp)) (evalWord G (w.drop (p + 1))) := by
  induction w generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    cases p with
    | zero => rfl
    | succ p' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih p' (Nat.lt_of_succ_lt_succ hp)

theorem evalWord_drop_end {k : Nat} (G : FGGenGroup k) (w : List (Fin k)) :
    evalWord G (w.drop w.length) = G.one := by
  rw [List.drop_length]; rfl

/--
A general word-constraint system on `(G, gen)` with `N` colors and `d` tracks:
each constraint `c : Fin M` specifies a source track `src c : Fin d`, a target track
`dst c : Fin d`, a word `word c : List (Fin k)`, and a compatibility predicate
`ok c : Fin N → Fin N → Bool`.
-/
structure WordSystem (k N d M : Nat) where
  src : Fin M → Fin d
  dst : Fin M → Fin d
  word : Fin M → List (Fin k)
  ok : Fin M → Fin N → Fin N → Bool

def WordSystem.Valid {k N d M : Nat} (G : FGGenGroup k) (W : WordSystem k N d M)
    (col : G.Carrier → Fin d → Fin N) : Prop :=
  ∀ (g : G.Carrier) (c : Fin M),
    W.ok c (col g (W.src c)) (col (G.mul g (evalWord G (W.word c))) (W.dst c)) = true

/-- Total number of `(c, p)` suffix slots across all constraints `c : Fin M`. -/
def slotOffsets {k N d M : Nat} (W : WordSystem k N d M) : (m : Nat) → m ≤ M → Nat
  | 0, _ => 0
  | m + 1, hm => slotOffsets W m (Nat.le_of_succ_le hm) + ((W.word ⟨m, hm⟩).length + 1)

def totalSlots {k N d M : Nat} (W : WordSystem k N d M) : Nat :=
  d + slotOffsets W M (Nat.le_refl M)

theorem slotOffsets_mono {k N d M : Nat} (W : WordSystem k N d M) :
    ∀ {a b : Nat} (hab : a ≤ b) (hb : b ≤ M),
      slotOffsets W a (Nat.le_trans hab hb) ≤ slotOffsets W b hb := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Nat.le_refl 0
  | succ b' ih =>
    by_cases h : a ≤ b'
    · exact Nat.le_trans (ih h (Nat.le_of_succ_le hb)) (Nat.le_add_right _ _)
    · have ha : a = b' + 1 := by omega
      subst ha; exact Nat.le_refl _

def trackIdx {k N d M : Nat} (W : WordSystem k N d M) (r : Fin d) : Fin (totalSlots W) :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d _)⟩

def suffixIdx {k N d M : Nat} (W : WordSystem k N d M) (c : Fin M)
    (p : Nat) (hp : p ≤ (W.word c).length) : Fin (totalSlots W) :=
  ⟨d + slotOffsets W c.val (Nat.le_of_lt c.isLt) + p, by
    have h1 : slotOffsets W (c.val + 1) c.isLt ≤ slotOffsets W M (Nat.le_refl M) :=
      slotOffsets_mono W c.isLt (Nat.le_refl M)
    dsimp only [slotOffsets] at h1
    have heq : (⟨c.val, c.isLt⟩ : Fin M) = c := rfl
    rw [heq] at h1
    dsimp only [totalSlots]
    omega⟩

/-- Local validity of a single state `s : Fin (totalSlots W) → Fin N`. -/
def stateLocalOk {k N d M : Nat} (W : WordSystem k N d M)
    (s : Fin (totalSlots W) → Fin N) : Bool :=
  finAll M fun c =>
    decide (s (suffixIdx W c (W.word c).length (Nat.le_refl _)) = s (trackIdx W (W.dst c))) &&
    W.ok c (s (trackIdx W (W.src c))) (s (suffixIdx W c 0 (Nat.zero_le _)))

/-- Propagation compatibility between states `s₁` and `s₂` along generator `j : Fin k`. -/
def stateStepOk {k N d M : Nat} (W : WordSystem k N d M) (j : Fin k)
    (s₁ s₂ : Fin (totalSlots W) → Fin N) : Bool :=
  finAll M fun c =>
    finAll (W.word c).length fun p =>
      if (W.word c)[p.val]'p.isLt == j then
        decide (s₁ (suffixIdx W c p.val (Nat.le_of_lt p.isLt)) =
                s₂ (suffixIdx W c (p.val + 1) p.isLt))
      else true

/-- Compile a `WordSystem` into a `DominoInstance k`. -/
def compileWordSystem {k N d M : Nat} (W : WordSystem k N d M) : DominoInstance k :=
  let tiles := (allFinFuns N (totalSlots W)).filter (stateLocalOk W)
  { numTiles := tiles.length
    compat := fun j a b =>
      stateStepOk W j (tiles[a.val]'a.isLt) (tiles[b.val]'b.isLt) }

def buildSlot {k N d M : Nat} (G : FGGenGroup k) (W : WordSystem k N d M)
    (col : G.Carrier → Fin d → Fin N) :
    (m : Nat) → (hm : m ≤ M) → (g : G.Carrier) → (idx : Nat) →
    d ≤ idx → idx < d + slotOffsets W m hm → Fin N
  | 0, _, _, idx, hge, hlt => by dsimp only [slotOffsets] at hlt; omega
  | m + 1, hm, g, idx, hge, hlt =>
    let base := d + slotOffsets W m (Nat.le_of_succ_le hm)
    if _ : base ≤ idx then
      col (G.mul g (evalWord G ((W.word ⟨m, hm⟩).drop (idx - base)))) (W.dst ⟨m, hm⟩)
    else
      buildSlot G W col m (Nat.le_of_succ_le hm) g idx hge (by omega)

theorem compileWordSystem_iff {k N d M : Nat} (G : FGGenGroup k) (W : WordSystem k N d M) :
    (∃ col : G.Carrier → Fin d → Fin N, W.Valid G col) ↔
    Tileable G (compileWordSystem W) := by
  let tiles := (allFinFuns N (totalSlots W)).filter (stateLocalOk W)
  constructor
  · rintro ⟨col, hcol⟩
    have hmk : ∃ s : G.Carrier → (Fin (totalSlots W) → Fin N),
        (∀ g r, s g (trackIdx W r) = col g r) ∧
        (∀ g c p (hp : p ≤ (W.word c).length),
          s g (suffixIdx W c p hp) = col (G.mul g (evalWord G ((W.word c).drop p))) (W.dst c)) := by
      have hbuild_eq : ∀ (m : Nat) (hm : m ≤ M) (g : G.Carrier) (c : Fin M)
          (hc : c.val < m) (p : Nat) (hp : p ≤ (W.word c).length)
          (hge : d ≤ (suffixIdx W c p hp).val)
          (hlt : (suffixIdx W c p hp).val < d + slotOffsets W m hm),
          buildSlot G W col m hm g (suffixIdx W c p hp).val hge hlt =
          col (G.mul g (evalWord G ((W.word c).drop p))) (W.dst c) := by
        intro m
        induction m with
        | zero => intro _ _ _ hc; omega
        | succ m' ih =>
          intro hm g c hc p hp hge hlt
          dsimp only [buildSlot]
          by_cases hcm : c.val = m'
          · have hbase : d + slotOffsets W m' (Nat.le_of_succ_le hm) ≤ (suffixIdx W c p hp).val := by
              dsimp only [suffixIdx]; subst hcm; omega
            rw [dif_pos hbase]
            have hsub : (suffixIdx W c p hp).val - (d + slotOffsets W m' (Nat.le_of_succ_le hm)) = p := by
              dsimp only [suffixIdx]; subst hcm; omega
            rw [hsub]
            have hceq : (⟨m', hm⟩ : Fin M) = c := Fin.ext hcm.symm
            rw [hceq]
          · have hltm : c.val < m' := by omega
            have hnot : ¬ (d + slotOffsets W m' (Nat.le_of_succ_le hm) ≤ (suffixIdx W c p hp).val) := by
              dsimp only [suffixIdx]
              have hmono : slotOffsets W (c.val + 1) c.isLt ≤ slotOffsets W m' (Nat.le_of_succ_le hm) :=
                slotOffsets_mono W hltm (Nat.le_of_succ_le hm)
              dsimp only [slotOffsets] at hmono
              have heq : (⟨c.val, c.isLt⟩ : Fin M) = c := rfl
              rw [heq] at hmono
              omega
            rw [dif_neg hnot]
            exact ih (Nat.le_of_succ_le hm) g c hltm p hp hge (by omega)
      refine ⟨fun g idx =>
        if h : idx.val < d then col g ⟨idx.val, h⟩
        else buildSlot G W col M (Nat.le_refl M) g idx.val (Nat.le_of_not_lt h) idx.isLt, ?_, ?_⟩
      · intro g r
        dsimp only [trackIdx]
        rw [dif_pos r.isLt]
      · intro g c p hp
        dsimp only
        have hnot : ¬ ((suffixIdx W c p hp).val < d) := by dsimp only [suffixIdx]; omega
        rw [dif_neg hnot]
        exact hbuild_eq M (Nat.le_refl M) g c c.isLt p hp _ _
    rcases hmk with ⟨s, hs_track, hs_suf⟩
    have hs_ok : ∀ g, stateLocalOk W (s g) = true := by
      intro g
      rw [stateLocalOk, finAll_eq_true]
      intro c
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rw [hs_suf, hs_track, evalWord_drop_end, G.mul_one]
      · rw [hs_track, hs_suf, List.drop_zero]
        exact hcol g c
    have hs_mem : ∀ g, s g ∈ tiles := fun g =>
      List.mem_filter.mpr ⟨mem_allFinFuns N (s g), hs_ok g⟩
    have hex_idx : ∀ g, ∃ i : Fin tiles.length, tiles[i.val]'i.isLt = s g := fun g => by
      rcases List.mem_iff_getElem.mp (hs_mem g) with ⟨idx, hidx, heq⟩
      exact ⟨⟨idx, hidx⟩, heq⟩
    let cG : G.Carrier → Fin (compileWordSystem W).numTiles := fun g =>
      Classical.choose (hex_idx g)
    refine ⟨cG, fun g j => ?_⟩
    dsimp only [compileWordSystem]
    have h1 : tiles[(cG g).val]'(cG g).isLt = s g := Classical.choose_spec (hex_idx g)
    have h2 : tiles[(cG (G.mul g (G.gen j))).val]'(cG (G.mul g (G.gen j))).isLt = s (G.mul g (G.gen j)) :=
      Classical.choose_spec (hex_idx (G.mul g (G.gen j)))
    change stateStepOk W j (tiles[(cG g).val]'(cG g).isLt)
      (tiles[(cG (G.mul g (G.gen j))).val]'(cG (G.mul g (G.gen j))).isLt) = true
    rw [h1, h2, stateStepOk, finAll_eq_true]
    intro c
    rw [finAll_eq_true]
    intro p
    split
    · rename_i heq
      have hj : (W.word c)[p.val]'p.isLt = j := beq_iff_eq.mp heq
      rw [decide_eq_true_eq, hs_suf, hs_suf, evalWord_drop_step G (W.word c) p.val p.isLt, hj, G.mul_assoc]
    · rfl
  · rintro ⟨cG, hcG⟩
    let s : G.Carrier → (Fin (totalSlots W) → Fin N) := fun g => tiles[(cG g).val]'(cG g).isLt
    have hs_ok : ∀ g, stateLocalOk W (s g) = true := fun g =>
      (List.mem_filter.mp (List.getElem_mem (cG g).isLt)).2
    have hs_step : ∀ g j, stateStepOk W j (s g) (s (G.mul g (G.gen j))) = true := fun g j =>
      hcG g j
    have hprop : ∀ (c : Fin M) (rem : Nat) (p : Nat) (hp : p ≤ (W.word c).length)
        (hrem : (W.word c).length - p = rem) (g : G.Carrier),
        s g (suffixIdx W c p hp) =
        s (G.mul g (evalWord G ((W.word c).drop p))) (trackIdx W (W.dst c)) := by
      intro c rem
      induction rem with
      | zero =>
        intro p hp hrem g
        have hpeq : p = (W.word c).length := by omega
        subst hpeq
        rw [evalWord_drop_end, G.mul_one]
        have hloc := (finAll_eq_true.mp (hs_ok g)) c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
        exact hloc.1
      | succ rem' ih =>
        intro p hp hrem g
        have hplt : p < (W.word c).length := by omega
        let j := (W.word c)[p]'hplt
        have hst := (finAll_eq_true.mp ((finAll_eq_true.mp (hs_step g j)) c)) ⟨p, hplt⟩
        have hbeq : ((W.word c)[p]'hplt == j) = true := beq_iff_eq.mpr rfl
        simp only [hbeq, ite_true, decide_eq_true_eq] at hst
        rw [hst, ih (p + 1) hplt (by omega) (G.mul g (G.gen j))]
        rw [evalWord_drop_step G (W.word c) p hplt, G.mul_assoc]
    refine ⟨fun g r => s g (trackIdx W r), fun g c => ?_⟩
    have hloc := (finAll_eq_true.mp (hs_ok g)) c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
    have h0 := hprop c (W.word c).length 0 (Nat.zero_le _) (Nat.sub_zero _) g
    rw [List.drop_zero] at h0
    dsimp only
    rw [← h0]
    exact hloc.2

/-! ## Section 3: Part 2 — Subgroup Transfer (`DP(H) ≤ₘ DP(G)`) -/

theorem part2 {kH kG : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG)
    (T : SubgroupTransversal H G) :
    ∃ reduce : DominoInstance kH → DominoInstance kG,
      ∀ D : DominoInstance kH, Tileable H D ↔ Tileable G (reduce D) := by
  refine ⟨fun D => compileWordSystem
    { src := fun _ => ⟨0, Nat.zero_lt_one⟩
      dst := fun _ => ⟨0, Nat.zero_lt_one⟩
      word := T.genWord
      ok := fun i a b => D.compat i a b }, fun D => ?_⟩
  rw [← compileWordSystem_iff G]
  constructor
  · rintro ⟨cH, hcH⟩
    refine ⟨fun g _ => cH (T.proj g), fun g i => ?_⟩
    dsimp only
    rw [T.genWord_spec i, T.proj_mul_emb]
    exact hcH (T.proj g) i
  · rintro ⟨col, hcol⟩
    refine ⟨fun h => col (T.emb h) ⟨0, Nat.zero_lt_one⟩, fun h i => ?_⟩
    have h1 := hcol (T.emb h) i
    dsimp only at h1
    rw [T.genWord_spec i, ← T.emb_mul] at h1
    exact h1

/-! ## Section 4: Part 3 — Finite-Index Equivalence (`DP(G) ≤ₘ DP(H)`) -/

theorem part3 {kH kG d : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG)
    (F : FiniteIndexDecomp H G d) :
    ∃ reduce : DominoInstance kG → DominoInstance kH,
      ∀ D : DominoInstance kG, Tileable G D ↔ Tileable H (reduce D) := by
  let pairToFin : Fin d × Fin kG → Fin (d * kG) := fun ⟨r, i⟩ =>
    ⟨r.val * kG + i.val, by
      have h1 : (r.val + 1) * kG ≤ d * kG := Nat.mul_le_mul_right kG r.isLt
      have h2 : r.val * kG + kG = (r.val + 1) * kG := by rw [Nat.succ_mul]
      omega⟩
  let finToPair : Fin (d * kG) → Fin d × Fin kG := fun idx =>
    if hk : 0 < kG then
      (⟨idx.val / kG, (Nat.div_lt_iff_lt_mul hk).mpr idx.isLt⟩,
       ⟨idx.val % kG, Nat.mod_lt idx.val hk⟩)
    else
      False.elim (by
        have h0 : d * kG = 0 := by rw [Nat.eq_zero_of_not_pos hk, Nat.mul_zero]
        have hlt := idx.isLt
        omega)
  refine ⟨fun D => compileWordSystem
    { src := fun idx => (finToPair idx).1
      dst := fun idx => F.coset (G.mul (F.rep (finToPair idx).1) (G.gen (finToPair idx).2))
      word := fun idx => F.schreierWord (finToPair idx).1 (finToPair idx).2
      ok := fun idx a b => D.compat (finToPair idx).2 a b }, fun D => ?_⟩
  rw [← compileWordSystem_iff H]
  constructor
  · rintro ⟨cG, hcG⟩
    refine ⟨fun h r => cG (G.mul (F.emb h) (F.rep r)), fun h idx => ?_⟩
    dsimp only
    let r := (finToPair idx).1
    let i := (finToPair idx).2
    have hmul : G.mul (F.emb (H.mul h (evalWord H (F.schreierWord r i))))
        (F.rep (F.coset (G.mul (F.rep r) (G.gen i)))) =
        G.mul (G.mul (F.emb h) (F.rep r)) (G.gen i) := by
      rw [F.emb_mul, G.mul_assoc, F.schreierWord_spec r i, F.decomp, ← G.mul_assoc]
    rw [hmul]
    exact hcG (G.mul (F.emb h) (F.rep r)) i
  · rintro ⟨col, hcol⟩
    refine ⟨fun g => col (F.hpart g) (F.coset g), fun g i => ?_⟩
    have hkG : 0 < kG := Nat.zero_lt_of_lt i.isLt
    let idx := pairToFin (F.coset g, i)
    have hpair : finToPair idx = (F.coset g, i) := by
      dsimp only [finToPair, idx, pairToFin]
      rw [dif_pos hkG]
      ext
      · dsimp only
        rw [Nat.mul_comm _ kG, Nat.mul_add_div hkG, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      · dsimp only
        rw [Nat.mul_comm _ kG, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have h1 := hcol (F.hpart g) idx
    dsimp only at h1
    rw [hpair] at h1
    dsimp only at h1
    have hdecomp : G.mul g (G.gen i) =
        G.mul (F.emb (F.hpart g)) (G.mul (F.rep (F.coset g)) (G.gen i)) := by
      rw [← G.mul_assoc, F.decomp]
    have hhpart : F.hpart (G.mul g (G.gen i)) =
        H.mul (F.hpart g) (evalWord H (F.schreierWord (F.coset g) i)) := by
      rw [hdecomp, F.hpart_mul, F.schreierWord_spec]
    have hcoset : F.coset (G.mul g (G.gen i)) =
        F.coset (G.mul (F.rep (F.coset g)) (G.gen i)) := by
      rw [hdecomp, F.coset_mul]
    dsimp only
    rw [hhpart, hcoset]
    exact h1

/-! ## Section 5: Part 4 — Concrete Genus-2 Surface Group `Σ₂` and Index-`n` Coverings -/

theorem invSurfGen_inv (i : Fin 8) : invSurfGen (invSurfGen i) = i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

def surf2InvWord (w : List (Fin 8)) : List (Fin 8) :=
  w.reverse.map invSurfGen

theorem surf2Step_append_left (p : List (Fin 8)) {u v : List (Fin 8)} (h : Surf2Step u v) :
    Surf2Step (p ++ u) (p ++ v) := by
  cases h with
  | cancel a b i =>
    have h1 : p ++ (a ++ [i, invSurfGen i] ++ b) = (p ++ a) ++ [i, invSurfGen i] ++ b := by
      simp [List.append_assoc]
    have h2 : p ++ (a ++ b) = (p ++ a) ++ b := by simp [List.append_assoc]
    rw [h1, h2]; exact Surf2Step.cancel (p ++ a) b i
  | relator a b =>
    have h1 : p ++ (a ++ surf2Relator ++ b) = (p ++ a) ++ surf2Relator ++ b := by
      simp [List.append_assoc]
    have h2 : p ++ (a ++ b) = (p ++ a) ++ b := by simp [List.append_assoc]
    rw [h1, h2]; exact Surf2Step.relator (p ++ a) b

theorem surf2Step_append_right (q : List (Fin 8)) {u v : List (Fin 8)} (h : Surf2Step u v) :
    Surf2Step (u ++ q) (v ++ q) := by
  cases h with
  | cancel a b i =>
    have h1 : a ++ [i, invSurfGen i] ++ b ++ q = a ++ [i, invSurfGen i] ++ (b ++ q) := by
      simp [List.append_assoc]
    have h2 : a ++ b ++ q = a ++ (b ++ q) := by simp [List.append_assoc]
    rw [h1, h2]; exact Surf2Step.cancel a (b ++ q) i
  | relator a b =>
    have h1 : a ++ surf2Relator ++ b ++ q = a ++ surf2Relator ++ (b ++ q) := by
      simp [List.append_assoc]
    have h2 : a ++ b ++ q = a ++ (b ++ q) := by simp [List.append_assoc]
    rw [h1, h2]; exact Surf2Step.relator a (b ++ q)

theorem surf2Eq_append_left (p : List (Fin 8)) {u v : List (Fin 8)} (h : Surf2Eq u v) :
    Surf2Eq (p ++ u) (p ++ v) := by
  induction h with
  | refl w => exact Surf2Eq.refl _
  | step hs => exact Surf2Eq.step (surf2Step_append_left p hs)
  | symm _ ih => exact Surf2Eq.symm ih
  | trans _ _ ih1 ih2 => exact Surf2Eq.trans ih1 ih2

theorem surf2Eq_append_right (q : List (Fin 8)) {u v : List (Fin 8)} (h : Surf2Eq u v) :
    Surf2Eq (u ++ q) (v ++ q) := by
  induction h with
  | refl w => exact Surf2Eq.refl _
  | step hs => exact Surf2Eq.step (surf2Step_append_right q hs)
  | symm _ ih => exact Surf2Eq.symm ih
  | trans _ _ ih1 ih2 => exact Surf2Eq.trans ih1 ih2

theorem surf2Eq_inv_left (w : List (Fin 8)) : Surf2Eq (surf2InvWord w ++ w) [] := by
  induction w with
  | nil => exact Surf2Eq.refl []
  | cons a rest ih =>
    have h1 : surf2InvWord (a :: rest) ++ (a :: rest) =
        surf2InvWord rest ++ [invSurfGen a, invSurfGen (invSurfGen a)] ++ rest := by
      simp [surf2InvWord, invSurfGen_inv, List.append_assoc]
    rw [h1]
    exact Surf2Eq.trans (Surf2Eq.step (Surf2Step.cancel (surf2InvWord rest) rest (invSurfGen a))) ih

theorem surf2Eq_inv_right (w : List (Fin 8)) : Surf2Eq (w ++ surf2InvWord w) [] := by
  induction w with
  | nil => exact Surf2Eq.refl []
  | cons a rest ih =>
    have h1 : (a :: rest) ++ surf2InvWord (a :: rest) =
        [a] ++ (rest ++ surf2InvWord rest) ++ [invSurfGen a] := by
      simp [surf2InvWord, List.append_assoc]
    rw [h1]
    have h2 : Surf2Eq ([a] ++ (rest ++ surf2InvWord rest) ++ [invSurfGen a])
        ([a] ++ [] ++ [invSurfGen a]) :=
      surf2Eq_append_right [invSurfGen a] (surf2Eq_append_left [a] ih)
    have h3 : [a] ++ [] ++ [invSurfGen a] = [] ++ [a, invSurfGen a] ++ [] := rfl
    rw [h3] at h2
    exact Surf2Eq.trans h2 (Surf2Eq.step (Surf2Step.cancel [] [] a))

theorem surf2Eq_inv_congr {u v : List (Fin 8)} (h : Surf2Eq u v) :
    Surf2Eq (surf2InvWord u) (surf2InvWord v) := by
  have h1 : Surf2Eq (surf2InvWord u) (surf2InvWord u ++ (v ++ surf2InvWord v)) := by
    have := surf2Eq_append_left (surf2InvWord u) (Surf2Eq.symm (surf2Eq_inv_right v))
    rw [List.append_nil] at this; exact this
  have h2 : Surf2Eq (surf2InvWord u ++ (v ++ surf2InvWord v))
      ((surf2InvWord u ++ u) ++ surf2InvWord v) := by
    rw [← List.append_assoc]
    exact surf2Eq_append_right (surf2InvWord v) (surf2Eq_append_left (surf2InvWord u) (Surf2Eq.symm h))
  have h3 : Surf2Eq ((surf2InvWord u ++ u) ++ surf2InvWord v) (surf2InvWord v) := by
    have := surf2Eq_append_right (surf2InvWord v) (surf2Eq_inv_left u)
    rw [List.nil_append] at this; exact this
  exact Surf2Eq.trans h1 (Surf2Eq.trans h2 h3)

def surf2Mul (a b : SurfaceGroup2) : SurfaceGroup2 :=
  Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk Surf2Eq (u ++ v))
      (fun _ _ h => Quot.sound (surf2Eq_append_left u h)) b)
    (fun _ _ h => by
      induction b using Quot.ind with | _ v =>
      exact Quot.sound (surf2Eq_append_right v h))
    a

def surf2Inv : SurfaceGroup2 → SurfaceGroup2 :=
  Quot.lift (fun u => Quot.mk Surf2Eq (surf2InvWord u))
    (fun _ _ h => Quot.sound (surf2Eq_inv_congr h))

def surf2Group : FGGenGroup 8 where
  Carrier := SurfaceGroup2
  mul := surf2Mul
  one := Quot.mk Surf2Eq []
  inv := surf2Inv
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    induction c using Quot.ind with | _ w =>
    change Quot.mk Surf2Eq ((u ++ v) ++ w) = Quot.mk Surf2Eq (u ++ (v ++ w))
    rw [List.append_assoc]
  one_mul := fun a => by
    induction a using Quot.ind with | _ u => rfl
  mul_one := fun a => by
    induction a using Quot.ind with | _ u =>
    change Quot.mk Surf2Eq (u ++ []) = Quot.mk Surf2Eq u
    rw [List.append_nil]
  inv_mul := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (surf2Eq_inv_left u)
  mul_inv := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (surf2Eq_inv_right u)
  gen := fun i => Quot.mk Surf2Eq [i]

def surf2PhiGen (i : Fin 8) : Int :=
  match i.val with
  | 0 => 1
  | 1 => -1
  | _ => 0

def surf2PhiWord : List (Fin 8) → Int
  | [] => 0
  | i :: rest => surf2PhiGen i + surf2PhiWord rest

theorem surf2PhiWord_append (u v : List (Fin 8)) :
    surf2PhiWord (u ++ v) = surf2PhiWord u + surf2PhiWord v := by
  induction u with
  | nil => simp [surf2PhiWord]
  | cons a rest ih => simp [surf2PhiWord, ih, Int.add_assoc]

theorem surf2PhiGen_cancel (i : Fin 8) : surf2PhiGen i + surf2PhiGen (invSurfGen i) = 0 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem surf2PhiWord_congr {u v : List (Fin 8)} (h : Surf2Eq u v) :
    surf2PhiWord u = surf2PhiWord v := by
  induction h with
  | refl _ => rfl
  | step hs =>
    cases hs with
    | cancel a b i =>
      simp only [surf2PhiWord_append, surf2PhiWord, Int.add_zero]
      rw [surf2PhiGen_cancel i, Int.add_zero]
    | relator a b =>
      simp only [surf2PhiWord_append]
      have hr : surf2PhiWord surf2Relator = 0 := rfl
      rw [hr, Int.add_zero]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def surf2Phi : SurfaceGroup2 → Int :=
  Quot.lift surf2PhiWord (fun _ _ h => surf2PhiWord_congr h)

theorem evalWord_surf2Group (w : List (Fin 8)) :
    evalWord surf2Group w = Quot.mk Surf2Eq w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [evalWord, ih]
    rfl

theorem surf2Group_isSurfaceGroup2 : isSurfaceGroup2 surf2Group := by
  refine ⟨rfl, ?_, ?_, surf2Phi, rfl, ?_, rfl, rfl, ?_⟩
  · rw [evalWord_surf2Group]
    have h := Surf2Step.relator [] []
    simp only [List.nil_append, List.append_nil] at h
    exact Quot.sound (Surf2Eq.step h)
  · intro i
    have h := Surf2Step.cancel [] [] i
    simp only [List.nil_append, List.append_nil] at h
    exact Quot.sound (Surf2Eq.step h)
  · intro x y
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    exact surf2PhiWord_append u v
  · intro i hi
    match i, hi with
    | ⟨0, _⟩, h | ⟨1, _⟩, h => simp at h
    | ⟨2, _⟩, _ | ⟨3, _⟩, _ | ⟨4, _⟩, _ | ⟨5, _⟩, _ | ⟨6, _⟩, _ | ⟨7, _⟩, _ => rfl

/-- Index-`n` unramified covering subgroup `Kₙ = ker(φ mod n) ≤ Σ₂`. -/
theorem surf2Phi_mul (x y : SurfaceGroup2) :
    surf2Phi (surf2Group.mul x y) = surf2Phi x + surf2Phi y := by
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  exact surf2PhiWord_append u v

theorem surf2Phi_inv (g : SurfaceGroup2) : surf2Phi (surf2Group.inv g) = -surf2Phi g := by
  have h1 : surf2Phi (surf2Group.mul (surf2Group.inv g) g) = 0 := by
    rw [surf2Group.inv_mul g]; rfl
  have h2 := surf2Phi_mul (surf2Group.inv g) g
  omega

def surf2Rep (n : Nat) (r : Fin n) : SurfaceGroup2 :=
  Quot.mk Surf2Eq (List.replicate r.val ⟨0, by omega⟩)

theorem surf2Phi_rep (n : Nat) (r : Fin n) : surf2Phi (surf2Rep n r) = (r.val : Int) := by
  dsimp only [surf2Rep, surf2Phi]
  induction r.val with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, surf2PhiWord, surf2PhiGen]
    omega

theorem surf2Inv_rep (n : Nat) (r : Fin n) :
    surf2Group.inv (surf2Rep n r) = Quot.mk Surf2Eq (List.replicate r.val ⟨1, by omega⟩) := by
  dsimp only [surf2Rep, surf2Group, surf2Inv, surf2InvWord]
  rw [List.reverse_replicate, List.map_replicate]
  rfl

def surf2Coset (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) : Fin n :=
  ⟨(surf2Phi g % (n : Int)).toNat, by
    have h0 : 0 ≤ surf2Phi g % (n : Int) := Int.emod_nonneg _ (by omega)
    have hlt : surf2Phi g % (n : Int) < (n : Int) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem surf2Coset_val (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) :
    ((surf2Coset n hn g).val : Int) = surf2Phi g % (n : Int) := by
  dsimp only [surf2Coset]
  have h0 : 0 ≤ surf2Phi g % (n : Int) := Int.emod_nonneg _ (by omega)
  omega

abbrev surf2CoverCarrier (n : Nat) : Type :=
  { g : SurfaceGroup2 // surf2Phi g % (n : Int) = 0 }

theorem int_emod_add_eq_zero {a b m : Int} (ha : a % m = 0) (hb : b % m = 0) :
    (a + b) % m = 0 := by
  rw [Int.add_emod, ha, hb, Int.zero_add, Int.zero_emod]

theorem int_emod_neg_eq_zero {a m : Int} (ha : a % m = 0) : (-a) % m = 0 := by
  rcases Int.dvd_of_emod_eq_zero ha with ⟨k, rfl⟩
  exact Int.emod_eq_zero_of_dvd ⟨-k, by rw [Int.mul_neg]⟩

theorem int_emod_add_left_zero {a b m : Int} (ha : a % m = 0) : (a + b) % m = b % m := by
  rw [Int.add_emod, ha, Int.zero_add, Int.emod_emod]

theorem int_emod_add_right_zero {a b m : Int} (hb : b % m = 0) : (a + b) % m = a % m := by
  rw [Int.add_emod, hb, Int.add_zero, Int.emod_emod]

theorem int_emod_sub_emod (a m : Int) : (a + -(a % m)) % m = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]

theorem surf2Hpart_mem (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) :
    surf2Phi (surf2Group.mul g (surf2Group.inv (surf2Rep n (surf2Coset n hn g)))) % (n : Int) = 0 := by
  have h1 := surf2Phi_mul g (surf2Group.inv (surf2Rep n (surf2Coset n hn g)))
  rw [h1, surf2Phi_inv, surf2Phi_rep, surf2Coset_val]
  exact int_emod_sub_emod _ _

theorem surf2Proj_mem (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) :
    surf2Phi (surf2Group.mul (surf2Group.inv (surf2Rep n (surf2Coset n hn g))) g) % (n : Int) = 0 := by
  have h1 := surf2Phi_mul (surf2Group.inv (surf2Rep n (surf2Coset n hn g))) g
  rw [h1, surf2Phi_inv, surf2Phi_rep, surf2Coset_val, Int.add_comm]
  exact int_emod_sub_emod _ _

def surf2Hpart (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) : surf2CoverCarrier n :=
  ⟨surf2Group.mul g (surf2Group.inv (surf2Rep n (surf2Coset n hn g))), surf2Hpart_mem n hn g⟩

def surf2Proj (n : Nat) (hn : 0 < n) (g : SurfaceGroup2) : surf2CoverCarrier n :=
  ⟨surf2Group.mul (surf2Group.inv (surf2Rep n (surf2Coset n hn g))) g, surf2Proj_mem n hn g⟩

def surf2CoverGroup (n : Nat) (hn : 0 < n) : FGGenGroup (n * 8) where
  Carrier := surf2CoverCarrier n
  mul := fun a b => ⟨surf2Group.mul a.val b.val, by
    rw [surf2Phi_mul]; exact int_emod_add_eq_zero a.property b.property⟩
  one := ⟨surf2Group.one, by change (0 : Int) % (n : Int) = 0; exact Int.zero_emod _⟩
  inv := fun a => ⟨surf2Group.inv a.val, by
    rw [surf2Phi_inv]; exact int_emod_neg_eq_zero a.property⟩
  mul_assoc := fun a b c => Subtype.ext (surf2Group.mul_assoc a.val b.val c.val)
  one_mul := fun a => Subtype.ext (surf2Group.one_mul a.val)
  mul_one := fun a => Subtype.ext (surf2Group.mul_one a.val)
  inv_mul := fun a => Subtype.ext (surf2Group.inv_mul a.val)
  mul_inv := fun a => Subtype.ext (surf2Group.mul_inv a.val)
  gen := fun idx =>
    let r : Fin n := ⟨idx.val / 8, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt⟩
    let i : Fin 8 := ⟨idx.val % 8, Nat.mod_lt idx.val (by omega)⟩
    surf2Hpart n hn (surf2Group.mul (surf2Rep n r) (surf2Group.gen i))

def surf2CoverTransversal (n : Nat) (hn : 0 < n) :
    SubgroupTransversal (surf2CoverGroup n hn) surf2Group where
  emb := Subtype.val
  emb_one := rfl
  emb_mul := fun _ _ => rfl
  proj := surf2Proj n hn
  proj_mul_emb := fun g h => by
    apply Subtype.ext
    dsimp only [surf2Proj, surf2CoverGroup]
    have hcos : surf2Coset n hn (surf2Group.mul g h.val) = surf2Coset n hn g := by
      apply Fin.ext
      have h1 := surf2Coset_val n hn (surf2Group.mul g h.val)
      have h2 := surf2Coset_val n hn g
      rw [surf2Phi_mul g h.val, int_emod_add_right_zero h.property] at h1
      omega
    rw [hcos]
    exact (surf2Group.mul_assoc _ _ _).symm
  genWord := fun idx =>
    let r : Fin n := ⟨idx.val / 8, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt⟩
    let i : Fin 8 := ⟨idx.val % 8, Nat.mod_lt idx.val (by omega)⟩
    let s := surf2Coset n hn (surf2Group.mul (surf2Rep n r) (surf2Group.gen i))
    List.replicate r.val (⟨0, by omega⟩ : Fin 8) ++ [i] ++ List.replicate s.val (⟨1, by omega⟩ : Fin 8)
  genWord_spec := fun idx => by
    rw [evalWord_surf2Group]
    dsimp only [surf2CoverGroup, surf2Hpart]
    rw [surf2Inv_rep]
    dsimp only [surf2Rep, surf2Group, surf2Mul]

def surf2CoverDecomp (n : Nat) (hn : 0 < n) :
    FiniteIndexDecomp (surf2CoverGroup n hn) surf2Group n where
  hd := hn
  emb := Subtype.val
  emb_one := rfl
  emb_mul := fun _ _ => rfl
  coset := surf2Coset n hn
  hpart := surf2Hpart n hn
  rep := surf2Rep n
  decomp := fun g => by
    dsimp only [surf2Hpart]
    exact (surf2Group.mul_assoc _ _ _).trans (by rw [surf2Group.inv_mul (surf2Rep n (surf2Coset n hn g)), surf2Group.mul_one])
  coset_mul := fun h g => by
    apply Fin.ext
    have h1 := surf2Coset_val n hn (surf2Group.mul h.val g)
    have h2 := surf2Coset_val n hn g
    rw [surf2Phi_mul h.val g, int_emod_add_left_zero h.property] at h1
    omega
  hpart_mul := fun h g => by
    apply Subtype.ext
    dsimp only [surf2Hpart, surf2CoverGroup]
    have hcos : surf2Coset n hn (surf2Group.mul h.val g) = surf2Coset n hn g := by
      apply Fin.ext
      have h1 := surf2Coset_val n hn (surf2Group.mul h.val g)
      have h2 := surf2Coset_val n hn g
      rw [surf2Phi_mul h.val g, int_emod_add_left_zero h.property] at h1
      omega
    rw [hcos]
    exact surf2Group.mul_assoc _ _ _
  schreierWord := fun r i =>
    [⟨r.val * 8 + i.val, by
      have h1 : (r.val + 1) * 8 ≤ n * 8 := Nat.mul_le_mul_right 8 r.isLt
      omega⟩]
  schreierWord_spec := fun r i => by
    simp only [evalWord, (surf2CoverGroup n hn).mul_one]
    dsimp only [surf2CoverGroup]
    have hdiv : (r.val * 8 + i.val) / 8 = r.val := by omega
    have hmod : (r.val * 8 + i.val) % 8 = i.val := by omega
    congr 2
    · congr 1; exact Fin.ext hdiv
    · congr 1; exact Fin.ext hmod

theorem part4 :
    ∃ G : FGGenGroup 8, isSurfaceGroup2 G ∧
      ∀ (n : Nat), 0 < n →
        ∃ (kH : Nat) (H : FGGenGroup kH),
          Nonempty (SubgroupTransversal H G) ∧
          Nonempty (FiniteIndexDecomp H G n) ∧
          (∃ r₁ : DominoInstance kH → DominoInstance 8,
            ∀ D, Tileable H D ↔ Tileable G (r₁ D)) ∧
          (∃ r₂ : DominoInstance 8 → DominoInstance kH,
            ∀ D, Tileable G D ↔ Tileable H (r₂ D)) := by
  refine ⟨surf2Group, surf2Group_isSurfaceGroup2, fun n hn => ?_⟩
  let H := surf2CoverGroup n hn
  let T := surf2CoverTransversal n hn
  let F := surf2CoverDecomp n hn
  exact ⟨n * 8, H, ⟨T⟩, ⟨F⟩, part2 H surf2Group T, part3 H surf2Group F⟩

/-! ## Section 6: Part 5 — Concrete Free Group `F₂` and Decidability of `DP(F₂)` -/

theorem invFreeGen_inv (i : Fin 4) : invFreeGen (invFreeGen i) = i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem reduceCons_isReduced (x : Fin 4) :
    ∀ {w : List (Fin 4)}, IsReduced w → IsReduced (reduceCons x w)
  | [], _ => trivial
  | y :: rest, hw => by
    dsimp only [reduceCons]
    split
    · cases rest with
      | nil => trivial
      | cons z rest' => exact hw.2
    · exact ⟨‹_›, hw⟩

theorem reduceWord_isReduced : ∀ (w : List (Fin 4)), IsReduced (reduceWord w)
  | [] => trivial
  | x :: rest => reduceCons_isReduced x (reduceWord_isReduced rest)

theorem reduceWord_of_isReduced : ∀ {w : List (Fin 4)}, IsReduced w → reduceWord w = w
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hw => by
    rw [reduceWord, reduceWord_of_isReduced hw.2, reduceCons, if_neg hw.1]

theorem reduceCons_cancel (x : Fin 4) :
    ∀ {w : List (Fin 4)}, IsReduced w → reduceCons (invFreeGen x) (reduceCons x w) = w
  | [], _ => by simp [reduceCons, invFreeGen_inv]
  | y :: rest, hw => by
    by_cases h : invFreeGen x = y
    · subst h
      rw [reduceCons, if_pos rfl]
      cases rest with
      | nil => rfl
      | cons z rest' =>
        rw [reduceCons, if_neg hw.1]
    · rw [reduceCons, if_neg h, reduceCons, if_pos (invFreeGen_inv x)]

theorem reduceWord_append (u v : List (Fin 4)) :
    reduceWord (u ++ v) = reduceWord (u ++ reduceWord v) := by
  induction u with
  | nil => simp [reduceWord_of_isReduced (reduceWord_isReduced v)]
  | cons a rest ih => simp [reduceWord, ih]

theorem reduceWord_append_left (u v : List (Fin 4)) :
    reduceWord (u ++ v) = reduceWord (reduceWord u ++ v) := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, reduceWord]
    rw [ih]
    -- Show reduceCons a (reduceWord (w ++ v)) = reduceWord (reduceCons a w ++ v) for reduced w
    have hstep : ∀ (x : Fin 4) (w : List (Fin 4)), IsReduced w →
        reduceCons x (reduceWord (w ++ v)) = reduceWord (reduceCons x w ++ v) := by
      intro x w hw
      cases w with
      | nil => rfl
      | cons y rest' =>
        by_cases h : invFreeGen x = y
        · subst h
          rw [reduceCons, if_pos rfl]
          simp only [List.cons_append, reduceWord]
          have h1 := reduceCons_cancel (invFreeGen x) (reduceWord_isReduced (rest' ++ v))
          rw [invFreeGen_inv] at h1
          exact h1
        · rw [reduceCons, if_neg h]; rfl
    exact hstep a (reduceWord rest) (reduceWord_isReduced rest)

def free2InvWord (w : List (Fin 4)) : List (Fin 4) :=
  w.reverse.map invFreeGen

theorem getLast?_snoc {α : Type} (u : List α) (a : α) :
    (u ++ [a]).getLast? = some a := by
  induction u with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r' => simpa using ih

theorem free2InvWord_isReduced : ∀ {w : List (Fin 4)}, IsReduced w → IsReduced (free2InvWord w) := by
  intro w
  induction w with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro hw
    have h1 : free2InvWord (a :: rest) = free2InvWord rest ++ [invFreeGen a] := by
      simp [free2InvWord]
    rw [h1]
    have hpush : ∀ (u : List (Fin 4)) (z : Fin 4), IsReduced u →
        (∀ y, u.getLast? = some y → invFreeGen y ≠ z) → IsReduced (u ++ [z]) := by
      intro u z hu hlast
      induction u with
      | nil => trivial
      | cons b r ihr =>
        cases r with
        | nil =>
          exact ⟨hlast b rfl, trivial⟩
        | cons c r' =>
          exact ⟨hu.1, ihr hu.2 (fun y hy => hlast y hy)⟩
    cases rest with
    | nil => trivial
    | cons b rest' =>
      apply hpush _ _ (ih hw.2)
      intro y hy
      have hlast : (free2InvWord (b :: rest')).getLast? = some (invFreeGen b) := by
        have : free2InvWord (b :: rest') = free2InvWord rest' ++ [invFreeGen b] := by
          simp [free2InvWord]
        rw [this, getLast?_snoc]
      rw [hlast] at hy
      cases hy
      rw [invFreeGen_inv]
      exact fun h => hw.1 h.symm

theorem reduceWord_inv_left (w : List (Fin 4)) :
    reduceWord (free2InvWord w ++ w) = [] := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have h1 : free2InvWord (a :: rest) ++ (a :: rest) =
        free2InvWord rest ++ (invFreeGen a :: a :: rest) := by
      simp [free2InvWord, List.append_assoc]
    rw [h1, reduceWord_append]
    have h2 : reduceWord (invFreeGen a :: a :: rest) = reduceWord rest := by
      simp only [reduceWord]
      exact reduceCons_cancel a (reduceWord_isReduced rest)
    rw [h2, ← reduceWord_append, ih]

theorem reduceWord_inv_right (w : List (Fin 4)) :
    reduceWord (w ++ free2InvWord w) = [] := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have h1 : (a :: rest) ++ free2InvWord (a :: rest) =
        [a] ++ (rest ++ free2InvWord rest) ++ [invFreeGen a] := by
      simp [free2InvWord, List.append_assoc]
    rw [h1, reduceWord_append_left ([a] ++ (rest ++ free2InvWord rest)) [invFreeGen a]]
    rw [reduceWord_append [a] (rest ++ free2InvWord rest), ih]
    simp [reduceWord, reduceCons]

def freeGroup2 : FGGenGroup 4 where
  Carrier := FreeGroup2
  mul := fun u v => ⟨reduceWord (u.val ++ v.val), reduceWord_isReduced _⟩
  one := ⟨[], trivial⟩
  inv := fun u => ⟨free2InvWord u.val, free2InvWord_isReduced u.property⟩
  mul_assoc := fun a b c => by
    apply Subtype.ext
    dsimp only
    rw [← reduceWord_append_left, ← reduceWord_append, List.append_assoc]
  one_mul := fun a => Subtype.ext (reduceWord_of_isReduced a.property)
  mul_one := fun a => Subtype.ext (by
    dsimp only; rw [List.append_nil]; exact reduceWord_of_isReduced a.property)
  inv_mul := fun a => Subtype.ext (reduceWord_inv_left a.val)
  mul_inv := fun a => Subtype.ext (reduceWord_inv_right a.val)
  gen := fun i => ⟨[i], trivial⟩

theorem freeGroup2_spec : isFreeGroup2 freeGroup2 :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- Symmetric edge compatibility in `F₂`. -/
def edgeOk (D : DominoInstance 4) (i : Fin 4) (a b : Fin D.numTiles) : Bool :=
  D.compat i a b && D.compat (invFreeGen i) b a

/-- One pruning step for `DP(F₂)`. -/
def pruneStep (D : DominoInstance 4) (S : Fin D.numTiles → Bool) : Fin D.numTiles → Bool :=
  fun t => S t && finAll 4 (fun i => finAny D.numTiles (fun t' => S t' && edgeOk D i t t'))

def pruneIter (D : DominoInstance 4) : Nat → (Fin D.numTiles → Bool) → (Fin D.numTiles → Bool)
  | 0, S => S
  | n + 1, S => pruneIter D n (pruneStep D S)

def decideFree2 (D : DominoInstance 4) : Bool :=
  finAny D.numTiles (pruneIter D D.numTiles (fun _ => true))

theorem pruneStep_sub (D : DominoInstance 4) (S : Fin D.numTiles → Bool) (t : Fin D.numTiles) :
    pruneStep D S t = true → S t = true := by
  simp only [pruneStep, Bool.and_eq_true]
  exact And.left

theorem pruneStep_mono (D : DominoInstance 4) {S₁ S₂ : Fin D.numTiles → Bool}
    (h : ∀ t, S₁ t = true → S₂ t = true) (t : Fin D.numTiles) :
    pruneStep D S₁ t = true → pruneStep D S₂ t = true := by
  simp only [pruneStep, Bool.and_eq_true, finAll_eq_true, finAny_eq_true]
  rintro ⟨ht, hall⟩
  refine ⟨h t ht, fun i => ?_⟩
  rcases hall i with ⟨t', ht', hed⟩
  exact ⟨t', h t' ht', hed⟩

theorem pruneIter_succ_right (D : DominoInstance 4) (n : Nat) (S : Fin D.numTiles → Bool) :
    pruneIter D (n + 1) S = pruneStep D (pruneIter D n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n' ih => exact ih (pruneStep D S)

def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
    countTrue n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem countTrue_le : ∀ (n : Nat) (S : Fin n → Bool), countTrue n S ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, S => by
    dsimp only [countTrue]
    have ih := countTrue_le n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    split <;> omega

theorem countTrue_le_of_sub : ∀ {n : Nat} {S₁ S₂ : Fin n → Bool},
    (∀ i, S₁ i = true → S₂ i = true) → countTrue n S₁ ≤ countTrue n S₂
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, S₁, S₂, h => by
    dsimp only [countTrue]
    have ih := countTrue_le_of_sub (fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi)
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    cases h1 : S₁ ⟨0, Nat.zero_lt_succ n⟩ <;> cases h2 : S₂ ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    · exfalso; have := h0 h1; rw [h2] at this; exact Bool.noConfusion this
    · simp only [ite_true]; omega

theorem countTrue_lt_of_strict : ∀ {n : Nat} {S₁ S₂ : Fin n → Bool},
    (∀ i, S₁ i = true → S₂ i = true) →
    (∃ i, S₂ i = true ∧ S₁ i = false) →
    countTrue n S₁ < countTrue n S₂
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, S₁, S₂, h, ⟨⟨idx, hidx⟩, h2, h1⟩ => by
    dsimp only [countTrue]
    cases idx with
    | zero =>
      have ih := countTrue_le_of_sub (fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi)
      rw [h1, h2]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    | succ j =>
      have ih := countTrue_lt_of_strict
        (fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi)
        ⟨⟨j, Nat.lt_of_succ_lt_succ hidx⟩, h2, h1⟩
      have h0 := h ⟨0, Nat.zero_lt_succ n⟩
      cases ha : S₁ ⟨0, Nat.zero_lt_succ n⟩ <;> cases hb : S₂ ⟨0, Nat.zero_lt_succ n⟩
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [Bool.false_eq_true, ite_false, ite_true]; omega
      · exfalso; have := h0 ha; rw [hb] at this; exact Bool.noConfusion this
      · simp only [ite_true]; omega

theorem pruneIter_fixpoint (D : DominoInstance 4) :
    pruneStep D (pruneIter D D.numTiles (fun _ => true)) =
    pruneIter D D.numTiles (fun _ => true) := by
  -- If step(S_k) = S_k for some k ≤ N, then step(S_N) = S_N.
  -- Otherwise countTrue strictly decreases at every step 0..N, contradicting countTrue S_0 ≤ N.
  let S : Nat → (Fin D.numTiles → Bool) := fun k => pruneIter D k (fun _ => true)
  have hfix_prop : ∀ k, pruneStep D (S k) = S k → ∀ m, S (k + m) = S k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m' ih =>
      show pruneIter D (k + m' + 1) (fun _ => true) = S k
      rw [pruneIter_succ_right]
      exact (congrArg (pruneStep D) ih).trans hk
  by_cases hex : ∃ k, k ≤ D.numTiles ∧ pruneStep D (S k) = S k
  · rcases hex with ⟨k, hk, hfix⟩
    have hN : S D.numTiles = S k := by
      have := hfix_prop k hfix (D.numTiles - k)
      have hadd : k + (D.numTiles - k) = D.numTiles := by omega
      rw [hadd] at this
      exact this
    rw [show pruneIter D D.numTiles (fun _ => true) = S D.numTiles from rfl, hN, hfix]
  · exfalso
    have hdec : ∀ k, k ≤ D.numTiles → countTrue D.numTiles (S k) + k ≤ D.numTiles := by
      intro k
      induction k with
      | zero => intro _; have := countTrue_le D.numTiles (S 0); omega
      | succ k' ih =>
        intro hk
        have hnot : pruneStep D (S k') ≠ S k' := fun h => hex ⟨k', by omega, h⟩
        have hstrict : ∃ t, S k' t = true ∧ pruneStep D (S k') t = false :=
          Classical.byContradiction fun hall => hnot (by
            funext t
            cases h1 : S k' t
            · cases h2 : pruneStep D (S k') t
              · rfl
              · have := pruneStep_sub D (S k') t h2; rw [h1] at this; exact Bool.noConfusion this
            · cases h2 : pruneStep D (S k') t
              · exact False.elim (hall ⟨t, h1, h2⟩)
              · rfl)
        have hlt : countTrue D.numTiles (S (k' + 1)) < countTrue D.numTiles (S k') := by
          change countTrue D.numTiles (pruneIter D (k' + 1) (fun _ => true)) < countTrue D.numTiles (S k')
          rw [pruneIter_succ_right]
          exact countTrue_lt_of_strict (pruneStep_sub D (S k')) hstrict
        have hprev := ih (by omega)
        omega
    have hN := hdec D.numTiles (Nat.le_refl _)
    have hnot : pruneStep D (S D.numTiles) ≠ S D.numTiles := fun h => hex ⟨D.numTiles, Nat.le_refl _, h⟩
    have hstrict : ∃ t, S D.numTiles t = true ∧ pruneStep D (S D.numTiles) t = false :=
      Classical.byContradiction fun hall => hnot (by
        funext t
        cases h1 : S D.numTiles t
        · cases h2 : pruneStep D (S D.numTiles) t
          · rfl
          · have := pruneStep_sub D (S D.numTiles) t h2; rw [h1] at this; exact Bool.noConfusion this
        · cases h2 : pruneStep D (S D.numTiles) t
          · exact False.elim (hall ⟨t, h1, h2⟩)
          · rfl)
    have hlt := countTrue_lt_of_strict (pruneStep_sub D (S D.numTiles)) hstrict
    omega

theorem reduceWord_snoc_of_isReduced (u : List (Fin 4)) (i : Fin 4)
    (hu : IsReduced u) (hlast : ∀ y, u.getLast? = some y → invFreeGen y ≠ i) :
    IsReduced (u ++ [i]) := by
  induction u with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hlast a rfl, trivial⟩
    | cons b rest' => exact ⟨hu.1, ih hu.2 (fun y hy => hlast y hy)⟩

noncomputable def colorWord (D : DominoInstance 4) (S : Fin D.numTiles → Bool)
    (hnext : ∀ (t : Fin D.numTiles), S t = true → ∀ (i : Fin 4),
      ∃ t' : Fin D.numTiles, S t' = true ∧ edgeOk D i t t' = true)
    (t : Fin D.numTiles) (ht : S t = true) :
    List (Fin 4) → { t' : Fin D.numTiles // S t' = true }
  | [] => ⟨t, ht⟩
  | i :: rest =>
    let nextT := Classical.choose (hnext t ht i)
    let nextH := (Classical.choose_spec (hnext t ht i)).1
    colorWord D S hnext nextT nextH rest

theorem colorWord_append (D : DominoInstance 4) (S : Fin D.numTiles → Bool)
    (hnext : ∀ (t : Fin D.numTiles), S t = true → ∀ (i : Fin 4),
      ∃ t' : Fin D.numTiles, S t' = true ∧ edgeOk D i t t' = true)
    (u v : List (Fin 4)) (t : Fin D.numTiles) (ht : S t = true) :
    colorWord D S hnext t ht (u ++ v) =
    colorWord D S hnext (colorWord D S hnext t ht u).val (colorWord D S hnext t ht u).property v := by
  induction u generalizing t ht with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [List.cons_append, colorWord]
    exact ih _ _

theorem decideFree2_iff (D : DominoInstance 4) :
    decideFree2 D = true ↔ Tileable freeGroup2 D := by
  let S := pruneIter D D.numTiles (fun _ => true)
  constructor
  · intro hdec
    rcases finAny_eq_true.mp hdec with ⟨t0, ht0⟩
    have hfix : pruneStep D S = S := pruneIter_fixpoint D
    have hnext : ∀ (t : Fin D.numTiles), S t = true → ∀ (i : Fin 4),
        ∃ t' : Fin D.numTiles, S t' = true ∧ edgeOk D i t t' = true := by
      intro t ht i
      have ht' : pruneStep D S t = true := by rw [hfix]; exact ht
      simp only [pruneStep, Bool.and_eq_true, finAll_eq_true, finAny_eq_true] at ht'
      exact ht'.2 i
    refine ⟨fun w => (colorWord D S hnext t0 ht0 w.val).val, fun w i => ?_⟩
    dsimp only
    -- Case split on whether w.val ends with invFreeGen i
    cases hrev : w.val.reverse with
    | nil =>
      have hw : w.val = [] := List.reverse_eq_nil_iff.mp hrev
      have hmul : (freeGroup2.mul w (freeGroup2.gen i)).val = [i] := by
        dsimp only [freeGroup2]; rw [hw]; rfl
      rw [hmul, hw]
      dsimp only [colorWord]
      have hed := (Classical.choose_spec (hnext t0 ht0 i)).2
      exact (Bool.and_eq_true _ _).mp hed |>.1
    | cons a restRev =>
      have hw : w.val = restRev.reverse ++ [a] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_reverse, List.reverse_cons] using this
      by_cases ha : a = invFreeGen i
      · subst ha
        -- w = u ++ [invFreeGen i], so w * i = u!
        have hmul : (freeGroup2.mul w (freeGroup2.gen i)).val = restRev.reverse := by
          dsimp only [freeGroup2]
          rw [hw, List.append_assoc]
          have hred_u : IsReduced restRev.reverse := by
            have hred_w := w.property
            rw [hw] at hred_w
            have hpref : ∀ (p q : List (Fin 4)), IsReduced (p ++ q) → IsReduced p := by
              intro p q hpq
              induction p with
              | nil => trivial
              | cons x r ihr =>
                cases r with
                | nil => trivial
                | cons y r' => exact ⟨hpq.1, ihr hpq.2⟩
            exact hpref restRev.reverse [invFreeGen i] hred_w
          rw [reduceWord_append]
          have hcancel : reduceWord [invFreeGen i, i] = [] := by
            simp [reduceWord, reduceCons, invFreeGen_inv]
          rw [show [invFreeGen i] ++ [i] = [invFreeGen i, i] from rfl, hcancel,
              List.append_nil, reduceWord_of_isReduced hred_u]
        rw [hmul, hw, colorWord_append]
        dsimp only [colorWord]
        have hed := (Classical.choose_spec (hnext (colorWord D S hnext t0 ht0 restRev.reverse).val
          (colorWord D S hnext t0 ht0 restRev.reverse).property (invFreeGen i))).2
        have hed2 := ((Bool.and_eq_true _ _).mp hed).2
        rw [invFreeGen_inv] at hed2
        exact hed2
      · -- a ≠ invFreeGen i, so w ++ [i] is already reduced!
        have hmul : (freeGroup2.mul w (freeGroup2.gen i)).val = w.val ++ [i] := by
          dsimp only [freeGroup2]
          apply reduceWord_of_isReduced
          apply reduceWord_snoc_of_isReduced w.val i w.property
          intro y hy
          rw [hw, getLast?_snoc] at hy
          cases hy
          exact fun h => ha (by rw [← invFreeGen_inv a, h])
        rw [hmul, colorWord_append]
        dsimp only [colorWord]
        have hed := (Classical.choose_spec (hnext (colorWord D S hnext t0 ht0 w.val).val
          (colorWord D S hnext t0 ht0 w.val).property i)).2
        exact ((Bool.and_eq_true _ _).mp hed).1
  · rintro ⟨c, hc⟩
    have hinv : ∀ k (w : freeGroup2.Carrier), pruneIter D k (fun _ => true) (c w) = true := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro w
        rw [pruneIter_succ_right]
        simp only [pruneStep, Bool.and_eq_true, finAll_eq_true, finAny_eq_true]
        refine ⟨ih w, fun i => ?_⟩
        refine ⟨c (freeGroup2.mul w (freeGroup2.gen i)), ih _, ?_⟩
        simp only [edgeOk, Bool.and_eq_true]
        refine ⟨hc w i, ?_⟩
        have hback : freeGroup2.mul (freeGroup2.mul w (freeGroup2.gen i))
            (freeGroup2.gen (invFreeGen i)) = w := by
          rw [freeGroup2.mul_assoc]
          have hgi : freeGroup2.mul (freeGroup2.gen i) (freeGroup2.gen (invFreeGen i)) = freeGroup2.one := by
            apply Subtype.ext
            simp [freeGroup2, reduceWord, reduceCons]
          rw [hgi, freeGroup2.mul_one]
        have hrev := hc (freeGroup2.mul w (freeGroup2.gen i)) (invFreeGen i)
        rw [hback] at hrev
        exact hrev
    rw [decideFree2, finAny_eq_true]
    exact ⟨c freeGroup2.one, hinv D.numTiles freeGroup2.one⟩

theorem part5 :
    ∃ (F : FGGenGroup 4) (decide : DominoInstance 4 → Bool),
      isFreeGroup2 F ∧
      (∀ D : DominoInstance 4, decide D = true ↔ Tileable F D) ∧
      (∃ D₁ : DominoInstance 4, 0 < D₁.numTiles ∧ decide D₁ = true ∧ Tileable F D₁) ∧
      (∃ D₂ : DominoInstance 4, 0 < D₂.numTiles ∧ decide D₂ = false ∧ ¬ Tileable F D₂) := by
  refine ⟨freeGroup2, decideFree2, freeGroup2_spec, decideFree2_iff, ?_, ?_⟩
  · let D₁ : DominoInstance 4 := ⟨1, fun _ _ _ => true⟩
    exact ⟨D₁, Nat.zero_lt_one, rfl, (decideFree2_iff D₁).mp rfl⟩
  · let D₂ : DominoInstance 4 := ⟨1, fun _ _ _ => false⟩
    refine ⟨D₂, Nat.zero_lt_one, rfl, fun h => ?_⟩
    have := (decideFree2_iff D₂).mpr h
    exact Bool.noConfusion this

end Mo406067Proof

theorem OMA.solution : type_of% @OMA.S_mo_406067.main :=
  ⟨Mo406067Proof.part1,
   fun H G T => Mo406067Proof.part2 H G T,
   fun H G F => Mo406067Proof.part3 H G F,
   Mo406067Proof.part4,
   Mo406067Proof.part5⟩
