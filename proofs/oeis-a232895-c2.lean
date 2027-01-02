import OMAStatements.S_oeis_a232895_c2
import Mathlib.Tactic

/-!
Proof of oeis-a232895-c2. Part (i) and the lemmas on `binaryBall` and `through` are the proof
of the former edition now on upstream main (by @Genbox, PR #53634, as shortened by @Ixionnyu in
PR #384425), copied with the namespace renamed. Parts (ii) and (iii) are new: `dedupFirst` is analysed as a left fold, the lists
`dedupFirst (through d)` are shown to extend each other, and the first occurrence of a value in
`through d` is shown to sit at index `position - 1`.
-/

namespace OddPositions
open OMA.S_oeis_a232895_c2

def binaryBall : ℕ → Finset ℕ
  | 0 => {1}
  | 1 => {1, 2}
  | d+2 => insert 1
      (((binaryBall (d+1)).image (fun y => 2*y)) ∪
       ((binaryBall d).image (fun y => 2*y+1)))

lemma decompose (d x : ℕ) : x ∈ binaryBall (d+2) ↔
    x = 1 ∨ (∃ y ∈ binaryBall (d+1), 2*y = x) ∨ ∃ y ∈ binaryBall d, 2*y+1 = x := by
  simp [binaryBall]

lemma monotoneStep : ∀ d, binaryBall d ⊆ binaryBall (d+1)
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    rw [binaryBall.eq_3 d, binaryBall.eq_3 (d+1)]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union
      (Finset.image_mono _ (monotoneStep (d+1))) (Finset.image_mono _ (monotoneStep d)))

lemma monotoneBall : Monotone binaryBall :=
  monotone_nat_of_le_succ monotoneStep

lemma oneIn (d : ℕ) : 1 ∈ binaryBall d :=
  monotoneBall (Nat.zero_le d) (by decide : 1 ∈ binaryBall 0)

lemma doubleIn : ∀ d y, y ∈ binaryBall d → 2*y ∈ binaryBall (d+1)
  | 0, y, hy => by
    have : y = 1 := by simpa [binaryBall] using hy
    subst y
    decide
  | d+1, y, hy => (decompose d _).mpr (Or.inr (Or.inl ⟨y, hy, rfl⟩))

lemma oddIn (d y : ℕ) (hy : y ∈ binaryBall d) : 2*y+1 ∈ binaryBall (d+2) :=
  (decompose d _).mpr (Or.inr (Or.inr ⟨y, hy, rfl⟩))

lemma incrementIn : ∀ d y, y ∈ binaryBall d → y+1 ∈ binaryBall (d+1)
  | 0, y, hy => by
    have : y = 1 := by simpa [binaryBall] using hy
    subst y
    decide
  | 1, y, hy => by
    have : y = 1 ∨ y = 2 := by simpa [binaryBall] using hy
    rcases this with rfl | rfl <;> decide
  | d+2, y, hy => by
    rcases (decompose d y).mp hy with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact doubleIn (d+2) 1 (oneIn _)
    · exact oddIn (d+1) z hz
    · have h := doubleIn (d+2) (z+1) (monotoneStep (d+1) (incrementIn d z hz))
      convert h using 1
      omega

lemma grow (d x : ℕ) : x ∈ binaryBall (d+1) ↔
    x = 1 ∨ (∃ y ∈ binaryBall d, 2*y = x) ∨ ∃ y ∈ binaryBall d, y+1 = x := by
  constructor
  · intro hx
    cases d with
    | zero =>
      have : x = 1 ∨ x = 2 := by simpa [binaryBall] using hx
      rcases this with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨1, oneIn _, rfl⟩)
    | succ d =>
      rcases (decompose d x).mp hx with h | h | ⟨y, hy, he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨2*y, doubleIn d y hy, he⟩)
  · rintro (rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact oneIn _
    · exact doubleIn d y hy
    · exact incrementIn d y hy

lemma positive : ∀ d x, x ∈ binaryBall d → 0 < x
  | 0, x, hx => by
    have : x = 1 := by simpa [binaryBall] using hx
    omega
  | d+1, x, hx => by
    rcases (grow d x).mp hx with rfl | ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
    · decide
    · have := positive d y hy
      omega
    · omega

lemma small (d : ℕ) : d+1 ∈ binaryBall d := by
  induction d with
  | zero => decide
  | succ d ih => exact incrementIn d (d+1) ih

lemma oddShortcut (d k : ℕ) (h : k ≤ d) : 2*k+1 ∈ binaryBall (d+1) := by
  cases k with
  | zero => exact oneIn _
  | succ k => exact monotoneBall (show k+2 ≤ d+1 by omega) (oddIn k (k+1) (small k))

lemma throughStep (d x : ℕ) : x ∈ through (d+1) ↔
    x = 1 ∨ x = 2 ∨ ∃ y ∈ through d, x = y+2 ∨ x = 2*y := by
  simp [through, children, List.mem_flatMap]

lemma reached : ∀ d x, x ∈ through d ↔
    (∃ k ≤ d, x = 2*k+1) ∨ ∃ y ∈ binaryBall d, x = 2*y
  | 0, x => by simp [through, binaryBall]
  | d+1, x => by
    rw [throughStep]
    constructor
    · rintro (rfl | rfl | ⟨y, hy, h⟩)
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · exact Or.inr ⟨1, oneIn _, rfl⟩
      · rcases (reached d y).mp hy with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · rcases h with h | h
          · exact Or.inl ⟨k+1, by omega, by omega⟩
          · exact Or.inr ⟨2*k+1, oddShortcut d k hk, by omega⟩
        · rcases h with h | h
          · exact Or.inr ⟨k+1, incrementIn d k hk, by omega⟩
          · exact Or.inr ⟨2*k, doubleIn d k hk, by omega⟩
    · rintro (⟨k, hk, he⟩ | ⟨k, hk, he⟩)
      · cases k with
        | zero => exact Or.inl (by omega)
        | succ k =>
          exact Or.inr (Or.inr ⟨2*k+1, (reached d _).mpr (Or.inl ⟨k, by omega, rfl⟩),
            Or.inl (by omega)⟩)
      · rcases (grow d k).mp hk with h | ⟨y, hy, h⟩ | ⟨y, hy, h⟩
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨2*y, (reached d _).mpr (Or.inr ⟨y, hy, rfl⟩),
            Or.inr (by omega)⟩)
        · exact Or.inr (Or.inr ⟨2*y, (reached d _).mpr (Or.inr ⟨y, hy, rfl⟩),
            Or.inl (by omega)⟩)

lemma disjointImages (s t : Finset ℕ) :
    Disjoint (s.image (fun y => 2*y)) (t.image (fun y => 2*y+1)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  grind

lemma doubleInjective : Function.Injective (fun y : ℕ => 2*y) := by
  intro a b h
  dsimp at h
  omega

lemma oddInjective : Function.Injective (fun y : ℕ => 2*y+1) := by
  intro a b h
  dsimp at h
  omega

lemma cardStep (d : ℕ) :
    (binaryBall (d+2)).card = (binaryBall (d+1)).card + (binaryBall d).card + 1 := by
  have h : 1 ∉ ((binaryBall (d+1)).image (fun y => 2*y) ∪
      (binaryBall d).image (fun y => 2*y+1)) := by
    simp only [Finset.mem_union, Finset.mem_image]
    grind [→ positive]
  rw [binaryBall, Finset.card_insert_of_notMem h, Finset.card_union_of_disjoint (disjointImages _ _),
    Finset.card_image_of_injective _ doubleInjective, Finset.card_image_of_injective _ oddInjective]

lemma cardBall : ∀ d, (binaryBall d).card + 1 = Nat.fib (d+3)
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    have first := cardBall d
    have second := cardBall (d+1)
    have fib := Nat.fib_add_two (n := d+3)
    rw [cardStep]
    simp only [Nat.add_assoc, Nat.reduceAdd] at second fib ⊢
    omega

lemma throughCard (d : ℕ) : (through d).toFinset.card = d+1+(binaryBall d).card := by
  have setEq : (through d).toFinset =
      (Finset.range (d+1)).image (fun y => 2*y+1) ∪ (binaryBall d).image (fun y => 2*y) := by
    ext x
    simp [reached, eq_comm]
  rw [setEq, Finset.card_union_of_disjoint (disjointImages _ _).symm,
    Finset.card_image_of_injective _ oddInjective, Finset.card_image_of_injective _ doubleInjective,
    Finset.card_range]

lemma nextLayer : ∀ d, ∃ tail : List ℕ,
    through (d+1) = through d ++ (2*(d+1)+1)::tail
  | 0 => ⟨[2, 4, 4], rfl⟩
  | d+1 => by
    obtain ⟨tail, h⟩ := nextLayer d
    refine ⟨2*(2*(d+1)+1) :: tail.flatMap children, ?_⟩
    have parentStep := congrArg (fun xs : List ℕ => [1,2] ++ xs.flatMap children) h
    have arithmetic : (2*(d+1)+1)+2 = 2*(d+2)+1 := by omega
    calc
      through (d+2) = [1,2] ++ (through d ++ (2*(d+1)+1)::tail).flatMap children := parentStep
      _ = through (d+1) ++ (2*(d+2)+1)::(2*(2*(d+1)+1))::tail.flatMap children := by
        simp [through, List.flatMap_append, children, arithmetic]

lemma prefixBefore (xs ys : List ℕ) (t : ℕ) (h : t ∉ xs) :
    (xs ++ t::ys).takeWhile (fun y => decide (y ≠ t)) = xs := by
  rw [List.takeWhile_append_of_pos (by simp; grind)]
  simp

lemma explicitTerm : ∀ d : ℕ, term d = (d : ℤ) + (Nat.fib (d+2) : ℤ)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | d+4 => by
    rw [term, explicitTerm (d+3), explicitTerm (d+2), explicitTerm (d+1), explicitTerm d]
    have f0 := Nat.fib_add_two (n := d+2)
    have f1 := Nat.fib_add_two (n := d+3)
    have f2 := Nat.fib_add_two (n := d+4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at f0 f1 f2 ⊢
    omega

lemma oddPosition : ∀ d : ℕ,
    2*d+1 ∈ through d ∧ (position (through d) (2*d+1) : ℤ) = term d
  | 0 => by decide
  | d+1 => by
    obtain ⟨tail, shape⟩ := nextLayer d
    have fresh : 2*(d+1)+1 ∉ through d := by
      intro h
      rcases (reached d _).mp h with ⟨k, hk, eq⟩ | ⟨k, _, eq⟩ <;> omega
    constructor
    · rw [shape]
      simp
    · rw [position, shape, prefixBefore _ _ _ fresh, throughCard, explicitTerm]
      have := cardBall d
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega


/-! Duplicates deleted as they occur. -/

def stepF (acc : List ℕ) (x : ℕ) : List ℕ := if x ∈ acc then acc else acc ++ [x]

lemma dedupFirst_eq (l : List ℕ) : dedupFirst l = l.foldl stepF [] := rfl

lemma fold_prefix : ∀ (l acc : List ℕ), acc <+: l.foldl stepF acc
  | [], acc => List.prefix_refl acc
  | x :: l, acc => by
    rw [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (fold_prefix l _)
    unfold stepF
    split_ifs
    · exact List.prefix_refl acc
    · exact List.prefix_append acc [x]

lemma fold_mem : ∀ (l acc : List ℕ) (x : ℕ), x ∈ l.foldl stepF acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc, x => by simp
  | y :: l, acc, x => by
    rw [List.foldl_cons, fold_mem l]
    unfold stepF
    split_ifs with h
    · simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl h
        · exact Or.inr h1
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto

lemma fold_nodup : ∀ (l acc : List ℕ), acc.Nodup → (l.foldl stepF acc).Nodup
  | [], acc, h => h
  | y :: l, acc, h => by
    rw [List.foldl_cons]
    apply fold_nodup l
    unfold stepF
    split_ifs with hy
    · exact h
    · rw [List.nodup_append]
      simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
        List.mem_singleton, true_and]
      refine ⟨h, ?_⟩
      intro u hu v hv
      subst hv
      intro e
      subst e
      exact hy hu

lemma dedup_mem (l : List ℕ) (x : ℕ) : x ∈ dedupFirst l ↔ x ∈ l := by
  rw [dedupFirst_eq, fold_mem]
  simp

lemma dedup_nodup (l : List ℕ) : (dedupFirst l).Nodup :=
  fold_nodup l [] List.nodup_nil

lemma dedup_length (l : List ℕ) : (dedupFirst l).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (dedup_nodup l)]
  congr 1
  ext x
  simp [dedup_mem]

lemma dedup_append (l m : List ℕ) : dedupFirst (l ++ m) = m.foldl stepF (dedupFirst l) := by
  rw [dedupFirst_eq, dedupFirst_eq, List.foldl_append]

lemma dedup_prefix (l m : List ℕ) : dedupFirst l <+: dedupFirst (l ++ m) := by
  rw [dedup_append]
  exact fold_prefix m _

/-! The lists `through d` grow by extension. -/

lemma through_prefix_succ (d : ℕ) : through d <+: through (d+1) := by
  obtain ⟨tail, h⟩ := nextLayer d
  rw [h]
  exact List.prefix_append _ _

lemma through_prefix {d e : ℕ} (h : d ≤ e) : through d <+: through e := by
  induction e, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ e _ ih => exact ih.trans (through_prefix_succ e)

lemma L_prefix {d e : ℕ} (h : d ≤ e) : dedupFirst (through d) <+: dedupFirst (through e) := by
  obtain ⟨m, hm⟩ := through_prefix h
  rw [← hm]
  exact dedup_prefix _ _

lemma L_length (d : ℕ) : d + 1 < (dedupFirst (through d)).length := by
  rw [dedup_length, throughCard]
  have : 0 < (binaryBall d).card := Finset.card_pos.mpr ⟨1, oneIn d⟩
  omega

lemma getD_of_prefix {l m : List ℕ} (h : l <+: m) {k : ℕ} (hk : k < l.length) :
    l.getD k 0 = m.getD k 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hk]

/-- Any long enough list `dedupFirst (through e)` gives the term. -/
lemma a_eq (e n : ℕ) (hn : 1 ≤ n) (h : n - 1 < (dedupFirst (through e)).length) :
    a n = (dedupFirst (through e)).getD (n-1) 0 := by
  unfold a
  rcases le_total n e with hne | hne
  · exact getD_of_prefix (L_prefix hne) (by have := L_length n; omega)
  · exact (getD_of_prefix (L_prefix hne) h).symm

lemma a_mem (n : ℕ) (hn : 1 ≤ n) : a n ∈ dedupFirst (through n) := by
  unfold a
  have := L_length n
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma through_pos : ∀ d x, x ∈ through d → 0 < x := by
  intro d x hx
  rcases (reached d x).mp hx with ⟨k, _, rfl⟩ | ⟨y, hy, rfl⟩
  · omega
  · have := positive d y hy
    omega

/-! The first occurrence of a value sits at its position. -/

lemma dedup_at_position (l : List ℕ) (t : ℕ) (ht : t ∈ l) :
    position l t - 1 < (dedupFirst l).length ∧
    (dedupFirst l).getD (position l t - 1) 0 = t := by
  set p : ℕ → Bool := fun y => decide (y ≠ t) with hp
  have split := List.takeWhile_append_dropWhile (p := p) (l := l)
  have hne : l.dropWhile p ≠ [] := by
    intro h
    have hall : ∀ y ∈ l, p y = true := by
      rw [List.dropWhile_eq_nil_iff] at h
      exact h
    have := hall t ht
    simp [hp] at this
  obtain ⟨u, rest, hur⟩ := List.exists_cons_of_ne_nil hne
  have hu : u = t := by
    have h0 := List.head_dropWhile_not p hne
    have hh : (l.dropWhile p).head hne = u := by
      have gen : ∀ (m : List ℕ) (hm : m ≠ []), m = u :: rest → m.head hm = u := by
        rintro m hm rfl
        rfl
      exact gen _ hne hur
    rw [hh] at h0
    simpa [hp] using h0
  subst hu
  have hnot : u ∉ l.takeWhile p := by
    intro h
    have := List.mem_takeWhile_imp h
    simp [hp] at this
  rw [hur] at split
  have key : dedupFirst l = (u :: rest).foldl stepF (dedupFirst (l.takeWhile p)) := by
    conv_lhs => rw [← split]
    exact dedup_append _ _
  rw [List.foldl_cons] at key
  have hstep : stepF (dedupFirst (l.takeWhile p)) u = dedupFirst (l.takeWhile p) ++ [u] := by
    unfold stepF
    rw [if_neg (by rw [dedup_mem]; exact hnot)]
  rw [hstep] at key
  have pre := fold_prefix rest (dedupFirst (l.takeWhile p) ++ [u])
  rw [← key] at pre
  have hpos : position l u - 1 = (dedupFirst (l.takeWhile p)).length := by
    rw [dedup_length]
    unfold position
    rfl
  rw [hpos]
  have hlen : (dedupFirst (l.takeWhile p)).length < (dedupFirst (l.takeWhile p) ++ [u]).length := by
    simp
  refine ⟨lt_of_lt_of_le hlen pre.length_le, ?_⟩
  rw [← getD_of_prefix pre hlen]
  simp

/-! The three parts. -/

lemma part_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n :=
  through_pos n _ ((dedup_mem _ _).mp (a_mem n hn))

lemma part_inj (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h : a n = a m) : n = m := by
  set e := max n m
  have he := L_length e
  have h1 : n - 1 < (dedupFirst (through e)).length := by omega
  have h2 : m - 1 < (dedupFirst (through e)).length := by omega
  rw [a_eq e n hn h1, a_eq e m hm h2, List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem _ _ h2] at h
  have := (List.Nodup.getElem_inj_iff (dedup_nodup _)).mp h
  omega

lemma part_surj (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨d, hd⟩ : ∃ d, m ∈ through d := by
    rcases Nat.even_or_odd m with ⟨y, hy⟩ | ⟨k, hk⟩
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      exact ⟨z, (reached z m).mpr (Or.inr ⟨z+1, small z, by omega⟩)⟩
    · exact ⟨k, (reached k m).mpr (Or.inl ⟨k, le_refl k, hk⟩)⟩
  obtain ⟨hlt, hval⟩ := dedup_at_position (through d) m hd
  refine ⟨position (through d) m, by unfold position; omega, ?_⟩
  rw [a_eq d _ (by unfold position; omega) hlt, hval]

lemma part_odd (d : ℕ) : 1 ≤ term d ∧ a (term d).toNat = 2*d+1 := by
  obtain ⟨hmem, hpos⟩ := oddPosition d
  have h1 : 1 ≤ position (through d) (2*d+1) := by unfold position; omega
  rw [← hpos]
  refine ⟨by exact_mod_cast h1, ?_⟩
  rw [Int.toNat_natCast]
  obtain ⟨hlt, hval⟩ := dedup_at_position (through d) _ hmem
  rw [a_eq d _ h1 hlt, hval]

end OddPositions

theorem OMA.solution : type_of% @OMA.S_oeis_a232895_c2.main :=
  ⟨OddPositions.oddPosition,
    ⟨OddPositions.part_pos, OddPositions.part_inj, OddPositions.part_surj⟩,
    OddPositions.part_odd⟩