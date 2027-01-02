import OMAStatements.S_oeis_a026589_c2

/-!
Proof of (i): the proof on upstream main (proofs/oeis-a026589.lean), copied into the namespace
OMA.A026589c2 with its comment lines removed. Its W n i counts walks with the step rule of the
strings (a step 0 only from odd values), and T n k = W n (n - k).
Proof of (ii): the strings of length n + 1 ending at i are the strings of length n ending at i - 1,
at i + 1, or (when i is odd) at i, each extended by i; so their number satisfies the recursion of
W, and a n = T n (n - 4) = W n 4.
-/

open OMA.S_oeis_a026589_c2

namespace OMA.A026589c2


private def W : ℕ → ℤ → ℤ
  | 0,i => if i=0 then 1 else 0
  | n+1,i => W n (i-1) + W n (i+1) + if i%2=1 then W n i else 0

private lemma sym (n : ℕ) (i : ℤ) : W n (-i) = W n i := by
  induction n generalizing i with
  | zero => simp [W]
  | succ n ih =>
    rw [W,W,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,
      show -i%2=i%2 by omega,ih,ih,ih]
    ring

private lemma far (n : ℕ) (i : ℤ) (h : n < i) : W n i = 0 := by
  induction n generalizing i with
  | zero => simp [W,show i ≠ 0 by omega]
  | succ n ih => simp (disch := omega) [W,ih]

private lemma edge (n : ℕ) : W n n = 1 ∧ W n (n-1) = ((n+0)/2 : ℕ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [W]
    push_cast
    simp (disch := omega) only [add_sub_cancel_right,ih.1,ih.2,far]
    split_ifs <;> omega

private lemma matchRow (n k : ℕ) (h : k ≤ 2*n) : (T n k : ℤ) = W n ((n:ℤ)-k) := by
  induction n generalizing k with
  | zero => have : k=0 := by omega
            subst k
            decide
  | succ n ih =>
    rw [T,if_neg (by omega)]
    split
    · rename_i e
      rcases e with rfl | rfl
      · simpa using (edge (n+1)).1.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1):ℕ) = -↑(n+1:ℕ) by omega,sym,(edge _).1]
      rfl
    split
    · rename_i e
      rcases e with rfl | rfl
      · exact (edge (n+1)).2.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1)-1:ℕ) = -(↑(n+1:ℕ)-1) by omega,sym,(edge _).2]
    rw [W]
    have hh : ((↑(n+1:ℕ):ℤ)-k)%2=1 ↔ (n+1+k)%2=1 := by omega
    rw [if_congr hh rfl rfl]
    split <;> simp (disch := omega) only [Nat.cast_add,ih,Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_ofNat] <;> ring_nf

private lemma step (n : ℕ) (i : ℤ) :
    W (n+2) (2*i) = W (n+1) (2*i) + W n (2*(i-1)) + 2*W n (2*i) + W n (2*(i+1)) := by
  simp (disch := omega) only [W,if_pos,if_neg]
  ring_nf

private def E : ℕ → ℤ → ℤ
  | 0,i | 1,i => if i=0 then 1 else 0
  | n+2,i => E (n+1) i + E n (i-1) + 2*E n i + E n (i+1)

private lemma negE (n : ℕ) (i : ℤ) : E n (-i) = E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero | one => simp [E]
  | more n ih jh =>
    rw [E,E,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,jh,ih,ih,ih]
    ring

private lemma evenCol (n : ℕ) (i : ℤ) : W (n+1) (2*i) = E (n+1) i - E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [W,E]; split_ifs <;> omega
  | one => simp [W,E]; split_ifs <;> omega
  | more n ih jh =>
    rw [step (n+1),jh,ih,ih,ih]
    simp only [E]
    ring

private lemma row (n : ℕ) (i : ℤ) :
    ((n:ℤ)+1+2*i)*E (n+1) i - (n+1+i)*E n i -
    (n+3-2*i)*E (n+1) (i-1) + (n+2-i)*E n (i-1) = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [E]; split_ifs <;> omega
  | one => simp [E]; split_ifs <;> omega
  | more n ih jh =>
    linear_combination (norm := (simp only [E,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      add_sub_cancel_right,sub_add_cancel]; ring))
      jh i + ih (i-1) + 2*ih i + ih (i+1)

private lemma closed (n : ℕ) (h : 4 ≤ n+1) :
    (a (n+1) : ℤ) = E (n+1) 2 - E n 2 := by
  rw [a,matchRow _ _ (by omega),show (↑(n+1:ℕ):ℤ)-↑(n+1-4:ℕ)=2*2 by omega]
  exact evenCol n 2

set_option maxHeartbeats 1800000 in
theorem parentMain : ∀ n : ℕ, 9 ≤ n →
        -((n : ℤ) + 4) * (65 * (n : ℤ) - 269) * (a n : ℤ) + (-65 * (n : ℤ) ^ 2 + 140 * (n : ℤ) + 1933) * (a (n - 1) : ℤ) + (809 * (n : ℤ) ^ 2 - 2431 * (n : ℤ) - 4514) * (a (n - 2) : ℤ) + (-123 * (n : ℤ) ^ 2 + 2496 * (n : ℤ) - 205) * (a (n - 3) : ℤ) + 2 * (-726 * (n : ℤ) ^ 2 + 3737 * (n : ℤ) - 4395) * (a (n - 4) : ℤ) + 8 * (56 * (n : ℤ) - 215) * (2 * (n : ℤ) - 9) * (a (n - 5) : ℤ) = 0 := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+6 := ⟨n-6,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+5) (by omega),
    closed (m+4) (by omega),
    closed (m+3) (by omega),
    closed (m+2) (by omega),
    closed (m+1) (by omega),
    closed m (by omega)]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; norm_num [E,negE]; ring))
    (195*z+1987)*row m 1 + (419*z+4739)*row m 2 + (1617-419*z)*row m 3
    + (-195*z-167)*row m 4 + (65*z+641)*row (m+1) 1 + (301-159*z)*row (m+1) 2
    + (3*(53*z+169))*row (m+1) 3 + (-65*z-121)*row (m+1) 4


/-- The step rule of the strings, read from the end point. -/
lemma ok_iff (x i : ℤ) :
    ((Odd x → |i - x| ≤ 1) ∧ (Even x → |i - x| = 1)) ↔
      (x = i - 1 ∨ x = i + 1 ∨ (x = i ∧ i % 2 = 1)) := by
  rw [abs_le, abs_eq zero_le_one, Int.odd_iff, Int.even_iff]
  omega

/-- The strings of length n ending at i. -/
def G (n : ℕ) (i : ℤ) : Set (Fin (n + 1) → ℤ) := {s | IsString n s ∧ s (Fin.last n) = i}

lemma isString_snoc (n : ℕ) (t : Fin (n + 1) → ℤ) (i : ℤ) :
    IsString (n + 1) (Fin.snoc t i) ↔
      IsString n t ∧ (t (Fin.last n) = i - 1 ∨ t (Fin.last n) = i + 1 ∨
        (t (Fin.last n) = i ∧ i % 2 = 1)) := by
  unfold IsString
  rw [Fin.forall_fin_succ', ← ok_iff]
  have h0 : (Fin.snoc t i : Fin (n + 2) → ℤ) 0 = t 0 := by
    rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  simp only [h0, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  tauto

lemma G_succ (n : ℕ) (i : ℤ) :
    G (n + 1) i = (fun t => (Fin.snoc t i : Fin (n + 2) → ℤ)) ''
      (G n (i - 1) ∪ G n (i + 1) ∪ {t | t ∈ G n i ∧ i % 2 = 1}) := by
  ext s
  constructor
  · rintro ⟨hs, hl⟩
    refine ⟨Fin.init s, ?_, ?_⟩
    · have : s = Fin.snoc (Fin.init s) i := by rw [← hl, Fin.snoc_init_self]
      rw [this, isString_snoc] at hs
      simp only [G, Set.mem_union, Set.mem_ofPred_eq]
      rcases hs with ⟨h1, h2 | h2 | ⟨h2, h3⟩⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · simp only
      rw [← hl, Fin.snoc_init_self]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, Fin.snoc_last _ _⟩
    rw [isString_snoc]
    simp only [G, Set.mem_union, Set.mem_ofPred_eq] at ht
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr (Or.inl h2)⟩
    · exact ⟨h1, Or.inr (Or.inr ⟨h2, h3⟩)⟩

lemma G_count (n : ℕ) : ∀ i : ℤ, (G n i).Finite ∧ ((G n i).ncard : ℤ) = W n i := by
  induction n with
  | zero =>
    intro i
    by_cases hi : i = 0
    · subst hi
      have : G 0 0 = {fun _ => 0} := by
        ext s
        simp only [G, IsString, Set.mem_ofPred_eq, Set.mem_singleton_iff, IsEmpty.forall_iff,
          and_true]
        constructor
        · rintro ⟨h, -⟩
          funext j
          rw [show j = 0 from Fin.fin_one_eq_zero j, h]
        · rintro rfl
          exact ⟨rfl, rfl⟩
      rw [this]
      simp [W]
    · have : G 0 i = ∅ := by
        ext s
        simp only [G, IsString, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h, -⟩, hl⟩
        exact hi (hl ▸ h)
      rw [this]
      simp [W, hi]
  | succ n ih =>
    intro i
    have hinj : Function.Injective (fun t => (Fin.snoc t i : Fin (n + 2) → ℤ)) := by
      intro t u h
      have := congrArg Fin.init h
      simpa only [Fin.init_snoc] using this
    have hd1 : Disjoint (G n (i - 1)) (G n (i + 1)) := by
      rw [Set.disjoint_left]
      rintro s ⟨-, h1⟩ ⟨-, h2⟩
      omega
    have hd2 : Disjoint (G n (i - 1) ∪ G n (i + 1)) {t | t ∈ G n i ∧ i % 2 = 1} := by
      rw [Set.disjoint_left]
      rintro s (⟨-, h1⟩ | ⟨-, h1⟩) ⟨⟨-, h2⟩, -⟩ <;> omega
    have hf3 : ({t | t ∈ G n i ∧ i % 2 = 1} : Set _).Finite :=
      (ih i).1.subset (fun t ht => ht.1)
    have h3 : (({t | t ∈ G n i ∧ i % 2 = 1} : Set _).ncard : ℤ) =
        if i % 2 = 1 then W n i else 0 := by
      split_ifs with h
      · rw [← (ih i).2]
        congr 2
        ext t
        simp [h]
      · have : ({t | t ∈ G n i ∧ i % 2 = 1} : Set _) = ∅ := by
          ext t
          simp [h]
        rw [this]
        simp
    rw [G_succ]
    refine ⟨(((ih _).1.union (ih _).1).union hf3).image _, ?_⟩
    rw [Set.ncard_image_of_injective _ hinj,
      Set.ncard_union_eq hd2 ((ih _).1.union (ih _).1) hf3,
      Set.ncard_union_eq hd1 (ih _).1 (ih _).1]
    push_cast
    rw [(ih _).2, (ih _).2, h3, W]

theorem count (n : ℕ) (hn : 4 ≤ n) :
    Nat.card {s : Fin (n + 1) → ℤ // IsString n s ∧ s (Fin.last n) = 4} = a n := by
  have h1 : Nat.card {s : Fin (n + 1) → ℤ // IsString n s ∧ s (Fin.last n) = 4} =
      (G n 4).ncard := rfl
  have h2 : (a n : ℤ) = W n 4 := by
    rw [a, matchRow _ _ (by omega)]
    congr 1
    omega
  have := (G_count n 4).2
  rw [h1]
  exact_mod_cast this.trans h2.symm

end OMA.A026589c2

theorem OMA.solution : type_of% @OMA.S_oeis_a026589_c2.main :=
  ⟨OMA.A026589c2.parentMain, OMA.A026589c2.count⟩
