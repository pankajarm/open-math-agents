import OMAStatements.S_mo_95082

open OMA.S_mo_95082

private lemma countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, h]

private lemma countFin_true (n : Nat) : countFin n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, ↓reduceIte]
    rw [ih]
    omega

private lemma countFin_false (n : Nat) : countFin n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih

private lemma countFin_add_disjoint {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ i, !(p i && q i) = true) :
    countFin n p + countFin n q = countFin n (fun i => p i || q i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin]
    have hlast := hdisj ⟨n, Nat.lt_succ_self n⟩
    have hrec := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hdisj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true <;>
      by_cases hq : q ⟨n, Nat.lt_succ_self n⟩ = true
    · simp [hp, hq] at hlast
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; exact hrec

private lemma countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin n p = 0 ↔ ∀ i : Fin n, p i = false := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [countFin]
    constructor
    · intro h i
      have h1 : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) = 0 := by omega
      have h2 : countFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      have hlast : p ⟨n, Nat.lt_succ_self n⟩ = false := by
        cases hp : p ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · simp [hp] at h1
      have hrest := (ih _).mp h2
      by_cases hi : i.val = n
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [heq]
        exact hlast
      · have hlt : i.val < n := by omega
        exact hrest ⟨i.val, hlt⟩
    · intro h
      have h1 : p ⟨n, Nat.lt_succ_self n⟩ = false := h ⟨n, Nat.lt_succ_self n⟩
      have h2 : countFin n (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 :=
        (ih _).mpr (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      simp [h1, h2]

private lemma countFin_erase {n : Nat} (p : Fin n → Bool) (i₀ : Fin n) (hi₀ : p i₀ = true) :
    countFin n p = 1 + countFin n (fun i => if i = i₀ then false else p i) := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [countFin]
    by_cases hlast : i₀.val = n
    · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst heq
      simp only [hi₀, ↓reduceIte]
      have hrest : countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) =
            ⟨n, Nat.lt_succ_self n⟩ then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h
          have : i.val = n := congrArg Fin.val h
          omega
        simp [hne]
      rw [hrest]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · have hlt : i₀.val < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i₀ := by
        intro h
        have : n = i₀.val := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte]
      have hrec := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i₀.val, hlt⟩ hi₀
      have hcongr : countFin n (fun i => if i = ⟨i₀.val, hlt⟩ then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i₀ then false
            else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        by_cases h : i.val = i₀.val
        · have h1 : i = ⟨i₀.val, hlt⟩ := Fin.ext h
          have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i₀ := Fin.ext h
          simp [h1, h2]
        · have h1 : i ≠ ⟨i₀.val, hlt⟩ := fun heq => h (congrArg Fin.val heq)
          have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ i₀ :=
            fun heq => h (congrArg Fin.val heq)
          simp [h1, h2]
      rw [hrec, hcongr]
      omega

private lemma countFin_comp_invol {n : Nat} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) :
    ∀ k : Nat, ∀ p : Fin n → Bool, countFin n p = k →
      countFin n (fun i => p (f i)) = k := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have hall := (countFin_eq_zero_iff p).mp hp
    exact (countFin_eq_zero_iff _).mpr (fun i => hall (f i))
  | succ k ih =>
    intro p hp
    have hex : ∃ i₀ : Fin n, p i₀ = true := by
      exact Classical.byContradiction fun hno => by
        have hall : ∀ i : Fin n, p i = false := by
          intro i
          cases hpi : p i
          · rfl
          · exact False.elim (hno ⟨i, hpi⟩)
        have := (countFin_eq_zero_iff p).mpr hall
        omega
    obtain ⟨i₀, hi₀⟩ := hex
    let p' : Fin n → Bool := fun i => if i = i₀ then false else p i
    have hp_erase := countFin_erase p i₀ hi₀
    have hp'_eq : countFin n p' = k := by
      change countFin n (fun i => if i = i₀ then false else p i) = k
      omega
    have hfi₀ : p (f (f i₀)) = true := by rw [hf i₀]; exact hi₀
    have hcomp_erase := countFin_erase (fun i => p (f i)) (f i₀) hfi₀
    have hcongr : countFin n (fun i => if i = f i₀ then false else p (f i)) =
        countFin n (fun i => p' (f i)) := by
      apply countFin_congr
      intro i
      dsimp only [p']
      by_cases h : i = f i₀
      · subst h
        simp [hf i₀]
      · have hne : f i ≠ i₀ := by
          intro heq
          apply h
          have := congrArg f heq
          rwa [hf i] at this
        simp [h, hne]
    rw [hcomp_erase, hcongr, ih p' hp'_eq]
    omega

private lemma frobenius_schur_identity (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (hconj : ∀ i : Fin N, conj (conj i) = i) :
    realTypeCount N conj isReal + quatTypeCount N conj isReal +
      2 * complexPairCount N conj = N := by
  have h1 : realTypeCount N conj isReal + quatTypeCount N conj isReal =
      countFin N (fun i => decide (conj i = i)) := by
    unfold realTypeCount quatTypeCount
    rw [countFin_add_disjoint]
    · apply countFin_congr
      intro i
      cases decide (conj i = i) <;> cases isReal i <;> rfl
    · intro i
      cases decide (conj i = i) <;> cases isReal i <;> rfl
  have h2 : complexPairCount N conj =
      countFin N (fun i => decide ((conj i).val < i.val)) := by
    unfold complexPairCount
    have hcomp := countFin_comp_invol conj hconj _ (fun i => decide (i.val < (conj i).val)) rfl
    rw [← hcomp]
    apply countFin_congr
    intro i
    rw [hconj i]
  have h3 : countFin N (fun i => decide (conj i = i)) +
      countFin N (fun i => decide (i.val < (conj i).val)) =
      countFin N (fun i => decide (conj i = i) || decide (i.val < (conj i).val)) := by
    apply countFin_add_disjoint
    intro i
    by_cases heq : conj i = i
    · simp [heq]
    · simp [heq]
  have h4 : countFin N (fun i => decide (conj i = i) || decide (i.val < (conj i).val)) +
      countFin N (fun i => decide ((conj i).val < i.val)) = N := by
    rw [countFin_add_disjoint]
    · refine Eq.trans ?_ (countFin_true N)
      apply countFin_congr
      intro i
      by_cases h1 : i.val < (conj i).val
      · simp [h1]
      · by_cases h2 : (conj i).val < i.val
        · simp [h2]
        · have heq : conj i = i := Fin.ext (by omega)
          simp [heq]
    · intro i
      by_cases h1 : (conj i).val < i.val
      · have hne : conj i ≠ i := fun h => by rw [h] at h1; omega
        have hnot : ¬ (i.val < (conj i).val) := by omega
        simp [h1, hne, hnot]
      · simp [h1]
  have hsum : realTypeCount N conj isReal + quatTypeCount N conj isReal +
      complexPairCount N conj + complexPairCount N conj = N := by
    rw [h1]
    have h2' := h2
    unfold complexPairCount at h2' ⊢
    rw [h3, h2']
    exact h4
  omega

theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨frobenius_schur_identity, ?_, ?_, ?_, ?_, ?_⟩
  · intro N conj isReal hconj
    constructor
    · intro n hn
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h0]
      · intro h1
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h1]
      · intro h2
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h2]
      · intro h3
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h3]
    · intro k hk
      have h41 : 2 ≤ 4 * k + 1 := by omega
      have h43 : 2 ≤ 4 * k + 3 := by omega
      have hm1 : (4 * k + 1) % 4 = 1 := by omega
      have hm3 : (4 * k + 3) % 4 = 3 := by omega
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
        h41, h43, hm1, hm3]
      have hfs := frobenius_schur_identity N conj isReal hconj
      omega
  · intro n hn
    have hr : realTypeCount 1 id (fun _ => true) = 1 := by decide
    have hq : quatTypeCount 1 id (fun _ => true) = 0 := by decide
    have hc : complexPairCount 1 id = 0 := by decide
    simp only [kTheoryRankGroupRing, hr, hq, hc, borelRealFactorRank, borelComplexFactorRank, hn]
    by_cases h1 : n % 4 = 1 <;> simp [h1]
  · intro N conj isReal k hconj ⟨i₀, hi₀_conj, hi₀_real⟩
    have h43 : 2 ≤ 4 * k + 3 := by omega
    have hm3 : (4 * k + 3) % 4 = 3 := by omega
    have hrank : kTheoryRankGroupRing N conj isReal (4 * k + 3) = complexPairCount N conj := by
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h43, hm3]
    rw [hrank]
    have hfs := frobenius_schur_identity N conj isReal hconj
    have hr_pos : 1 ≤ realTypeCount N conj isReal := by
      have htrue : (decide (conj i₀ = i₀) && isReal i₀) = true := by simp [hi₀_conj, hi₀_real]
      have := countFin_erase (fun i => decide (conj i = i) && isReal i) i₀ htrue
      unfold realTypeCount
      omega
    omega
  · intro N conj isReal k hconj
    have h43 : 2 ≤ 4 * k + 3 := by omega
    have hm3 : (4 * k + 3) % 4 = 3 := by omega
    have hrank : kTheoryRankGroupRing N conj isReal (4 * k + 3) = complexPairCount N conj := by
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h43, hm3]
    rw [hrank]
    unfold complexPairCount
    rw [countFin_eq_zero_iff]
    constructor
    · intro h0 i
      by_cases hlt : i.val < (conj i).val
      · have := h0 i
        simp [hlt] at this
      · by_cases hgt : (conj i).val < i.val
        · have := h0 (conj i)
          rw [hconj i] at this
          simp [hgt] at this
        · exact Fin.ext (by omega)
    · intro hall i
      simp [hall i]
  · let conj : Fin 3 → Fin 3 := fun i =>
      if i = 0 then 0 else if i = 1 then 2 else 1
    let isReal : Fin 3 → Bool := fun _ => true
    refine ⟨conj, isReal, ?_, ⟨0, rfl, rfl⟩, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    · intro k hk
      have h41 : 2 ≤ 4 * k + 1 := by omega
      have h43 : 2 ≤ 4 * k + 3 := by omega
      have hm1 : (4 * k + 1) % 4 = 1 := by omega
      have hm3 : (4 * k + 3) % 4 = 3 := by omega
      have hr : realTypeCount 3 conj isReal = 1 := by decide
      have hq : quatTypeCount 3 conj isReal = 0 := by decide
      have hc : complexPairCount 3 conj = 1 := by decide
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
        h41, h43, hm1, hm3, hr, hq, hc]
