import OMAStatements.S_oeis_a262599_c2
import Mathlib

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a262599.lean` (upstream main), only renamed to the `-c2` statement; its final
theorem, renamed `parent_main`, proves conjunct 1. The parent proof file names no handle; the
PR that filed the file now on main was not found (no GitHub API access to the upstream
repository from this session). -/

namespace OMA.S_oeis_a262599_c2


private theorem a_eq_of_pos {n : ℕ} (hn : 0 < n) :
    a n = chooseTerm n (fun i => a (i : ℕ)) := by
  rw [a.eq_def, if_neg (Nat.ne_of_gt hn)]

private theorem eligible_of_pos_output {n : ℕ} (hn : 0 < n) (ha : 0 < a n) :
    Eligible n (fun i => a (i : ℕ)) (a n) := by
  classical
  rw [a_eq_of_pos hn] at ha ⊢
  unfold chooseTerm at ha ⊢
  split at ha
  next h =>
    rw [dif_pos h]
    exact (Nat.find_spec h).2
  next h =>
    rw [dif_neg h]
    split at ha
    next h' =>
      rw [dif_pos h']
      exact Nat.find_spec h'
    next =>
      exact (Nat.lt_irrefl 0 ha).elim

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  classical
  -- Earlier indices of this totient cannot cover the entire fiber up through n.
  let aa := (Finset.range (n + 1)).filter
    (fun m => 0 < m ∧ m.totient = n.totient)
  have hnCandidates : n ∈ aa := by
    simp [aa, hn]
  have af : ∃ m, Eligible n (fun i => a (i : ℕ)) m := by
    by_contra h
    have covers : Set.SurjOn a (↑(aa.erase n)) (↑aa) := by
      intro m hm
      have hmFiber : 0 < m ∧ m.totient = n.totient :=
        (Finset.mem_filter.mp (show m ∈ aa from hm)).2
      have used : ∃ i : Fin n, 0 < (i : ℕ) ∧ a (i : ℕ) = m := by
        by_contra! unused
        exact h ⟨m, hmFiber.1, hmFiber.2, unused⟩
      obtain ⟨i, hi, him⟩ := used
      have hiOutput : 0 < a (i : ℕ) := him ▸ hmFiber.1
      have ad := (eligible_of_pos_output hi hiOutput).2.1
      rw [him] at ad
      have hiFiber : (i : ℕ).totient = n.totient := ad.symm.trans hmFiber.2
      have hiRange : (i : ℕ) < n + 1 := Nat.lt_succ_of_lt i.isLt
      refine ⟨i, ?_, him⟩
      change (i : ℕ) ∈ aa.erase n
      simp [aa, Nat.ne_of_lt i.isLt, hi, hiFiber, hiRange]
    exact (Finset.card_erase_lt_of_mem hnCandidates).not_ge
      (Finset.card_le_card_of_surjOn a covers)
  rw [a_eq_of_pos hn]
  unfold chooseTerm
  split
  next h => exact (Nat.find_spec h).2.1
  next => exact (Nat.find_spec af).1

private theorem choose_above {n m : ℕ} (hn : 0 < n) (hnm : n < m)
    (hm : Eligible n (fun i => a (i : ℕ)) m) : n < a n ∧ a n ≤ m := by
  classical
  have af : ∃ k, n < k ∧ Eligible n (fun i => a (i : ℕ)) k :=
    ⟨m, hnm, hm⟩
  rw [a_eq_of_pos hn]
  unfold chooseTerm
  rw [dif_pos af]
  exact ⟨(Nat.find_spec af).1, Nat.find_min' af ⟨hnm, hm⟩⟩

private theorem parent_main :
    CarmichaelTotientConjecture → ∀ n : ℕ, 0 < n → a n ≠ n := by
  classical
  intro carmichael n hn fixed
  obtain ⟨m, hm, hmn, hmTotient⟩ := carmichael n hn
  have nUnused : ∀ i : Fin n, 0 < (i : ℕ) → a (i : ℕ) ≠ n := by
    have h := (eligible_of_pos_output hn (a_pos hn)).2.2
    rwa [fixed] at h
  -- Before n, a putative fixed point n is still af at any index in its fiber.
  have nEligibleEarlier {i : ℕ} (hin : i < n) (ad : i.totient = n.totient) :
      Eligible i (fun j => a (j : ℕ)) n := by
    refine ⟨hn, ad.symm, ?_⟩
    intro j hj
    exact nUnused ⟨j, j.isLt.trans hin⟩ hj
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · -- At the largest smaller member of the fiber, the greedy rule must choose n.
    let ag := fun k : ℕ => 0 < k ∧ k.totient = n.totient
    let p := Nat.findGreatest ag (n - 1)
    have hp : ag p := Nat.findGreatest_spec (by omega : m ≤ n - 1) ⟨hm, hmTotient⟩
    have hpBound : p ≤ n - 1 := Nat.findGreatest_le (P := ag) _
    have hpn : p < n := by omega
    obtain ⟨hpa, han⟩ := choose_above hp.1 hpn (nEligibleEarlier hpn hp.2)
    have hEqual : a p = n := by
      apply le_antisymm han
      by_contra! hlt
      have haTotient := (eligible_of_pos_output hp.1 (a_pos hp.1)).2.1
      have hInFiber : ag (a p) := ⟨a_pos hp.1, haTotient.trans hp.2⟩
      have haBound : a p ≤ p := Nat.le_findGreatest (by omega : a p ≤ n - 1) hInFiber
      exact (not_lt_of_ge haBound) hpa
    exact nUnused ⟨p, hpn⟩ hp.1 hEqual
  · -- A larger member is still af, since earlier choices in this fiber are at most n.
    have mEligible : Eligible n (fun i => a (i : ℕ)) m := by
      refine ⟨hm, hmTotient, ?_⟩
      intro i hi him
      change a (i : ℕ) = m at him
      have hiOutput : 0 < a (i : ℕ) := him ▸ hm
      have ad := (eligible_of_pos_output hi hiOutput).2.1
      rw [him] at ad
      have hiFiber := ad.symm.trans hmTotient
      have hiBound := (choose_above hi i.isLt (nEligibleEarlier i.isLt hiFiber)).2
      rw [him] at hiBound
      exact (not_lt_of_ge hiBound) hnm
    have hGreater := (choose_above hn hnm mEligible).1
    rw [fixed] at hGreater
    exact (Nat.lt_irrefl n) hGreater


/-! New part: the permutation, formula and orbit claims of the entry. -/

open Classical in
/-- The cyclic successor in the totient class of `n`: the least larger member if one exists,
otherwise the least member. -/
private noncomputable def f (n : ℕ) : ℕ :=
  if h : ∃ m, n < m ∧ m.totient = n.totient then Nat.find h
  else if h' : ∃ m, 0 < m ∧ m.totient = n.totient then Nat.find h' else 0

private lemma f_up {i : ℕ} (h : ∃ m, i < m ∧ m.totient = i.totient) :
    i < f i ∧ (f i).totient = i.totient ∧
      ∀ m, i < m → m.totient = i.totient → f i ≤ m := by
  classical
  unfold f
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun m hm1 hm2 => Nat.find_min' h ⟨hm1, hm2⟩⟩

private lemma f_low {i : ℕ} (hi : 0 < i) (h : ¬ ∃ m, i < m ∧ m.totient = i.totient) :
    0 < f i ∧ (f i).totient = i.totient ∧
      ∀ m, 0 < m → m.totient = i.totient → f i ≤ m := by
  classical
  have h' : ∃ m, 0 < m ∧ m.totient = i.totient := ⟨i, hi, rfl⟩
  unfold f
  rw [dif_neg h, dif_pos h']
  exact ⟨(Nat.find_spec h').1, (Nat.find_spec h').2,
    fun m hm1 hm2 => Nat.find_min' h' ⟨hm1, hm2⟩⟩

private lemma f_pos {i : ℕ} (hi : 0 < i) : 0 < f i := by
  by_cases h : ∃ m, i < m ∧ m.totient = i.totient
  · exact lt_of_le_of_lt (Nat.zero_le _) (f_up h).1
  · exact (f_low hi h).1

private lemma f_tot {i : ℕ} (hi : 0 < i) : (f i).totient = i.totient := by
  by_cases h : ∃ m, i < m ∧ m.totient = i.totient
  · exact (f_up h).2.1
  · exact (f_low hi h).2.1

/-- The greedy rule of the sequence is the cyclic successor in each totient class. -/
private lemma a_eq_f : ∀ n : ℕ, 0 < n → a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  classical
  have hE : ∀ m, Eligible n (fun i : Fin n => a (i : ℕ)) m ↔
      (0 < m ∧ m.totient = n.totient ∧ ∀ i, 0 < i → i < n → f i ≠ m) := by
    intro m
    unfold Eligible
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun i hi hin => ?_⟩
      rw [← ih i hin hi]
      exact h3 ⟨i, hin⟩ hi
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun i hi => ?_⟩
      change a (i : ℕ) ≠ m
      rw [ih i i.isLt hi]
      exact h3 i hi i.isLt
  have classOf : ∀ i, 0 < i → f i = f n → n ≠ 0 → i.totient = n.totient := by
    intro i hi heq _
    rw [← f_tot hi, heq, f_tot hn]
  rw [a_eq_of_pos hn]
  unfold chooseTerm
  by_cases hA : ∃ m, n < m ∧ m.totient = n.totient
  · obtain ⟨hlt, htot, hmin⟩ := f_up hA
    have notUsed : ∀ i, 0 < i → i < n → f i ≠ f n := by
      intro i hi hin heq
      have ti := classOf i hi heq (by omega)
      have hiA : ∃ m, i < m ∧ m.totient = i.totient := ⟨n, hin, ti.symm⟩
      have := (f_up hiA).2.2 n hin ti.symm
      omega
    have hel : Eligible n (fun i : Fin n => a (i : ℕ)) (f n) :=
      (hE (f n)).2 ⟨by omega, htot, notUsed⟩
    have hex : ∃ m, n < m ∧ Eligible n (fun i : Fin n => a (i : ℕ)) m := ⟨f n, hlt, hel⟩
    rw [dif_pos hex]
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hlt, hel⟩
    · have hs := Nat.find_spec hex
      exact hmin _ hs.1 ((hE _).1 hs.2).2.1
  · obtain ⟨hpos, htot, hmin⟩ := f_low hn hA
    have hle : f n ≤ n := hmin n hn rfl
    have notUsed : ∀ i, 0 < i → i < n → f i ≠ f n := by
      intro i hi hin heq
      have ti := classOf i hi heq (by omega)
      have hiA : ∃ m, i < m ∧ m.totient = i.totient := ⟨n, hin, ti.symm⟩
      have h1 := (f_up hiA).1
      have h2 := hmin i hi ti
      omega
    have hel : Eligible n (fun i : Fin n => a (i : ℕ)) (f n) :=
      (hE (f n)).2 ⟨hpos, htot, notUsed⟩
    have hnex : ¬ ∃ m, n < m ∧ Eligible n (fun i : Fin n => a (i : ℕ)) m := by
      rintro ⟨m, hm1, hm2⟩
      exact hA ⟨m, hm1, ((hE m).1 hm2).2.1⟩
    have hex : ∃ m, Eligible n (fun i : Fin n => a (i : ℕ)) m := ⟨f n, hel⟩
    rw [dif_neg hnex, dif_pos hex]
    apply le_antisymm
    · exact Nat.find_min' hex hel
    · have hs := (hE _).1 (Nat.find_spec hex)
      exact hmin _ hs.1 hs.2.1

/-- The formula of the entry. -/
private lemma formula {n : ℕ} (hn : 0 < n) : f n = max (A066659 n) (A049283 n.totient) := by
  classical
  have hw : ∃ k, 0 < k ∧ k.totient = n.totient := ⟨n, hn, rfl⟩
  have hB : A049283 n.totient ≤ n ∧ 0 < A049283 n.totient ∧
      (A049283 n.totient).totient = n.totient ∧
      ∀ m, 0 < m → m.totient = n.totient → A049283 n.totient ≤ m := by
    unfold A049283
    rw [dif_pos hw]
    exact ⟨Nat.find_min' hw ⟨hn, rfl⟩, (Nat.find_spec hw).1, (Nat.find_spec hw).2,
      fun m hm1 hm2 => Nat.find_min' hw ⟨hm1, hm2⟩⟩
  by_cases hA : ∃ m, n < m ∧ m.totient = n.totient
  · obtain ⟨hlt, htot, hmin⟩ := f_up hA
    have h66 : A066659 n = f n := by
      unfold A066659
      rw [dif_pos hA]
      apply le_antisymm
      · exact Nat.find_min' hA ⟨hlt, htot⟩
      · exact hmin _ (Nat.find_spec hA).1 (Nat.find_spec hA).2
    rw [h66]
    omega
  · obtain ⟨hpos, htot, hmin⟩ := f_low hn hA
    have h66 : A066659 n = 0 := by
      unfold A066659
      rw [dif_neg hA]
    rw [h66, Nat.zero_max]
    apply le_antisymm
    · exact hmin _ hB.2.1 hB.2.2.1
    · exact hB.2.2.2 _ hpos htot

/-- `k ≤ 2 φ(k)^2`, and `k ≤ φ(k)^2` for odd `k`: the totient classes are finite. -/
private lemma tot_bound : ∀ k : ℕ, (Odd k → k ≤ k.totient ^ 2) ∧ k ≤ 2 * k.totient ^ 2 := by
  intro k
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p ^ e' := Nat.one_le_pow _ _ hp.pos
    have h2 := hp.two_le
    rcases Nat.lt_or_ge p 3 with h3 | h3
    · have hp2 : p = 2 := by omega
      subst hp2
      refine ⟨fun hodd => ?_, ?_⟩
      · exfalso
        rw [pow_succ] at hodd
        exact absurd (Nat.odd_mul.mp hodd).2 (by decide)
      · have : 2 ^ (e' + 1) = 2 ^ e' * 2 := pow_succ _ _
        rw [this]
        norm_num
        nlinarith
    · have hq : p ≤ (p - 1) ^ 2 := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
        simp only [show q + 3 - 1 = q + 2 by omega]
        nlinarith
      have key : p ^ (e' + 1) ≤ (p ^ e' * (p - 1)) ^ 2 := by
        calc p ^ (e' + 1) = p ^ e' * p := pow_succ _ _
          _ ≤ p ^ e' * (p ^ e' * (p - 1) ^ 2) := by
            apply Nat.mul_le_mul_left
            calc p ≤ (p - 1) ^ 2 := hq
              _ ≤ p ^ e' * (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ h1
          _ = (p ^ e' * (p - 1)) ^ 2 := by ring
      exact ⟨fun _ => key, by omega⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    refine ⟨fun hodd => ?_, ?_⟩
    · have hoa : Odd a := (Nat.odd_mul.mp hodd).1
      have hob : Odd b := (Nat.odd_mul.mp hodd).2
      calc a * b ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul (iha.1 hoa) (ihb.1 hob)
        _ = (a.totient * b.totient) ^ 2 := by ring
    · rcases Nat.even_or_odd a with hea | hoa
      · rcases Nat.even_or_odd b with heb | hob
        · exfalso
          have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp hea)
            (even_iff_two_dvd.mp heb)
          rw [hab] at h2
          omega
        · calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul iha.2 (ihb.1 hob)
            _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (iha.1 hoa) ihb.2
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring

private lemma class_bound {k n : ℕ} (hk : k.totient = n.totient) : k ≤ 2 * n.totient ^ 2 := by
  rw [← hk]
  exact (tot_bound k).2

private lemma inj_aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (ht : x.totient = y.totient) : f x ≠ f y := by
  intro heq
  have hxA : ∃ m, x < m ∧ m.totient = x.totient := ⟨y, hxy, ht.symm⟩
  obtain ⟨h1, _, h3⟩ := f_up hxA
  have hfx : f x ≤ y := h3 y hxy ht.symm
  by_cases hyA : ∃ m, y < m ∧ m.totient = y.totient
  · have := (f_up hyA).1
    omega
  · have := (f_low hy hyA).2.2 x hx ht
    omega

private lemma surj_aux {m : ℕ} (hm : 0 < m) : ∃ x, 0 < x ∧ f x = m := by
  classical
  let P : ℕ → Prop := fun k => 0 < k ∧ k.totient = m.totient
  by_cases hlow : ∃ k, k < m ∧ P k
  · obtain ⟨k, hk, hPk⟩ := hlow
    let p := Nat.findGreatest P (m - 1)
    have hp : P p := Nat.findGreatest_spec (by omega : k ≤ m - 1) hPk
    have hpb : p ≤ m - 1 := Nat.findGreatest_le (P := P) _
    have hpA : ∃ j, p < j ∧ j.totient = p.totient := ⟨m, by omega, hp.2.symm⟩
    obtain ⟨h1, h2, h3⟩ := f_up hpA
    have hle : f p ≤ m := h3 m (by omega) hp.2.symm
    refine ⟨p, hp.1, le_antisymm hle ?_⟩
    by_contra hlt
    push Not at hlt
    have hPf : P (f p) := ⟨by omega, h2.trans hp.2⟩
    have := Nat.le_findGreatest (P := P) (by omega : f p ≤ m - 1) hPf
    omega
  · push Not at hlow
    let q := Nat.findGreatest P (2 * m.totient ^ 2)
    have hq : P q := Nat.findGreatest_spec (class_bound (n := m) rfl) ⟨hm, rfl⟩
    have hqA : ¬ ∃ j, q < j ∧ j.totient = q.totient := by
      rintro ⟨j, hj, hjt⟩
      have hPj : P j := ⟨by omega, hjt.trans hq.2⟩
      have := Nat.le_findGreatest (P := P) (class_bound hPj.2) hPj
      omega
    obtain ⟨h1, h2, h3⟩ := f_low hq.1 hqA
    refine ⟨q, hq.1, le_antisymm (h3 m hm hq.2.symm) ?_⟩
    have := hlow (f q)
    by_contra hlt
    push Not at hlt
    exact this hlt ⟨h1, h2.trans hq.2⟩

open Fin.NatCast in
private lemma orbit {n : ℕ} (hn : 0 < n) :
    n ∈ Function.periodicPts a ∧ Function.minimalPeriod a n = A066412 n := by
  classical
  let S : Finset ℕ := (Finset.range (2 * n.totient ^ 2 + 1)).filter
    (fun k => 0 < k ∧ k.totient = n.totient)
  have memS : ∀ k, k ∈ S ↔ (0 < k ∧ k.totient = n.totient) := by
    intro k
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨Nat.lt_succ_of_le (class_bound h.2), h⟩
  have hnS : n ∈ S := (memS n).2 ⟨hn, rfl⟩
  have hsetS : {k : ℕ | k.totient = n.totient} = (S : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, memS]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        rw [Nat.totient_zero] at h
        have := Nat.totient_pos.mpr hn
        omega
      · exact h0
    · exact fun h => h.2
  have hcard : A066412 n = S.card := by
    unfold A066412
    rw [hsetS, Set.ncard_coe_finset]
  obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by
    have := Finset.card_pos.mpr ⟨n, hnS⟩
    omega⟩
  let e := S.orderIsoOfFin hr
  have eS : ∀ i, 0 < (e i : ℕ) ∧ (e i : ℕ).totient = n.totient := fun i => (memS _).1 (e i).2
  have epre : ∀ k, 0 < k → k.totient = n.totient → ∃ j, (e j : ℕ) = k := by
    intro k hk hkt
    obtain ⟨j, hj⟩ := e.surjective ⟨k, (memS k).2 ⟨hk, hkt⟩⟩
    exact ⟨j, by rw [hj]⟩
  have emono : ∀ i j, i < j → (e i : ℕ) < (e j : ℕ) := by
    intro i j hij
    exact e.strictMono hij
  have emono' : ∀ i j, (e i : ℕ) < (e j : ℕ) → i < j := by
    intro i j h
    by_contra hc
    push Not at hc
    have : (e j : ℕ) ≤ (e i : ℕ) := e.monotone hc
    omega
  have step : ∀ i, a (e i : ℕ) = (e (i + 1) : ℕ) := by
    intro i
    rw [a_eq_f _ (eS i).1]
    by_cases hi : (i : ℕ) < r
    · have hv : ((i + 1 : Fin (r + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt (by
        rw [Fin.lt_last_iff_ne_last]
        intro h
        rw [h] at hi
        simp at hi)
      have hlt : i < i + 1 := by
        rw [Fin.lt_def, hv]
        omega
      have hup : ∃ m, (e i : ℕ) < m ∧ m.totient = (e i : ℕ).totient :=
        ⟨e (i + 1), emono _ _ hlt, (eS _).2.trans (eS i).2.symm⟩
      obtain ⟨h1, h2, h3⟩ := f_up hup
      have hle := h3 _ (emono _ _ hlt) ((eS _).2.trans (eS i).2.symm)
      obtain ⟨j, hj⟩ := epre (f (e i)) (by omega) (h2.trans (eS i).2)
      have hij : i < j := emono' _ _ (by rw [hj]; exact h1)
      have hij' : i + 1 ≤ j := by
        rw [Fin.le_iff_val_le_val, hv]
        exact hij
      have : (e (i + 1) : ℕ) ≤ (e j : ℕ) := e.monotone hij'
      omega
    · have hil : i = Fin.last r := by
        ext
        simp only [Fin.val_last]
        omega
      have hi1 : i + 1 = 0 := by
        rw [hil]
        exact Fin.last_add_one r
      rw [hi1]
      have hnoup : ¬ ∃ m, (e i : ℕ) < m ∧ m.totient = (e i : ℕ).totient := by
        rintro ⟨m, hm, hmt⟩
        obtain ⟨j, hj⟩ := epre m (by omega) (hmt.trans (eS i).2)
        have : j ≤ i := by
          rw [hil]
          exact Fin.le_last j
        have := e.monotone this
        change (e j : ℕ) ≤ (e i : ℕ) at this
        omega
      obtain ⟨h1, h2, h3⟩ := f_low (eS i).1 hnoup
      have hle := h3 _ (eS 0).1 ((eS 0).2.trans (eS i).2.symm)
      obtain ⟨j, hj⟩ := epre (f (e i)) h1 (h2.trans (eS i).2)
      have : (e 0 : ℕ) ≤ (e j : ℕ) := e.monotone (Fin.zero_le j)
      omega
  have iter : ∀ (k : ℕ) (i : Fin (r + 1)), a^[k] (e i : ℕ) = (e (i + (k : Fin (r + 1))) : ℕ) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, step]
      congr 2
      rw [Nat.cast_succ, add_assoc]
  obtain ⟨i0, hi0⟩ := epre n hn rfl
  have hper : ∀ k, Function.IsPeriodicPt a k n ↔ (r + 1) ∣ k := by
    intro k
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← hi0, iter]
    constructor
    · intro h
      have h' : e (i0 + (k : Fin (r + 1))) = e i0 := Subtype.ext h
      have := e.injective h'
      have hk0 : (k : Fin (r + 1)) = 0 := by
        have := congrArg (fun x => x - i0) this
        simpa using this
      exact (Fin.natCast_eq_zero).mp hk0
    · intro h
      have hk0 : (k : Fin (r + 1)) = 0 := (Fin.natCast_eq_zero).mpr h
      rw [hk0, add_zero]
  have hpp : Function.IsPeriodicPt a (r + 1) n := (hper _).2 dvd_rfl
  have hmem : n ∈ Function.periodicPts a := Function.mk_mem_periodicPts (by omega) hpp
  refine ⟨hmem, ?_⟩
  rw [hcard, hr]
  apply Nat.dvd_antisymm
  · exact (Function.isPeriodicPt_iff_minimalPeriod_dvd).mp hpp
  · exact (hper _).1 (Function.isPeriodicPt_minimalPeriod a n)

end OMA.S_oeis_a262599_c2

open OMA.S_oeis_a262599_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262599_c2.main := by
  refine ⟨parent_main, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    exact a_pos hn
  · intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [a_eq_f x hx, a_eq_f y hy] at hxy
    have ht : x.totient = y.totient := by rw [← f_tot hx, hxy, f_tot hy]
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (inj_aux hx hy h ht)
    · exact h
    · exact absurd hxy.symm (inj_aux hy hx h ht.symm)
  · intro m hm
    simp only [Set.mem_ofPred_eq] at hm
    obtain ⟨x, hx, hfx⟩ := surj_aux hm
    exact ⟨x, hx, by rw [a_eq_f x hx, hfx]⟩
  · intro n hn
    rw [a_eq_f n hn, formula hn]
  · intro n hn
    exact orbit hn
