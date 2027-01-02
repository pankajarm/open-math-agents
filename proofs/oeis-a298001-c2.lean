import OMAStatements.S_oeis_a298001_c2
import Mathlib

/-!
Proof of the completing edition of A298001. The part for (i) is the proof file now on upstream
main (shorter proof by Zan Perko, @zanperko, PR #122309), copied with its theorem renamed. Part
(ii) is new here: `B5Compl.bb` is b built by the rule that b(n) is the least integer above
b(n-1) not among a(0), ..., a(n-1), with a given by the equation; a(n) > b(n) for n >= 2, the
gaps of b are at most 2 and the gaps of a from a(2) on at least 2, which gives the
complementarity; any solution agrees with this one by induction.
-/

namespace B5Compl

variable (c : ℕ)

def aval (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (i + 2) => 2 * b (i + 2) - b (i + 1) + c * (i + 2)

noncomputable def bb : ℕ → ℕ
  | 0 => 3
  | (n + 1) => sInf {m | bb n < m ∧
      ∀ i ≤ n, m ≠ aval c (fun j => if _h : j < n + 1 then bb j else 0) i}

theorem aval_congr (b b' : ℕ → ℕ) (i : ℕ) (h : ∀ j ≤ i, b j = b' j) : aval c b i = aval c b' i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => simp only [aval, h (i + 2) le_rfl, h (i + 1) (by omega)]

def SS (n : ℕ) : Set ℕ := {m | bb c n < m ∧ ∀ i ≤ n, m ≠ aval c (bb c) i}

theorem bb_eq (n : ℕ) : bb c (n + 1) = sInf (SS c n) := by
  rw [bb, SS]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [aval_congr c (bb c) (fun j => if _h : j < n + 1 then bb c j else 0) i
      (fun j hj => by simp [show j < n + 1 by omega])]
    exact h2 i hi
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [← aval_congr c (bb c) (fun j => if _h : j < n + 1 then bb c j else 0) i
      (fun j hj => by simp [show j < n + 1 by omega])]
    exact h2 i hi

theorem SS_ne (n : ℕ) : (SS c n).Nonempty := by
  refine ⟨bb c n + 1 + ∑ i ∈ Finset.range (n + 1), aval c (bb c) i, by omega, fun i hi => ?_⟩
  have : aval c (bb c) i ≤ ∑ i ∈ Finset.range (n + 1), aval c (bb c) i :=
    Finset.single_le_sum (f := fun i => aval c (bb c) i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

theorem bb_mem (n : ℕ) : bb c (n + 1) ∈ SS c n := by
  rw [bb_eq]; exact Nat.sInf_mem (SS_ne c n)

theorem bb_le (n m : ℕ) (h : m ∈ SS c n) : bb c (n + 1) ≤ m := by
  rw [bb_eq]; exact Nat.sInf_le h

theorem bb_succ (n : ℕ) : bb c n < bb c (n + 1) := (bb_mem c n).1

theorem bb_mono : StrictMono (bb c) := strictMono_nat_of_lt_succ (bb_succ c)

theorem bb0 : bb c 0 = 3 := by simp [bb]

theorem bb_ge (n : ℕ) : n + 3 ≤ bb c n := by
  induction n with
  | zero => simp [bb]
  | succ k ih => have := bb_succ c k; omega

theorem bb1 : bb c 1 = 4 := by
  have h1 : bb c 0 < bb c 1 := bb_succ c 0
  have h2 : bb c 1 ≤ 4 := bb_le c 0 4 ⟨by simp [bb], fun i hi => by
    obtain rfl : i = 0 := by omega
    simp [aval]⟩
  rw [bb0] at h1
  omega

theorem bb2 : bb c 2 = 5 := by
  have h1 : bb c 1 < bb c 2 := bb_succ c 1
  have h2 : bb c 2 ≤ 5 := bb_le c 1 5 ⟨by rw [bb1]; omega, fun i hi => by
    interval_cases i <;> simp [aval]⟩
  rw [bb1] at h1
  omega

theorem A_succ2 (i : ℕ) : aval c (bb c) (i + 2) = 2 * bb c (i + 2) - bb c (i + 1) + c * (i + 2) := rfl

theorem A_gt (i : ℕ) : bb c (i + 2) < aval c (bb c) (i + 2) := by
  rw [A_succ2]; have : bb c (i + 1) < bb c (i + 2) := bb_succ c (i + 1)
  have h2 : 0 ≤ c * (i + 2) := Nat.zero_le _
  omega

theorem A_small (i : ℕ) (h : i ≤ 1) : aval c (bb c) i ≤ 2 := by
  interval_cases i <;> simp [aval]

theorem spread (N : ℕ) (h : ∀ i, 2 ≤ i → i < N → aval c (bb c) i + 2 ≤ aval c (bb c) (i + 1)) :
    ∀ i' i, 2 ≤ i → i < i' → i' ≤ N → aval c (bb c) i + 2 ≤ aval c (bb c) i' := by
  intro i'
  induction i' with
  | zero => intro i _ h; omega
  | succ k ih =>
    intro i hi hik hk
    rcases Nat.lt_or_ge i k with h1 | h1
    · have := ih i hi h1 (by omega); have := h k (by omega) (by omega); omega
    · have : i = k := by omega
      subst this; exact h i hi (by omega)

theorem cstep (hc : 2 ≤ c) (j : ℕ) (g : bb c (j + 2) ≤ bb c (j + 1) + 2) :
    aval c (bb c) (j + 2) + 2 ≤ aval c (bb c) (j + 3) := by
  have s1 : bb c (j + 1) < bb c (j + 2) := bb_succ c (j + 1)
  have s2 : bb c (j + 2) < bb c (j + 3) := bb_succ c (j + 2)
  have e : c * (j + 1 + 2) = c * (j + 2) + c := by ring
  rw [show j + 3 = (j + 1) + 2 by omega, A_succ2, A_succ2, e]
  rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega]
  omega

theorem bb_gap (hc : 2 ≤ c) : ∀ k, bb c (k + 1) ≤ bb c k + 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hcons : ∀ i, 2 ≤ i → i < k → aval c (bb c) i + 2 ≤ aval c (bb c) (i + 1) := by
      intro i hi hin
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      exact cstep c hc j (ih (j + 1) (by omega))
    have hsp := spread c k hcons
    by_contra hcon
    have h1 : bb c k + 1 ∉ SS c k := fun hm => by have := bb_le c k _ hm; omega
    have h2 : bb c k + 2 ∉ SS c k := fun hm => by have := bb_le c k _ hm; omega
    simp only [SS, Set.mem_ofPred_eq, not_and, not_forall, not_not] at h1 h2
    obtain ⟨i, hi, e1⟩ := h1 (by omega)
    obtain ⟨i', hi', e2⟩ := h2 (by omega)
    have g4 := bb_ge c k
    have hi2 : 2 ≤ i := by
      by_contra h; have := A_small c i (by omega); omega
    have hi2' : 2 ≤ i' := by
      by_contra h; have := A_small c i' (by omega); omega
    rcases lt_trichotomy i i' with h | h | h
    · have := hsp i' i hi2 h hi'; omega
    · subst h; omega
    · have := hsp i i' hi2' h hi; omega

theorem A_succ (hc : 2 ≤ c) (i : ℕ) : aval c (bb c) i < aval c (bb c) (i + 1) := by
  match i with
  | 0 => simp [aval]
  | 1 =>
    have h1 : bb c 2 < aval c (bb c) 2 := A_gt c 0
    rw [bb2] at h1
    have h : aval c (bb c) 1 = 2 := rfl
    show aval c (bb c) 1 < aval c (bb c) 2
    omega
  | j + 2 =>
    have h1 : aval c (bb c) (j + 2) + 2 ≤ aval c (bb c) (j + 3) := cstep c hc j (bb_gap c hc (j + 1))
    show aval c (bb c) (j + 2) < aval c (bb c) (j + 3)
    omega

theorem A_mono (hc : 2 ≤ c) : StrictMono (aval c (bb c)) := strictMono_nat_of_lt_succ (A_succ c hc)

theorem compl (m : ℕ) (hm : 0 < m) : m ∈ Set.range (aval c (bb c)) ↔ m ∉ Set.range (bb c) := by
  constructor
  · rintro ⟨i, rfl⟩ ⟨n, hn⟩
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have := A_small c i (by omega); have := bb_ge c n; omega
    rcases Nat.lt_or_ge i n with hni | hni
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact (bb_mem c k).2 i (by omega) hn
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have h1 := A_gt c j
      have h2 : bb c n ≤ bb c (j + 2) := (bb_mono c).monotone hni
      omega
  · intro hnb
    rcases Nat.lt_or_ge m 3 with h3 | h3
    · interval_cases m
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hex : ∃ n, m < bb c (n + 1) := ⟨m, by have := bb_ge c (m + 1); omega⟩
    have hlt : m < bb c (Nat.find hex + 1) := Nat.find_spec hex
    have hge : bb c (Nat.find hex) ≤ m := by
      rcases hnn : Nat.find hex with _ | k
      · rw [bb0]; omega
      · have := Nat.find_min hex (show k < Nat.find hex by omega)
        omega
    have hne : bb c (Nat.find hex) ≠ m := fun h => hnb ⟨_, h⟩
    have hns : m ∉ SS c (Nat.find hex) := fun hm => by have := bb_le c _ m hm; omega
    simp only [SS, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hns
    obtain ⟨i, _, e⟩ := hns (by omega)
    exact ⟨i, e.symm⟩

theorem sol_aval {a b : ℕ → ℕ} (hb : StrictMono b) (a0 : a 0 = 1) (a1 : a 1 = 2)
    (hr : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = 2 * b n - b (n - 1) + c * n) : a = aval c b := by
  funext n
  match n with
  | 0 => simp [aval, a0]
  | 1 => simp [aval, a1]
  | i + 2 =>
    have e := hr (i + 2) (by omega)
    have s : b (i + 1) < b (i + 2) := hb (by omega)
    simp only [show i + 2 - 1 = i + 1 by omega] at e
    simp only [aval]
    have e2 : ((c * (i + 2) : ℕ) : ℤ) = (c : ℤ) * ((i : ℤ) + 2) := by push_cast; ring
    push_cast at e
    omega

theorem A_rec (n : ℕ) (hn : 2 ≤ n) :
    (aval c (bb c) n : ℤ) = 2 * bb c n - bb c (n - 1) + c * n := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have s : bb c (i + 1) < bb c (i + 2) := bb_succ c (i + 1)
  simp only [A_succ2, show i + 2 - 1 = i + 1 by omega]
  push_cast
  omega

theorem sol_unique {a b : ℕ → ℕ} (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a0 : a 0 = 1) (a1 : a 1 = 2) (b0 : b 0 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = 2 * b n - b (n - 1) + c * n) : b = bb c := by
  have hA := sol_aval c hb a0 a1 hr
  have key : ∀ n, ∀ j ≤ n, b j = bb c j := by
    intro n
    induction n with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              rw [b0, bb0]
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact ih j (by omega)
      obtain rfl : j = k + 1 := by omega
      have hAk : ∀ i ≤ k, a i = aval c (bb c) i := by
        intro i hi
        rw [hA]; exact aval_congr c b (bb c) i (fun j hj => ih j (by omega))
      have hprev : b k = bb c k := ih k le_rfl
      have hpos : 0 < b (k + 1) := by have := hb.monotone (Nat.zero_le (k + 1)); omega
      have hmem : b (k + 1) ∈ SS c k := by
        refine ⟨by rw [← hprev]; exact hb (by omega), fun i hi he => ?_⟩
        exact ((hc _ hpos).1 ⟨i, by rw [hAk i hi]; exact he.symm⟩) ⟨k + 1, rfl⟩
      have h1 := bb_le c k _ hmem
      by_contra hne
      have hlt : bb c (k + 1) < b (k + 1) := by omega
      have hm := bb_mem c k
      have hpos' : 0 < bb c (k + 1) := by have := bb_ge c (k + 1); omega
      have hnb : bb c (k + 1) ∉ Set.range b := by
        rintro ⟨j, hj⟩
        have hm1 := hm.1
        rw [← hprev] at hm1
        rcases Nat.lt_or_ge j (k + 1) with h2 | h2
        · have := hb.monotone (show j ≤ k by omega); omega
        · rcases Nat.eq_or_lt_of_le h2 with h3 | h3
          · subst h3; omega
          · have := hb h3; omega
      obtain ⟨j, hj⟩ := (hc _ hpos').2 hnb
      rcases Nat.lt_or_ge j (k + 1) with h2 | h2
      · exact hm.2 j (by omega) (by rw [← hAk j (by omega)]; exact hj.symm)
      · rcases Nat.lt_or_ge j 2 with h3 | h3
        · have : a j ≤ 2 := by
            interval_cases j <;> omega
          have := bb_ge c (k + 1); omega
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
          have e : a (i + 2) = aval c b (i + 2) := by rw [hA]
          have s : b (i + 1) < b (i + 2) := hb (by omega)
          have hmono : b (k + 1) ≤ b (i + 2) := hb.monotone (by omega)
          simp only [aval] at e
          omega
  funext n
  exact key n n le_rfl

end B5Compl

theorem A298001old.old_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 → b 2 = 5 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b n : ℤ) - (a 0 : ℤ) * (b (n - 1) : ℤ) + 3 * (n : ℤ)) →
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) - (n : ℝ) * ((5 + Real.sqrt 13) / 2) < 4 := by
  intro a b s v c d f o p t e n w
  have r : ∀ m, a (m+1+1) + b (m+1) = 2 * b (m+1+1) + 3*m+6 := fun m => by
    have h := e (m+1+1) (by omega)
    simp [d, f] at h
    omega
  have g : ∀ n, n + 3 ≤ b n := fun n => by simpa [o] using v.add_le_nat n 0
  have M : ∀ n, b n < b (n+1) := fun n => v n.lt_succ_self
  have K : ∀ n y J, b n < y → a J < y → y < a (J+1) → b (n+1) ≤ y := fun n y J h p q => by
    obtain ⟨k, rfl⟩ : y ∈ Set.range b := by
      by_contra u
      obtain ⟨i, h⟩ := (c y (by omega)).2 u
      have := @s.lt_iff_lt _ _ _ _ _ J i
      have := @s.lt_iff_lt _ _ _ _ _ i (J+1)
      omega
    exact v.monotone (v.lt_iff_lt.1 h)
  have S : ∀ n, ∃ j, b n = n+j+3 ∧ a (j+1) < b n ∧ b n < a (j+1+1) ∧
      ∀ k, n = k+1 → b n ≤ b k + 2 := fun n => n.strong_induction_on fun n I => by
    rcases n with _ | n
    · exact ⟨0, by omega, by simp [*], by have := r 0; simp [p, t] at this ⊢; omega, by simp⟩
    · obtain ⟨j, G, H, L, -⟩ := I n n.lt_succ_self
      have := M n
      by_cases F : b n + 1 = a (j+1+1)
      · have := r j
        have := r (j+1)
        have := M (j+1)
        have := M (j+1+1)
        obtain ⟨_, -, -, -, h⟩ := I (j+1+1) (by omega)
        have := h (j+1) rfl
        have := K n (b n + 2) (j+1+1) (by omega) (by omega) (by omega)
        have : a (j+1+1) ≠ b (n+1) := fun h => (c _ (by omega)).1 ⟨_, h⟩ ⟨_, rfl⟩
        refine ⟨j+1, ?_, ?_, ?_, fun k h => by cases h; omega⟩ <;> omega
      · have := K n (b n + 1) (j+1) (by omega) (by omega) (by omega)
        refine ⟨j, ?_, ?_, ?_, fun k h => by cases h; omega⟩ <;> omega
  have z := Real.sqrt_nonneg 13
  have x := Real.mul_self_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have D : √13 ≤ 3.606 := by nlinarith
  have Y : ∀ k : ℝ, √13*√13*k = 13*k := fun k => by rw [x]
  have B : ∀ n : ℕ, 1.4 ≤ a (n+1+1) - (n+1+1)*((5+√13)/2) ∧
      a (n+1+1) - (n+1+1)*((5+√13)/2) ≤ 3.9 := fun m => m.strong_induction_on fun m I => by
    obtain ⟨j, G, H, L, N⟩ := S (m+1+1)
    have := N (m+1) rfl
    have := r m
    have := M (m+1)
    have := g (m+1)
    have E : j < m ∨ m = 0 ∧ j = 0 := by
      rcases j with _ | q
      · omega
      · have := r q
        have := M (q+1)
        omega
    obtain ⟨O, R⟩ : 4*m+12+j ≤ a (m+1+1) ∧ m+j+6 ≤ a (j+1+1) := by omega
    rify at O R
    constructor
    · rcases E with h | ⟨rfl, -⟩
      · have u := (I j h).2
        nlinarith [Y j]
      · norm_num at O ⊢
        linarith
    · rcases j with _ | q
      · have T : a (m+1+1) ≤ 4*m+12 := by omega
        rify at T
        nlinarith
      · have l := (I q (by omega)).1
        obtain ⟨P, Q⟩ : a (m+1+1) ≤ 4*m+14+q ∧ a (q+1+1) + 1 ≤ m+q+6 := by omega
        rify at P Q
        nlinarith [Y q]
  rcases n with _ | _ | k
  · omega
  · norm_num [f]
    linarith
  · have := (B k).2
    push_cast
    linarith


open OMA.S_oeis_a298001_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298001_c2.main := by
  have hc : 2 ≤ 3 := by norm_num
  have conv : ∀ a b : ℕ → ℕ, a 0 = 1 → a 1 = 2 →
      (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b n : ℤ) - (a 0 : ℤ) * (b (n - 1) : ℤ) + 3 * (n : ℤ)) →
      ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = 2 * b n - b (n - 1) + ((3 : ℕ) : ℤ) * n := by
    intro a b a0 a1 h n hn
    have := h n hn
    rw [a0, a1] at this
    push_cast at this ⊢
    linarith
  refine ⟨A298001old.old_main, ⟨(B5Compl.aval 3 (B5Compl.bb 3), B5Compl.bb 3), ?_, ?_⟩⟩
  · refine ⟨B5Compl.A_mono 3 hc, B5Compl.bb_mono 3, B5Compl.compl 3, rfl, rfl, B5Compl.bb0 3,
      B5Compl.bb1 3, B5Compl.bb2 3, fun n hn => ?_⟩
    have := B5Compl.A_rec 3 n hn
    show _ = ((2 : ℕ) : ℤ) * _ - ((1 : ℕ) : ℤ) * _ + _
    push_cast at this ⊢
    linarith
  · rintro ⟨a, b⟩ ⟨ha, hb, hco, a0, a1, b0, -, -, hr⟩
    have hr' := conv a b a0 a1 hr
    have hbb := B5Compl.sol_unique 3 hb hco a0 a1 b0 hr'
    have haa := B5Compl.sol_aval 3 hb a0 a1 hr'
    subst hbb
    simp only [Prod.mk.injEq]
    exact ⟨haa, trivial⟩
