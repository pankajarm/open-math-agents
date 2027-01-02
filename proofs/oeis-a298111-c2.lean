import OMAStatements.S_oeis_a298111_c2
import Mathlib

/-!
Proof of the completing edition of A298111. The part for (i) is the proof file now on upstream
main (by @ceejcake), copied with namespaces renamed. Part (ii) is new here: `B5Compl.bb` is b
built by the rule that b(n) is the least integer above b(n-1) not among a(0), ..., a(n-1), with
a given by the equation; a(n) > b(n) for n >= 2, the gaps of b are at most 2 and the gaps of a
from a(2) on at least 2, which gives the complementarity; any solution agrees with this one by
induction.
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

-- Generic argument. Writing b n = n + J + 2 with a J < b n < a (J + 1), the recurrence becomes
-- a n = (c + 1) n + (t + 2 + d) + J + δ with δ ∈ {0, 1}, and two-sided bounds on a n - α n follow by
-- strong induction, where θ (c + θ) = 1 and α = c + 1 + θ.

namespace A298111old

set_option maxHeartbeats 3000000 in
theorem b_bounds {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a1 : a 1 = 2) (b0 : b 0 = 3) (t : ℕ) (c d : ℤ) (hc2 : 2 ≤ c) (hd : -3 ≤ d)
    (hr : ∀ m : ℕ, (a (m + 2) : ℤ) = 2 * b (m + t + 1) - b (m + t) + c * (m + 2) + d)
    (θ L U : ℝ) (hθ0 : 0 < θ) (hθ : θ * (c + θ) = 1)
    (hA : t + 3 + d + θ * (t - L) ≤ U)
    (hB : L ≤ t + 2 + d + θ * (t + 1 - c - θ - U))
    (hC : t + 3 + d - 2 * θ ≤ U) (hD : L ≤ t + 3 + d - 2 * θ) (M : ℝ)
    (hE : 2 + θ * (1 - L) < M) (hM : 3 ≤ M) :
    ∀ n : ℕ, 1 ≤ n →
      1 - θ * (U - 2) ≤ (b n : ℝ) - (1 + θ) * n ∧ (b n : ℝ) - (1 + θ) * n < M := by
  have ge (n) : n+3 ≤ b n := by
    induction n with
    | zero => omega
    | succ n ih => have h : b n < b (n+1) := hb (by omega); omega
  have dis (i j) : a i ≠ b j := fun e =>
    ((hc (b j) (by have := ge j; omega)).mp ⟨i,e⟩) ⟨j,rfl⟩
  have gap {f : ℕ → ℕ} (h : StrictMono f) {k x} (lo : f k < x) (hi : x < f (k+1)) : x ∉ Set.range f := by
    rintro ⟨j,rfl⟩
    have := h.lt_iff_lt.mp lo
    have := h.lt_iff_lt.mp hi
    omega
  have fill (j k x) (lo : a j < x) (hi : x < a (j+1)) (p : b k < x) (q : x ≤ b (k+1)) : b (k+1)=x := by
    by_contra h
    exact gap ha lo hi ((hc x (by omega)).mpr (gap hb p (by omega)))
  have hlow : ∀ m : ℕ, (m : ℤ) + t + 5 + c * (m + 2) + d ≤ a (m + 2) := by
    intro m
    have h1 := hr m
    have h2 := ge (m + t + 1)
    have h4 : b (m + t) < b (m + t + 1) := hb (by omega)
    omega
  have hS : ∀ n, ∃ J, 1 ≤ J ∧ b n = n + J + 2 ∧ a J < b n ∧ b n < a (J + 1) ∧
      (∀ k, n = k + 1 → (b n = b k + 1 ∨ (b n = b k + 2 ∧ b n = a J + 1 ∧ 2 ≤ J))) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
    match n, ih with
    | 0, _ =>
      have := dis 2 0
      have h : a 1 < a 2 := ha (by decide)
      refine ⟨1,le_rfl,by omega,by omega,?_,fun k hk => by omega⟩
      show b 0 < a 2
      omega
    | n+1, ih =>
      obtain ⟨J,hJ1,hbn,hJa,hJb,-⟩ := ih n (by omega)
      have hlt : b n < b (n+1) := hb (by omega)
      have hj := dis (J+1) (n+1)
      by_cases hcase : b n+1 = a (J+1)
      · obtain ⟨m,rfl⟩ : ∃ m, J = m+1 := ⟨J-1,by omega⟩
        have hl := hlow m
        have hgrow : a (m + 2) + 2 ≤ a (m + 3) := by
          have hmul : 2 * ((m : ℤ) + 2) ≤ c * (m + 2) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
          have hcase' : b n + 1 = a (m + 2) := hcase
          have hidx : m + t + 1 ≤ n := by omega
          have hgap : b (m + t + 1) ≤ b (m + t) + 2 := by
            obtain ⟨J', -, -, -, -, h⟩ := ih (m + t + 1) (by omega)
            rcases h (m + t) rfl with h | h <;> omega
          have e1 := hr m
          have e2 := hr (m + 1)
          have hs : b (m + t + 1) < b (m + t + 2) := hb (by omega)
          rw [show m + 1 + t + 1 = m + t + 2 by omega, show m + 1 + t = m + t + 1 by omega,
            show m + 1 + 2 = m + 3 by omega] at e2
          push_cast at e2
          have e3 : c * ((m : ℤ) + 1 + 2) = c * (m + 2) + c := by ring
          rw [e3] at e2
          omega
        have hcase' : b n + 1 = a (m + 2) := hcase
        have hne := dis (m+2) (n+1)
        have hnext := fill (m+2) n (b n+2) (by omega) (by change b n+2 < a (m+3); omega) (by omega) (by omega)
        refine ⟨m+2,by omega,by omega,by omega,?_,fun k hk => ?_⟩
        · show b (n+1) < a (m+3)
          omega
        · obtain rfl : k=n := by omega
          omega
      · have hnext := fill J n (b n+1) (by omega) (by omega) (by omega) (by omega)
        refine ⟨J,hJ1,by omega,by omega,by omega,fun k hk => ?_⟩
        obtain rfl : k=n := by omega
        omega
  have hAB : ∀ n : ℕ, 2 ≤ n → L ≤ (a n : ℝ) - (c + 1 + θ) * n ∧ (a n : ℝ) - (c + 1 + θ) * n ≤ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨J, hJ1, hbn, hJa, hJb, hgap⟩ := hS (m + t + 1)
      have hrec := hr m
      have hg := hgap (m + t) rfl
      have hval : ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ (J = 1 → e = 0) ∧
          (a (m + 2) : ℤ) = (c + 1) * (m + 2) + t + 2 + d + J + e := by
        rcases hg with h | ⟨h, -, hJ2⟩
        · refine ⟨0, le_rfl, by norm_num, fun _ => rfl, ?_⟩
          have e3 : (c + 1) * ((m : ℤ) + 2) = c * (m + 2) + m + 2 := by ring
          rw [e3]; omega
        · refine ⟨1, by norm_num, le_rfl, fun h => by omega, ?_⟩
          have e3 : (c + 1) * ((m : ℤ) + 2) = c * (m + 2) + m + 2 := by ring
          rw [e3]; omega
      obtain ⟨e, he0, he1, heJ, hval⟩ := hval
      have hvalR : (a (m + 2) : ℝ) = (c + 1) * (m + 2) + t + 2 + d + J + e := by exact_mod_cast hval
      have he0R : (0 : ℝ) ≤ e := by exact_mod_cast he0
      have he1R : (e : ℝ) ≤ 1 := by exact_mod_cast he1
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hidx : 2 ≤ J → J + 1 < m + 2 := by
        intro hJ2
        obtain ⟨q, rfl⟩ : ∃ q, J = q + 2 := ⟨J - 2, by omega⟩
        have hl := hlow q
        have hmul : 2 * ((q : ℤ) + 2) ≤ c * (q + 2) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
        omega
      push_cast
      constructor
      · by_cases h2 : J = 1 ∧ m = 0
        · obtain ⟨rfl, rfl⟩ := h2
          rw [hvalR]
          push_cast
          nlinarith
        · have hlt : J + 1 < m + 2 := by
            by_cases hJ2 : 2 ≤ J
            · exact hidx hJ2
            · omega
          have hu := (ih (J + 1) hlt (by omega)).2
          have hbR : ((m + t + 1 + J + 2 : ℕ) : ℝ) + 1 ≤ a (J + 1) := by
            have : m + t + 1 + J + 2 + 1 ≤ a (J + 1) := by omega
            exact_mod_cast this
          push_cast at hu hbR
          have key : (m : ℝ) + 2 + t + 1 - c - θ - U ≤ (c + θ) * J := by nlinarith
          have key2 := mul_le_mul_of_nonneg_left key hθ0.le
          have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
          rw [hvalR]
          nlinarith
      · by_cases hJ2 : 2 ≤ J
        · have hl := (ih J (by have := hidx hJ2; omega) hJ2).1
          have hbR : (a J : ℝ) + 1 ≤ ((m + t + 1 + J + 2 : ℕ) : ℝ) := by
            have : a J + 1 ≤ m + t + 1 + J + 2 := by omega
            exact_mod_cast this
          push_cast at hbR
          have key : (c + θ) * J ≤ (m : ℝ) + 2 + t - L := by nlinarith
          have key2 := mul_le_mul_of_nonneg_left key hθ0.le
          have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
          rw [hvalR]
          nlinarith
        · have hJe : J = 1 := by omega
          have he : e = 0 := heJ hJe
          subst hJe he
          rw [hvalR]
          push_cast
          nlinarith


  -- Conversion to b. With b n = n + J + 2 and a J < b n < a (J + 1), the upper bound on a (J + 1)
  -- and b n + 1 <= a (J + 1) give 1 - θ (U - 2) <= b n - (1 + θ) n; the lower bound on a J (J >= 2)
  -- and a J + 1 <= b n give b n - (1 + θ) n <= 2 + θ (1 - L), and J = 1 gives b n = n + 3.
  intro n hn
  obtain ⟨J, hJ1, hbn, hJa, hJb, -⟩ := hS n
  have hbnR : (b n : ℝ) = n + J + 2 := by exact_mod_cast hbn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hu := (hAB (J + 1) (by omega)).2
    have h1 : (b n : ℝ) + 1 ≤ a (J + 1) := by
      have : b n + 1 ≤ a (J + 1) := hJb
      exact_mod_cast this
    push_cast at hu
    have key : (n : ℝ) + 2 - U ≤ (c + θ) * (J + 1) := by nlinarith
    have key2 := mul_le_mul_of_nonneg_left key hθ0.le
    have key3 : θ * ((c + θ) * (J + 1)) = J + 1 := by rw [← mul_assoc, hθ, one_mul]
    rw [hbnR]
    nlinarith
  · by_cases hJ2 : 2 ≤ J
    · have hl := (hAB J hJ2).1
      have h1 : (a J : ℝ) + 1 ≤ b n := by
        have : a J + 1 ≤ b n := hJa
        exact_mod_cast this
      have key : (c + θ) * J ≤ (n : ℝ) + 1 - L := by nlinarith
      have key2 := mul_le_mul_of_nonneg_left key hθ0.le
      have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
      rw [hbnR]
      nlinarith
    · have hJe : J = 1 := by omega
      subst hJe
      rw [hbnR]
      push_cast
      nlinarith

end A298111old

open OMA.S_oeis_a298111_c2 in
theorem A298111old.old_main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    1 / 5 < (b n : ℝ) - n * Real.sqrt 2 ∧ (b n : ℝ) - n * Real.sqrt 2 < 3 := by
  rintro a b ⟨a0, a1, b0, b1, b2, hrec, ha, hb, hc'⟩ n hn
  have hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b) := fun m hm => by
    have := hc' m hm; tauto
  have h0 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hl : (1.4142:ℝ) < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < 1.4143 := by nlinarith
  have hr : ∀ m : ℕ, (a (m + 2) : ℤ) =
      2 * b (m + 1 + 1) - b (m + 1) + (2 : ℤ) * (m + 2) + (0 : ℤ) := by
    intro m
    have h := hrec (m + 2) (by omega)
    rw [a0, a1] at h
    simp only [show m + 2 - 1 = m + 1 by omega] at h
    simp only [show m + 1 + 1 = m + 2 by omega]
    push_cast at h ⊢
    linarith
  have hb' := A298111old.b_bounds ha hb hc a1 b0 1 2 (0) (by norm_num) (by norm_num) hr
    (Real.sqrt 2 - 1) (1.2) (3.925) (by linarith) (by push_cast; nlinarith)
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
    (by push_cast; nlinarith) 3 (by nlinarith) le_rfl n hn
  obtain ⟨h1, h2⟩ := hb'
  constructor <;> nlinarith


open OMA.S_oeis_a298111_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298111_c2.main := by
  have hc : 2 ≤ 2 := le_rfl
  have conv : ∀ a b : ℕ → ℕ, a 0 = 1 → a 1 = 2 →
      (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b n - a 0 * b (n - 1) + 2 * n) →
      ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = 2 * b n - b (n - 1) + ((2 : ℕ) : ℤ) * n := by
    intro a b a0 a1 h n hn
    have := h n hn
    rw [a0, a1] at this
    push_cast at this ⊢
    linarith
  refine ⟨A298111old.old_main, ⟨(B5Compl.aval 2 (B5Compl.bb 2), B5Compl.bb 2), ?_, ?_⟩⟩
  · refine ⟨rfl, rfl, B5Compl.bb0 2, B5Compl.bb1 2, B5Compl.bb2 2, fun n hn => ?_,
      B5Compl.A_mono 2 hc, B5Compl.bb_mono 2, fun m hm => ?_⟩
    · have := B5Compl.A_rec 2 n hn
      show _ = ((2 : ℕ) : ℤ) * _ - ((1 : ℕ) : ℤ) * _ + _
      push_cast at this ⊢
      linarith
    · have := B5Compl.compl 2 m hm
      tauto
  · rintro ⟨a, b⟩ ⟨a0, a1, b0, -, -, hr, ha, hb, hco⟩
    have hco' : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b) := fun m hm => by
      have := hco m hm; tauto
    have hr' := conv a b a0 a1 hr
    have hbb := B5Compl.sol_unique 2 hb hco' a0 a1 b0 hr'
    have haa := B5Compl.sol_aval 2 hb a0 a1 hr'
    subst hbb
    simp only [Prod.mk.injEq]
    exact ⟨haa, trivial⟩
