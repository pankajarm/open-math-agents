import OMAStatements.S_oeis_a294425_c2
import Mathlib

/-!
Proof of the completing edition of A294425. The part for (i) is the proof file now on upstream
main, copied with its theorem renamed. Part (ii) is new here: `B5Compl2.bb` is b built by the
rule that b(n) is the least integer above b(n-1) not among a(0), ..., a(n), with a given by the
equation; a(n+1) > b(n) gives the complementarity, and any solution agrees with this one by
induction.
-/

namespace B5Compl2

def aval (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | (i + 2) => aval b (i + 1) + aval b i + 2 * b (i + 1) - b i - 1

noncomputable def bb : ℕ → ℕ
  | 0 => 2
  | (n + 1) => sInf {m | bb n < m ∧
      ∀ i ≤ n + 1, m ≠ aval (fun j => if _h : j < n + 1 then bb j else 0) i}

theorem aval_congr (b b' : ℕ → ℕ) : ∀ i, (∀ j < i, b j = b' j) → aval b i = aval b' i
  | 0, _ => rfl
  | 1, _ => rfl
  | i + 2, h => by
    simp only [aval, h (i + 1) (by omega), h i (by omega),
      aval_congr b b' (i + 1) (fun j hj => h j (by omega)), aval_congr b b' i (fun j hj => h j (by omega))]

theorem A_pos {b : ℕ → ℕ} (hb : StrictMono b) : ∀ i, 1 ≤ aval b i ∧ 1 ≤ aval b (i + 1) := by
  intro i
  induction i with
  | zero => simp [aval]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : aval b (k + 2) = aval b (k + 1) + aval b k + 2 * b (k + 1) - b k - 1 := rfl
    have s : b k < b (k + 1) := hb (by omega)
    show 1 ≤ aval b (k + 2)
    omega

theorem A_gt {b : ℕ → ℕ} (hb : StrictMono b) (b0 : b 0 = 2) (i : ℕ) : b i < aval b (i + 1) := by
  match i with
  | 0 => simp [aval, b0]
  | j + 1 =>
    have e : aval b (j + 2) = aval b (j + 1) + aval b j + 2 * b (j + 1) - b j - 1 := rfl
    have s : b j < b (j + 1) := hb (by omega)
    have p := A_pos hb j
    show b (j + 1) < aval b (j + 2)
    omega

theorem A_succ {b : ℕ → ℕ} (hb : StrictMono b) (i : ℕ) : aval b i < aval b (i + 1) := by
  match i with
  | 0 => simp [aval]
  | j + 1 =>
    have e : aval b (j + 2) = aval b (j + 1) + aval b j + 2 * b (j + 1) - b j - 1 := rfl
    have s : b j < b (j + 1) := hb (by omega)
    have p := A_pos hb j
    show aval b (j + 1) < aval b (j + 2)
    omega

def SS (n : ℕ) : Set ℕ := {m | bb n < m ∧ ∀ i ≤ n + 1, m ≠ aval bb i}

theorem bb_eq (n : ℕ) : bb (n + 1) = sInf (SS n) := by
  rw [bb, SS]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [aval_congr bb (fun j => if _h : j < n + 1 then bb j else 0) i
      (fun j hj => by simp [show j < n + 1 by omega])]
    exact h2 i hi
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [← aval_congr bb (fun j => if _h : j < n + 1 then bb j else 0) i
      (fun j hj => by simp [show j < n + 1 by omega])]
    exact h2 i hi

theorem SS_ne (n : ℕ) : (SS n).Nonempty := by
  refine ⟨bb n + 1 + ∑ i ∈ Finset.range (n + 2), aval bb i, by omega, fun i hi => ?_⟩
  have : aval bb i ≤ ∑ i ∈ Finset.range (n + 2), aval bb i :=
    Finset.single_le_sum (f := fun i => aval bb i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

theorem bb_mem (n : ℕ) : bb (n + 1) ∈ SS n := by
  rw [bb_eq]; exact Nat.sInf_mem (SS_ne n)

theorem bb_le (n m : ℕ) (h : m ∈ SS n) : bb (n + 1) ≤ m := by
  rw [bb_eq]; exact Nat.sInf_le h

theorem bb_succ (n : ℕ) : bb n < bb (n + 1) := (bb_mem n).1

theorem bb_mono : StrictMono bb := strictMono_nat_of_lt_succ bb_succ

theorem bb0 : bb 0 = 2 := by simp [bb]

theorem bb_ge (n : ℕ) : n + 2 ≤ bb n := by
  induction n with
  | zero => simp [bb]
  | succ k ih => have := bb_succ k; omega

theorem bb1 : bb 1 = 4 := by
  have h1 : bb 0 < bb 1 := bb_succ 0
  have h2 : bb 1 ≤ 4 := bb_le 0 4 ⟨by rw [bb0]; omega, fun i hi => by
    interval_cases i <;> simp [aval]⟩
  have h3 : bb 1 ∈ SS 0 := bb_mem 0
  have h4 := h3.2 1 le_rfl
  simp only [aval] at h4
  rw [bb0] at h1
  omega

theorem compl (m : ℕ) (hm : 0 < m) : m ∈ Set.range (aval bb) ↔ m ∉ Set.range bb := by
  constructor
  · rintro ⟨i, rfl⟩ ⟨n, hn⟩
    rcases Nat.lt_or_ge n i with hni | hni
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 := A_gt bb_mono bb0 j
      have h2 : bb n ≤ bb j := bb_mono.monotone (by omega)
      omega
    · rcases n with _ | k
      · rw [bb0] at hn
        interval_cases i
        simp [aval] at hn
      · exact (bb_mem k).2 i (by omega) hn
  · intro hnb
    rcases Nat.lt_or_ge m 3 with h3 | h3
    · interval_cases m
      · exact ⟨0, rfl⟩
      · exact absurd ⟨0, bb0⟩ hnb
    have hex : ∃ n, m < bb (n + 1) := ⟨m, by have := bb_ge (m + 1); omega⟩
    have hlt : m < bb (Nat.find hex + 1) := Nat.find_spec hex
    have hge : bb (Nat.find hex) ≤ m := by
      rcases hnn : Nat.find hex with _ | k
      · rw [bb0]; omega
      · have := Nat.find_min hex (show k < Nat.find hex by omega)
        omega
    have hne : bb (Nat.find hex) ≠ m := fun h => hnb ⟨_, h⟩
    have hns : m ∉ SS (Nat.find hex) := fun hm => by have := bb_le _ m hm; omega
    simp only [SS, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hns
    obtain ⟨i, _, e⟩ := hns (by omega)
    exact ⟨i, e.symm⟩

theorem A_rec {b : ℕ → ℕ} (hb : StrictMono b) (n : ℕ) (hn : 2 ≤ n) :
    (aval b n : ℤ) = aval b (n - 1) + aval b (n - 2) + 2 * b (n - 1) - b (n - 2) - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have s : b i < b (i + 1) := hb (by omega)
  have e : aval b (i + 2) = aval b (i + 1) + aval b i + 2 * b (i + 1) - b i - 1 := rfl
  simp only [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega]
  omega

theorem sol_aval {a b : ℕ → ℕ} (hb : StrictMono b) (a0 : a 0 = 1) (a1 : a 1 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 2) + 2 * b (n - 1) - b (n - 2) - 1) :
    a = aval b := by
  have key : ∀ i, a i = aval b i ∧ a (i + 1) = aval b (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨a0, a1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e := hr (k + 2) (by omega)
      have e2 := A_rec hb (k + 2) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at e e2
      rw [ih.1, ih.2] at e
      show a (k + 2) = aval b (k + 2)
      omega
  funext i
  exact (key i).1

theorem sol_unique {a b : ℕ → ℕ} (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a0 : a 0 = 1) (a1 : a 1 = 3) (b0 : b 0 = 2)
    (hr : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 2) + 2 * b (n - 1) - b (n - 2) - 1) :
    b = bb := by
  have hA := sol_aval hb a0 a1 hr
  have key : ∀ n, ∀ j ≤ n, b j = bb j := by
    intro n
    induction n with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              rw [b0, bb0]
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact ih j (by omega)
      obtain rfl : j = k + 1 := by omega
      have hAk : ∀ i ≤ k + 1, a i = aval bb i := by
        intro i hi
        rw [hA]; exact aval_congr b bb i (fun j hj => ih j (by omega))
      have hprev : b k = bb k := ih k le_rfl
      have hpos : 0 < b (k + 1) := by have := hb.monotone (Nat.zero_le (k + 1)); omega
      have hmem : b (k + 1) ∈ SS k := by
        refine ⟨by rw [← hprev]; exact hb (by omega), fun i hi he => ?_⟩
        exact ((hc _ hpos).1 ⟨i, by rw [hAk i hi]; exact he.symm⟩) ⟨k + 1, rfl⟩
      have h1 := bb_le k _ hmem
      by_contra hne
      have hlt : bb (k + 1) < b (k + 1) := by omega
      have hm := bb_mem k
      have hpos' : 0 < bb (k + 1) := by have := bb_ge (k + 1); omega
      have hnb : bb (k + 1) ∉ Set.range b := by
        rintro ⟨j, hj⟩
        have hm1 := hm.1
        rw [← hprev] at hm1
        rcases Nat.lt_or_ge j (k + 1) with h2 | h2
        · have := hb.monotone (show j ≤ k by omega); omega
        · rcases Nat.eq_or_lt_of_le h2 with h3 | h3
          · subst h3; omega
          · have := hb h3; omega
      obtain ⟨j, hj⟩ := (hc _ hpos').2 hnb
      rcases Nat.lt_or_ge j (k + 2) with h2 | h2
      · exact hm.2 j (by omega) (by rw [← hAk j (by omega)]; exact hj.symm)
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have e : a (i + 1) = aval b (i + 1) := by rw [hA]
        have g := A_gt hb b0 i
        have hmono : b (k + 1) ≤ b i := hb.monotone (by omega)
        omega
  funext n
  exact key n n le_rfl

end B5Compl2

open goldenRatio Real Filter

theorem A294425old.old_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 3 → b 0 = 2 → b 1 = 4 →
    (∀ n : ℕ, 2 ≤ n →
      (a n : ℤ) = a (n - 1) + a (n - 2) + 2 * b (n - 1) - b (n - 2) - 1) →
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
      (nhds ((1 + Real.sqrt 5) / 2)) := by
  intro a b A B c _ _ _ _ r
  have P n : a (n+1) + a n ≤ a (n+2) ∧ a (n+2) ≤ a (n+1) + a n + 4 * b (n+1) := by
    have : _ ∧ _ ∧ _ := ⟨r (n+2), @B n (n+1), B.add_le_nat n 0⟩
    lia
  have Q n : ¬b n + 2 < b (n+1) := by
    intro
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨@B 0 n, @A j i, @A (i+1) j, @A 0 (i-1), P (i-1)⟩
    lia +mbtc
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm ?_ (by simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 p).comp (tendsto_add_atTop_nat 2)).const_mul (4*φ^2)))
  intro n
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 4 * (n+2)^2 ∧ φ < 2 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;> nlinarith [P n, Q n, goldenRatio_sq]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div, norm_natCast]
  exact (div_le_div₀ (by positivity) t q g).trans_eq (by rw [pow_add]; field_simp)


open OMA.S_oeis_a294425_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a294425_c2.main := by
  refine ⟨A294425old.old_main, ⟨(B5Compl2.aval B5Compl2.bb, B5Compl2.bb), ?_, ?_⟩⟩
  · exact ⟨strictMono_nat_of_lt_succ (B5Compl2.A_succ B5Compl2.bb_mono), B5Compl2.bb_mono,
      B5Compl2.compl, rfl, rfl, B5Compl2.bb0, B5Compl2.bb1, B5Compl2.A_rec B5Compl2.bb_mono⟩
  · rintro ⟨a, b⟩ ⟨-, hb, hco, a0, a1, b0, -, hr⟩
    have hbb := B5Compl2.sol_unique hb hco a0 a1 b0 hr
    have haa := B5Compl2.sol_aval hb a0 a1 hr
    subst hbb
    simp only [Prod.mk.injEq]
    exact ⟨haa, trivial⟩
