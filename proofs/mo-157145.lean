import OMAStatements.S_mo_157145
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_157145.Pf

def hP (n p : ℕ) (m : ℤ) : ℕ :=
  if p = 0 then
    if 0 ≤ m then Nat.choose (m.toNat + n) n else 0
  else if p = n then
    if m ≤ -(n : ℤ) - 1 then Nat.choose ((-m - 1).toNat) n else 0
  else 0

def hQ (p : ℕ) (u v : ℤ) : ℕ :=
  if p = 0 then hP 1 0 u * hP 1 0 v
  else if p = 1 then hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v
  else if p = 2 then hP 1 1 u * hP 1 1 v
  else 0

theorem hP_van (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    (∀ p : ℕ, hP n p m = 0) ↔ (-(n : ℤ) ≤ m ∧ m ≤ -1) := by
  constructor
  · intro H
    have h0 := H 0
    have h1 := H n
    unfold hP at h0 h1
    rw [if_pos rfl] at h0
    rw [if_neg (by omega), if_pos rfl] at h1
    split_ifs at h0 with hm
    · exact absurd h0 (Nat.choose_pos (by omega)).ne'
    split_ifs at h1 with hm2
    · exact absurd h1 (Nat.choose_pos (by omega)).ne'
    omega
  · rintro ⟨h1, h2⟩ p
    unfold hP
    split_ifs <;> first | rfl | omega

theorem hP_serre (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (m : ℤ) (hp : p ≤ n) :
    hP n p m = hP n (n - p) (-m - (n : ℤ) - 1) := by
  unfold hP
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem fin_chain (r : ℕ) (k : Fin r → ℤ) (hr : 0 < r)
    (H : ∀ i j : Fin r, i < j → k i + 1 ≤ k j) :
    ∀ (m : ℕ) (hm : m < r), k ⟨0, hr⟩ + m ≤ k ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero => intro hm; simp
  | succ m ih =>
    intro hm
    have := ih (by omega)
    have h2 := H ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def])
    push_cast
    linarith

theorem part1 : ∀ (n : ℕ), 1 ≤ n →
      (∀ (a b : ℤ), (∀ p : ℕ, hP n p (a - b) = 0) ↔ (1 ≤ b - a ∧ b - a ≤ (n : ℤ))) ∧
      (∀ (p : ℕ) (m : ℤ), p ≤ n → hP n p m = hP n (n - p) (-m - (n : ℤ) - 1)) := by
  intro n hn
  refine ⟨fun a b => ?_, fun p m hp => hP_serre n hn p m hp⟩
  rw [hP_van n hn]
  omega

theorem part2 : ∀ (n : ℕ), 1 ≤ n →
      (∀ i : Fin (n + 1), hP n 0 ((i : ℤ) - (i : ℤ)) = 1 ∧
        ∀ p : ℕ, p ≠ 0 → hP n p ((i : ℤ) - (i : ℤ)) = 0) ∧
      (∀ i j : Fin (n + 1), i < j → ∀ p : ℕ, hP n p ((i : ℤ) - (j : ℤ)) = 0) := by
  intro n hn
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simp [hP]
  · intro p hp
    simp only [sub_self, hP, if_neg hp]
    split_ifs <;> first | rfl | omega
  · intro i j hij p
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : (i : ℕ) < j := hij
    apply (hP_van n hn _).2
    omega

theorem part3 : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d →
      (∀ (r : ℕ) (k : Fin r → ℤ),
        (∀ i j : Fin r, i < j → ∀ p : ℕ, hP n p ((d : ℤ) * k i - (d : ℤ) * k j) = 0) →
        r ≤ n / d + 1 ∧ r < n + 1 ∧ (n < d → r ≤ 1)) ∧
      (∃ k : Fin (n / d + 1) → ℤ,
        ∀ i j : Fin (n / d + 1), i < j →
          ∀ p : ℕ, hP n p ((d : ℤ) * k i - (d : ℤ) * k j) = 0) := by
  intro n d hn hd
  have hdiv : n / d * d ≤ n := Nat.div_mul_le_self n d
  have hdiv2 : n / d ≤ n / 2 := Nat.div_le_div_left hd (by norm_num)
  have hdiv3 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  refine ⟨fun r k H => ?_, ⟨fun i => (i : ℤ), ?_⟩⟩
  · have H' : ∀ i j : Fin r, i < j → k i + 1 ≤ k j ∧ (d : ℤ) * (k j - k i) ≤ n := by
      intro i j hij
      have := (hP_van n hn _).1 (H i j hij)
      have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
      constructor
      · by_contra hc
        push Not at hc
        have : (d : ℤ) * (k j - k i) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos <;> linarith
        linarith
      · linarith
    have hrle : r ≤ n / d + 1 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h]; exact Nat.zero_le _
      by_cases h1 : r = 1
      · rw [h1]; exact Nat.le_add_left 1 _
      have hlast := fin_chain r k h (fun i j hij => (H' i j hij).1) (r - 1) (by omega)
      have h2 := (H' ⟨0, h⟩ ⟨r - 1, by omega⟩ (by simp [Fin.lt_def]; omega)).2
      have h3 : (d : ℤ) * ((r - 1 : ℕ) : ℤ) ≤ n := by
        have : (0:ℤ) ≤ d := by positivity
        nlinarith
      have h4 : d * (r - 1) ≤ n := by exact_mod_cast h3
      have h5 : r - 1 ≤ n / d := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        linarith [Nat.mul_comm d (r - 1)]
      calc r = (r - 1) + 1 := by omega
        _ ≤ n / d + 1 := Nat.add_le_add_right h5 1
    refine ⟨hrle, lt_of_le_of_lt hrle (by
      have := Nat.div_lt_self (n := n) (k := d) (by omega) (by omega); omega), fun hnd => ?_⟩
    have : n / d = 0 := Nat.div_eq_of_lt hnd
    rw [this] at hrle
    exact hrle
  · intro i j hij p
    apply (hP_van n hn _).2
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : (i : ℕ) < j := hij
    have h4 : (j : ℕ) * d ≤ n := le_trans (Nat.mul_le_mul_right d (by omega)) hdiv
    have h5 : ((j : ℕ) : ℤ) * d ≤ n := by exact_mod_cast h4
    have h6 : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by exact_mod_cast h3
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    have h7 : (0 : ℤ) ≤ (i : ℕ) := by positivity
    constructor <;> nlinarith

theorem L1 (u : ℤ) (hu : 0 ≤ u) : hP 1 0 u = u.toNat + 1 ∧ hP 1 1 u = 0 := by
  constructor
  · unfold hP
    split_ifs <;> first | rfl | omega | simp_all
  · unfold hP
    split_ifs <;> first | rfl | omega | simp_all

theorem L2 (u : ℤ) (hu : u = -1) : hP 1 0 u = 0 ∧ hP 1 1 u = 0 := by
  subst hu
  constructor
  · simp [hP]
  · simp [hP]

theorem L3 (u : ℤ) (hu : u ≤ -2) : hP 1 0 u = 0 ∧ hP 1 1 u = (-u - 1).toNat := by
  constructor
  · unfold hP
    split_ifs <;> first | rfl | omega
  · unfold hP
    split_ifs <;> first | rfl | omega | simp_all

theorem trich (u : ℤ) : 0 ≤ u ∨ u = -1 ∨ u ≤ -2 := by omega

theorem hQ_van (u v : ℤ) : (∀ p : ℕ, hQ p u v = 0) ↔ (u = -1 ∨ v = -1) := by
  constructor
  · intro H
    have h0 := H 0
    have h1 := H 1
    have h2 := H 2
    simp only [hQ] at h0 h1 h2
    norm_num at h0 h1 h2
    rcases trich u with hu | hu | hu
    · rcases trich v with hv | hv | hv
      · obtain ⟨a, b⟩ := L1 u hu
        obtain ⟨c, e⟩ := L1 v hv
        rw [a, c] at h0
        omega
      · exact Or.inr hv
      · obtain ⟨a, b⟩ := L1 u hu
        obtain ⟨c, e⟩ := L3 v hv
        rw [a, e, b, c] at h1
        simp at h1
        omega
    · exact Or.inl hu
    · rcases trich v with hv | hv | hv
      · obtain ⟨a, b⟩ := L3 u hu
        obtain ⟨c, e⟩ := L1 v hv
        rw [a, e, b, c] at h1
        simp at h1
        omega
      · exact Or.inr hv
      · obtain ⟨a, b⟩ := L3 u hu
        obtain ⟨c, e⟩ := L3 v hv
        rw [b, e] at h2
        simp at h2
        omega
  · intro h p
    rcases h with h | h
    · obtain ⟨a, b⟩ := L2 u h
      simp only [hQ, a, b]
      split_ifs <;> simp
    · obtain ⟨a, b⟩ := L2 v h
      simp only [hQ, a, b]
      split_ifs <;> simp

theorem swap01 (u : ℤ) : hP 1 0 (-u - 2) = hP 1 1 u ∧ hP 1 1 (-u - 2) = hP 1 0 u := by
  rcases trich u with hu | hu | hu
  · obtain ⟨a, b⟩ := L1 u hu
    obtain ⟨c, e⟩ := L3 (-u - 2) (by omega)
    rw [a, b, c, e]
    exact ⟨by omega, by omega⟩
  · obtain ⟨a, b⟩ := L2 u hu
    obtain ⟨c, e⟩ := L2 (-u - 2) (by omega)
    rw [a, b, c, e]
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, b⟩ := L3 u hu
    obtain ⟨c, e⟩ := L1 (-u - 2) (by omega)
    rw [a, b, c, e]
    exact ⟨by omega, by omega⟩

theorem euler1 (u : ℤ) : (hP 1 0 u : ℤ) - (hP 1 1 u : ℤ) = u + 1 := by
  rcases trich u with hu | hu | hu
  · obtain ⟨a, b⟩ := L1 u hu
    rw [a, b]; push_cast; omega
  · obtain ⟨a, b⟩ := L2 u hu
    rw [a, b]; push_cast; omega
  · obtain ⟨a, b⟩ := L3 u hu
    rw [a, b]; push_cast; omega

theorem part4 : ((∀ u v : ℤ, (∀ p : ℕ, hQ p u v = 0) ↔ (u = -1 ∨ v = -1)) ∧
      (∀ (p : ℕ) (u v : ℤ), p ≤ 2 → hQ p u v = hQ (2 - p) (-u - 2) (-v - 2)) ∧
      (∀ u v : ℤ, (hQ 0 u v : ℤ) - (hQ 1 u v : ℤ) + (hQ 2 u v : ℤ) = (u + 1) * (v + 1)) ∧
      (let col : Fin 4 → ℤ × ℤ := fun i =>
        match i.val with
        | 0 => (0, 0)
        | 1 => (1, 0)
        | 2 => (0, 1)
        | _ => (1, 1)
       (∀ i : Fin 4, hQ 0 ((col i).1 - (col i).1) ((col i).2 - (col i).2) = 1 ∧
         ∀ p : ℕ, p ≠ 0 → hQ p ((col i).1 - (col i).1) ((col i).2 - (col i).2) = 0) ∧
       (∀ i j : Fin 4, i < j →
         ∀ p : ℕ, hQ p ((col i).1 - (col j).1) ((col i).2 - (col j).2) = 0))) := by
  refine ⟨hQ_van, ?_, ?_, ?_⟩
  · intro p u v hp
    obtain ⟨a, b⟩ := swap01 u
    obtain ⟨c, e⟩ := swap01 v
    interval_cases p
    · simp [hQ, b, e]
    · simp [hQ, a, b, c, e, add_comm]
    · simp [hQ, a, c]
  · intro u v
    have h1 := euler1 u
    have h2 := euler1 v
    simp only [hQ]
    norm_num
    linear_combination (↑(hP 1 0 v) - ↑(hP 1 1 v) : ℤ) * h1 + (u + 1) * h2
  · intro col
    have z := L1 0 le_rfl
    simp only [Int.toNat_zero, zero_add] at z
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · simp [hQ, z.1]
    · intro p hp
      simp only [sub_self, hQ, if_neg hp, z.1, z.2]
      split_ifs <;> simp
    · intro i j hij p
      apply (hQ_van _ _).2
      fin_cases i <;> fin_cases j <;> simp_all [col]

theorem part5 : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      (∀ (r : ℕ) (k : Fin r → ℤ),
        (∀ i j : Fin r, i < j →
          ∀ p : ℕ, hQ p ((a : ℤ) * k i - (a : ℤ) * k j) ((b : ℤ) * k i - (b : ℤ) * k j) = 0) →
        r ≤ 2 ∧ r < 4 ∧ (2 ≤ a → 2 ≤ b → r ≤ 1)) ∧
      ((a = 1 ∨ b = 1) →
        ∃ k : Fin 2 → ℤ,
          ∀ i j : Fin 2, i < j →
            ∀ p : ℕ, hQ p ((a : ℤ) * k i - (a : ℤ) * k j) ((b : ℤ) * k i - (b : ℤ) * k j) = 0) := by
  intro a b ha hb
  have key : ∀ (c : ℕ) (x : ℤ), 1 ≤ c → (c : ℤ) * x = -1 → c = 1 ∧ x = -1 := by
    intro c x hc h
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    have hx : x ≤ -1 := by
      by_contra hx
      push Not at hx
      nlinarith
    have : (c : ℤ) = 1 := by nlinarith
    exact ⟨by exact_mod_cast this, by rw [this] at h; linarith⟩
  refine ⟨fun r k H => ?_, fun hab => ⟨fun i => (i : ℤ), ?_⟩⟩
  · have H' : ∀ i j : Fin r, i < j → k i - k j = -1 ∧ (a = 1 ∨ b = 1) := by
      intro i j hij
      have := (hQ_van _ _).1 (H i j hij)
      rcases this with h | h
      · rw [← mul_sub] at h
        obtain ⟨h1, h2⟩ := key a _ ha h
        exact ⟨h2, Or.inl h1⟩
      · rw [← mul_sub] at h
        obtain ⟨h1, h2⟩ := key b _ hb h
        exact ⟨h2, Or.inr h1⟩
    have hr2 : r ≤ 2 := by
      by_contra hr
      have e1 := (H' ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])).1
      have e2 := (H' ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])).1
      have e3 := (H' ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])).1
      linarith
    refine ⟨hr2, by omega, fun ha2 hb2 => ?_⟩
    by_contra hr
    have e1 := (H' ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])).2
    omega
  · intro i j hij p
    apply (hQ_van _ _).2
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp
      omega
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

end OMA.S_mo_157145.Pf

theorem OMA.solution : type_of% @OMA.S_mo_157145.main := by
  intro hP hQ
  exact ⟨OMA.S_mo_157145.Pf.part1, OMA.S_mo_157145.Pf.part2, OMA.S_mo_157145.Pf.part3,
    OMA.S_mo_157145.Pf.part4, OMA.S_mo_157145.Pf.part5⟩
