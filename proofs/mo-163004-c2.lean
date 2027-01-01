import OMAStatements.S_mo_163004_c2
import Mathlib

namespace X5_163004
open OMA.S_mo_163004_c2

lemma up_succ (a b c : ℕ) : up a (b + 1) (c + 1) = up a b (up a (b + 1) c) :=
  Function.iterate_succ_apply' (up a b) c 1

lemma up_zero (a b : ℕ) : up a (b + 1) 0 = 1 := rfl

lemma grow {a : ℕ} (ha : 2 ≤ a) : ∀ b, StrictMono (up a b) ∧ ∀ x, 1 ≤ x → 2 * x ≤ up a b x
  | 0 => ⟨fun x y h => Nat.mul_lt_mul_of_pos_left h (by omega), fun x _ => Nat.mul_le_mul_right x ha⟩
  | b + 1 => by
    obtain ⟨h1, h2⟩ := grow ha b
    have pos : ∀ c, 1 ≤ up a (b + 1) c := by
      intro c
      induction c with
      | zero => exact le_rfl
      | succ c ih => rw [up_succ]; have := h2 _ ih; omega
    refine ⟨strictMono_nat_of_lt_succ fun c => ?_, fun x hx => ?_⟩
    · rw [up_succ]; have := h2 _ (pos c); have := pos c; omega
    · induction x, hx using Nat.le_induction with
      | base => rw [up_succ, up_zero]; exact h2 1 le_rfl
      | succ c hc ih => rw [up_succ]; have := h2 _ (pos c); omega

lemma pos {a : ℕ} (ha : 2 ≤ a) (b c : ℕ) : 1 ≤ up a (b + 1) c := by
  have := (grow ha (b + 1)).1.monotone (Nat.zero_le c)
  rwa [up_zero] at this

lemma base {a a' : ℕ} (ha : 2 ≤ a) (h : a < a') : ∀ b c, 1 ≤ c → up a b c < up a' b c
  | 0, c, hc => Nat.mul_lt_mul_of_pos_right h hc
  | b + 1, c, hc => by
    induction c, hc using Nat.le_induction with
    | base => rw [up_succ, up_succ, up_zero, up_zero]; exact base ha h b 1 le_rfl
    | succ c hc ih =>
      rw [up_succ, up_succ]
      exact (base ha h b _ (pos ha b c)).trans ((grow (by omega) b).1 ih)

lemma arrow {a : ℕ} (ha : 2 ≤ a) (b c : ℕ) (hc : 2 ≤ c) (hn : ¬ (a = 2 ∧ c = 2)) :
    up a b c < up a (b + 1) c := by
  obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [up_succ]
  apply (grow ha b).1
  rcases Nat.lt_or_ge 1 c with h | h
  · have := (grow ha (b + 1)).2 c (by omega); omega
  · obtain rfl : c = 1 := by omega
    have h1 : ∀ b, up a b 1 = a := by
      intro b
      induction b with
      | zero => exact Nat.mul_one a
      | succ b ih => rw [up_succ, up_zero, ih]
    rw [h1]; omega

lemma arrows {a : ℕ} (ha : 2 ≤ a) (c : ℕ) (hc : 2 ≤ c) (hn : ¬ (a = 2 ∧ c = 2)) :
    StrictMono fun b => up a b c := strictMono_nat_of_lt_succ fun b => arrow ha b c hc hn

lemma part1 (a b c d e f : ℕ) (ha : 1 < a) (hc : 1 < c) (hd : 1 < d) (hf : 1 < f)
    (hn : ¬ (a = 2 ∧ c = 2)) (h1 : d ≤ a) (h2 : e ≤ b) (h3 : f ≤ c) (h : ¬ (d = a ∧ e = b ∧ f = c)) :
    up d e f < up a b c := by
  have s1 : up d e f ≤ up a e f := by
    rcases h1.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact (base hd h1 e f (by omega)).le
  have s2 : up a e f ≤ up a e c := (grow ha e).1.monotone h3
  have s3 : up a e c ≤ up a b c := (arrows ha c hc hn).monotone h2
  by_cases e1 : d = a
  · by_cases e2 : e = b
    · have : f < c := lt_of_le_of_ne h3 fun e3 => h ⟨e1, e2, e3⟩
      exact (s1.trans_lt ((grow ha e).1 this)).trans_le s3
    · exact (s1.trans s2).trans_lt (arrows ha c hc hn (lt_of_le_of_ne h2 e2))
  · exact (base hd (lt_of_le_of_ne h1 e1) e f (by omega)).trans_le (s2.trans s3)

lemma part2 (a b c e f : ℕ) (ha : 1 < a) (hc : 1 < c) (hf : 1 < f) :
    ∃ D ≤ up a b c, ∀ d, 1 < d → (up d e f < up a b c ↔ d < D) := by
  have hM : 2 ≤ up a b c := by have := (grow ha b).2 c (by omega); omega
  have key : ∀ d, 1 < d → d ≤ up d e f := by
    intro d hd
    have h1 : up d e 1 = d := by
      induction e with
      | zero => exact Nat.mul_one d
      | succ b ih => rw [up_succ, up_zero, ih]
    calc d = up d e 1 := h1.symm
      _ ≤ up d e f := (grow hd e).1.monotone hf.le
  have ex : ∃ d, 1 < d ∧ up a b c ≤ up d e f := ⟨up a b c, hM, key _ hM⟩
  classical
  refine ⟨Nat.find ex, Nat.find_min' ex ⟨hM, key _ hM⟩, fun d hd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc'
    obtain ⟨h1, h2⟩ := Nat.find_spec ex
    rcases (not_lt.1 hc').eq_or_lt with h3 | h3
    · rw [h3] at h2; omega
    · have := base h1 h3 e f (by omega); omega
  · by_contra h'
    exact Nat.find_min ex h ⟨hd, not_lt.1 h'⟩

lemma up_one (a c : ℕ) : up a 1 c = a ^ c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [up_succ, ih, pow_succ, mul_comm]; rfl

lemma up_two (a : ℕ) : up a 2 2 = a ^ a := by
  rw [up_succ, up_succ, up_zero, up_one, up_one, pow_one]

lemma up_two' (a : ℕ) : up a 2 3 = a ^ a ^ a := by
  rw [up_succ, up_two, up_one]

lemma ex1 : up 3 3 2 < up 12 2 2 := by
  rw [up_succ, up_succ, up_zero, up_two, show up 3 2 1 = 3 by rw [up_succ, up_zero, up_one]; rfl, up_two']
  norm_num

lemma ex2 : up 2 2 3 < up 4 2 2 := by
  rw [up_two, up_two']; norm_num

end X5_163004

theorem OMA.solution : type_of% @OMA.S_mo_163004_c2.main :=
  ⟨fun a b c d e f ha _ hc hd _ hf => X5_163004.part1 a b c d e f ha hc hd hf,
   fun a b c e f ha _ hc _ hf => X5_163004.part2 a b c e f ha hc hf, X5_163004.ex1, X5_163004.ex2⟩
