import OMAStatements.S_oeis_a226678_c2
import Mathlib

namespace L6A226678

open OMA.S_oeis_a226678_c2

private lemma Tscale {k d x : ℤ} (hk : Odd k) (hd : Odd d) : T (d * k) (d * x) = d * T k x := by
  rcases Int.even_or_odd x with hx | hx
  · have h1 : Even (d * x) := hx.mul_left d
    rw [T, T, if_pos h1, if_pos hx]
    obtain ⟨y, hy⟩ := hx
    have h2 : (2 : ℤ) ∣ x := ⟨y, by omega⟩
    rw [Int.mul_ediv_assoc d h2]
  · have h1 : Odd (d * x) := hd.mul hx
    rw [T, T, if_neg (by simpa [Int.not_even_iff_odd] using h1),
      if_neg (by simpa [Int.not_even_iff_odd] using hx)]
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hk
    have h2 : 3 * (d * x) - d * k = d * (3 * x - k) := by ring
    have h3 : (2 : ℤ) ∣ 3 * x - k := ⟨3 * a - b + 1, by rw [ha, hb]; ring⟩
    rw [h2, Int.mul_ediv_assoc d h3]

private lemma iter_scale {k d : ℤ} (hk : Odd k) (hd : Odd d) (x : ℤ) (i : ℕ) :
    (T (d * k))^[i] (d * x) = d * (T k)^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tscale hk hd, ih]

private lemma scale_cycle {k d : ℤ} (hk : Odd k) (hd : Odd d) (hd0 : 0 < d) {C : Set ℤ}
    (hC : C ∈ cycles k) : (fun y => d * y) '' C ∈ cycles (d * k) := by
  obtain ⟨x, hx0, ⟨m, hm, hmx⟩, hpos, rfl⟩ := hC
  refine ⟨d * x, by positivity, ⟨m, hm, ?_⟩, ?_, ?_⟩
  · rw [iter_scale hk hd, hmx]
  · intro i
    rw [iter_scale hk hd]
    have h := hpos i
    positivity
  · ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (iter_scale hk hd x i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(T k)^[i] x, ⟨i, rfl⟩, (iter_scale hk hd x i).symm⟩

private lemma Tfix {k : ℤ} (hk : Odd k) : T k k = k := by
  rw [T, if_neg (by simpa [Int.not_even_iff_odd] using hk)]
  have h : 3 * k - k = 2 * k := by ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma fix_cycle {k : ℤ} (hk : Odd k) (hk0 : 0 < k) : ({k} : Set ℤ) ∈ cycles k := by
  have hT := Tfix hk
  refine ⟨k, hk0, ⟨1, one_pos, by simpa using hT⟩, ?_, ?_⟩
  · intro i
    rw [Function.iterate_fixed hT i]
    exact hk0
  · ext y
    simp [Function.iterate_fixed hT]

private lemma fix_not_prim {k : ℤ} (hk : Odd k) (hk1 : 1 < k) : ({k} : Set ℤ) ∉ primCycles k := by
  rintro ⟨-, hno⟩
  refine hno ⟨k, hk1, dvd_refl k, {1}, ?_, ?_⟩
  · have hkk : k / k = 1 := Int.ediv_self (by omega)
    rw [hkk]
    exact fix_cycle odd_one one_pos
  · simp

private lemma prim_of_one {C : Set ℤ} (hC : C ∈ cycles 1) : C ∈ primCycles 1 := by
  refine ⟨hC, ?_⟩
  rintro ⟨d, hd1, hdvd, -, -, -⟩
  have := Int.le_of_dvd one_pos hdvd
  omega

private lemma T5 : T 1 5 = 7 := by decide
private lemma T7 : T 1 7 = 10 := by decide
private lemma T10 : T 1 10 = 5 := by decide

private lemma orb5 (i : ℕ) : (T 1)^[i] 5 = 5 ∨ (T 1)^[i] 5 = 7 ∨ (T 1)^[i] 5 = 10 := by
  induction i with
  | zero => left; simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h]
      · right; left; exact T5
      · right; right; exact T7
      · left; exact T10

private lemma cyc5 : ({5, 7, 10} : Set ℤ) ∈ cycles 1 := by
  have h3 : (T 1)^[3] 5 = 5 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, T5, T7, T10]
  refine ⟨5, by norm_num, ⟨3, by norm_num, h3⟩, ?_, ?_⟩
  · intro i
    rcases orb5 i with h | h | h <;> rw [h] <;> norm_num
  · ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [Function.iterate_one, T5]⟩
      · exact ⟨2, by rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_one, T5, T7]⟩
    · rintro ⟨i, rfl⟩
      rcases orb5 i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private lemma ne15 : ({1} : Set ℤ) ≠ ({5, 7, 10} : Set ℤ) := by
  intro h
  have h5 : (5 : ℤ) ∈ ({1} : Set ℤ) := by rw [h]; norm_num
  simp at h5

end L6A226678

theorem OMA.solution : type_of% @OMA.S_oeis_a226678_c2.main :=
  ⟨fun k d hk hd hd0 C hC => L6A226678.scale_cycle hk hd hd0 hC,
   fun k hk hk1 => ⟨L6A226678.fix_cycle hk (by omega), L6A226678.fix_not_prim hk hk1⟩,
   L6A226678.prim_of_one (L6A226678.fix_cycle odd_one one_pos),
   L6A226678.prim_of_one L6A226678.cyc5, L6A226678.ne15⟩
