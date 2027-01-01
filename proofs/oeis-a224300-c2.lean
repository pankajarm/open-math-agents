import OMAStatements.S_oeis_a224300_c2
import Mathlib

namespace F2A224300

open OMA.S_oeis_a224300_c2

lemma even_num_iff (d k : ℤ) (hd : 0 < d) (ho : Odd d) :
    Even ((k : ℚ) / d).num ↔ Even k := by
  set x : ℚ := (k : ℚ) / d with hx
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hcross : x.num * d = k * x.den := by
    have h1 : (x.num : ℚ) / x.den = (k : ℚ) / d := by rw [Rat.num_div_den]
    rw [div_eq_div_iff hden hdq] at h1
    exact_mod_cast h1
  have hdvd : (x.den : ℤ) ∣ d := by
    have : x = Rat.divInt k d := by rw [hx, Rat.divInt_eq_div]
    rw [this]
    exact Rat.den_dvd k d
  have hodd : Odd (x.den : ℤ) := by
    rcases Int.even_or_odd (x.den : ℤ) with h | h
    · exact absurd (h.two_dvd.trans hdvd) (by
        rw [← even_iff_two_dvd]; exact Int.not_even_iff_odd.2 ho)
    · exact h
  have e1 : Even (x.num * d) ↔ Even x.num := by
    rw [Int.even_mul]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (Int.not_even_iff_odd.2 ho)
    · exact Or.inl
  have e2 : Even (k * x.den) ↔ Even k := by
    rw [Int.even_mul]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (Int.not_even_iff_odd.2 hodd)
    · exact Or.inl
  rw [← e1, hcross, e2]

lemma red (d k : ℤ) (hd : 0 < d) (ho : Odd d) :
    collatzRat ((k : ℚ) / d) = (T d k : ℚ) / d := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he := even_num_iff d k hd ho
  unfold collatzRat T
  by_cases hk : (2 : ℤ) ∣ k
  · have hn : (2 : ℤ) ∣ ((k : ℚ) / d).num := by
      rw [← even_iff_two_dvd, he, even_iff_two_dvd]; exact hk
    rw [if_pos hn, if_pos hk, Int.cast_div hk (by norm_num)]
    push_cast
    field_simp
  · have hn : ¬ (2 : ℤ) ∣ ((k : ℚ) / d).num := by
      rw [← even_iff_two_dvd, he, even_iff_two_dvd]; exact hk
    rw [if_neg hn, if_neg hk]
    push_cast
    field_simp

lemma red_iter (d : ℤ) (hd : 0 < d) (ho : Odd d) (t : ℕ) (k : ℤ) :
    collatzRat^[t] ((k : ℚ) / d) = ((T d)^[t] k : ℚ) / d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, red d _ hd ho, Function.iterate_succ_apply']

lemma start_eq (n : ℤ) : (1 : ℚ) / (2 * n + 1) = ((-1 : ℤ) : ℚ) / ((-(2 * n + 1) : ℤ) : ℚ) := by
  push_cast
  rw [neg_div_neg_eq]

lemma d_pos (n : ℤ) (hn : n < 0) : 0 < -(2 * n + 1) := by omega

lemma d_odd (n : ℤ) : Odd (-(2 * n + 1)) := ⟨-n - 1, by ring⟩

/-- Once two iterates agree, the orbit is among the first j iterates. -/
lemma orbit_finite (f : ℚ → ℚ) (x : ℚ) (i j : ℕ) (hij : i < j) (h : f^[i] x = f^[j] x) :
    ∀ t, ∃ s < j, f^[t] x = f^[s] x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t j with ht | ht
    · exact ⟨t, ht, rfl⟩
    · have e : f^[t] x = f^[t - j + i] x := by
        rw [show t = (t - j) + j by omega, Function.iterate_add_apply, ← h,
          ← Function.iterate_add_apply]
        congr 1
        omega
      obtain ⟨s, hs, hs'⟩ := ih (t - j + i) (by omega)
      exact ⟨s, hs, e.trans hs'⟩

lemma cycle_iff (n : ℤ) (hn : n < 0) :
    ReachesCycle (1 / (2 * n + 1)) ↔
      ∃ M : ℚ, ∀ t : ℕ, |collatzRat^[t] (1 / (2 * n + 1))| ≤ M := by
  set x : ℚ := 1 / (2 * n + 1) with hx
  constructor
  · rintro ⟨i, j, hij, h⟩
    refine ⟨∑ s ∈ Finset.range j, |collatzRat^[s] x|, fun t => ?_⟩
    obtain ⟨s, hs, e⟩ := orbit_finite collatzRat x i j hij h t
    rw [e]
    exact Finset.single_le_sum (f := fun s => |collatzRat^[s] x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hs)
  · rintro ⟨M, hM⟩
    set d : ℤ := -(2 * n + 1) with hd
    have hdp : 0 < d := d_pos n hn
    have hdq : (0 : ℚ) < d := by exact_mod_cast hdp
    have hxe : x = ((-1 : ℤ) : ℚ) / (d : ℚ) := by rw [hx, hd]; exact start_eq n
    set K : ℕ → ℤ := fun t => (T d)^[t] (-1) with hK
    have hxt : ∀ t, collatzRat^[t] x = (K t : ℚ) / d := by
      intro t
      rw [hxe, red_iter d hdp (d_odd n) t]
    set B : ℤ := ⌈M * d⌉ with hB
    have hKB : ∀ t, K t ∈ Finset.Icc (-B) B := by
      intro t
      have h1 := hM t
      rw [hxt t, abs_div, abs_of_pos hdq, div_le_iff₀ hdq] at h1
      have h2 : ((|K t| : ℤ) : ℚ) ≤ (B : ℚ) := by
        push_cast
        exact h1.trans (Int.le_ceil _)
      have h3 : |K t| ≤ B := by exact_mod_cast h2
      rw [Finset.mem_Icc]
      exact ⟨by linarith [neg_abs_le (K t)], (le_abs_self _).trans h3⟩
    let g : ℕ → Finset.Icc (-B) B := fun t => ⟨K t, hKB t⟩
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite g
    have e' : K a = K b := congrArg Subtype.val e
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, by rw [hxt, hxt, e']⟩
    · exact ⟨b, a, h, by rw [hxt, hxt, e']⟩

/-- Floyd cycle search on the T_d trajectory: slow pointer s, fast pointer f. -/
def loop (d : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | n + 1, s, f => if T d s = T d (T d f) then true else loop d n (T d s) (T d (T d f))

lemma loop_sound (d x : ℤ) (fuel : ℕ) : ∀ t : ℕ,
    loop d fuel ((T d)^[t] x) ((T d)^[2 * t] x) = true →
      ∃ u, 0 < u ∧ (T d)^[u] x = (T d)^[2 * u] x := by
  induction fuel with
  | zero => intro t h; simp [loop] at h
  | succ fuel ih =>
    intro t h
    have e1 : T d ((T d)^[t] x) = (T d)^[t + 1] x := (Function.iterate_succ_apply' _ _ _).symm
    have e2 : T d (T d ((T d)^[2 * t] x)) = (T d)^[2 * (t + 1)] x := by
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    simp only [loop, e1, e2] at h
    by_cases hc : (T d)^[t + 1] x = (T d)^[2 * (t + 1)] x
    · exact ⟨t + 1, by omega, hc⟩
    · rw [if_neg hc] at h
      exact ih (t + 1) h

/-- The finite check: for d = 1, 3, ..., 399 the trajectory of -1 closes up. -/
def allOK : Bool :=
  (List.range 200).all (fun i => loop (2 * (i : ℤ) + 1) 3000 ((T (2 * (i : ℤ) + 1))^[0] (-1))
    ((T (2 * (i : ℤ) + 1))^[2 * 0] (-1)))

lemma allOK_true : allOK = true := by decide +kernel

lemma small (n : ℤ) (h1 : -200 ≤ n) (hn : n < 0) : ReachesCycle (1 / (2 * n + 1)) := by
  set i : ℕ := (-n - 1).toNat with hi
  have hi' : (i : ℤ) = -n - 1 := by rw [hi]; exact Int.toNat_of_nonneg (by omega)
  have hlt : i < 200 := by omega
  have hd : 2 * (i : ℤ) + 1 = -(2 * n + 1) := by rw [hi']; ring
  have hall := allOK_true
  unfold allOK at hall
  rw [List.all_eq_true] at hall
  have hloop := hall i (List.mem_range.2 hlt)
  obtain ⟨u, hu, e⟩ := loop_sound _ (-1) 3000 0 hloop
  rw [hd] at e
  refine ⟨u, 2 * u, by omega, ?_⟩
  rw [start_eq n, red_iter _ (d_pos n hn) (d_odd n), red_iter _ (d_pos n hn) (d_odd n), e]

end F2A224300

theorem OMA.solution : type_of% @OMA.S_oeis_a224300_c2.main :=
  ⟨fun d k hd ho => F2A224300.red d k hd ho, F2A224300.cycle_iff, F2A224300.small⟩
