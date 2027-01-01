import OMAStatements.S_oeis_a395235_c2

/-!
The first block is the parent's proof (the proof on upstream main, by @dreadloop, pull request
271789), copied with credit; only the statement namespace it opens is changed and its final
theorem is named parent_main. Its own header:
The first term of OEIS A395235 and Wouter van Doorn's Pell construction
appear in section 3.2 of arXiv:2605.06697 and in @romechenko's proof
for Left to Solve (PR #55279). The proof below uses the original seed
and a direct cubic identity on all terms of the conjecture.
-/
open OMA.S_oeis_a395235_c2

private theorem powerful_times_square (s : ℕ) {n : ℕ} (hs : 0 < s) (hn : IsPowerful n) :
    IsPowerful (n * s^2) := by
  refine ⟨mul_pos hn.1 (by positivity), fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hn.2 p hp h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

private theorem seed : IsTerm 130576327 := by
  refine ⟨?_, 11427, by decide, by decide⟩
  apply powerful_times_square 617 (by decide) (n := 343)
  refine ⟨by decide, fun f hf hd => ?_⟩
  have h := hf.dvd_of_dvd_pow (show f ∣ 7 ^ 3 from hd)
  have eq := (Nat.prime_dvd_prime_iff_eq hf (by decide)).mp h
  exact eq ▸ (by decide)

/-- If N is a term with N + 2 = k², then N(2N+3)² is a larger term. -/
private theorem grow {n : ℕ} (h : IsTerm n) : ∃ m, IsTerm m ∧ n < m := by
  rcases h with ⟨ha, k, hk, h⟩
  have hc : k^2 = n+2 := by have := Nat.pow_le_pow_left hk 2; omega
  have cross : (k*(2*n+1))^2 = n*(2*n+3)^2 + 2 := by
    rw [mul_pow, hc]
    ring
  refine ⟨n*(2*n+3)^2, ⟨powerful_times_square _ (by omega) ha, k*(2*n+1), ?_, by omega⟩, ?_⟩
  · exact hk.trans (Nat.le_mul_of_pos_right k (by omega))
  · exact lt_mul_of_one_lt_right ha.1 (by nlinarith)

theorem parent_main : {N : ℕ | IsTerm N}.Infinite := by
  intro h
  obtain ⟨a, ha, hmax⟩ := h.exists_maximal ⟨_, seed⟩
  obtain ⟨b, hb, hlt⟩ := grow ha
  exact hlt.not_ge (hmax hb hlt.le)

/-! New part: the entry's bound. With D = 343, u = 130576328, v = 7050459 one has
u^2 = D v^2 + 1, and (x, y) = (11427, 617) solves x^2 = D y^2 + 2. Multiplying by the unit
u + v sqrt D gives solutions (x_j, y_j), and N_j = x_j^2 - 2 = 7^3 y_j^2 are terms (van Doorn's
subsequence). They increase, so the j-th term is at most N_j. With C = 4u^2 - 2 one has
(u x + D v y)^2 < C x^2 (step), so x_j^2 <= x_0^2 C^j and N_j < C^(j + 1). -/

namespace Bound395235

def u : ℕ := 130576328
def v : ℕ := 7050459

def xy : ℕ → ℕ × ℕ
  | 0 => (11427, 617)
  | j + 1 => (u * (xy j).1 + 343 * v * (xy j).2, v * (xy j).1 + u * (xy j).2)

theorem hu : (u : ℤ) ^ 2 = 343 * v ^ 2 + 1 := by norm_num [u, v]

theorem pell (j : ℕ) : ((xy j).1 : ℤ) ^ 2 = 343 * ((xy j).2 : ℤ) ^ 2 + 2 := by
  induction j with
  | zero => norm_num [xy]
  | succ j ih =>
    simp only [xy]
    push_cast
    linear_combination (((xy j).1 : ℤ) ^ 2 - 343 * ((xy j).2 : ℤ) ^ 2) * hu + ih

theorem pos (j : ℕ) : 1 ≤ (xy j).1 ∧ 1 ≤ (xy j).2 := by
  induction j with
  | zero => simp [xy]
  | succ j ih =>
    simp only [xy, u, v]
    constructor <;> nlinarith [ih.1, ih.2]

theorem x_lt (j : ℕ) : (xy j).1 < (xy (j + 1)).1 := by
  have := pos j
  simp only [xy, u, v]
  nlinarith [this.1, this.2]

theorem step (u v x y : ℤ) (hu : u ^ 2 = 343 * v ^ 2 + 1) (hx : x ^ 2 = 343 * y ^ 2 + 2)
    (hu2 : 2 ≤ u) (hv : 0 ≤ v) (hx0 : 0 ≤ x) (hy : 0 ≤ y) :
    (u * x + 343 * v * y) ^ 2 < (4 * u ^ 2 - 2) * x ^ 2 := by
  have hsq : (2 * u * 343 * v * x * y) ^ 2 + (x ^ 4 + 8 * u ^ 2 * (u ^ 2 - 1) * x ^ 2) =
      ((2 * u ^ 2 - 1) * x ^ 2) ^ 2 := by
    linear_combination (-4 * u ^ 2 * x ^ 2 * (x ^ 2 - 2)) * hu + (-4 * u ^ 2 * x ^ 2 * 343 * v ^ 2) * hx
  have hB : 0 ≤ (2 * u ^ 2 - 1) * x ^ 2 := by nlinarith
  have hA0 : 0 ≤ 2 * u * 343 * v * x * y := by positivity
  have hrest : 0 ≤ x ^ 4 + 8 * u ^ 2 * (u ^ 2 - 1) * x ^ 2 := by nlinarith
  have hA : 2 * u * 343 * v * x * y ≤ (2 * u ^ 2 - 1) * x ^ 2 := by
    by_contra h
    push_neg at h
    nlinarith
  have he : (4 * u ^ 2 - 2) * x ^ 2 - (u * x + 343 * v * y) ^ 2 =
      (2 * u ^ 2 - 1) * x ^ 2 + 2 * (u ^ 2 - 1) - 2 * u * 343 * v * x * y := by
    linear_combination (x ^ 2 - 2) * hu + 343 * v ^ 2 * hx
  nlinarith

def C : ℕ := 68200709735854334

theorem grow (j : ℕ) : ((xy j).1 : ℤ) ^ 2 ≤ 130576329 * (C : ℤ) ^ j := by
  induction j with
  | zero => norm_num [xy]
  | succ j ih =>
    have hp := pos j
    have h := step u v (xy j).1 (xy j).2 hu (pell j) (by norm_num [u]) (by positivity)
      (by positivity) (by positivity)
    have hC : (4 * (u : ℤ) ^ 2 - 2) = C := by norm_num [u, C]
    rw [hC] at h
    simp only [xy]
    push_cast
    have hC0 : (0 : ℤ) ≤ C := by positivity
    have e : (C : ℤ) ^ (j + 1) = C ^ j * C := pow_succ _ _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left ih hC0]

theorem isTerm (j : ℕ) : IsTerm ((xy j).1 ^ 2 - 2) := by
  have hp := pos j
  have hN : (xy j).1 ^ 2 = 343 * (xy j).2 ^ 2 + 2 := by exact_mod_cast pell j
  have e : (xy j).1 ^ 2 - 2 = 343 * (xy j).2 ^ 2 := by omega
  refine ⟨?_, (xy j).1, ?_, rfl⟩
  · rw [e]
    apply powerful_times_square (xy j).2 (by omega) (n := 343)
    refine ⟨by decide, fun f hf hd => ?_⟩
    have h := hf.dvd_of_dvd_pow (show f ∣ 7 ^ 3 from hd)
    have eq := (Nat.prime_dvd_prime_iff_eq hf (by decide)).mp h
    exact eq ▸ (by decide)
  · by_contra hlt
    push_neg at hlt
    have h1 : (xy j).1 ^ 2 ≤ 1 := by
      have : (xy j).1 ≤ 1 := by omega
      nlinarith
    have h2 : 1 ≤ (xy j).2 ^ 2 := Nat.one_le_pow _ _ hp.2
    omega

theorem N_strictMono : StrictMono fun j => (xy j).1 ^ 2 - 2 := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := x_lt j
  have h2 := pos j
  have : (xy j).1 ^ 2 < (xy (j + 1)).1 ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 1 ≤ (xy j).1 ^ 2 := Nat.one_le_pow _ _ h2.1
  have : 2 ≤ (xy j).1 ^ 2 := by
    have := (isTerm j).2
    obtain ⟨k, hk, -⟩ := this
    have hp := (isTerm j).1.1
    omega
  omega

theorem bound (n : ℕ) (hn : 1 ≤ n) : a n < C ^ n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hle : Nat.nth IsTerm j ≤ (xy j).1 ^ 2 - 2 :=
    Nat.nth_le_of_strictMonoOn_of_mapsTo (p := IsTerm) (fun j => (xy j).1 ^ 2 - 2)
      (fun k _ => isTerm k) (N_strictMono.strictMonoOn _)
  have hg := grow j
  have hx : ((xy j).1 ^ 2 : ℕ) ≤ 130576329 * C ^ j := by exact_mod_cast hg
  have hlt : (xy j).1 ^ 2 - 2 < C ^ (j + 1) := by
    have hC : 130576329 < C := by norm_num [C]
    have hCj : 0 < C ^ j := by positivity
    rw [pow_succ C j]
    have : 130576329 * C ^ j < C ^ j * C := by nlinarith
    omega
  show Nat.nth IsTerm (j + 1 - 1) < C ^ (j + 1)
  simpa using lt_of_le_of_lt hle hlt

end Bound395235

theorem OMA.solution : type_of% @OMA.S_oeis_a395235_c2.main :=
  ⟨Bound395235.bound, parent_main⟩
