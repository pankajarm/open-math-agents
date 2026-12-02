import OMAStatements.S_mo_471521
import Mathlib

namespace OMA.W247

def conv (x y : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), x i * y (n - i)

def tr (l : List ℚ) : ℕ → ℚ := fun i => l.getD i 0

def lmul (N : ℕ) (x y : List ℚ) : List ℚ := (List.range N).map (conv (tr x) (tr y))

def lpow (N : ℕ) (x : List ℚ) : ℕ → List ℚ
  | 0 => (List.range N).map (fun i => if i = 0 then 1 else 0)
  | k + 1 => lmul N (lpow N x k) x

def Rep (N : ℕ) (f : PowerSeries ℚ) (l : List ℚ) : Prop :=
  ∀ n < N, tr l n = PowerSeries.coeff n f

theorem tr_map_range (N : ℕ) (g : ℕ → ℚ) (n : ℕ) (hn : n < N) :
    tr ((List.range N).map g) n = g n := by
  unfold tr
  rw [List.getD_eq_getElem _ _ (by simpa using hn)]
  simp

theorem rep_mul (N : ℕ) (f g : PowerSeries ℚ) (x y : List ℚ) (hx : Rep N f x)
    (hy : Rep N g y) : Rep N (f * g) (lmul N x y) := by
  intro n hn
  unfold lmul
  rw [tr_map_range N _ n hn, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold conv
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hx i (by omega), hy (n - i) (by omega)]

theorem rep_pow (N : ℕ) (f : PowerSeries ℚ) (x : List ℚ) (hx : Rep N f x) :
    ∀ k, Rep N (f ^ k) (lpow N x k)
  | 0 => by
      intro n hn
      simp only [lpow, pow_zero]
      rw [tr_map_range N _ n hn, PowerSeries.coeff_one]
  | k + 1 => by
      rw [pow_succ]
      exact rep_mul N _ _ _ _ (rep_pow N f x hx k) hx

theorem rep_F (N : ℕ) (a b : ℚ) :
    Rep N (OMA.S_mo_471521.F a b) ((List.range N).map (OMA.S_mo_471521.hypCoeff a b)) := by
  intro n hn
  rw [tr_map_range N _ n hn]
  simp [OMA.S_mo_471521.F]

def cval (p : ℕ) : ℚ :=
  tr (lpow 50 ((List.range 50).map (OMA.S_mo_471521.hypCoeff (1 / 12) (5 / 12))) 24) (p - 1) -
  tr (lpow 50 ((List.range 50).map (OMA.S_mo_471521.hypCoeff (1 / 12) (7 / 12))) 24) (p - 1)

theorem key (p : ℕ) (hp : 1 ≤ p) (h : p < 50) :
    PowerSeries.coeff (p - 1)
      (OMA.S_mo_471521.F (1 / 12) (5 / 12) ^ 24 - OMA.S_mo_471521.F (1 / 12) (7 / 12) ^ 24)
      = cval p := by
  rw [map_sub, cval, rep_pow 50 _ _ (rep_F 50 _ _) 24 (p - 1) (by omega),
    rep_pow 50 _ _ (rep_F 50 _ _) 24 (p - 1) (by omega)]


set_option maxHeartbeats 4000000 in
theorem c5 : (5 : ℤ) ∣ (cval 5).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c7 : (7 : ℤ) ∣ (cval 7).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c11 : (11 : ℤ) ∣ (cval 11).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c13 : (13 : ℤ) ∣ (cval 13).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c17 : (17 : ℤ) ∣ (cval 17).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c19 : (19 : ℤ) ∣ (cval 19).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c23 : (23 : ℤ) ∣ (cval 23).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c29 : (29 : ℤ) ∣ (cval 29).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c31 : (31 : ℤ) ∣ (cval 31).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c37 : (37 : ℤ) ∣ (cval 37).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c41 : (41 : ℤ) ∣ (cval 41).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c43 : (43 : ℤ) ∣ (cval 43).num := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c47 : (47 : ℤ) ∣ (cval 47).num := by decide +kernel

end OMA.W247

theorem OMA.solution : type_of% @OMA.S_mo_471521.main := by
  intro p hp h5 h50
  rw [OMA.W247.key p (by omega) h50]
  interval_cases p
  all_goals try (exfalso; norm_num at hp; done)
  all_goals first
    | exact OMA.W247.c5
    | exact OMA.W247.c7
    | exact OMA.W247.c11
    | exact OMA.W247.c13
    | exact OMA.W247.c17
    | exact OMA.W247.c19
    | exact OMA.W247.c23
    | exact OMA.W247.c29
    | exact OMA.W247.c31
    | exact OMA.W247.c37
    | exact OMA.W247.c41
    | exact OMA.W247.c43
    | exact OMA.W247.c47
