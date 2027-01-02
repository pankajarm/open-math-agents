import OMAStatements.S_mo_363969_c2
import Mathlib

namespace DZ5
open OMA.S_mo_363969_c2

def E : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(3, 4), s(0, 4)}

theorem adj_mem : ∀ a b : Fin 5, adj a b → s(a, b) ∈ E := by
  unfold adj; decide

theorem trail_le (w : List (Fin 5)) (h : ClosedTrail w) : w.length ≤ 6 := by
  have := Finset.card_le_card_of_injOn (s := Finset.range w.length) (t := E)
    (fun i => s(cyc w i, cyc w (i + 1)))
    (fun i hi => adj_mem _ _ (h.1.2 i (Finset.mem_range.mp hi)))
    (fun i hi j hj hij => h.2 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)
  simpa [E] using this

def getb {n : ℕ} (s : Fin n → Bool) (k : ℕ) : Bool := if h : k < n then s ⟨k, h⟩ else false

def B {n : ℕ} (s : Fin n → Bool) (j : ℕ) : Bool :=
  if j < 2 then true else if j < 2 * n + 2 then (if j % 2 = 0 then false else getb s ((j - 3) / 2))
  else false

def V {n : ℕ} (s : Fin n → Bool) (q : ℕ) : Fin 5 :=
  if q % 3 = 0 then 0 else if B s (q / 3) then (if q % 3 = 1 then 3 else 4)
  else (if q % 3 = 1 then 1 else 2)

def W (n : ℕ) (s : Fin n → Bool) : List (Fin 5) :=
  List.ofFn (fun p : Fin (3 * (2 * n + 3)) => V s p)

theorem W_len (n : ℕ) (s : Fin n → Bool) : (W n s).length = 3 * (2 * n + 3) := by
  simp only [W, List.length_ofFn]

theorem cyc_W (n : ℕ) (s : Fin n → Bool) (i : ℕ) :
    cyc (W n s) i = V s (i % (3 * (2 * n + 3))) := by
  have hl := W_len n s
  have hi : i % (3 * (2 * n + 3)) < 3 * (2 * n + 3) := Nat.mod_lt _ (by omega)
  unfold cyc
  rw [hl, List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]
  simp only [W, List.getElem_ofFn]

theorem V_class {n : ℕ} (s : Fin n → Bool) (q : ℕ) :
    (q % 3 = 0 ∧ V s q = 0) ∨ (q % 3 = 1 ∧ (V s q = 1 ∨ V s q = 3)) ∨
      (q % 3 = 2 ∧ (V s q = 2 ∨ V s q = 4)) := by
  unfold V
  have : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h | h <;>
    simp [h]

theorem mod3 (n x : ℕ) : x % (3 * (2 * n + 3)) % 3 = x % 3 :=
  Nat.mod_mod_of_dvd x (Dvd.intro _ rfl)

theorem W_walk (n : ℕ) (s : Fin n → Bool) : ClosedWalk (W n s) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := W_len n s
    rw [h] at this
    simp at this
  · intro i hi
    rw [W_len] at hi
    rw [cyc_W, cyc_W]
    have h1 := mod3 n i
    have h2 := mod3 n (i + 1)
    by_cases hc : i % 3 = 1
    · obtain ⟨t, rfl⟩ : ∃ t, i = 3 * t + 1 := ⟨i / 3, by omega⟩
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
      unfold V
      rw [show (3 * t + 1) % 3 = 1 by omega, show (3 * t + 1 + 1) % 3 = 2 by omega,
        show (3 * t + 1) / 3 = t by omega, show (3 * t + 1 + 1) / 3 = t by omega]
      cases B s t <;> (unfold adj; decide)
    rcases V_class s (i % (3 * (2 * n + 3))) with ⟨a1, a2⟩ | ⟨a1, a2 | a2⟩ | ⟨a1, a2 | a2⟩ <;>
    rcases V_class s ((i + 1) % (3 * (2 * n + 3))) with ⟨b1, b2⟩ | ⟨b1, b2 | b2⟩ | ⟨b1, b2 | b2⟩ <;>
    first
    | omega
    | (rw [a2, b2]; unfold adj; decide)

theorem W_geod (n : ℕ) (s : Fin n → Bool) (i : ℕ) : cyc (W n s) i ≠ cyc (W n s) (i + 2) := by
  rw [cyc_W, cyc_W]
  have h1 := mod3 n i
  have h2 := mod3 n (i + 2)
  rcases V_class s (i % (3 * (2 * n + 3))) with ⟨a1, a2⟩ | ⟨a1, a2 | a2⟩ | ⟨a1, a2 | a2⟩ <;>
  rcases V_class s ((i + 2) % (3 * (2 * n + 3))) with ⟨b1, b2⟩ | ⟨b1, b2 | b2⟩ | ⟨b1, b2 | b2⟩ <;>
  omega

theorem V_one {n : ℕ} (s : Fin n → Bool) (t : ℕ) :
    V s (3 * t + 1) = if B s t then 3 else 1 := by
  unfold V
  have e1 : (3 * t + 1) % 3 = 1 := by omega
  have e2 : (3 * t + 1) / 3 = t := by omega
  rw [e1, e2]
  simp

theorem B_eq_of_V {n : ℕ} (s s' : Fin n → Bool) (t t' : ℕ)
    (h : V s (3 * t + 1) = V s' (3 * t' + 1)) : B s t = B s' t' := by
  rw [V_one, V_one] at h
  cases h1 : B s t <;> cases h2 : B s' t' <;> simp_all

theorem B_unique {n : ℕ} (s : Fin n → Bool) (k : ℕ) (hk : k < 2 * n + 3)
    (h1 : B s k = true) (h2 : B s (if k + 1 < 2 * n + 3 then k + 1 else k + 1 - (2 * n + 3)) = true) :
    k = 0 := by
  by_contra hne
  unfold B at h1 h2
  split_ifs at h1 h2 <;> omega

theorem B_s {n : ℕ} (s : Fin n → Bool) (i : Fin n) : B s (2 * i.val + 3) = s i := by
  unfold B getb
  have hi := i.2
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), dif_pos (by omega)]
  congr 1
  ext
  simp

theorem key (n : ℕ) (s s' : Fin n → Bool) (r : ℕ)
    (h : ∀ i, V s ((i + r) % (3 * (2 * n + 3))) = V s' (i % (3 * (2 * n + 3)))) :
    r % (3 * (2 * n + 3)) = 0 ∧ s = s' := by
  set m := 2 * n + 3 with hm
  have hL : 0 < 3 * m := by omega
  have hrl : r % (3 * m) < 3 * m := Nat.mod_lt _ hL
  have h0 := h 0
  rw [Nat.zero_add, Nat.zero_mod] at h0
  have hv0 : V s' 0 = 0 := by simp [V]
  rw [hv0] at h0
  have hr3 : r % (3 * m) % 3 = 0 := by
    rcases V_class s (r % (3 * m)) with ⟨a1, _⟩ | ⟨_, a2 | a2⟩ | ⟨_, a2 | a2⟩
    · exact a1
    all_goals (rw [h0] at a2; exact absurd a2 (by decide))
  obtain ⟨k, hk⟩ : ∃ k, r % (3 * m) = 3 * k := ⟨r % (3 * m) / 3, by omega⟩
  have hkm : k < m := by omega
  have hB : ∀ j, j < m → B s' j = B s (if j + k < m then j + k else j + k - m) := by
    intro j hj
    have hj' := h (3 * j + 1)
    rw [← Nat.add_mod_mod, hk, Nat.mod_eq_of_lt (show 3 * j + 1 < 3 * m by omega)] at hj'
    symm
    apply B_eq_of_V
    rw [← hj']
    congr 1
    split_ifs with hc
    · rw [Nat.mod_eq_of_lt (by omega)]
      ring
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hb0 := hB 0 (by omega)
  have hb1 := hB 1 (by omega)
  have t0 : B s' 0 = true := by simp [B]
  have t1 : B s' 1 = true := by simp [B]
  rw [t0, if_pos (by omega), Nat.zero_add] at hb0
  have hk0 : k = 0 := by
    apply B_unique s k hkm hb0.symm
    have e : (if k + 1 < 2 * n + 3 then k + 1 else k + 1 - (2 * n + 3)) =
        (if 1 + k < m then 1 + k else 1 + k - m) := by
      split_ifs <;> omega
    rw [e, ← hb1, t1]
  subst hk0
  refine ⟨by omega, ?_⟩
  funext i
  have := hB (2 * i.val + 3) (by have := i.2; omega)
  rw [if_pos (by have := i.2; omega), Nat.add_zero, B_s, B_s] at this
  exact this.symm

theorem W_prime (n : ℕ) (s : Fin n → Bool) : PrimeGeodesic (W n s) := by
  refine ⟨W_walk n s, fun i _ => W_geod n s i, ?_⟩
  intro d hd hdl _
  by_contra hne
  push Not at hne
  rw [W_len] at hdl
  have := (key n s s d (fun i => by rw [← cyc_W, ← cyc_W]; exact hne i)).1
  rw [Nat.mod_eq_of_lt hdl] at this
  omega

theorem W_rot (n : ℕ) (s s' : Fin n → Bool) (h : Rotation (W n s) (W n s')) : s = s' := by
  obtain ⟨r, hr⟩ := h.2
  exact (key n s s' r (fun i => by rw [← cyc_W, ← cyc_W]; exact hr i)).2

theorem W_inj (n : ℕ) : Function.Injective (W n) := by
  intro s s' h
  exact W_rot n s s' ⟨by rw [h], 0, fun i => by rw [h, Nat.add_zero]⟩

theorem T_bound (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (T : Multiset (List (Fin 5))) :
    (T.map (factor z)).prod ≤ (1 - z)⁻¹ ^ Multiset.card T := by
  have hf : ∀ w, 0 ≤ factor z w ∧ factor z w ≤ (1 - z)⁻¹ := by
    intro w
    unfold factor
    rcases Nat.eq_zero_or_pos w.length with h | h
    · rw [h]
      simp
      linarith
    · have h1 : z ^ w.length ≤ z := pow_le_of_le_one hz0.le hz1.le (by omega)
      have h2 : 0 < 1 - z ^ w.length := by linarith
      refine ⟨inv_nonneg.mpr h2.le, ?_⟩
      exact inv_anti₀ (by linarith) (by linarith)
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have hp : 0 ≤ (t.map (factor z)).prod :=
      Multiset.prod_nonneg (fun x hx => by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
        exact (hf w).1)
    exact mul_le_mul (hf a).2 ih hp (le_trans (hf a).1 (hf a).2)

theorem S_bound (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    1 + z ^ 9 * (2 * z ^ 6) ^ n ≤
      ∏ w ∈ (Finset.univ : Finset (Fin n → Bool)).image (W n), factor z w := by
  rw [Finset.prod_image (fun a _ b _ h => W_inj n h)]
  have hc : ∀ s : Fin n → Bool, factor z (W n s) = (1 - z ^ (3 * (2 * n + 3)))⁻¹ := by
    intro s
    unfold factor
    rw [W_len]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  set y := z ^ (3 * (2 * n + 3)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
  have e : z ^ 9 * (2 * z ^ 6) ^ n = (2 ^ n : ℕ) * y := by
    rw [hy, show 3 * (2 * n + 3) = 6 * n + 9 by ring, pow_add, pow_mul, mul_pow]
    push_cast
    ring
  rw [e]
  calc 1 + ((2 ^ n : ℕ) : ℝ) * y ≤ (1 + y) ^ (2 ^ n) := one_add_mul_le_pow (by linarith) _
    _ ≤ ((1 - y)⁻¹) ^ (2 ^ n) := by
      apply pow_le_pow_left₀ (by linarith)
      rw [le_inv_comm₀ (by linarith) (by linarith)]
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith

end DZ5

theorem OMA.solution : type_of% @OMA.S_mo_363969_c2.main := by
  refine ⟨DZ5.trail_le, 9 / 10, by norm_num, by norm_num, fun T => ?_⟩
  have hz0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hz1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hq : (1 : ℝ) < 2 * (9 / 10) ^ 6 := by norm_num
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((1 - 9 / 10 : ℝ)⁻¹ ^ Multiset.card T / (9 / 10) ^ 9) hq
  refine ⟨(Finset.univ : Finset (Fin n → Bool)).image (DZ5.W n), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    exact DZ5.W_prime n s
  · intro w hw w' hw' hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hw'
    rw [DZ5.W_rot n s s' hr]
  · have h1 := DZ5.T_bound (9 / 10) hz0 hz1 T
    have h2 := DZ5.S_bound (9 / 10) hz0 hz1 n
    have h3 : (1 - 9 / 10 : ℝ)⁻¹ ^ Multiset.card T < (9 / 10) ^ 9 * (2 * (9 / 10) ^ 6) ^ n := by
      rw [div_lt_iff₀ (by norm_num)] at hn
      linarith
    linarith
