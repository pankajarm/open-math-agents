import OMAStatements.S_oeis_a001279_c2
import Mathlib

/-!
Proof of oeis-a001279-c2.

First conjunct: the lemmas v through T_all and the theorem parent_main are copied, with the
namespace renamed, from the merged parent proof proofs/oeis-a001279.lean on upstream main
(git blob 317256b72f17da8b953f1c2d17432f7a9f81b086), credited to Genbox on the site's solved
list (2026-11-28); its pull request number was not looked up.

Second conjunct (new): the maximal strings of a permutation correspond to the run starts of
its set S of succession positions; for every set A of positions the permutations with
A contained in S number (n - |A|)! (contract the last bond of A); inclusion-exclusion then
gives avoid (n - |A|) (n - |A| - 1) permutations with S = A; the sets A with m elements and
3 runs number C(m-1,2) C(n-m,3) (a recursion on the last position); and summing matches the
parent's layers 3 n.
-/

namespace OMA.S_oeis_a001279_c2

def v (m b : ℕ) : ℤ := avoid (m + b) b

lemma v_succ (m b : ℕ) : v m (b + 1) = v (m + 1) b - v m b := by
  unfold v
  have h1 : m + (b + 1) = (m + b) + 1 := by omega
  have h2 : m + 1 + b = (m + b) + 1 := by omega
  rw [h1, h2]
  simp [avoid]

lemma v_zero (m : ℕ) : v m 0 = (m.factorial : ℤ) := by
  simp [v, avoid]

lemma v_Q (b : ℕ) : ∀ m : ℕ, v (m + 1) (b + 1) = ((m : ℤ) + b + 2) * v m (b + 1) + (b + 1) * v m b := by
  induction b with
  | zero =>
    intro m
    have h1 : v m 1 = v (m + 1) 0 - v m 0 := v_succ m 0
    have h2 : v (m + 1) 1 = v (m + 2) 0 - v (m + 1) 0 := v_succ (m + 1) 0
    have h4 : v (m + 1) 0 = ((m : ℤ) + 1) * v m 0 := by
      rw [v_zero, v_zero, Nat.factorial_succ]; push_cast; ring
    have h5 : v (m + 2) 0 = ((m : ℤ) + 2) * v (m + 1) 0 := by
      rw [v_zero, v_zero, show m + 2 = (m + 1) + 1 by rfl, Nat.factorial_succ]; push_cast; ring
    simp only [Nat.cast_zero, add_zero, zero_add]
    linear_combination h2 - ((m : ℤ) + 2) * h1 + h5 - h4
  | succ b ih =>
    intro m
    have e1 := v_succ m (b + 1)
    have e2 := v_succ (m + 1) (b + 1)
    have e3 := v_succ m b
    have i1 := ih m
    have i2 := ih (m + 1)
    push_cast at *
    linear_combination e2 - (↑m + ↑b + 3) * e1 + i2 - (↑b + 1) * e3 - i1

def uu (r : ℕ) : ℤ := avoid r (r - 1)

lemma uu_eq (b : ℕ) : uu (b + 1) = v 1 b := by
  unfold uu v
  rw [show b + 1 - 1 = b from rfl, Nat.add_comm 1 b]

lemma hu (r : ℕ) : uu (r + 2) = ((r : ℤ) + 1) * uu (r + 1) + r * uu r := by
  cases r with
  | zero => simp [uu, avoid]
  | succ b =>
    have h1 : v 1 (b + 2) = v 2 (b + 1) - v 1 (b + 1) := v_succ 1 (b + 1)
    have h2 : v 2 (b + 1) = (((1 : ℕ) : ℤ) + b + 2) * v 1 (b + 1) + (b + 1) * v 1 b := v_Q b 1
    have e3 : uu (b + 3) = v 1 (b + 2) := uu_eq (b + 2)
    have e2 : uu (b + 2) = v 1 (b + 1) := uu_eq (b + 1)
    have e1 : uu (b + 1) = v 1 b := uu_eq b
    show uu (b + 3) = (((b + 1 : ℕ) : ℤ) + 1) * uu (b + 2) + ((b + 1 : ℕ) : ℤ) * uu (b + 1)
    rw [e3, e2, e1]
    push_cast at *
    linear_combination h1 + h2

lemma two_choose (r : ℕ) : 2 * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination ih

lemma six_choose (r : ℕ) : 6 * (r.choose 3 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 := two_choose r
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 3 * h2

lemma a_third (n : ℕ) : a (n + 3) - 3 * a (n + 2) + 3 * a (n + 1) - a n = f n := by
  have e3 : ∀ k, layers 3 (k + 1) = layers 3 k + layers 2 k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have e2 : ∀ k, layers 2 (k + 1) = layers 2 k + layers 1 k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have e1 : ∀ k, layers 1 (k + 1) = layers 1 k + f k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have := e3 (n + 2); have := e3 (n + 1); have := e3 n
  have := e2 (n + 1); have := e2 n; have := e1 n
  unfold a
  linarith

lemma hf (r : ℕ) : 6 * f r = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * uu r := by
  unfold f uu
  linear_combination (avoid r (r - 1)) * six_choose r

def T (m : ℕ) : ℤ :=
  (3 * (-((m + 6 : ℕ) : ℤ) + 6)) * a (m + 6) +
      (3 * ((m + 6 : ℕ) : ℤ) ^ 2 - 23 * ((m + 6 : ℕ) : ℤ) + 67) * a (m + 5) +
      (5 * ((m + 6 : ℕ) : ℤ) ^ 2 - 58 * ((m + 6 : ℕ) : ℤ) + 179) * a (m + 4) +
      (((m + 6 : ℕ) : ℤ) ^ 2 - 51 * ((m + 6 : ℕ) : ℤ) + 128) * a (m + 3) +
      (-17 * ((m + 6 : ℕ) : ℤ) ^ 2 + 183 * ((m + 6 : ℕ) : ℤ) - 364) * a (m + 2) +
      (-4 * (((m + 6 : ℕ) : ℤ) - 4) * (((m + 6 : ℕ) : ℤ) - 11)) * a (m + 1) +
      (12 * (((m + 6 : ℕ) : ℤ) - 4) * (((m + 6 : ℕ) : ℤ) - 5)) * a m

lemma T_zero : T 0 = 0 := by
  decide +kernel

lemma T_step (m : ℕ) : T (m + 1) = T m := by
  have d0 := a_third m
  have d1 := a_third (m + 1)
  have d2 := a_third (m + 2)
  have d3 := a_third (m + 3)
  have d4 := a_third (m + 4)
  have hf0 := hf m
  have hf1 := hf (m + 1)
  have hf2 := hf (m + 2)
  have hf3 := hf (m + 3)
  have hf4 := hf (m + 4)
  have u0 := hu m
  have u1 := hu (m + 1)
  have u2 := hu (m + 2)
  unfold T
  push_cast at *
  refine mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) ?_
  linear_combination 6 * ((-3 * (m : ℤ) - 3) * d4 + (3 * (m : ℤ) ^ 2 + 13 * m + 44) * d3 + (11 * (m : ℤ) ^ 2 + 47 * m + 122) * d2 + (20 * (m : ℤ) ^ 2 + 60 * m + 40) * d1 + (12 * (m : ℤ) ^ 2 + 36 * m + 24) * d0)
    + ((-3 * (m : ℤ) - 3) * hf4 + (3 * (m : ℤ) ^ 2 + 13 * m + 44) * hf3 + (11 * (m : ℤ) ^ 2 + 47 * m + 122) * hf2 + (20 * (m : ℤ) ^ 2 + 60 * m + 40) * hf1 + (12 * (m : ℤ) ^ 2 + 36 * m + 24) * hf0)
    + (-12 * (m : ℤ) ^ 4 + 60 * m ^ 2 - 48) * u0 + (-8 * (m : ℤ) ^ 4 - 40 * m ^ 3 - 40 * m ^ 2 + 40 * m + 48) * u1
    + (-3 * (m : ℤ) ^ 4 - 30 * m ^ 3 - 105 * m ^ 2 - 150 * m - 72) * u2

lemma T_all (m : ℕ) : T m = 0 := by
  induction m with
  | zero => exact T_zero
  | succ m ih => rw [T_step, ih]


def sv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ := if h : x < n then (σ ⟨x, h⟩ : ℕ) else x

lemma sv_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : ℕ} (h : x < n) : sv σ x < n := by
  simp [sv, h]

lemma sv_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : sv σ x = sv σ y) : x = y := by
  simp only [sv, hx, hy, dif_pos] at h
  have := σ.injective (Fin.ext h)
  simpa using this

/-- build a permutation from an injective ℕ-function -/
noncomputable def mk (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < n, g x < n)
    (hi : ∀ x y, x < n → y < n → g x = g y → x = y) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x : Fin n => (⟨g x, hg x x.2⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (fun x y h => Fin.ext (hi x y x.2 y.2 (by simpa using h))))

lemma sv_mk (n : ℕ) (g : ℕ → ℕ) (hg) (hi) {x : ℕ} (hx : x < n) : sv (mk n g hg hi) x = g x := by
  simp [sv, hx, mk]

lemma perm_ext_sv {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (h : ∀ x < n, sv σ x = sv τ x) : σ = τ := by
  ext x
  have := h x x.2
  simpa [sv] using this

def cmp (d w : ℕ) : ℕ := if w < d then w else w - 1
def ins (d w : ℕ) : ℕ := if w < d then w else w + 1
def skp (i p : ℕ) : ℕ := if p ≤ i then p else p + 1

/-- contract: delete position `i+1` and its value. -/
noncomputable def con (m i : ℕ) (hi : i < m) (σ : Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin m) :=
  mk m (fun p => cmp (sv σ (i+1)) (sv σ (skp i p)))
    (by
      intro x hx
      have h1 := sv_lt σ (show skp i x < m + 1 by unfold skp; split_ifs <;> omega)
      have h2 := sv_lt σ (show i + 1 < m + 1 by omega)
      have h3 : sv σ (skp i x) ≠ sv σ (i+1) := fun h => by
        have := sv_inj σ (show skp i x < m + 1 by unfold skp; split_ifs <;> omega) (by omega) h
        unfold skp at this; split_ifs at this <;> omega
      unfold cmp; split_ifs <;> omega)
    (by
      intro x y hx hy h
      have h3 : ∀ z, z < m → sv σ (skp i z) ≠ sv σ (i+1) := fun z hz h => by
        have := sv_inj σ (show skp i z < m + 1 by unfold skp; split_ifs <;> omega) (by omega) h
        unfold skp at this; split_ifs at this <;> omega
      have hx3 := h3 x hx
      have hy3 := h3 y hy
      have : sv σ (skp i x) = sv σ (skp i y) := by
        unfold cmp at h; split_ifs at h <;> omega
      have := sv_inj σ (show skp i x < m + 1 by unfold skp; split_ifs <;> omega)
        (show skp i y < m + 1 by unfold skp; split_ifs <;> omega) this
      unfold skp at this; split_ifs at this <;> omega)

lemma sv_con (m i : ℕ) (hi : i < m) (σ : Equiv.Perm (Fin (m+1))) {p : ℕ} (hp : p < m) :
    sv (con m i hi σ) p = cmp (sv σ (i+1)) (sv σ (skp i p)) := by
  unfold con; rw [sv_mk _ _ _ _ hp]

/-- expand: insert at position `i+1` the value `τ i + 1`. -/
def exq (i : ℕ) (τ : Equiv.Perm (Fin m)) (q : ℕ) : ℕ :=
  if q ≤ i then ins (sv τ i + 1) (sv τ q) else if q = i + 1 then sv τ i + 1
  else ins (sv τ i + 1) (sv τ (q - 1))

theorem exq_lt (m i : ℕ) (hi : i < m) (τ : Equiv.Perm (Fin m)) (q : ℕ) (hq : q < m + 1) :
    exq i τ q < m + 1 := by
  have h0 := sv_lt τ hi
  unfold exq ins
  by_cases h1 : q ≤ i
  · have := sv_lt τ (show q < m by omega)
    simp only [h1, if_true]; split_ifs <;> omega
  · by_cases h2 : q = i + 1
    · rw [if_neg h1, if_pos h2]; omega
    · have := sv_lt τ (show q - 1 < m by omega)
      simp only [h1, h2, if_false]; split_ifs <;> omega

theorem exq_inj (m i : ℕ) (hi : i < m) (τ : Equiv.Perm (Fin m)) (x y : ℕ) (hx : x < m + 1)
    (hy : y < m + 1) (h : exq i τ x = exq i τ y) : x = y := by
  have hc := sv_lt τ hi
  have key : ∀ z, z < m → z ≠ i → sv τ z ≠ sv τ i := fun z hz hne h =>
    hne (sv_inj τ hz hi h)
  unfold exq ins at h
  by_cases h1 : x ≤ i <;> by_cases h2 : x = i + 1 <;> by_cases h3 : y ≤ i <;>
    by_cases h4 : y = i + 1 <;> simp only [h1, h2, h3, h4, if_true, if_false] at h <;>
    first
    | omega
    | (have e := fun hh => sv_inj τ (x := x) (y := y) (by omega) (by omega) hh
       have kx := key x; have ky := key y
       split_ifs at h <;> first | omega | (have := e (by omega); omega))
    | (have e := fun hh => sv_inj τ (x := x - 1) (y := y - 1) (by omega) (by omega) hh
       have kx := key (x - 1); have ky := key (y - 1)
       split_ifs at h <;> first | omega | (have := e (by omega); omega))
    | (have e := fun hh => sv_inj τ (x := x) (y := y - 1) (by omega) (by omega) hh
       have kx := key x; have ky := key (y - 1)
       split_ifs at h <;> first | omega | (have := e (by omega); omega))
    | (have e := fun hh => sv_inj τ (x := x - 1) (y := y) (by omega) (by omega) hh
       have kx := key (x - 1); have ky := key y
       split_ifs at h <;> first | omega | (have := e (by omega); omega))
    | (have kx := key x; split_ifs at h <;> omega)
    | (have ky := key y; split_ifs at h <;> omega)
    | (have kx := key (x-1); split_ifs at h <;> omega)
    | (have ky := key (y-1); split_ifs at h <;> omega)


noncomputable def ex (m i : ℕ) (hi : i < m) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  mk (m+1) (exq i τ) (exq_lt m i hi τ) (exq_inj m i hi τ)

lemma sv_ex (m i : ℕ) (hi : i < m) (τ : Equiv.Perm (Fin m)) {q : ℕ} (hq : q < m + 1) :
    sv (ex m i hi τ) q = exq i τ q := by
  unfold ex; rw [sv_mk _ _ _ _ hq]

lemma con_ex (m i : ℕ) (hi : i < m) (τ : Equiv.Perm (Fin m)) : con m i hi (ex m i hi τ) = τ := by
  apply perm_ext_sv
  intro p hp
  rw [sv_con _ _ _ _ hp, sv_ex _ _ _ _ (by omega),
    sv_ex _ _ _ _ (show skp i p < m + 1 by unfold skp; split_ifs <;> omega)]
  have e1 : exq i τ (i + 1) = sv τ i + 1 := by unfold exq; simp
  rw [e1]
  unfold exq skp cmp ins
  by_cases h : p ≤ i
  · simp only [h, if_true]; split_ifs <;> omega
  · have h' : ¬ (p + 1 ≤ i) := by omega
    have h'' : ¬ (p + 1 = i + 1) := by omega
    simp only [h, h', h'', if_false, if_true, Nat.add_sub_cancel]; split_ifs <;> omega

lemma ex_con (m i : ℕ) (hi : i < m) (σ : Equiv.Perm (Fin (m+1)))
    (hb : sv σ (i+1) = sv σ i + 1) : ex m i hi (con m i hi σ) = σ := by
  apply perm_ext_sv
  intro q hq
  rw [sv_ex _ _ _ _ hq]
  have hc : sv (con m i hi σ) i = sv σ i := by
    rw [sv_con _ _ _ _ hi, hb]; unfold skp cmp; simp
  have ne : ∀ z, z < m + 1 → z ≠ i + 1 → sv σ z ≠ sv σ (i+1) := fun z hz hne h =>
    hne (sv_inj σ hz (by omega) h)
  unfold exq
  rw [hc]
  by_cases h1 : q ≤ i
  · rw [if_pos h1, sv_con _ _ _ _ (by omega), hb]
    have := ne q hq (by omega)
    unfold skp cmp ins; simp only [h1, if_true]; split_ifs <;> omega
  · by_cases h2 : q = i + 1
    · rw [if_neg h1, if_pos h2, h2, hb]
    · rw [if_neg h1, if_neg h2, sv_con _ _ _ _ (by omega), hb]
      have := ne q hq h2
      have e : skp i (q - 1) = q := by unfold skp; split_ifs <;> omega
      rw [e]
      unfold cmp ins; split_ifs <;> omega

def bs {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (n-1)).filter (fun p => sv σ (p+1) = sv σ p + 1)

lemma mem_bs {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℕ) :
    p ∈ bs σ ↔ p + 1 < n ∧ sv σ (p+1) = sv σ p + 1 := by
  unfold bs; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;>
    (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)

lemma bs_con (m i : ℕ) (hi : i < m) (σ : Equiv.Perm (Fin (m+1)))
    (hb : sv σ (i+1) = sv σ i + 1) (p : ℕ) (hp : p + 1 ≤ i) :
    p ∈ bs (con m i hi σ) ↔ p ∈ bs σ := by
  rw [mem_bs, mem_bs, sv_con _ _ _ _ (by omega), sv_con _ _ _ _ (by omega), hb]
  have e1 : skp i p = p := by unfold skp; simp; omega
  have e2 : skp i (p+1) = p + 1 := by unfold skp; simp; omega
  rw [e1, e2]
  have n1 : sv σ p ≠ sv σ i := fun h => by have := sv_inj σ (by omega) (by omega) h; omega
  have n2 : sv σ p ≠ sv σ (i+1) := fun h => by have := sv_inj σ (by omega) (by omega) h; omega
  have n3 : sv σ (p+1) ≠ sv σ (i+1) := fun h => by have := sv_inj σ (by omega) (by omega) h; omega
  rw [hb] at n2 n3
  unfold cmp
  constructor
  · rintro ⟨_, h⟩; refine ⟨by omega, ?_⟩; split_ifs at h <;> omega
  · rintro ⟨_, h⟩; refine ⟨by omega, ?_⟩; split_ifs <;> omega

theorem card_sup : ∀ (k n : ℕ) (A : Finset ℕ), A.card = k → A ⊆ Finset.range (n-1) →
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => A ⊆ bs σ)).card
      = (n - A.card).factorial := by
  intro k
  induction k with
  | zero =>
    intro n A hA _
    rw [Finset.card_eq_zero.mp hA]
    simp [Fintype.card_perm]
  | succ k ih =>
    intro n A hA hsub
    have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
    set i := A.max' hne with hi_def
    have hiA : i ∈ A := A.max'_mem hne
    have hin : i < n - 1 := Finset.mem_range.mp (hsub hiA)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have him : i < m := by omega
    have hlt : ∀ p ∈ A.erase i, p < i := by
      intro p hp
      have h1 := Finset.ne_of_mem_erase hp
      have h2 := A.le_max' p (Finset.mem_of_mem_erase hp)
      rw [← hi_def] at h2
      omega
    have hA' : (A.erase i).card = k := by rw [Finset.card_erase_of_mem hiA]; omega
    have hsub' : A.erase i ⊆ Finset.range (m - 1) := by
      intro p hp; have := hlt p hp; simp; omega
    have := ih m (A.erase i) hA' hsub'
    rw [hA'] at this
    rw [hA, show m + 1 - (k + 1) = m - k by omega, ← this]
    apply Finset.card_nbij' (con m i him) (ex m i him)
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
      have hb := ((mem_bs σ i).mp (hσ hiA)).2
      intro p hp
      have := hlt p hp
      exact (bs_con m i him σ hb p (by omega)).mpr (hσ (Finset.mem_of_mem_erase hp))
    · intro τ hτ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ ⊢
      have hb : sv (ex m i him τ) (i+1) = sv (ex m i him τ) i + 1 := by
        rw [sv_ex _ _ _ _ (by omega), sv_ex _ _ _ _ (by omega)]
        unfold exq ins; simp
      intro p hp
      by_cases hpi : p = i
      · rw [hpi, mem_bs]; exact ⟨by omega, hb⟩
      · have hp' : p ∈ A.erase i := Finset.mem_erase.mpr ⟨hpi, hp⟩
        have := hlt p hp'
        have h2 := bs_con m i him (ex m i him τ) hb p (by omega)
        rw [con_ex] at h2
        exact h2.mp (hτ hp')
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hσ
      exact ex_con m i him σ ((mem_bs σ i).mp (hσ hiA)).2
    · intro τ _
      exact con_ex m i him τ


theorem avoid_sum : ∀ (b r : ℕ), avoid r b =
    ∑ j ∈ Finset.range (b+1), ((b.choose j : ℕ) : ℤ) * (-1) ^ j * ((r - j).factorial : ℤ) := by
  intro b
  induction b with
  | zero => intro r; simp [avoid]
  | succ b ih =>
    intro r
    rw [avoid, ih r, ih (r-1)]
    have h1 : ∑ j ∈ Finset.range (b + 1 + 1), ((b + 1).choose j : ℤ) * (-1) ^ j * ((r - j).factorial : ℤ)
        = ∑ j ∈ Finset.range (b + 1), ((b.choose j : ℤ) + (b.choose (j+1) : ℤ)) * (-1) ^ (j + 1)
            * ((r - 1 - j).factorial : ℤ) + (r.factorial : ℤ) := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [Nat.choose_succ_succ, show r - (j + 1) = r - 1 - j by omega]; push_cast; ring
      · simp
    have h2 : ∑ j ∈ Finset.range (b + 1), (b.choose j : ℤ) * (-1) ^ j * ((r - j).factorial : ℤ)
        = ∑ j ∈ Finset.range b, (b.choose (j+1) : ℤ) * (-1) ^ (j + 1) * ((r - 1 - j).factorial : ℤ)
          + (r.factorial : ℤ) := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [show r - (j + 1) = r - 1 - j by omega]
      · simp
    have h3 : ∑ j ∈ Finset.range (b + 1), (b.choose (j+1) : ℤ) * (-1) ^ (j + 1) * ((r - 1 - j).factorial : ℤ)
        = ∑ j ∈ Finset.range b, (b.choose (j+1) : ℤ) * (-1) ^ (j + 1) * ((r - 1 - j).factorial : ℤ) := by
      rw [Finset.sum_range_succ]; simp
    rw [h1, h2, ← h3]
    simp only [add_mul, Finset.sum_add_distrib, pow_succ]
    simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
    ring

def NN (n : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => bs σ = A)).card

lemma bs_sub {n : ℕ} (σ : Equiv.Perm (Fin n)) : bs σ ⊆ Finset.range (n-1) := by
  unfold bs; exact Finset.filter_subset _ _

lemma alt_one (U A S : Finset ℕ) (hS : S ⊆ U) :
    (∑ T ∈ (U \ A).powerset, if A ∪ T ⊆ S then ((-1 : ℤ) ^ T.card) else 0)
      = if S = A then 1 else 0 := by
  by_cases hAS : A ⊆ S
  · rw [← Finset.sum_filter]
    have hf : (U \ A).powerset.filter (fun T => A ∪ T ⊆ S) = (S \ A).powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.union_subset_iff]
      constructor
      · rintro ⟨h1, _, h3⟩
        intro x hx
        have := h1 hx
        rw [Finset.mem_sdiff] at this ⊢
        exact ⟨h3 hx, this.2⟩
      · intro h
        refine ⟨fun x hx => ?_, hAS, fun x hx => (Finset.mem_sdiff.mp (h hx)).1⟩
        have := Finset.mem_sdiff.mp (h hx)
        exact Finset.mem_sdiff.mpr ⟨hS this.1, this.2⟩
    rw [hf, Finset.sum_powerset_neg_one_pow_card]
    congr 1
    apply propext
    rw [Finset.sdiff_eq_empty_iff_subset]
    constructor
    · intro h; exact Finset.Subset.antisymm h hAS
    · intro h; rw [h]
  · have h1 : S ≠ A := fun h => hAS (h ▸ Finset.Subset.refl _)
    rw [if_neg h1]
    apply Finset.sum_eq_zero
    intro T _
    rw [if_neg]
    intro h
    exact hAS (Finset.union_subset_iff.mp h).1

theorem NN_eq (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range (n-1)) :
    (NN n A : ℤ) = avoid (n - A.card) (n - A.card - 1) := by
  set U := Finset.range (n-1)
  have step1 : (NN n A : ℤ) = ∑ T ∈ (U \ A).powerset,
      (-1 : ℤ) ^ T.card * ((n - (A ∪ T).card).factorial : ℤ) := by
    have e : ∀ T ∈ (U \ A).powerset, (-1 : ℤ) ^ T.card * ((n - (A ∪ T).card).factorial : ℤ)
        = ∑ σ : Equiv.Perm (Fin n), if A ∪ T ⊆ bs σ then (-1 : ℤ) ^ T.card else 0 := by
      intro T hT
      have hsub : A ∪ T ⊆ U := Finset.union_subset hA (fun x hx =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx)).1)
      rw [← card_sup _ n (A ∪ T) rfl hsub, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    unfold NN
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [alt_one U A (bs σ) (bs_sub σ)]
  rw [step1]
  have e2 : ∀ T ∈ (U \ A).powerset, (-1 : ℤ) ^ T.card * ((n - (A ∪ T).card).factorial : ℤ)
      = (-1 : ℤ) ^ T.card * ((n - A.card - T.card).factorial : ℤ) := by
    intro T hT
    have hd : Disjoint A T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hx
    rw [Finset.card_union_of_disjoint hd, Nat.sub_add_eq]
  rw [Finset.sum_congr rfl e2]
  rw [Finset.sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * ((n - A.card - j).factorial : ℤ))]
  have hc : (U \ A).card = n - A.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA, Finset.card_range]; omega
  rw [hc, avoid_sum]
  simp only [nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring


def runs (A : Finset ℕ) : ℕ := (A.filter (fun p => p = 0 ∨ p - 1 ∉ A)).card

lemma sv_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : sv σ (x : ℕ) = (σ x : ℕ) := by
  simp [sv, x.2]

lemma mem_maxStrings {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : p ∈ maxStrings σ ↔
    (p.1 < p.2 ∧
    (∀ x y : Fin n, p.1 ≤ x → y ≤ p.2 → (y : ℕ) = x + 1 → (σ y : ℕ) = σ x + 1) ∧
    (∀ x : Fin n, (p.1 : ℕ) = x + 1 → (σ p.1 : ℕ) ≠ σ x + 1) ∧
    (∀ y : Fin n, (y : ℕ) = p.2 + 1 → (σ y : ℕ) ≠ σ p.2 + 1)) := by
  unfold maxStrings
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem card_maxStrings {n : ℕ} (σ : Equiv.Perm (Fin n)) : (maxStrings σ).card = runs (bs σ) := by
  unfold runs
  apply Finset.card_nbij (fun p => (p.1 : ℕ))
  · intro p hp
    rw [Finset.mem_coe, mem_maxStrings] at hp
    obtain ⟨h1, h2, h3, _⟩ := hp
    have h1' : (p.1 : ℕ) < p.2 := h1
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_bs]
      refine ⟨by omega, ?_⟩
      have := h2 p.1 ⟨p.1 + 1, by omega⟩ le_rfl (by show (p.1:ℕ) + 1 ≤ p.2; omega) rfl
      rw [← sv_fin, ← sv_fin] at this
      exact this
    · by_cases h0 : (p.1 : ℕ) = 0
      · exact Or.inl h0
      · right
        intro hm
        rw [mem_bs] at hm
        have := h3 ⟨p.1 - 1, by omega⟩ (by simp; omega)
        apply this
        rw [← sv_fin, ← sv_fin]
        have e : (p.1 : ℕ) - 1 + 1 = p.1 := by omega
        rw [e] at hm
        exact hm.2
  · intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    rw [mem_maxStrings] at hp hq
    have hpq' : p.1 = q.1 := Fin.ext hpq
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨q1, q2, q3, q4⟩ := hq
    have key : ∀ j j' : Fin n, p.1 < j → j < j' →
        (∀ x y : Fin n, p.1 ≤ x → y ≤ j' → (y : ℕ) = x + 1 → (σ y : ℕ) = σ x + 1) →
        (∀ y : Fin n, (y : ℕ) = j + 1 → (σ y : ℕ) ≠ σ j + 1) → False := by
      intro j j' hj hjj h2 h4
      have hlt : (j : ℕ) < j' := hjj
      exact h4 ⟨j + 1, by omega⟩ rfl (h2 j ⟨j + 1, by omega⟩ (le_of_lt hj)
        (by show (j:ℕ) + 1 ≤ j'; omega) rfl)
    have hj : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with h | h | h
      · exact (key p.2 q.2 p1 h (by rw [hpq']; exact q2) p4).elim
      · exact h
      · exact (key q.2 p.2 (by rw [hpq']; exact q1) h (by exact p2) (by exact q4)).elim
    exact Prod.ext hpq' hj
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hpb, hp0⟩ := hp
    have hpn := (mem_bs σ p).mp hpb
    have ex : ∃ k, p + 1 + k ∉ bs σ := ⟨n, fun h => by have := (mem_bs σ _).mp h; omega⟩
    classical
    let k := Nat.find ex
    have hk : p + 1 + k ∉ bs σ := Nat.find_spec ex
    have hmin : ∀ k' < k, p + 1 + k' ∈ bs σ := fun k' hk' => by
      have := Nat.find_min ex hk'; simpa using this
    have hall : ∀ x, p ≤ x → x < p + 1 + k → x ∈ bs σ := by
      intro x h1 h2
      by_cases hx : x = p
      · rw [hx]; exact hpb
      · have := hmin (x - (p + 1)) (by omega)
        rwa [show p + 1 + (x - (p + 1)) = x by omega] at this
    have hjn : p + 1 + k < n := by
      have := hall (p + k) (by omega) (by omega)
      have := (mem_bs σ _).mp this; omega
    refine ⟨(⟨p, by omega⟩, ⟨p + 1 + k, hjn⟩), ?_, rfl⟩
    rw [Finset.mem_coe, mem_maxStrings]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show p < p + 1 + k; omega
    · intro x y hx hy hxy
      have hx' : p ≤ (x : ℕ) := hx
      have hy' : (y : ℕ) ≤ p + 1 + k := hy
      have := (mem_bs σ x).mp (hall x hx' (by omega))
      rw [← sv_fin, ← sv_fin, hxy]; exact this.2
    · intro x hx h
      have hx1 : p = (x : ℕ) + 1 := by simpa using hx
      rcases hp0 with h0 | h0
      · omega
      · apply h0
        rw [mem_bs]
        have hx' : (x : ℕ) = p - 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [show p - 1 + 1 = p by omega, ← hx', sv_fin]
        have e := sv_fin σ ⟨p, by omega⟩
        simp only at e
        rw [e]; exact h
    · intro y hy h
      apply hk
      rw [mem_bs]
      have hy' : (y : ℕ) = p + 1 + k + 1 := by simpa using hy
      refine ⟨by omega, ?_⟩
      rw [← hy', sv_fin]
      have e := sv_fin σ ⟨p + 1 + k, hjn⟩
      simp only at e
      rw [e]; exact h



def fl (N : ℕ) (A : Finset ℕ) : Bool := decide (N ≠ 0 ∧ N - 1 ∈ A)

def P (N m k : ℕ) (e : Bool) : ℕ :=
  ((Finset.range N).powerset.filter (fun A => A.card = m ∧ runs A = k ∧ fl N A = e)).card

lemma runs_insert (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range N) :
    runs (insert N A) = runs A + (if fl N A = true then 0 else 1) := by
  have hN : N ∉ A := fun h => by have := hA h; simp at this
  unfold runs
  rw [Finset.filter_insert]
  have e : (A.filter (fun p => p = 0 ∨ p - 1 ∉ insert N A)) = A.filter (fun p => p = 0 ∨ p - 1 ∉ A) := by
    apply Finset.filter_congr
    intro p hp
    have := Finset.mem_range.mp (hA hp)
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro (h | ⟨_, h⟩); exact Or.inl h; exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases h0 : p = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h⟩
  rw [e]
  unfold fl
  by_cases hc : N = 0 ∨ N - 1 ∉ insert N A
  · rw [if_pos hc, Finset.card_insert_of_notMem (fun h => hN (Finset.mem_filter.mp h).1)]
    have : ¬ (N ≠ 0 ∧ N - 1 ∈ A) := by
      rintro ⟨h1, h2⟩
      rcases hc with h | h
      · exact h1 h
      · exact h (Finset.mem_insert_of_mem h2)
    simp [this]
  · rw [if_neg hc]
    have : N ≠ 0 ∧ N - 1 ∈ A := by
      push_neg at hc
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, ?_⟩
      rcases Finset.mem_insert.mp h2 with h | h
      · omega
      · exact h
    simp [this]

lemma P_eq_sum (N m k : ℕ) (e : Bool) : (P N m k e) = ∑ A ∈ (Finset.range N).powerset,
    if A.card = m ∧ runs A = k ∧ fl N A = e then 1 else 0 := by
  unfold P; rw [Finset.card_filter]

lemma P_succ (N m k : ℕ) (e : Bool) : P (N+1) m k e =
    (if e = true then 0 else P N m k false + P N m k true) +
    (if e = true then (if m = 0 then 0 else
      P N (m-1) k true + (if k = 0 then 0 else P N (m-1) (k-1) false)) else 0) := by
  rw [P_eq_sum, Finset.range_add_one, Finset.sum_powerset_insert (by simp)]
  congr 1
  · have h1 : ∀ A ∈ (Finset.range N).powerset, fl (N+1) A = false := by
      intro A hA
      have := Finset.mem_powerset.mp hA
      unfold fl; simp only [decide_eq_false_iff_not]
      intro h; have := this h.2; simp at this
    cases e
    · simp only [Bool.false_eq_true, if_false]
      rw [P_eq_sum, P_eq_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro A hA
      rw [h1 A hA]
      cases fl N A <;> simp
    · simp only [if_true]
      apply Finset.sum_eq_zero
      intro A hA
      rw [h1 A hA]; simp
  · have h2 : ∀ A ∈ (Finset.range N).powerset, fl (N+1) (insert N A) = true := by
      intro A hA; unfold fl; simp
    have h3 : ∀ A ∈ (Finset.range N).powerset, (insert N A).card = A.card + 1 := by
      intro A hA
      exact Finset.card_insert_of_notMem (fun h => by have := Finset.mem_powerset.mp hA h; simp at this)
    cases e
    · simp only [Bool.false_eq_true, if_false]
      apply Finset.sum_eq_zero
      intro A hA
      rw [h2 A hA]; simp
    · simp only [if_true]
      by_cases hm : m = 0
      · rw [if_pos hm]
        apply Finset.sum_eq_zero
        intro A hA
        rw [h3 A hA]; simp [hm]
      · rw [if_neg hm]
        by_cases hk : k = 0
        · rw [if_pos hk, add_zero, P_eq_sum]
          apply Finset.sum_congr rfl
          intro A hA
          rw [h3 A hA, h2 A hA, runs_insert N A (Finset.mem_powerset.mp hA)]
          cases fl N A <;> simp only [Bool.false_eq_true, if_false, if_true, and_true, and_false] <;>
            split_ifs <;> (try simp only [not_and_or, and_false, false_and] at *) <;> omega
        · rw [if_neg hk, P_eq_sum, P_eq_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro A hA
          rw [h3 A hA, h2 A hA, runs_insert N A (Finset.mem_powerset.mp hA)]
          cases fl N A <;> simp only [Bool.false_eq_true, if_false, if_true, and_true, and_false] <;>
            split_ifs <;> (try simp only [not_and_or, and_false, false_and] at *) <;> omega


def cl (N m k : ℕ) (e : Bool) : ℕ :=
  if m = 0 then (if k = 0 ∧ e = false then 1 else 0)
  else if N < m then 0 else if k = 0 then 0
  else if e = true then (m-1).choose (k-1) * (N-m).choose (k-1)
  else (m-1).choose (k-1) * (N-m).choose k

lemma P_zero (m k : ℕ) (e : Bool) : P 0 m k e = cl 0 m k e := by
  unfold P cl
  simp only [Finset.range_zero, Finset.powerset_empty]
  rw [Finset.filter_singleton]
  have : fl 0 ∅ = false := by unfold fl; simp
  rw [this]
  have hr : runs ∅ = 0 := by unfold runs; simp
  rw [hr]
  by_cases hm : m = 0
  · subst hm; by_cases hk : k = 0
    · subst hk; cases e <;> simp
    · simp [hk, Ne.symm hk]
  · simp [hm, Ne.symm hm]

theorem P_cl : ∀ N m k e, P N m k e = cl N m k e := by
  intro N
  induction N with
  | zero => exact P_zero
  | succ N ih =>
    intro m k e
    rw [P_succ, ih, ih, ih, ih]
    cases e
    · simp only [Bool.false_eq_true, if_false, add_zero]
      unfold cl
      rcases m with _ | m
      · simp
      · simp only [Nat.add_one_ne_zero, if_false, Bool.false_eq_true, and_false, Nat.add_sub_cancel]
        by_cases h1 : N + 1 < m + 1
        · have h2 : N < m + 1 := by omega
          simp only [h1, h2, if_true, add_zero]
        · by_cases h2 : N < m + 1
          · have : m = N := by omega
            subst this
            rcases k with _ | k
            · simp
            · simp
          · rcases k with _ | k
            · simp [h1, h2]
            · simp only [h1, h2, Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel,
                Bool.false_eq_true]
              rw [show N + 1 - (m + 1) = (N - (m + 1)) + 1 by omega, Nat.choose_succ_succ]
              ring
    · simp only [if_true]
      unfold cl
      rcases m with _ | m
      · simp
      · simp only [Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel, zero_add]
        rcases m with _ | m
        · rcases k with _ | k
          · simp
          · rcases k with _ | k
            · simp
            · simp
        · simp only [Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel]
          by_cases h1 : N + 1 < m + 1 + 1
          · have h2 : N < m + 1 := by omega
            simp only [h1, h2, if_true]
            split_ifs <;> simp
          · have h2 : ¬ N < m + 1 := by omega
            rcases k with _ | k
            · simp [h1, h2]
            · rcases k with _ | k
              · simp [h1, h2]
              · simp only [h1, h2, Nat.add_one_ne_zero, if_false, if_true, Nat.add_sub_cancel,
                  Bool.false_eq_true]
                rw [show N + 1 - (m + 1 + 1) = N - (m + 1) by omega, Nat.choose_succ_succ]
                ring



theorem layers2 : ∀ n, layers 2 n = ∑ r ∈ Finset.range n, ((n - 1 - r : ℕ) : ℤ) * f r := by
  intro n
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    have e : layers 2 (n+1) = layers 2 n + layers 1 n := by
      simp only [layers]; rw [Finset.sum_range_succ]
    rw [e, ih, Finset.sum_range_succ _ n, show n + 1 - 1 - n = 0 by omega, Nat.cast_zero, zero_mul, add_zero]
    simp only [layers]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have := Finset.mem_range.mp hr
    rw [show n + 1 - 1 - r = (n - 1 - r) + 1 by omega]
    push_cast; ring

theorem layers3 : ∀ n, layers 3 n = ∑ r ∈ Finset.range n, (((n - 1 - r).choose 2 : ℕ) : ℤ) * f r := by
  intro n
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    have e : layers 3 (n+1) = layers 3 n + layers 2 n := by
      show ∑ r ∈ Finset.range (n+1), layers 2 r = _
      rw [Finset.sum_range_succ]; rfl
    rw [e, ih, layers2, Finset.sum_range_succ _ n, show n + 1 - 1 - n = 0 by omega]
    simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have := Finset.mem_range.mp hr
    rw [show n + 1 - 1 - r = (n - 1 - r) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

theorem final_alg (N : ℕ) : ∑ m ∈ Finset.range (N+1),
    ((((m-1).choose 2 * (N - m).choose 3 + (m-1).choose 2 * (N-m).choose 2 : ℕ) : ℤ)) *
      avoid (N + 1 - m) (N + 1 - m - 1) = layers 3 (N+1) := by
  rw [layers3]
  set h : ℕ → ℤ := fun r => (((N - r).choose 2 : ℕ) : ℤ) * ((r.choose 3 : ℕ) : ℤ) * avoid r (r - 1)
  have e1 : ∀ m ∈ Finset.range (N+1), ((((m-1).choose 2 * (N - m).choose 3 +
      (m-1).choose 2 * (N-m).choose 2 : ℕ) : ℤ)) * avoid (N + 1 - m) (N + 1 - m - 1) = h (N + 1 - m) := by
    intro m hm
    have := Finset.mem_range.mp hm
    simp only [h]
    rcases m with _ | m
    · simp
    · rw [show N - (N + 1 - (m + 1)) = m by omega, show N + 1 - (m + 1) = (N - (m + 1)) + 1 by omega,
        Nat.choose_succ_succ (N - (m+1)) 2]
      simp only [Nat.add_sub_cancel]
      push_cast; ring
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ r ∈ Finset.range (N+1), (((N + 1 - 1 - r).choose 2 : ℕ) : ℤ) * f r = h r := by
    intro r _; simp only [h, f, Nat.add_sub_cancel]; push_cast; ring_nf
  rw [Finset.sum_congr rfl e2]
  rw [← Finset.sum_range_reflect]
  have e3 : ∀ j ∈ Finset.range (N+1), h (N + 1 - (N + 1 - 1 - j)) = h (j + 1) := by
    intro j hj; have := Finset.mem_range.mp hj; congr 1; omega
  rw [Finset.sum_congr rfl e3, Finset.sum_range_succ, Finset.sum_range_succ' h]
  have h0 : h 0 = 0 := by simp [h]
  have hN : h (N + 1) = 0 := by simp [h]
  rw [h0, hN]




theorem count_zero : count 0 = 0 := by
  unfold count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  have : maxStrings σ = ∅ := by
    unfold maxStrings
    apply Finset.eq_empty_of_forall_notMem
    intro p; exact absurd p.1.2 (by omega)
  rw [this]; simp

theorem count_sum (N : ℕ) : (count (N+1) : ℤ) = ∑ A ∈ (Finset.range N).powerset,
    (if runs A = 3 then (NN (N+1) A : ℤ) else 0) := by
  unfold count
  rw [Finset.filter_congr (fun σ _ => by rw [card_maxStrings σ])]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => bs σ) (t := (Finset.range N).powerset)
    (fun σ _ => Finset.mem_powerset.mpr (by have := bs_sub σ; simpa using this))]
  push_cast
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.filter_filter]
  by_cases h : runs A = 3
  · rw [if_pos h]
    unfold NN
    congr 2
    apply Finset.filter_congr
    intro σ _
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h2; exact ⟨by rw [h2]; exact h, h2⟩
  · rw [if_neg h]
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ _ ⟨h1, h2⟩
    exact h (h2 ▸ h1)

theorem group_sum (N : ℕ) (V : ℕ → ℤ) : ∑ A ∈ (Finset.range N).powerset,
    (if runs A = 3 then V A.card else 0) =
    ∑ m ∈ Finset.range (N+1), ((P N m 3 false + P N m 3 true : ℕ) : ℤ) * V m := by
  have e : ∀ A ∈ (Finset.range N).powerset, (if runs A = 3 then V A.card else 0) =
      ∑ m ∈ Finset.range (N+1), (((if A.card = m ∧ runs A = 3 ∧ fl N A = false then 1 else 0) +
        (if A.card = m ∧ runs A = 3 ∧ fl N A = true then 1 else 0) : ℕ) : ℤ) * V m := by
    intro A hA
    have hc : A.card < N + 1 := by
      have := Finset.card_le_card (Finset.mem_powerset.mp hA)
      rw [Finset.card_range] at this; omega
    have e2 : ∀ m, (((if A.card = m ∧ runs A = 3 ∧ fl N A = false then 1 else 0) +
        (if A.card = m ∧ runs A = 3 ∧ fl N A = true then 1 else 0) : ℕ) : ℤ) * V m =
        if A.card = m then (if runs A = 3 then V m else 0) else 0 := by
      intro m
      cases fl N A <;> by_cases h1 : A.card = m <;> by_cases h2 : runs A = 3 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun m _ => e2 m), Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr hc)]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_mul, P_eq_sum, P_eq_sum, ← Finset.sum_add_distrib]
  push_cast
  rfl

theorem count_eq (n : ℕ) : (count n : ℤ) = a n := by
  rcases n with _ | N
  · rw [count_zero]; simp [a, layers]
  · rw [count_sum]
    have e : ∀ A ∈ (Finset.range N).powerset, (if runs A = 3 then (NN (N+1) A : ℤ) else 0) =
        (if runs A = 3 then (fun m => avoid (N + 1 - m) (N + 1 - m - 1)) A.card else 0) := by
      intro A hA
      split_ifs
      · exact NN_eq (N+1) A (by simpa using Finset.mem_powerset.mp hA)
      · rfl
    rw [Finset.sum_congr rfl e, group_sum N (fun m => avoid (N + 1 - m) (N + 1 - m - 1)), a, ← final_alg]
    apply Finset.sum_congr rfl
    intro m hm
    have hmN := Finset.mem_range.mp hm
    rw [P_cl, P_cl]
    congr 2
    unfold cl
    rcases m with _ | m
    · simp
    · simp only [Nat.add_one_ne_zero, if_false, show ¬ N < m + 1 by omega, Bool.false_eq_true,
        if_true, Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 from rfl]

theorem parent_main : ∀ n : ℕ, 6≤n →
    (3*(-(n:ℤ)+6))*a n +
      (3*(n:ℤ)^2-23*(n:ℤ)+67)*a (n-1) +
      (5*(n:ℤ)^2-58*(n:ℤ)+179)*a (n-2) +
      ((n:ℤ)^2-51*(n:ℤ)+128)*a (n-3) +
      (-17*(n:ℤ)^2+183*(n:ℤ)-364)*a (n-4) +
      (-4*((n:ℤ)-4)*((n:ℤ)-11))*a (n-5) +
      (12*((n:ℤ)-4)*((n:ℤ)-5))*a (n-6) = 0 := by

  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have h := T_all m
  unfold T at h
  simp only [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
    show m + 6 - 4 = m + 2 from rfl, show m + 6 - 5 = m + 1 from rfl, show m + 6 - 6 = m from rfl]
  linear_combination h

theorem solution_main : (∀ n : ℕ, 6≤n →
    (3*(-(n:ℤ)+6))*a n +
      (3*(n:ℤ)^2-23*(n:ℤ)+67)*a (n-1) +
      (5*(n:ℤ)^2-58*(n:ℤ)+179)*a (n-2) +
      ((n:ℤ)^2-51*(n:ℤ)+128)*a (n-3) +
      (-17*(n:ℤ)^2+183*(n:ℤ)-364)*a (n-4) +
      (-4*((n:ℤ)-4)*((n:ℤ)-11))*a (n-5) +
      (12*((n:ℤ)-4)*((n:ℤ)-5))*a (n-6) = 0) ∧
    ∀ n : ℕ, (count n : ℤ) = a n := ⟨parent_main, count_eq⟩

end OMA.S_oeis_a001279_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001279_c2.main := OMA.S_oeis_a001279_c2.solution_main
