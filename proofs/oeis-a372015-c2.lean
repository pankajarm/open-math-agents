import OMAStatements.S_oeis_a372015_c2
import Mathlib

/-! Proof of oeis-a372015-c2. Part (i) is the proof on upstream main by @rgoldman73-dev (PR #44782),
copied with renamed namespaces. Part (ii) enumerates the colored compositions by their first part, derives
W = 1 + D W for their number and L = D L + M W for the total number of equally colored adjacent
pairs (D the series of n), and compares with the former proof's series identities G_eq and series_eq.
-/

open OMA.S_oeis_a372015_c2
namespace A372015C2Proof

def w (r k : ℕ) : ℕ := ((completions r k).map List.prod).sum

def uv : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (2*(uv n).1+(uv n).2, (uv n).1+(uv n).2)

lemma w_eq (r k : ℕ) : w r k = (uv r).1 * k + (uv r).2 := by
  induction r generalizing k with
  | zero => simp [w, completions, uv]
  | succ r ih =>
    have h : w (r+1) k = w r (k+1) + k * w r 1 := by
      simp [w, completions, List.map_map, Function.comp_def, List.sum_map_mul_left]
    rw [h, ih, ih]
    simp only [uv]
    ring

lemma count_uv (n : ℕ) : coloredCount (n+1) = (uv n).1 + (uv n).2 := by
  simpa [coloredCount, compositions, w] using w_eq n 1

lemma count_rec (n : ℕ) :
    coloredCount (n+3) + coloredCount (n+1) = 3 * coloredCount (n+2) := by
  simp only [show n+3=(n+2)+1 by omega, show n+2=(n+1)+1 by omega, count_uv, uv]
  ring

lemma pair_range (n : ℕ) : pairChoices n = ∑ k ∈ Finset.range (n+1), min k (n-k) := by
  simp [pairChoices, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]

lemma pair_rec (n : ℕ) : pairChoices (n+2) = pairChoices n + n+1 := by
  rw [pair_range, pair_range, show n+2+1=(n+2)+1 by omega, Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.min_zero, add_zero]
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
  simp only [Nat.zero_min]
  have h : ∀ k ∈ Finset.range (n+1), min (k+1) (n+2-(k+1)) = min k (n-k)+1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show n+2-(k+1)=(n-k)+1 by omega, Nat.add_min_add_right]
  simp_rw [Finset.sum_congr rfl h]
  simp [Finset.sum_add_distrib, Nat.add_assoc]

lemma conv_step (n : ℕ) : fibConvolution (n+1) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.fib (p.1+1) * Nat.fib p.2 := by
  simp [fibConvolution, Finset.Nat.sum_antidiagonal_succ]

lemma conv_rec (n : ℕ) : fibConvolution (n+2) =
    fibConvolution (n+1) + fibConvolution n + Nat.fib (n+1) := by
  rw [show n+2=(n+1)+1 by omega, conv_step, Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.zero_add, Nat.fib_one, one_mul, Nat.add_assoc, Nat.fib_add_two,
    add_mul, Finset.sum_add_distrib]
  rw [← conv_step]
  unfold fibConvolution
  omega

open PowerSeries

def G : PowerSeries ℤ := mk fun n => (coloredCount n : ℤ)
def M : PowerSeries ℤ := mk fun n => (pairChoices n : ℤ)
def H : PowerSeries ℤ := mk fun n => (Nat.fib n * fibConvolution n : ℤ)
noncomputable def Q : PowerSeries ℤ := 1 - 3*X + X^2

lemma G_eq : Q * G = (1-X)^2 := by
  have lhs : Q * G = G - C 3*(G*X^1) + G*X^2 := by
    norm_num [Q, map_ofNat]; ring
  have rhs : ((1-X)^2 : PowerSeries ℤ) = C 1 - C 2*X^1 + X^2 := by
    norm_num [map_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', G, coeff_mk, coeff_C,
    coeff_X_pow]
  by_cases hn : 3 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := count_rec (n-3)
    have he : n-3+3=n := by omega
    have he1 : n-3+1=n-2 := by omega
    have he2 : n-3+2=n-1 := by omega
    rw [he,he1,he2] at h
    have hz : (coloredCount n:ℤ)+(coloredCount (n-2):ℤ)=3*(coloredCount (n-1):ℤ) := by exact_mod_cast h
    linarith
  · interval_cases n <;> norm_num [coloredCount, compositions, completions]

lemma M_eq : (1-X)^2 * (1-X^2) * M = X^2 := by
  have lhs : (1-X)^2 * (1-X^2) * M = M - C 2*(M*X^1) + C 2*(M*X^3) - M*X^4 := by
    norm_num [map_ofNat]; ring
  rw [lhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', M, coeff_mk, coeff_X_pow]
  by_cases hn : 4 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h0 := pair_rec (n-4)
    have h1 := pair_rec (n-3)
    have h2 := pair_rec (n-2)
    have e0 : n-4+2=n-2 := by omega
    have e1 : n-3+2=n-1 := by omega
    have e2 : n-2+2=n := by omega
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    omega
  · interval_cases n <;> norm_num [pairChoices, Finset.Nat.antidiagonal_zero,
      Finset.Nat.antidiagonal_succ]

lemma h_rec (n : ℕ) :
    (Nat.fib (n+5):ℤ) * fibConvolution (n+5)
      - 5 * (Nat.fib (n+4):ℤ) * fibConvolution (n+4)
      + 5 * (Nat.fib (n+3):ℤ) * fibConvolution (n+3)
      + 5 * (Nat.fib (n+2):ℤ) * fibConvolution (n+2)
      - 5 * (Nat.fib (n+1):ℤ) * fibConvolution (n+1)
      + (Nat.fib n:ℤ) * fibConvolution n = 0 := by
  simp only [Nat.fib_add_two, conv_rec, Nat.cast_add]
  ring

lemma H_eq : (1+X)*Q^2*H = X^2*(1-X) := by
  have lhs : (1+X)*Q^2*H = H - C 5*(H*X^1) + C 5*(H*X^2)
      + C 5*(H*X^3) - C 5*(H*X^4) + H*X^5 := by
    norm_num [Q, map_ofNat]; ring
  have rhs : (X^2*(1-X) : PowerSeries ℤ) = X^2-X^3 := by ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', H, coeff_mk, coeff_X_pow]
  by_cases hn : 5 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    have h := h_rec (n-5)
    have e5 : n-5+5=n := by omega
    have e4 : n-5+4=n-1 := by omega
    have e3 : n-5+3=n-2 := by omega
    have e2 : n-5+2=n-3 := by omega
    have e1 : n-5+1=n-4 := by omega
    rw [e5,e4,e3,e2,e1] at h
    linarith
  · interval_cases n <;> norm_num [fibConvolution, Finset.Nat.antidiagonal_zero,
      Finset.Nat.antidiagonal_succ, Nat.fib_add_two]

lemma series_eq : G * (M*G) = H := by
  have h : (1+X)*Q^2*(G*(M*G)) = X^2*(1-X) := by
    calc
      _ = (1+X)*(Q*G)^2*M := by ring
      _ = (1+X)*((1-X)^2)^2*M := by rw [G_eq]
      _ = (1-X)*((1-X)^2*(1-X^2)*M) := by ring
      _ = _ := by rw [M_eq]; ring
  have hn : (1+X)*Q^2 ≠ 0 := by
    intro hz
    have h0 := congrArg (coeff 0) hz
    norm_num [Q, coeff_mul, Finset.Nat.antidiagonal_zero] at h0
  exact mul_left_cancel₀ hn (h.trans H_eq.symm)

lemma total_eq (n : ℕ) : totalPairs n = Nat.fib n * fibConvolution n := by
  have h := congrArg (coeff n) series_eq
  simp only [coeff_mul, G, M, H, coeff_mk] at h
  exact_mod_cast h


/-! ### Part (ii): the literal count over the n-color compositions

Colored compositions are enumerated by their first part (size, color), with a fuel argument.
The number of colored compositions and the total number of equally colored adjacent pairs
then satisfy coefficient identities that give their generating functions; these are
compared with the former proof's series G and G * (M * G). -/

/-- Colored compositions of `N`, enumerated by the first part; correct when `N ≤ fuel`. -/
def T : ℕ → ℕ → Finset (List (ℕ × ℕ))
  | 0, _ => {[]}
  | f+1, N => if N = 0 then {[]} else
      (Finset.HasAntidiagonal.antidiagonal N).biUnion fun p =>
        (Finset.Icc 1 p.1).biUnion fun c => (T f p.2).image (List.cons (p.1, c))

lemma isNCC_zero (l : List (ℕ × ℕ)) : IsNColorComposition 0 l ↔ l = [] := by
  constructor
  · rintro ⟨h1, h2⟩
    cases l with
    | nil => rfl
    | cons x l =>
      have := h1 x (by simp)
      simp at h2
      omega
  · rintro rfl
    simp [IsNColorComposition]

lemma isNCC_cons (N : ℕ) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    IsNColorComposition N (x :: l) ↔
      (1 ≤ x.2 ∧ x.2 ≤ x.1) ∧ x.1 ≤ N ∧ IsNColorComposition (N - x.1) l := by
  simp only [IsNColorComposition, List.mem_cons, forall_eq_or_imp, List.map_cons,
    List.sum_cons]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, by omega, h1, by omega⟩
  · rintro ⟨h0, h3, h1, h2⟩
    exact ⟨⟨h0, h1⟩, by omega⟩

lemma mem_T (f : ℕ) : ∀ N l, N ≤ f → (l ∈ T f N ↔ IsNColorComposition N l) := by
  induction f with
  | zero =>
    intro N l hN
    obtain rfl : N = 0 := by omega
    simp [T, isNCC_zero]
  | succ f ih =>
    intro N l hN
    by_cases h0 : N = 0
    · subst h0
      simp [T, isNCC_zero]
    simp only [T, h0, if_false, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨i, j⟩, hij, c, hc, l', hl', rfl⟩
      have hij' := hij
      simp only at hij' hc
      rw [ih j l' (by omega)] at hl'
      rw [isNCC_cons]
      refine ⟨⟨hc.1, hc.2⟩, by simp; omega, ?_⟩
      simpa [show N - i = j by omega] using hl'
    · intro hl
      cases l with
      | nil =>
        simp [IsNColorComposition] at hl
        omega
      | cons x l =>
        rw [isNCC_cons] at hl
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hl
        refine ⟨(x.1, N - x.1), (by dsimp only; omega), x.2, ⟨h1, h2⟩, l, ?_, rfl⟩
        rw [ih _ l (by omega)]
        exact h4

/-- The colored compositions of `N`. -/
def S (N : ℕ) : Finset (List (ℕ × ℕ)) := T N N

lemma mem_S (N : ℕ) (l : List (ℕ × ℕ)) : l ∈ S N ↔ IsNColorComposition N l :=
  mem_T N N l le_rfl

lemma T_eq {f N : ℕ} (h : N ≤ f) : T f N = S N := by
  ext l; rw [mem_T f N l h, mem_S]

lemma S_zero : S 0 = {[]} := rfl

lemma sum_T_succ (f N : ℕ) (hN : N ≠ 0) (g : List (ℕ × ℕ) → ℕ) :
    ∑ l ∈ T (f+1) N, g l = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ∑ c ∈ Finset.Icc 1 p.1, ∑ l ∈ T f p.2, g ((p.1, c) :: l) := by
  simp only [T, hN, if_false]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact List.cons_injective hab
    · intro c _ c' _ hcc'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_image] at hl hl'
      obtain ⟨a, _, rfl⟩ := hl
      obtain ⟨b, _, hb⟩ := hl'
      simp only [List.cons.injEq, Prod.mk.injEq] at hb
      exact hcc' hb.1.2.symm
  · intro p hp p' hp' hpp'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_biUnion, Finset.mem_image] at hl hl'
    obtain ⟨c, _, a, _, rfl⟩ := hl
    obtain ⟨c', _, b, _, hb⟩ := hl'
    simp only [List.cons.injEq, Prod.mk.injEq] at hb
    apply hpp'
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp'
    have := hb.1.1
    ext <;> omega

lemma sum_S (N : ℕ) (hN : N ≠ 0) (g : List (ℕ × ℕ) → ℕ) :
    ∑ l ∈ S N, g l = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ∑ c ∈ Finset.Icc 1 p.1, ∑ l ∈ S p.2, g ((p.1, c) :: l) := by
  obtain ⟨f, rfl⟩ : ∃ f, N = f + 1 := ⟨N - 1, by omega⟩
  rw [S, sum_T_succ f (f+1) hN]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun c hc => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 hc
  rw [T_eq (f := f) (N := p.2) (by omega)]

/-- The number of colored compositions of `N`. -/
def W (N : ℕ) : ℕ := (S N).card

lemma W_zero : W 0 = 1 := rfl

lemma W_rec (N : ℕ) (hN : N ≠ 0) :
    W N = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, p.1 * W p.2 := by
  have h := sum_S N hN (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h
  rw [W, h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [W, Nat.add_sub_cancel]

/-- The color of the first part (`0`, never a color, for the empty list). -/
def hc : List (ℕ × ℕ) → ℕ
  | [] => 0
  | y :: _ => y.2

lemma hc_cons (y : ℕ × ℕ) (l : List (ℕ × ℕ)) : hc (y :: l) = y.2 := rfl

lemma pairs_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (hx : 1 ≤ x.2) :
    sameColorPairs (x :: l) = sameColorPairs l + if hc l = x.2 then 1 else 0 := by
  cases l with
  | nil =>
    have h0 : (0:ℕ) ≠ x.2 := by omega
    simp [sameColorPairs, hc, h0]
  | cons y l =>
    simp only [sameColorPairs, List.tail_cons, List.zip_cons_cons, List.countP_cons, hc]
    by_cases h : y.2 = x.2
    · simp [h]
    · simp [h, Ne.symm h]

/-- Total number of equally colored adjacent pairs over the colored compositions of `N`. -/
def L (N : ℕ) : ℕ := ∑ l ∈ S N, sameColorPairs l

lemma L_zero : L 0 = 0 := by simp [L, S_zero, sameColorPairs]

lemma head_count (c j : ℕ) (hc1 : 1 ≤ c) :
    (∑ l ∈ S j, if hc l = c then 1 else 0) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, if c ≤ q.1 then W q.2 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have h0 : (0:ℕ) ≠ c := by omega
    have h0' : c ≠ 0 := by omega
    simp [S_zero, hc, h0, h0']
  rw [sum_S j hj]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ c' l, (if hc ((q.1, c') :: l) = c then 1 else 0) = (if c' = c then 1 else 0) :=
    fun _ _ => rfl
  simp only [e]
  rw [Finset.sum_comm' (t' := S q.2) (s' := fun _ => Finset.Icc 1 q.1)
    (by intro a b; simp [and_comm])]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  rw [W, Finset.card_eq_sum_ones]
  by_cases h : c ≤ q.1
  · simp [h, hc1]
  · simp [h]

lemma min_count (i a w : ℕ) :
    (∑ c ∈ Finset.Icc 1 i, if c ≤ a then w else 0) = min i a * w := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (Finset.Icc 1 i).filter (· ≤ a) = Finset.Icc 1 (min i a) := by
    ext c; simp; omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma reassoc (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2 =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 q.2 p.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    rfl

lemma L_rec (N : ℕ) (hN : N ≠ 0) :
    L N = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, p.1 * L p.2 +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, pairChoices p.1 * W p.2 := by
  rw [L, sum_S N hN]
  have step : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      (∑ c ∈ Finset.Icc 1 p.1, ∑ l ∈ S p.2, sameColorPairs ((p.1, c) :: l)) =
        p.1 * L p.2 + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, min p.1 q.1 * W q.2 := by
    intro p _
    have h1 : ∀ c ∈ Finset.Icc 1 p.1,
        (∑ l ∈ S p.2, sameColorPairs ((p.1, c) :: l)) =
          L p.2 + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            if c ≤ q.1 then W q.2 else 0 := by
      intro c hc
      have hc1 := (Finset.mem_Icc.1 hc).1
      rw [← head_count c p.2 hc1, L, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pairs_cons _ _ hc1]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    exact min_count p.1 q.1 (W q.2)
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
  congr 1
  rw [reassoc N (fun a b r => min a b * W r)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairChoices, Finset.sum_mul]

open PowerSeries

def Ws : PowerSeries ℤ := mk fun n => (W n : ℤ)
def Ls : PowerSeries ℤ := mk fun n => (L n : ℤ)
def D : PowerSeries ℤ := mk fun n => (n : ℤ)

lemma D_eq : (1 - X)^2 * D = X := by
  have lhs : (1 - X)^2 * D = D - C 2 * (D * X^1) + D * X^2 := by
    norm_num [map_ofNat]; ring
  rw [lhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', D, coeff_mk, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp (disch := omega) only [if_pos]
    simp
    push_cast
    ring

lemma Ws_eq : Ws = 1 + D * Ws := by
  ext N
  rw [map_add, coeff_mul, coeff_one]
  simp only [Ws, D, coeff_mk]
  by_cases hN : N = 0
  · subst hN; simp [W_zero]
  · rw [if_neg hN, W_rec N hN]
    push_cast
    ring

lemma Ls_eq : Ls = D * Ls + M * Ws := by
  ext N
  rw [map_add, coeff_mul, coeff_mul]
  simp only [Ls, D, Ws, M, coeff_mk]
  by_cases hN : N = 0
  · subst hN; simp [L_zero, pairChoices]
  · rw [L_rec N hN]
    push_cast
    ring

lemma Q_ne : Q ≠ 0 := by
  intro hz
  have h0 := congrArg (coeff 0) hz
  norm_num [Q] at h0

lemma Ws_G : Ws = G := by
  have h : Q * Ws = Q * G := by
    rw [G_eq]
    unfold Q
    linear_combination (1 - X)^2 * Ws_eq + Ws * D_eq
  exact mul_left_cancel₀ Q_ne h

lemma Ls_H : Ls = H := by
  have hb := Ls_eq
  rw [Ws_G] at hb
  have h : Q * Ls = Q * (G * (M * G)) := by
    have hg := G_eq
    unfold Q at hg ⊢
    linear_combination (1 - X)^2 * hb + Ls * D_eq - M * G * hg
  rw [mul_left_cancel₀ Q_ne h, series_eq]

lemma L_eq (N : ℕ) : L N = Nat.fib N * fibConvolution N := by
  have h := congrArg (coeff N) Ls_H
  simp only [Ls, H, coeff_mk] at h
  exact_mod_cast h

lemma part2 (n : ℕ) : {l : List (ℕ × ℕ) | IsNColorComposition (n+1) l}.Finite ∧
    ∑ᶠ l ∈ {l : List (ℕ × ℕ) | IsNColorComposition (n+1) l}, sameColorPairs l =
      Nat.fib (n+1) * fibConvolution (n+1) := by
  have hset : {l : List (ℕ × ℕ) | IsNColorComposition (n+1) l} = ↑(S (n+1)) := by
    ext l; simp [mem_S]
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [finsum_mem_coe_finset]
  exact L_eq (n+1)

end A372015C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372015_c2.main :=
  ⟨fun n => A372015C2Proof.total_eq (n+1), A372015C2Proof.part2⟩
