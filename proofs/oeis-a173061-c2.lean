import OMAStatements.S_oeis_a173061_c2
import Mathlib

namespace PfA173061
open OMA.S_oeis_a173061_c2 Matrix

/-! sums of squares -/

theorem ac_succ (x : ℕ → ℤ) (L s : ℕ) :
    autocorr x (L+1) (s+1) = autocorr x L (s+1) + if s < L then x (L-1-s) * x L else 0 := by
  unfold autocorr
  split_ifs with h
  · rw [show L + 1 - (s+1) = (L - (s+1)) + 1 by omega, Finset.sum_range_succ]
    congr 3 <;> omega
  · rw [show L + 1 - (s+1) = 0 by omega, show L - (s+1) = 0 by omega]; simp

theorem sq_sum (x : ℕ → ℤ) (M L : ℕ) (h : L ≤ M) :
    (∑ i ∈ Finset.range L, x i)^2 = ∑ i ∈ Finset.range L, x i ^ 2 + 2 * ∑ s ∈ Finset.range M, autocorr x L (s+1) := by
  induction L with
  | zero => simp [autocorr]
  | succ L ih =>
    have e : ∑ s ∈ Finset.range M, autocorr x (L+1) (s+1) = ∑ s ∈ Finset.range M, autocorr x L (s+1) + (∑ i ∈ Finset.range L, x i) * x L := by
      simp_rw [ac_succ]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 1
      have : (Finset.range M).filter (fun s => s < L) = Finset.range L := by
        ext s; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]; omega
      rw [this, Finset.sum_mul, ← Finset.sum_range_reflect (fun i => x i * x L)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e, add_sq, ih (by omega)]; ring

theorem sq_sign (x : ℕ → ℤ) (L : ℕ) (h : IsSign x L) : ∑ i ∈ Finset.range L, x i ^ 2 = L := by
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℤ))]
  · simp
  · intro i hi; rcases h i (Finset.mem_range.1 hi) with h | h <;> rw [h] <;> norm_num

theorem part3 (n : ℕ) (A B C D : ℕ → ℤ) (h : IsBaseSequence n A B C D) :
      (∑ i ∈ Finset.range (n + 1), A i) ^ 2 + (∑ i ∈ Finset.range (n + 1), B i) ^ 2 +
        (∑ i ∈ Finset.range n, C i) ^ 2 + (∑ i ∈ Finset.range n, D i) ^ 2 = 4 * (n : ℤ) + 2 := by
  obtain ⟨a, b, c, d, e⟩ := h
  rw [sq_sum A (n+1) (n+1) le_rfl, sq_sum B (n+1) (n+1) le_rfl, sq_sum C (n+1) n (by omega), sq_sum D (n+1) n (by omega),
    sq_sign _ _ a, sq_sign _ _ b, sq_sign _ _ c, sq_sign _ _ d]
  have : ∑ s ∈ Finset.range (n+1), (autocorr A (n + 1) (s+1) + autocorr B (n + 1) (s+1) + autocorr C n (s+1) + autocorr D n (s+1)) = 0 :=
    Finset.sum_eq_zero fun s _ => e (s+1) (by omega)
  simp only [Finset.sum_add_distrib] at this
  push_cast; linarith

/-! Goethals-Seidel array -/

theorem gs {S : Type*} [Ring S] (A B C D A' B' C' D' R c : S)
    (hR : R * R = 1)
    (_a1 : R * A = A' * R) (a2 : R * A' = A * R) (b1 : R * B = B' * R) (b2 : R * B' = B * R)
    (c1 : R * C = C' * R) (c2 : R * C' = C * R) (d1 : R * D = D' * R) (d2 : R * D' = D * R)
    (bc : B * C = C * B) (bd : B * D = D * B) (cd : C * D = D * C)
    (bcp : B' * C' = C' * B') (bdp : B' * D' = D' * B') (cdp : C' * D' = D' * C')
    (ab : A * B = B * A) (ac : A * C = C * A) (ad : A * D = D * A) 
    (ab' : A * B' = B' * A) (ac' : A * C' = C' * A) (ad' : A * D' = D' * A)
    (bc' : B * C' = C' * B) (bd' : B * D' = D' * B) (cd' : C * D' = D' * C) (cb' : C * B' = B' * C)
    (db' : D * B' = B' * D) (dc' : D * C' = C' * D)
    (bb : B * B' = B' * B) (cc : C * C' = C' * C) (dd : D * D' = D' * D)
    (hs : A * A' + B * B' + C * C' + D * D' = c) :
    (!![A, B*R, C*R, D*R; -(B*R), A, D'*R, -(C'*R); -(C*R), -(D'*R), A, B'*R; -(D*R), C'*R, -(B'*R), A] : Matrix (Fin 4) (Fin 4) S) *
    !![A', -(R*B'), -(R*C'), -(R*D'); R*B', A', -(R*D), R*C; R*C', R*D, A', -(R*B); R*D', -(R*C), R*B, A'] =
    !![c, 0, 0, 0; 0, c, 0, 0; 0, 0, c, 0; 0, 0, 0, c] := by
  have k : ∀ X Y : S, X * R * (R * Y) = X * Y := fun X Y => by rw [mul_assoc, ← mul_assoc R R, hR, one_mul]
  have ra : ∀ X : S, X * R * A' = X * A * R := fun X => by rw [mul_assoc, a2, mul_assoc]
  have rb : ∀ X : S, X * (R * B) = X * B' * R := fun X => by rw [b1, mul_assoc]
  have rb' : ∀ X : S, X * (R * B') = X * B * R := fun X => by rw [b2, mul_assoc]
  have rc : ∀ X : S, X * (R * C) = X * C' * R := fun X => by rw [c1, mul_assoc]
  have rc' : ∀ X : S, X * (R * C') = X * C * R := fun X => by rw [c2, mul_assoc]
  have rd : ∀ X : S, X * (R * D) = X * D' * R := fun X => by rw [d1, mul_assoc]
  have rd' : ∀ X : S, X * (R * D') = X * D * R := fun X => by rw [d2, mul_assoc]
  rw [← hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, neg_mul, mul_neg, neg_neg, k, ra] <;>
    simp only [rb, rb', rc, rc', rd, rd', bc, bd, cd, bcp, bdp, cdp, ab, ac, ad, ab', ac', ad', bc', bd', cd', cb', db', dc', bb, cc, dd] <;>
    abel

/-! circulants -/

variable {N : ℕ} [NeZero N]

def Rm : Matrix (ZMod N) (ZMod N) ℤ := fun i j => if i + j = 0 then 1 else 0

theorem Rm_mul (M : Matrix (ZMod N) (ZMod N) ℤ) (i j : ZMod N) : (Rm * M : Matrix (ZMod N) (ZMod N) ℤ) i j = M (-i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
  · simp [Rm]
  · intro b _ hb
    have : i + b ≠ 0 := fun h => hb (by linear_combination h)
    simp [Rm, this]
  · simp

theorem mul_Rm (M : Matrix (ZMod N) (ZMod N) ℤ) (i j : ZMod N) : (M * Rm : Matrix (ZMod N) (ZMod N) ℤ) i j = M i (-j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
  · simp [Rm]
  · intro b _ hb
    have : b + j ≠ 0 := fun h => hb (by linear_combination h)
    simp [Rm, this]
  · simp

theorem Rm_sq : (Rm * Rm : Matrix (ZMod N) (ZMod N) ℤ) = 1 := by
  ext i j
  rw [Rm_mul, Matrix.one_apply, Rm]
  congr 1
  apply propext
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

theorem Rm_T : (Rm : Matrix (ZMod N) (ZMod N) ℤ)ᵀ = Rm := by
  ext i j; simp [Rm, add_comm]

theorem Rm_circ (v : ZMod N → ℤ) : Rm * circulant v = (circulant v)ᵀ * Rm := by
  ext i j
  rw [Rm_mul, mul_Rm, Matrix.transpose_apply, circulant_apply, circulant_apply]
  congr 1; ring

theorem Rm_circ' (v : ZMod N → ℤ) : Rm * (circulant v)ᵀ = circulant v * Rm := by
  rw [transpose_circulant, Rm_circ, transpose_circulant]; simp

theorem comm (v w : ZMod N → ℤ) : circulant v * circulant w = circulant w * circulant v := circulant_mul_comm v w

theorem comm' (v w : ZMod N → ℤ) : circulant v * (circulant w)ᵀ = (circulant w)ᵀ * circulant v := by
  rw [transpose_circulant]; exact circulant_mul_comm _ _

theorem commT (v w : ZMod N → ℤ) : (circulant v)ᵀ * (circulant w)ᵀ = (circulant w)ᵀ * (circulant v)ᵀ := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, comm]

theorem t1 (v : ZMod N → ℤ) : (circulant v * Rm)ᵀ = Rm * (circulant v)ᵀ := by rw [Matrix.transpose_mul, Rm_T]
theorem t2 (v : ZMod N → ℤ) : ((circulant v)ᵀ * Rm)ᵀ = Rm * circulant v := by
  rw [Matrix.transpose_mul, Rm_T, Matrix.transpose_transpose]
theorem n1 (v : ZMod N → ℤ) : (-(circulant v * Rm))ᵀ = -(Rm * (circulant v)ᵀ) := by rw [Matrix.transpose_neg, t1]
theorem n2 (v : ZMod N → ℤ) : (-((circulant v)ᵀ * Rm))ᵀ = -(Rm * circulant v) := by rw [Matrix.transpose_neg, t2]

theorem sgn_neg {z : ℤ} (h : z = 1 ∨ z = -1) : -z = 1 ∨ -z = -1 := by rcases h with h | h <;> rw [h] <;> simp

theorem reidx {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (m : ℕ) (hc : Fintype.card ι = m)
    (h1 : ∀ i j, H i j = 1 ∨ H i j = -1) (h2 : H * Hᵀ = (m:ℤ) • (1 : Matrix ι ι ℤ)) : HadamardExists m := by
  have e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨H.submatrix e e, fun i j => h1 _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h2]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [e.injective.eq_iff]

/-- four sign vectors on the cyclic group whose circulants have Gram matrices adding up to a multiple of the identity -/
theorem had4 (a b c d : ZMod N → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hs : circulant a * (circulant a)ᵀ + circulant b * (circulant b)ᵀ + circulant c * (circulant c)ᵀ + circulant d * (circulant d)ᵀ
      = ((4 * N : ℕ) : ℤ) • (1 : Matrix (ZMod N) (ZMod N) ℤ)) : HadamardExists (4 * N) := by
  have g := gs (circulant a) (circulant b) (circulant c) (circulant d) (circulant a)ᵀ (circulant b)ᵀ (circulant c)ᵀ (circulant d)ᵀ
    Rm _ Rm_sq (Rm_circ a) (Rm_circ' a) (Rm_circ b) (Rm_circ' b) (Rm_circ c) (Rm_circ' c) (Rm_circ d) (Rm_circ' d)
    (comm _ _) (comm _ _) (comm _ _) (commT _ _) (commT _ _) (commT _ _)
    (comm _ _) (comm _ _) (comm _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _) (comm' _ _)
    (comm' _ _) (comm' _ _) (comm' _ _) hs
  set M := (!![circulant a, circulant b*Rm, circulant c*Rm, circulant d*Rm; -(circulant b*Rm), circulant a, (circulant d)ᵀ*Rm, -((circulant c)ᵀ*Rm);
    -(circulant c*Rm), -((circulant d)ᵀ*Rm), circulant a, (circulant b)ᵀ*Rm;
    -(circulant d*Rm), (circulant c)ᵀ*Rm, -((circulant b)ᵀ*Rm), circulant a] : Matrix (Fin 4) (Fin 4) (Matrix (ZMod N) (ZMod N) ℤ)) with hM
  have hT : ∀ i j, (M j i)ᵀ = (!![(circulant a)ᵀ, -(Rm*(circulant b)ᵀ), -(Rm*(circulant c)ᵀ), -(Rm*(circulant d)ᵀ);
      Rm*(circulant b)ᵀ, (circulant a)ᵀ, -(Rm*circulant d), Rm*circulant c;
      Rm*(circulant c)ᵀ, Rm*circulant d, (circulant a)ᵀ, -(Rm*circulant b);
      Rm*(circulant d)ᵀ, -(Rm*circulant c), Rm*circulant b, (circulant a)ᵀ] : Matrix (Fin 4) (Fin 4) (Matrix (ZMod N) (ZMod N) ℤ)) i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact rfl
    · exact n1 b
    · exact n1 c
    · exact n1 d
    · exact t1 b
    · exact rfl
    · exact n2 d
    · exact t2 c
    · exact t1 c
    · exact t2 d
    · exact rfl
    · exact n2 b
    · exact t1 d
    · exact n2 c
    · exact t2 b
    · exact rfl
  have key : ∀ i j x y, ∑ k, ∑ z, M i k x z * M j k y z = if i = j ∧ x = y then ((4 * N : ℕ) : ℤ) else 0 := by
    intro i j x y
    have h1 := congrFun (congrFun (congrFun (congrFun g i) j) x) y
    rw [Matrix.mul_apply, Matrix.sum_apply] at h1
    have h2 : ∀ k, (M i k * (M j k)ᵀ) x y = ∑ z, M i k x z * M j k y z := fun k => by rw [Matrix.mul_apply]; rfl
    simp_rw [← hT, h2] at h1
    refine h1.trans ?_
    have hW : (((4 * N : ℕ) : ℤ) • (1 : Matrix (ZMod N) (ZMod N) ℤ)) x y = if x = y then ((4 * N : ℕ) : ℤ) else 0 := by
      rw [Matrix.smul_apply, Matrix.one_apply]; simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
    generalize ((4 * N : ℕ) : ℤ) • (1 : Matrix (ZMod N) (ZMod N) ℤ) = W at hW
    generalize ((4 * N : ℕ) : ℤ) = w at hW
    fin_cases i <;> fin_cases j <;>
      first
      | exact hW.trans (if_congr (and_iff_right rfl).symm rfl rfl)
      | exact (if_neg (fun h => absurd h.1 (by decide))).symm
  let BM : Matrix (Fin 4 × ZMod N) (Fin 4 × ZMod N) ℤ := Matrix.of fun p q => M p.1 q.1 p.2 q.2
  refine reidx BM _ (by simp [ZMod.card]) ?_ ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩
    have e1 : ∀ v : ZMod N → ℤ, (∀ i, v i = 1 ∨ v i = -1) → (circulant v * Rm : Matrix (ZMod N) (ZMod N) ℤ) x y = 1 ∨ (circulant v * Rm : Matrix (ZMod N) (ZMod N) ℤ) x y = -1 :=
      fun v hv => by rw [mul_Rm]; exact hv _
    have e2 : ∀ v : ZMod N → ℤ, (∀ i, v i = 1 ∨ v i = -1) → ((circulant v)ᵀ * Rm : Matrix (ZMod N) (ZMod N) ℤ) x y = 1 ∨ ((circulant v)ᵀ * Rm : Matrix (ZMod N) (ZMod N) ℤ) x y = -1 :=
      fun v hv => by rw [mul_Rm]; exact hv _
    have e0 : circulant a x y = 1 ∨ circulant a x y = -1 := ha _
    show M i j x y = 1 ∨ M i j x y = -1
    fin_cases i <;> fin_cases j
    · exact e0
    · exact e1 _ hb
    · exact e1 _ hc
    · exact e1 _ hd
    · exact sgn_neg (e1 _ hb)
    · exact e0
    · exact e2 _ hd
    · exact sgn_neg (e2 _ hc)
    · exact sgn_neg (e1 _ hc)
    · exact sgn_neg (e2 _ hd)
    · exact e0
    · exact e2 _ hb
    · exact sgn_neg (e1 _ hd)
    · exact e2 _ hc
    · exact sgn_neg (e2 _ hb)
    · exact e0
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply]
    refine (key i j x y).trans ?_
    simp only [Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-! from base sequences to circulants -/

theorem gram (x : ℕ → ℤ) (i j : ZMod N) (hij : i ≠ j) :
    (circulant (fun k : ZMod N => x k.val) * (circulant (fun k : ZMod N => x k.val))ᵀ) i j
      = autocorr x N (j - i).val + autocorr x N (N - (j - i).val) := by
  set s := (j - i).val with hs
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : s < N := ZMod.val_lt _
  have hs0 : 0 < s := by
    rw [hs, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    exact fun h => hij (sub_eq_zero.1 h).symm
  have e1 : (circulant (fun k : ZMod N => x k.val) * (circulant (fun k : ZMod N => x k.val))ᵀ) i j
      = ∑ t : ZMod N, x t.val * x (t + (j - i)).val := by
    rw [Matrix.mul_apply]
    rw [← (Equiv.subLeft i).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.subLeft_apply, Matrix.transpose_apply, circulant_apply]
    congr 3
    · ring
    · ring
  have e2 : ∑ t : ZMod N, x t.val * x (t + (j - i)).val = ∑ t ∈ Finset.range N, x t * x ((t + s) % N) := by
    symm
    refine Finset.sum_bij' (fun t _ => (t : ZMod N)) (fun t _ => t.val) ?_ ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t _; exact Finset.mem_range.2 (ZMod.val_lt t)
    · intro t ht; exact ZMod.val_cast_of_lt (Finset.mem_range.1 ht)
    · intro t _; simp
    · intro t ht
      rw [ZMod.val_add, ← hs, ZMod.val_cast_of_lt (Finset.mem_range.1 ht)]
  rw [e1, e2]
  unfold autocorr
  have e3 : Finset.range N = Finset.range ((N - s) + s) := by congr 1; omega
  rw [e3, Finset.sum_range_add, show N - (N - s) = s by omega]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    rw [Nat.mod_eq_of_lt (by omega)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    rw [show N - s + t + s = t + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), mul_comm, add_comm t]

theorem gram_diag (x : ℕ → ℤ) (hx : IsSign x N) (i : ZMod N) :
    (circulant (fun k : ZMod N => x k.val) * (circulant (fun k : ZMod N => x k.val))ᵀ) i i = N := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (g := fun _ => (1:ℤ))]
  · simp [ZMod.card]
  · intro k _
    rw [Matrix.transpose_apply, circulant_apply]
    rcases hx (i-k).val (ZMod.val_lt _) with h | h <;> rw [h] <;> norm_num

/-- concatenation of x (length n+1) and e times y -/
def cat (n : ℕ) (e : ℤ) (x y : ℕ → ℤ) (i : ℕ) : ℤ := if i < n + 1 then x i else e * y (i - (n+1))

theorem cat_ac (n : ℕ) (x y : ℕ → ℤ) (s : ℕ) :
    autocorr (cat n 1 x y) (2*n+1) s + autocorr (cat n (-1) x y) (2*n+1) s = 2 * (autocorr x (n+1) s + autocorr y n s) := by
  unfold autocorr
  have e1 : ∀ i, cat n 1 x y i * cat n 1 x y (i+s) + cat n (-1) x y i * cat n (-1) x y (i+s)
      = (if i + s < n + 1 then 2 * (x i * x (i+s)) else 0) + (if n + 1 ≤ i then 2 * (y (i-(n+1)) * y (i-(n+1)+s)) else 0) := by
    intro i
    unfold cat
    by_cases h1 : i + s < n + 1
    · rw [if_pos h1, if_neg (by omega : ¬ n+1 ≤ i), if_pos (by omega : i < n+1), if_pos h1, if_pos (by omega : i < n+1), if_pos h1]; ring
    · by_cases h2 : n + 1 ≤ i
      · rw [if_neg h1, if_pos h2, if_neg (by omega : ¬ i < n+1), if_neg h1, if_neg (by omega : ¬ i < n+1), if_neg h1,
          show i + s - (n+1) = i - (n+1) + s by omega]; ring
      · rw [if_neg h1, if_neg h2, if_pos (by omega : i < n+1), if_neg h1, if_pos (by omega : i < n+1), if_neg h1]; ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]; omega
  · refine Finset.sum_bij' (fun i _ => i - (n+1)) (fun i _ => i + (n+1)) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢ <;> omega

theorem cat_sign (n : ℕ) (e : ℤ) (he : e = 1 ∨ e = -1) (x y : ℕ → ℤ) (hx : IsSign x (n+1)) (hy : IsSign y n) : IsSign (cat n e x y) (2*n+1) := by
  intro i hi
  unfold cat
  split_ifs with h
  · exact hx i h
  · rcases hy (i-(n+1)) (by omega) with h | h <;> rcases he with h' | h' <;> rw [h, h'] <;> norm_num

theorem part1 (n : ℕ) (h : BaseSequenceExists n) : HadamardExists (4 * (2 * n + 1)) := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := h
  have s1 := cat_sign n 1 (Or.inl rfl) A C hA hC
  have s2 := cat_sign n (-1) (Or.inr rfl) A C hA hC
  have s3 := cat_sign n 1 (Or.inl rfl) B D hB hD
  have s4 := cat_sign n (-1) (Or.inr rfl) B D hB hD
  refine had4 (N := 2*n+1) (fun k => cat n 1 A C k.val) (fun k => cat n (-1) A C k.val) (fun k => cat n 1 B D k.val) (fun k => cat n (-1) B D k.val)
    (fun k => s1 _ (ZMod.val_lt k)) (fun k => s2 _ (ZMod.val_lt k)) (fun k => s3 _ (ZMod.val_lt k)) (fun k => s4 _ (ZMod.val_lt k)) ?_
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [gram_diag _ s1, gram_diag _ s2, gram_diag _ s3, gram_diag _ s4, if_pos rfl]
    push_cast; simp; ring
  · rw [gram _ i j hij, gram _ i j hij, gram _ i j hij, gram _ i j hij, if_neg hij]
    have hlt : (j - i).val < 2*n+1 := ZMod.val_lt _
    have hpos : 1 ≤ (j - i).val := by
      rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
      exact fun h => hij (sub_eq_zero.1 h).symm
    generalize (j - i).val = s at *
    have a1 := cat_ac n A C s
    have a2 := cat_ac n B D s
    have a3 := cat_ac n A C (2*n+1-s)
    have a4 := cat_ac n B D (2*n+1-s)
    have a5 := H s hpos
    have a6 := H (2*n+1-s) (by omega)
    rw [smul_zero]
    linarith

theorem double (m : ℕ) (h : HadamardExists m) : HadamardExists (2 * m) := by
  obtain ⟨H, h1, h2⟩ := h
  let K : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
  have hK : ∀ i j, ∑ k, K i k * K j k = if i = j then 2 else 0 := by decide
  have hH : ∀ x y, ∑ z, H x z * H y z = if x = y then (m:ℤ) else 0 := by
    intro x y
    have := congrFun (congrFun h2 x) y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simpa only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using this
  let L : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ := Matrix.of fun p q => K p.1 q.1 * H p.2 q.2
  refine reidx L _ (by simp) ?_ ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩
    show K i j * H x y = 1 ∨ K i j * H x y = -1
    have hk : K i j = 1 ∨ K i j = -1 := by
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hk with h | h <;> rcases h1 x y with h' | h' <;> rw [h, h'] <;> norm_num
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply]
    have e : ∀ k, ∑ z, L (i, x) (k, z) * Lᵀ (k, z) (j, y) = (K i k * K j k) * ∑ z, H x z * H y z := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      show (K i k * H x z) * (K j k * H y z) = _
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_mul, hK, hH]
    by_cases hi : i = j <;> by_cases hx : x = y <;> simp [hi, hx]

theorem part2 (H : ∀ n, BaseSequenceExists n) (m : ℕ) (hm : 1 ≤ m) : HadamardExists (4 * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have := double _ (ih k (by omega) (by omega))
      rwa [show 2 * (4 * k) = 4 * (2 * k) by ring] at this
    · exact part1 k (H k)

/-! small cases -/

def l (L : List ℤ) (i : ℕ) : ℤ := L.getD i 0

theorem mk (n : ℕ) (A B C D : ℕ → ℤ) (h1 : IsSign A (n+1)) (h2 : IsSign B (n+1)) (h3 : IsSign C n) (h4 : IsSign D n)
    (h : ∀ s < n + 1, 1 ≤ s → autocorr A (n + 1) s + autocorr B (n + 1) s + autocorr C n s + autocorr D n s = 0) : BaseSequenceExists n := by
  refine ⟨A, B, C, D, h1, h2, h3, h4, fun s hs => ?_⟩
  rcases Nat.lt_or_ge s (n+1) with h' | h'
  · exact h s h' hs
  · unfold autocorr
    rw [show n + 1 - s = 0 by omega, show n - s = 0 by omega]; simp

theorem part4 : BaseSequenceExists 0 ∧ BaseSequenceExists 1 ∧ BaseSequenceExists 2 ∧ BaseSequenceExists 3 := by
  refine ⟨mk 0 (l [1]) (l [1]) (l []) (l []) ?_ ?_ ?_ ?_ ?_, mk 1 (l [1,1]) (l [1,-1]) (l [1]) (l [1]) ?_ ?_ ?_ ?_ ?_,
    mk 2 (l [1,1,1]) (l [1,1,-1]) (l [1,-1]) (l [1,-1]) ?_ ?_ ?_ ?_ ?_,
    mk 3 (l [1,1,1,-1]) (l [1,-1,-1,1]) (l [1,1,1]) (l [1,-1,1]) ?_ ?_ ?_ ?_ ?_⟩ <;>
  first
  | (unfold IsSign; decide)
  | (unfold autocorr; decide)

end PfA173061

theorem OMA.solution : type_of% @OMA.S_oeis_a173061_c2.main :=
  ⟨PfA173061.part1, PfA173061.part2, PfA173061.part3, PfA173061.part4⟩
