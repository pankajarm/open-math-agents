import OMAStatements.S_mo_301151
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209W8A

open OMA.S_mo_301151

def decE {n : ℕ} (i : Fin n) (e : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun j => if j = i then ⟨(e i).1 - 1, by omega⟩ else e j

theorem mulVar_eq {n : ℕ} (i : Fin n) (f : (Fin n → Fin 3) → ℤ) (e : Fin n → Fin 3) :
    mulVar i f e = if (e i).1 = 0 then 0 else f (decE i e) := rfl

theorem natFact_pos (m : ℕ) : 0 < natFact m := by
  induction m with
  | zero => simp [natFact]
  | succ m ih => simp only [natFact]; positivity

theorem fujikiConst_pos (m : ℕ) : 0 < fujikiConst m := by
  induction m with
  | zero => simp [fujikiConst]
  | succ m ih => simp only [fujikiConst]; positivity

theorem natFact_pred (m : ℕ) (h : m ≠ 0) : natFact m = m * natFact (m - 1) := by
  cases m with
  | zero => exact absurd rfl h
  | succ m => simp [natFact]

theorem denom_dec {n : ℕ} (i : Fin n) (e : Fin n → Fin 3) (h : (e i).1 ≠ 0) :
    denomFact e = (e i).1 * denomFact (decE i e) := by
  unfold denomFact
  rw [← Finset.mul_prod_erase Finset.univ (fun j => natFact (e j).1) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => natFact (decE i e j).1) (Finset.mem_univ i)]
  have hp : ∏ x ∈ Finset.univ.erase i, natFact (e x).1 =
      ∏ x ∈ Finset.univ.erase i, natFact (decE i e x).1 := by
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [decE, this]
  rw [hp, natFact_pred _ h]
  simp [decE]
  ring

theorem deg_dec {n : ℕ} (i : Fin n) (e : Fin n → Fin 3) (h : (e i).1 ≠ 0) :
    degExp e = degExp (decE i e) + 1 := by
  unfold degExp
  rw [← Finset.add_sum_erase Finset.univ (fun j => (e j).1) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (decE i e j).1) (Finset.mem_univ i)]
  have hp : ∑ x ∈ Finset.univ.erase i, (e x).1 =
      ∑ x ∈ Finset.univ.erase i, (decE i e x).1 := by
    apply Finset.sum_congr rfl
    intro j hj
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [decE, this]
  rw [hp]
  simp [decE]
  omega

theorem term_eq {n k : ℕ} (i : Fin n) (f : (Fin n → Fin 3) → ℤ)
    (IH : ∀ e, (denomFact e : ℤ) * f e = if degExp e = k then (natFact k : ℤ) else 0)
    (e : Fin n → Fin 3) :
    (denomFact e : ℤ) * mulVar i f e =
      ((e i).1 : ℤ) * (if degExp e = k + 1 then (natFact k : ℤ) else 0) := by
  rw [mulVar_eq]
  by_cases h : (e i).1 = 0
  · simp [h]
  · rw [if_neg h, denom_dec i e h, deg_dec i e h]
    push_cast
    rw [mul_assoc, IH]

theorem part1 (n k : ℕ) (e : Fin n → Fin 3) :
    (denomFact e : ℤ) * symSumPow n k e = if degExp e = k then (natFact k : ℤ) else 0 := by
  induction k generalizing e with
  | zero =>
    show (denomFact e : ℤ) * (if ∀ i, e i = 0 then 1 else 0) = _
    by_cases h : ∀ i, e i = 0
    · have h1 : denomFact e = 1 := by
        unfold denomFact
        apply Finset.prod_eq_one
        intro i _
        rw [h i]; rfl
      have h2 : degExp e = 0 := by
        unfold degExp
        apply Finset.sum_eq_zero
        intro i _
        rw [h i]; rfl
      rw [if_pos h, h1, h2]; simp [natFact]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      have : degExp e ≠ 0 := by
        unfold degExp
        intro h0
        rw [Finset.sum_eq_zero_iff] at h0
        exact hi (Fin.ext (h0 i (Finset.mem_univ _)))
      simp [this]
  | succ k ih =>
    show (denomFact e : ℤ) * ∑ i, mulVar i (symSumPow n k) e = _
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => term_eq i (symSumPow n k) ih e)]
    rw [← Finset.sum_mul]
    have hs : ∑ i, ((e i).1 : ℤ) = (degExp e : ℤ) := by
      unfold degExp; push_cast; rfl
    rw [hs]
    split_ifs with hd
    · rw [hd]; simp [natFact]
    · simp

theorem part2a (n : ℕ) : 2 ^ n * natFact n * fujikiConst n = natFact (2 * n) := by
  induction n with
  | zero => simp [natFact, fujikiConst]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring]
    simp only [natFact, fujikiConst]
    rw [← ih]
    ring

theorem part2b (n : ℕ) :
    symSumPow n (2 * n) (topExp n) = (natFact n : ℤ) * (fujikiConst n : ℤ) := by
  have h := part1 n (2 * n) (topExp n)
  have hd : degExp (topExp n) = 2 * n := by
    simp [degExp, topExp, mul_comm]
  have hden : denomFact (topExp n) = 2 ^ n := by
    simp [denomFact, topExp, natFact]
  rw [if_pos hd, hden, ← part2a n] at h
  push_cast at h
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  exact mul_left_cancel₀ h2.ne' (h.trans (mul_assoc _ _ _))

theorem quad_pos (A B C t : ℤ) (hC : 0 < C) (ht : |A| + 2 * |B| + 1 ≤ t) :
    0 < A + 2 * t * B + t * t * C := by
  have h1 : 1 ≤ t := by have := abs_nonneg A; have := abs_nonneg B; linarith
  have hA : -|A| ≤ A := neg_abs_le A
  have hB : -|B| ≤ B := neg_abs_le B
  have hAt : |A| ≤ |A| * t := by nlinarith [abs_nonneg A]
  have hBt : -|B| * t ≤ B * t := by nlinarith
  have hCt : t * t ≤ t * t * C := by nlinarith
  nlinarith

def linL {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q) (z : Q) :
    Q →+ ℤ :=
  AddMonoidHom.mk' (fun x => q x z) (fun x y => hq.2 x y z)

theorem smul_l {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q)
    (t : ℤ) (y z : Q) : q (t • y) z = t * q y z := by
  have := map_zsmul (linL q hq z) t y
  simpa [linL] using this

theorem add_r {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q)
    (x y z : Q) : q z (x + y) = q z x + q z y := by
  rw [hq.1, hq.2, hq.1 x, hq.1 y]

theorem smul_r {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q)
    (t : ℤ) (y z : Q) : q z (t • y) = t * q z y := by
  rw [hq.1, smul_l q hq, hq.1]

theorem expand_sq {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q)
    (t : ℤ) (x y : Q) :
    q (x + t • y) (x + t • y) = q x x + 2 * t * q x y + t * t * q y y := by
  rw [hq.2, add_r q hq, add_r q hq, smul_l q hq, smul_l q hq, smul_r q hq, smul_r q hq,
    hq.1 y x]
  ring

theorem polar {Q : Type} [AddCommGroup Q] (q : Q → Q → ℤ) (hq : IsSymmBilinear q)
    (x y : Q) : q (x + y) (x + y) = q x x + 2 * q x y + q y y := by
  rw [hq.2, add_r q hq, add_r q hq, hq.1 y x]
  ring

theorem part3 {P : Type} [AddCommGroup P] (n : ℕ) (hn : 1 ≤ n) (I q : P → P → ℤ)
    (hI : IsSymmBilinear I) (hq : IsSymmBilinear q)
    (hF : ∀ L : P, (natFact n : ℤ) * ((fujikiConst n : ℤ) * (q L L) ^ n) =
        symSumPow n (2 * n) (topExp n) * (I L L) ^ n)
    (hH : ∃ H : P, 0 < I H H ∧ 0 < q H H) :
    ∀ L L' : P, q L L' = I L L' := by
  obtain ⟨H, hIH, hqH⟩ := hH
  have hpow : ∀ L, q L L ^ n = I L L ^ n := by
    intro L
    have h := hF L
    rw [part2b] at h
    have hc : (0 : ℤ) < (natFact n : ℤ) * (fujikiConst n : ℤ) := by
      have := natFact_pos n; have := fujikiConst_pos n; positivity
    apply mul_left_cancel₀ hc.ne'
    rw [← h]; ring
  have hpos : ∀ L, 0 < q L L → 0 < I L L → q L L = I L L := by
    intro L h1 h2
    exact (pow_left_inj₀ h1.le h2.le (by omega)).1 (hpow L)
  have hdiag : ∀ L, q L L = I L L := by
    intro L
    have hHH := hpos H hqH hIH
    set T : ℤ := |q L L| + 2 * |q L H| + |I L L| + 2 * |I L H| + 1 with hT
    have key : ∀ t : ℤ, T ≤ t →
        q L L + 2 * t * q L H + t * t * q H H = I L L + 2 * t * I L H + t * t * I H H := by
      intro t ht
      rw [← expand_sq q hq, ← expand_sq I hI]
      apply hpos
      · rw [expand_sq q hq]
        apply quad_pos _ _ _ _ hqH
        have := abs_nonneg (I L L); have := abs_nonneg (I L H); linarith
      · rw [expand_sq I hI]
        apply quad_pos _ _ _ _ hIH
        have := abs_nonneg (q L L); have := abs_nonneg (q L H); linarith
    have D1 := key T le_rfl
    have D2 := key (T + 1) (by linarith)
    have h3 : 2 * (q L H - I L H) = 0 := by
      linear_combination D2 - D1 - (2 * T + 1) * hHH
    have h4 : q L H = I L H := by linarith
    linear_combination D1 - 2 * T * h4 - T * T * hHH
  intro L L'
  have h := polar q hq L L'
  rw [hdiag, hdiag, hdiag, polar I hI] at h
  linarith

theorem qp_vanish (A B C : ℤ) (n : ℕ) : ∀ d, 2 * n < d → quadPow A B C n d = 0 := by
  induction n with
  | zero =>
    intro d hd
    show (if d = 0 then 1 else 0) = 0
    rw [if_neg (by omega)]
  | succ n ih =>
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    show mulQuad A B C (quadPow A B C n) (m + 2) = 0
    simp only [mulQuad]
    rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)]
    ring

theorem qp_top (A B C : ℤ) (n : ℕ) : quadPow A B C n (2 * n) = A ^ n := by
  induction n with
  | zero => simp [quadPow]
  | succ n ih =>
    show mulQuad A B C (quadPow A B C n) (2 * n + 2) = _
    simp only [mulQuad]
    rw [ih, qp_vanish A B C n (2 * n + 1) (by omega), qp_vanish A B C n (2 * n + 2) (by omega)]
    ring

theorem qp_sub (A B C : ℤ) (n : ℕ) :
    quadPow A B C (n + 1) (2 * n + 1) = 2 * ((n + 1 : ℕ) : ℤ) * A ^ n * B := by
  induction n with
  | zero =>
    show mulQuad A B C (quadPow A B C 0) 1 = _
    simp only [mulQuad]
    show 2 * B * (if (0 : ℕ) = 0 then 1 else 0) + C * (if (1 : ℕ) = 0 then 1 else 0) = _
    simp
  | succ n ih =>
    show mulQuad A B C (quadPow A B C (n + 1)) (2 * n + 1 + 2) = _
    simp only [mulQuad]
    rw [ih, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, qp_top,
      qp_vanish A B C (n + 1) (2 * n + 1 + 2) (by omega)]
    push_cast
    ring

theorem part4a (n : ℕ) (A B C : ℤ) :
    quadPow A B C n (2 * n) = A ^ n ∧
    (1 ≤ n → quadPow A B C n (2 * n - 1) = 2 * (n : ℤ) * A ^ (n - 1) * B) := by
  refine ⟨qp_top A B C n, ?_⟩
  intro hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, qp_sub]
  simp

theorem part4b {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (n : ℕ) (hn : 1 ≤ n)
    (ι : P → Q) (q : Q → Q → ℤ) (E δ : Q)
    (hι : ∀ x y, ι (x + y) = ι x + ι y) (hE : E = δ + δ) (hq : IsSymmBilinear q)
    (hH : ∃ H : P, 0 < q (ι H) (ι H))
    (hv : ∀ L : P, (fujikiConst n : ℤ) *
          quadPow (q (ι L) (ι L)) (q (ι L) E) (q E E) n (2 * n - 1) = 0) :
    ∀ L : P, q (ι L) E = 0 ∧ q (ι L) δ = 0 := by
  have hb : ∀ L : P, q (ι L) (ι L) ≠ 0 → q (ι L) E = 0 := by
    intro L hL
    have h := hv L
    rw [(part4a n _ _ _).2 hn] at h
    have hf : (fujikiConst n : ℤ) ≠ 0 := by have := fujikiConst_pos n; positivity
    have hn' : (n : ℤ) ≠ 0 := by have : (1 : ℤ) ≤ n := by exact_mod_cast hn
                                 omega
    have hp : q (ι L) (ι L) ^ (n - 1) ≠ 0 := pow_ne_zero _ hL
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hf
    · rcases mul_eq_zero.1 h with h | h
      · exfalso
        rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · norm_num at h
          · exact hn' h
        · exact hp h
      · exact h
  let ιh : P →+ Q := AddMonoidHom.mk' ι hι
  have hιs : ∀ (t : ℤ) (x : P), ι (t • x) = t • ι x := fun t x => map_zsmul ιh t x
  obtain ⟨H, hH⟩ := hH
  have hHE : q (ι H) E = 0 := hb H hH.ne'
  have hE0 : ∀ L, q (ι L) E = 0 := by
    intro L
    set T : ℤ := |q (ι L) (ι L)| + 2 * |q (ι L) (ι H)| + 1 with hT
    have hpos : 0 < q (ι (L + T • H)) (ι (L + T • H)) := by
      rw [hι, hιs, expand_sq q hq]
      exact quad_pos _ _ _ _ hH le_rfl
    have h := hb (L + T • H) hpos.ne'
    rw [hι, hιs, hq.2, smul_l q hq, hHE] at h
    simpa using h
  intro L
  refine ⟨hE0 L, ?_⟩
  have h := hE0 L
  rw [hE, add_r q hq] at h
  linarith

end OMA.X209W8A

theorem OMA.solution : type_of% @OMA.S_mo_301151.main :=
  ⟨OMA.X209W8A.part1, fun n => ⟨OMA.X209W8A.part2a n, OMA.X209W8A.part2b n⟩,
    fun n hn I q hI hq hF hH => OMA.X209W8A.part3 n hn I q hI hq hF hH,
    OMA.X209W8A.part4a,
    fun n hn ι q E δ hι hE hq hH hv => OMA.X209W8A.part4b n hn ι q E δ hι hE hq hH hv⟩
