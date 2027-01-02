import OMAStatements.S_oeis_a159596_c2
import Mathlib

-- Proof of the A159596 edition (oeis-a159596-c2).
-- Part (i), the limit for the parent's `term n`: the namespace `ExponentialCoefficients` below is
-- reused unchanged (apart from the opened statement namespace and the final theorem's name,
-- `parent_main` instead of `OMA.solution`) from @KoaOkano's merged proof of oeis-a159596 (PR #17568).
-- Parts (ii) and (iii), the agreement of `term n` with the coefficient of x^n in the g.f. and the
-- limit for those coefficients, are proved in the namespace `A159596c2GF` from Mathlib.

open OMA.S_oeis_a159596_c2 Filter Topology Finset

namespace ExponentialCoefficients

private def area (n : ℕ) := n^2/4

private lemma rectangle (a b : ℕ) : a*b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have h : (a:ℤ)*b*4 ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

private lemma areaAdd (a b : ℕ) : area a + area b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  unfold area
  nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)]


private lemma pointwise (k : ℕ) : k*2 ≤ 2^k := by
  cases k with
  | zero => decide
  | succ k => induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega

private lemma listBound (L : List ℕ) : L.prod*2^L.length ≤ 2^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    simp only [List.prod_cons,List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (k*2)*(L.prod*2^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul (pointwise k) ih

private lemma weightUpper {n : ℕ} (c : Composition n) : weight c ≤ 2^n*2^area n := by
  have le := c.length_le
  have P : c.blocks.prod ≤ 2^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using listBound c.blocks
  have R : (n-c.length)*c.length ≤ area n := by
    simpa only [Nat.sub_add_cancel le] using rectangle (n-c.length) c.length
  have H : c.blocks.prod^c.length ≤ 2^area n := by
    calc
      _ ≤ (2^(n-c.length))^c.length := Nat.pow_le_pow_left P _
      _ = _ := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) R
  have K : c.blocks.prod ≤ 2^n := P.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  simpa [weight,pow_succ,mul_comm] using Nat.mul_le_mul H K

private lemma witness (n : ℕ) : ∃ c : Composition n, 2^area n ≤ 2^n*weight c := by
  have useBlocks (c : Composition n) (hc : 0 < c.blocks.prod)
      (w : c.blocks.prod^c.length = 2^area n) : 2^area n ≤ 2^n*weight c := by
    rw [←w]
    exact (Nat.pow_le_pow_right hc (Nat.le_succ c.length)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' n
  · subst n
    let c : Composition (2*k) := ⟨List.replicate k 2,by simp,by simp [mul_comm]⟩
    have E : area (2*k)=k*k := by unfold area; rw [show (2*k)^2=4*(k*k) by ring]; omega
    exact ⟨c,useBlocks c (by simp [c]) (by simp [c,Composition.length,E,←pow_mul])⟩
  · subst n
    let c : Composition (2*k+1) := ⟨1::List.replicate k 2,by simp,by simp [mul_comm,add_comm]⟩
    have E : area (2*k+1)=k*(k+1) := by unfold area; rw [show (2*k+1)^2=4*(k*(k+1))+1 by ring]; omega
    exact ⟨c,useBlocks c (by simp [c]) (by simp [c,Composition.length,E,←pow_mul])⟩

private lemma logNonneg (n : ℕ) : 0 ≤ logCoeff n := by
  unfold logCoeff
  exact sum_nonneg (fun _ _ => by positivity)

private lemma logBounds (n : ℕ) :
    logCoeff n ≤ (4:ℝ)^n*2^area n ∧
    (0<n → (2:ℝ)^area n ≤ (2:ℝ)^(2*n)*logCoeff n) := by
  classical
  have upper (c : Composition n) : (weight c:ℝ)/c.length ≤ (2:ℝ)^n*2^area n := by
    by_cases h : c.length=0
    · simp [h]
    · have hlen : (1:ℝ)≤c.length := by exact_mod_cast (Nat.pos_of_ne_zero h)
      exact (div_le_self (by positivity) hlen).trans (by exact_mod_cast weightUpper c)
  constructor
  · calc
      logCoeff n ≤ ∑ _c : Composition n, (2:ℝ)^n*2^area n := sum_le_sum (fun c _ => upper c)
      _ = (2:ℝ)^(n-1)*((2:ℝ)^n*2^area n) := by simp [composition_card]
      _ ≤ (2:ℝ)^n*((2:ℝ)^n*2^area n) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num
  · intro hn
    obtain ⟨c,hc⟩ := witness n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have size : (c.length:ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (c.length_le.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2≤2) n)))
    have sub : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    have W : (weight c:ℝ) ≤ (2:ℝ)^n*logCoeff n := by
      calc
        _ = (c.length:ℝ)*((weight c:ℝ)/c.length) := by field_simp
        _ ≤ _ := mul_le_mul size sub (by positivity) (by positivity)
    calc
      (2:ℝ)^area n ≤ (2:ℝ)^n*(weight c:ℝ) := by exact_mod_cast hc
      _ ≤ (2:ℝ)^n*((2:ℝ)^n*logCoeff n) := mul_le_mul_of_nonneg_left W (by positivity)
      _ = _ := by rw [two_mul,pow_add]; ring

private lemma outerBound (L : List ℕ) :
    (L.map logCoeff).prod ≤ (4:ℝ)^L.sum*2^area L.sum := by
  induction L with
  | nil => norm_num [area]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((4:ℝ)^k*2^area k)*((4:ℝ)^L.sum*2^area L.sum) :=
        mul_le_mul (logBounds k).1 ih
          (List.prod_nonneg (fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact logNonneg i))
          (by positivity)
      _ = (4:ℝ)^(k+L.sum)*2^(area k+area L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (areaAdd k L.sum)) (by positivity)

private lemma coefficientBounds (n : ℕ) (hn : 0<n) :
    (2:ℝ)^area n ≤ (2:ℝ)^(2*n)*term n ∧ term n ≤ (8:ℝ)^n*2^area n ∧ 0 ≤ term n := by
  classical
  have nonneg (c : Composition n) : 0 ≤ (c.blocks.map logCoeff).prod :=
    List.prod_nonneg (fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact logNonneg i)
  have onePart : logCoeff n ≤ term n := by
    let c : Composition n := ⟨[n],by simpa using hn,by simp⟩
    have h := single_le_sum (f:=fun d : Composition n =>
      (d.blocks.map logCoeff).prod/(d.length.factorial:ℝ))
      (fun d _ => div_nonneg (nonneg d) (by positivity)) (mem_univ c)
    simpa [c,Composition.length,term] using h
  refine ⟨((logBounds n).2 hn).trans (mul_le_mul_of_nonneg_left onePart (by positivity)),?_,?_⟩
  · have h (c : Composition n) : (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ) ≤
        (4:ℝ)^n*2^area n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (nonneg c) fact).trans (by simpa using outerBound c.blocks)
    calc
      term n ≤ ∑ _c : Composition n, (4:ℝ)^n*2^area n := sum_le_sum (fun c _ => h c)
      _ = (2:ℝ)^(n-1)*((4:ℝ)^n*2^area n) := by simp [composition_card]
      _ ≤ (2:ℝ)^n*((4:ℝ)^n*2^area n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num
  · exact (logNonneg n).trans onePart

private lemma asymptotic : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop
    (𝓝 ((2:ℝ)^((1:ℝ)/4))) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have low : Tendsto (fun n : ℕ => (2:ℝ)^((1:ℝ)/4-(1/(n:ℝ))^2-2*(1/(n:ℝ)))) atTop
      (𝓝 ((2:ℝ)^((1:ℝ)/4))) := by
    have e := ((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub (inv.const_mul 2)
    simpa [Function.comp_def] using
      (Real.continuous_const_rpow (by norm_num : (2:ℝ)≠0)).continuousAt.tendsto.comp e
  have high : Tendsto (fun n : ℕ => (8:ℝ)^(1/(n:ℝ))*2^((1:ℝ)/4)) atTop
      (𝓝 ((2:ℝ)^((1:ℝ)/4))) := by
    have e := (Real.continuous_const_rpow (by norm_num : (8:ℝ)≠0)).continuousAt.tendsto.comp inv
    simpa using e.mul_const ((2:ℝ)^((1:ℝ)/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,_,_⟩ := coefficientBounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have baseLo : (2:ℝ)^((area n:ℝ)-((2*n:ℕ):ℝ)) ≤ term n := by
      rw [Real.rpow_sub (by norm_num),Real.rpow_natCast,Real.rpow_natCast,div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using lo
    have h := Real.rpow_le_rpow (by positivity) baseLo (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2 < (area n+1)*4 := by unfold area; omega
    have remR : (n:ℝ)^2 < ((area n:ℝ)+1)*4 := by exact_mod_cast rem
    push_cast
    field_simp [hp.ne']
    nlinarith only [remR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := coefficientBounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := Real.rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤8),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : area n*4 ≤ n^2 := by unfold area; omega
    have remR : (area n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast rem
    field_simp [hp.ne']
    linarith


end ExponentialCoefficients

theorem A159596c2Proof.parent_main :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 ((2:ℝ)^((1:ℝ)/4))) :=
  ExponentialCoefficients.asymptotic

namespace A159596c2GF

open OMA.S_oeis_a159596_c2 PowerSeries Finset

/-- The part lists of the compositions of `n`. -/
def comps (n : ℕ) : Finset (List ℕ) := (Finset.univ : Finset (Composition n)).image Composition.blocks

lemma mem_comps {n : ℕ} {l : List ℕ} : l ∈ comps n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  constructor
  · intro hl
    simp only [comps, mem_image, mem_univ, true_and] at hl
    obtain ⟨c, rfl⟩ := hl
    exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩
    simp only [comps, mem_image, mem_univ, true_and]
    exact ⟨⟨l, fun hx => h1 _ hx, h2⟩, rfl⟩

lemma sum_comps {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List ℕ → M) :
    ∑ c : Composition n, F c.blocks = ∑ l ∈ comps n, F l := by
  rw [comps, sum_image]
  intro x _ y _ h
  exact Composition.ext h

lemma comps_zero : comps 0 = {[]} := by
  ext l
  rw [mem_comps, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    cases l with
    | nil => rfl
    | cons x t =>
      have := h1 x List.mem_cons_self
      simp only [List.sum_cons] at h2
      omega
  · rintro rfl
    simp

lemma length_le_of_mem {n : ℕ} {l : List ℕ} (h : l ∈ comps n) : l.length ≤ n := by
  simp only [comps, mem_image, mem_univ, true_and] at h
  obtain ⟨c, rfl⟩ := h
  exact c.length_le

lemma length_pos_of_mem {n : ℕ} {l : List ℕ} (hn : 0 < n) (h : l ∈ comps n) : 0 < l.length := by
  rw [mem_comps] at h
  cases l with
  | nil => simp at h; omega
  | cons x t => simp

lemma sum_comps_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List ℕ → M) :
    ∑ l ∈ comps (n + 1), F l = ∑ i ∈ range (n + 1), ∑ l ∈ comps (n - i), F ((i + 1) :: l) := by
  have hset : comps (n + 1) =
      (range (n + 1)).biUnion (fun i => (comps (n - i)).image (List.cons (i + 1))) := by
    ext l
    simp only [mem_biUnion, mem_image, mem_range, mem_comps]
    constructor
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h2
      | cons x t =>
        have hx := h1 x List.mem_cons_self
        simp only [List.sum_cons] at h2
        refine ⟨x - 1, by omega, t, ⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), by omega⟩, ?_⟩
        congr 1
        omega
    · rintro ⟨i, hi, t, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact h1 y hy
      · simp only [List.sum_cons]
        omega
  rw [hset, sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image]
    intro x _ y _ h
    exact List.cons_injective h
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro l h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    simp only [List.cons.injEq] at hb
    omega

/-- For `g` with no constant term, the coefficient of `x^n` in `g^d` is the sum over the
compositions of `n` into `d` parts of the product of the coefficients of `g` at the parts. -/
lemma coeff_pow_comps {R : Type*} [CommRing R] (g : R⟦X⟧) (hg : coeff 0 g = 0) (d n : ℕ) :
    coeff n (g ^ d) =
      ∑ l ∈ comps n, if l.length = d then (l.map (fun k => coeff k g)).prod else 0 := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    rcases n with _ | n
    · simp [comps_zero]
    · rw [if_neg (by omega)]
      symm
      apply sum_eq_zero
      intro l hl
      have := length_pos_of_mem (by omega) hl
      rw [if_neg (by omega)]
  | succ d ih =>
    rw [pow_succ', coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j (g ^ d))]
    rcases n with _ | n
    · simp [comps_zero, hg]
    · rw [sum_range_succ', sum_comps_succ]
      simp only [hg, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      rw [show n + 1 - (i + 1) = n - i by omega, ih, mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [List.length_cons, List.map_cons, List.prod_cons, add_left_inj]
      split_ifs <;> simp

lemma coeff_eulerD (f : ℝ⟦X⟧) (n : ℕ) : coeff n (eulerD f) = n * coeff n f := by
  rcases n with _ | n
  · simp [eulerD]
  · rw [eulerD, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_seed (n : ℕ) : coeff n seed = n := by
  have h : seed = PowerSeries.mk (fun n => (n : ℝ)) := by
    rw [seed, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    rw [show ((1 - X) ^ 2 : ℝ⟦X⟧) = 1 - 2 * X + X ^ 2 by ring]
    ext k
    rw [mul_add, mul_sub, map_add, map_sub, mul_one, coeff_mul_X_pow',
      show (PowerSeries.mk fun n => (n : ℝ)) * (2 * X) = C 2 * ((PowerSeries.mk fun n => (n : ℝ)) * X) by
        rw [map_ofNat]; ring,
      coeff_C_mul]
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [coeff_mk, coeff_succ_mul_X, coeff_X]
      push_cast
      ring
  simp [h]

lemma coeff_iter (m n : ℕ) : coeff n (eulerD^[m] seed) = (n : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp [coeff_seed]
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_eulerD, ih]
    ring

lemma coeff_pow_iter (m n : ℕ) :
    coeff n ((eulerD^[m] seed) ^ m) =
      ∑ l ∈ comps n, if l.length = m then ((l.prod ^ (m + 1) : ℕ) : ℝ) else 0 := by
  rw [coeff_pow_comps _ (by rw [coeff_iter]; simp)]
  apply sum_congr rfl
  intro l _
  split_ifs
  · simp only [coeff_iter]
    clear * -
    induction l with
    | nil => simp
    | cons x t ih => simp [List.prod_cons, mul_pow, ih]
  · rfl

lemma coeff_logSeries (n : ℕ) : coeff n logSeries = logCoeff n := by
  rw [logSeries, coeff_mk, logCoeff,
    show (∑ c : Composition n, (weight c : ℝ) / (c.length : ℝ)) =
      ∑ l ∈ comps n, ((l.prod ^ (l.length + 1) : ℕ) : ℝ) / (l.length : ℝ) from
      sum_comps n (fun l => ((l.prod ^ (l.length + 1) : ℕ) : ℝ) / (l.length : ℝ))]
  rw [tsum_eq_sum (s := range n)]
  · simp only [coeff_pow_iter, sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro l hl
    have hle := length_le_of_mem hl
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · rw [h0]
      simp
    · rw [sum_eq_single (l.length - 1)]
      · rw [if_pos (by omega), show l.length - 1 + 1 = l.length by omega]
      · intro b _ hb
        rw [if_neg (by omega), zero_div]
      · intro hb
        exfalso
        exact hb (mem_range.mpr (by omega))
  · intro m hm
    rw [mem_range] at hm
    rw [coeff_pow_iter]
    rw [sum_eq_zero, zero_div]
    intro l hl
    have := length_le_of_mem hl
    rw [if_neg (by omega)]

lemma constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, logSeries, coeff_mk]
  have h : ∀ m : ℕ, coeff 0 ((eulerD^[m + 1] seed) ^ (m + 1)) = 0 := by
    intro m
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_iter]
    simp
  simp only [h, zero_div, tsum_zero]

theorem coeff_gfA (n : ℕ) : coeff n gfA = term n := by
  rw [gfA, coeff_subst' (HasSubst.of_constantCoeff_zero' constantCoeff_logSeries)]
  have hL : (fun k => coeff k logSeries) = logCoeff := funext coeff_logSeries
  have hg : coeff 0 logSeries = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_logSeries]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp only [coeff_exp, coeff_pow_comps _ hg, hL, smul_eq_mul, mul_sum]
    rw [term, show (∑ c : Composition n, (c.blocks.map logCoeff).prod / (c.length.factorial : ℝ)) =
      ∑ l ∈ comps n, (l.map logCoeff).prod / (l.length.factorial : ℝ) from
      sum_comps n (fun l => (l.map logCoeff).prod / (l.length.factorial : ℝ)), sum_comm]
    apply sum_congr rfl
    intro l hl
    have hle := length_le_of_mem hl
    rw [sum_eq_single l.length]
    · rw [if_pos rfl]
      simp [div_eq_inv_mul]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro hb
      exfalso
      exact hb (mem_range.mpr (by omega))
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    rw [coeff_pow_comps _ hg, sum_eq_zero, smul_zero]
    intro l hl
    have := length_le_of_mem hl
    rw [if_neg (by omega)]

end A159596c2GF

theorem OMA.solution : type_of% @OMA.S_oeis_a159596_c2.main := by
  refine ⟨A159596c2Proof.parent_main, A159596c2GF.coeff_gfA, ?_⟩
  simp only [A159596c2GF.coeff_gfA]
  exact A159596c2Proof.parent_main
