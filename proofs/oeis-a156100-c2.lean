import OMAStatements.S_oeis_a156100_c2
import Mathlib

/- Proof of the completing edition of oeis-a156100. Conjunct (i) is @KoaOkano's merged proof of
oeis-a156100 (PR #17455), copied below with renamed declarations (namespace A156100c2Parent,
final theorem parent_main). Conjuncts (ii) and (iii) are proved at the end; the Finset comps and
its membership lemma are the compositions tool from writer_kit. -/

open OMA.S_oeis_a156100_c2 Filter Topology Finset

namespace A156100c2Parent

private def area (n : ℕ) := n^2/4

private lemma rectangle (a b : ℕ) : a*b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have h : (a:ℤ)*b*4 ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

private lemma areaAdd (a b : ℕ) : area a + area b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  unfold area
  nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)]


private lemma pointwise (k : ℕ) : partWeight k*2 ≤ 2^k := by
  by_cases h₁ : k=1
  · subst k; decide
  by_cases h₂ : k=2
  · subst k; decide
  simp [partWeight,h₁,h₂]

private lemma listBound (L : List ℕ) :
    (L.map partWeight).prod * 2^L.length ≤ 2^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    change ((partWeight k)*(L.map partWeight).prod)*2^(L.length+1) ≤ 2^(k+L.sum)
    rw [pow_succ,pow_add]
    calc
      _ = ((partWeight k)*2)*((L.map partWeight).prod*2^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul (pointwise k) ih

private lemma weightUpper {n : ℕ} (c : Composition n) : weight c ≤ 2^area n := by
  have le := c.length_le
  have P : (c.blocks.map partWeight).prod ≤ 2^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using listBound c.blocks
  have R : (n-c.length)*c.length ≤ area n := by
    simpa only [Nat.sub_add_cancel le] using rectangle (n-c.length) c.length
  calc
    weight c ≤ (2^(n-c.length))^c.length := Nat.pow_le_pow_left P _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) R

private lemma witness (n : ℕ) : ∃ c : Composition n, 2^area n ≤ 2^n*weight c := by
  obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' n
  · subst n
    let c : Composition (2*k) := ⟨List.replicate k 2,by simp,by simp [mul_comm]⟩
    have E : area (2*k)=k*k := by unfold area; rw [show (2*k)^2=4*(k*k) by ring]; omega
    refine ⟨c,?_⟩
    have W : weight c=2^area (2*k) := by simp [c,weight,partWeight,Composition.length,E,←pow_mul]
    rw [W]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · subst n
    let c : Composition (2*k+1) := ⟨1::List.replicate k 2,by simp,by simp [mul_comm,add_comm]⟩
    have E : area (2*k+1)=k*(k+1) := by unfold area; rw [show (2*k+1)^2=4*(k*(k+1))+1 by ring]; omega
    refine ⟨c,?_⟩
    have W : weight c=2^area (2*k+1) := by simp [c,weight,partWeight,Composition.length,E,←pow_mul]
    rw [W]
    exact Nat.le_mul_of_pos_left _ (by positivity)

private lemma logNonneg (n : ℕ) : 0 ≤ logCoeff n := by
  unfold logCoeff
  exact sum_nonneg (fun _ _ => by positivity)

private lemma logBounds (n : ℕ) :
    logCoeff n ≤ (2:ℝ)^n*2^area n ∧
    (0<n → (2:ℝ)^area n ≤ (2:ℝ)^(2*n)*logCoeff n) := by
  classical
  have upper (c : Composition n) : (weight c:ℝ)/c.length ≤ (2:ℝ)^area n := by
    by_cases h : c.length=0
    · simp [h]
    · have hlen : (1:ℝ)≤c.length := by exact_mod_cast (Nat.pos_of_ne_zero h)
      exact (div_le_self (by positivity) hlen).trans (by exact_mod_cast weightUpper c)
  constructor
  · calc
      logCoeff n ≤ ∑ _c : Composition n, (2:ℝ)^area n := sum_le_sum (fun c _ => upper c)
      _ = (2:ℝ)^(n-1)*2^area n := by simp [composition_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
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
    (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*2^area L.sum := by
  induction L with
  | nil => norm_num [area]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((2:ℝ)^k*2^area k)*((2:ℝ)^L.sum*2^area L.sum) :=
        mul_le_mul (logBounds k).1 ih
          (List.prod_nonneg (fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact logNonneg i))
          (by positivity)
      _ = (2:ℝ)^(k+L.sum)*2^(area k+area L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (areaAdd k L.sum)) (by positivity)

private lemma coefficientBounds (n : ℕ) (hn : 0<n) :
    (2:ℝ)^area n ≤ (2:ℝ)^(2*n)*term n ∧ term n ≤ (4:ℝ)^n*2^area n ∧ 0 ≤ term n := by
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
        (2:ℝ)^n*2^area n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (nonneg c) fact).trans (by simpa using outerBound c.blocks)
    calc
      term n ≤ ∑ _c : Composition n, (2:ℝ)^n*2^area n := sum_le_sum (fun c _ => h c)
      _ = (2:ℝ)^(n-1)*((2:ℝ)^n*2^area n) := by simp [composition_card]
      _ ≤ (2:ℝ)^n*((2:ℝ)^n*2^area n) :=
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
  have high : Tendsto (fun n : ℕ => (4:ℝ)^(1/(n:ℝ))*2^((1:ℝ)/4)) atTop
      (𝓝 ((2:ℝ)^((1:ℝ)/4))) := by
    have e := (Real.continuous_const_rpow (by norm_num : (4:ℝ)≠0)).continuousAt.tendsto.comp inv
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
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : area n*4 ≤ n^2 := by unfold area; omega
    have remR : (area n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast rem
    field_simp [hp.ne']
    linarith


end A156100c2Parent

theorem A156100c2Parent.parent_main : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 ((2:ℝ)^((1:ℝ)/4))) := A156100c2Parent.asymptotic

namespace A156100c2Gf

open PowerSeries Finset OMA.S_oeis_a156100_c2

/-- All lists of positive integers with sum `s` (compositions tool from writer_kit). -/
def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 => Finset.univ.biUnion fun q : Fin (s + 1) =>
      (comps (s - q)).image (List.cons ((q : ℕ) + 1))
decreasing_by omega

lemma comps_succ (s : ℕ) : comps (s + 1) = Finset.univ.biUnion fun q : Fin (s + 1) =>
      (comps (s - q)).image (List.cons ((q : ℕ) + 1)) := by
  rw [comps]

lemma mem_comps (s : ℕ) (l : List ℕ) : l ∈ comps s ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = s := by
  induction s using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    cases s with
    | zero =>
      simp only [comps, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => rfl
        | cons x l =>
          have := h1 x (by simp)
          simp at h2; omega
    | succ s =>
      rw [comps_succ]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨q, l', hl', rfl⟩
        rw [ih _ (by omega)] at hl'
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hl'.1 x hx
        · simp only [List.sum_cons, hl'.2]; omega
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp at h2
        | cons x l =>
          have hx := h1 x (by simp)
          simp only [List.sum_cons] at h2
          refine ⟨⟨x - 1, by omega⟩, l, ?_, ?_⟩
          · rw [ih _ (by omega)]
            refine ⟨fun y hy => h1 y (by simp [hy]), ?_⟩
            simp only
            omega
          · simp only [List.cons.injEq, and_true]; omega

/-- Sum over the compositions of `s + 1`, split by the first part. -/
lemma sum_comps_succ {M : Type*} [AddCommMonoid M] (s : ℕ) (g : List ℕ → M) :
    ∑ l ∈ comps (s + 1), g l = ∑ q ∈ range (s + 1), ∑ l ∈ comps (s - q), g ((q + 1) :: l) := by
  rw [comps_succ, sum_biUnion]
  · rw [← Fin.sum_univ_eq_sum_range (fun q => ∑ l ∈ comps (s - q), g ((q + 1) :: l))]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_image (fun _ _ _ _ h => List.cons_injective h)]
  · intro q _ r _ hqr
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    simp only [List.cons.injEq] at hb
    exact hqr (Fin.ext (by omega))

lemma length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- The power series `∑_{i ≥ 1} f(i) x^i`. -/
noncomputable def ser (f : ℕ → ℝ) : ℝ⟦X⟧ := mk fun i => if i = 0 then 0 else f i

/-- The coefficient of `x^n` in `(∑_{i ≥ 1} f(i) x^i)^k`, as a sum over compositions. -/
lemma coeff_ser_pow (f : ℕ → ℝ) (k n : ℕ) :
    coeff n (ser f ^ k) = ∑ l ∈ comps n, if l.length = k then (l.map f).prod else 0 := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | s
    · simp [comps]
    · rw [pow_zero, coeff_one, if_neg (Nat.succ_ne_zero s)]
      refine (sum_eq_zero fun l hl => ?_).symm
      rw [mem_comps] at hl
      have : l ≠ [] := by rintro rfl; simp at hl
      rw [if_neg (by simpa using this)]
  | succ k ih =>
    rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (ser f) * coeff j (ser f ^ k))]
    rcases n with _ | s
    · simp [comps, ser]
    · have h0 : coeff 0 (ser f) = 0 := by simp [ser]
      have h1 (q : ℕ) : coeff (q + 1) (ser f) = f (q + 1) := by simp [ser]
      rw [sum_range_succ', sum_comps_succ, h0, zero_mul, add_zero]
      simp only [h1]
      refine sum_congr rfl fun q hq => ?_
      rw [ih, mul_sum, show s + 1 - (q + 1) = s - q by omega]
      refine sum_congr rfl fun l _ => ?_
      simp only [List.length_cons, add_left_inj, List.map_cons, List.prod_cons]
      split_ifs <;> simp

/-- Grouping a sum over compositions by the number of parts. -/
lemma sum_comps_by_length {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → List ℕ → M) :
    ∑ l ∈ comps n, g l.length l =
      ∑ k ∈ range (n + 1), ∑ l ∈ comps n, if l.length = k then g k l else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_comps] at hl
  have hlen := length_le_sum l hl.1
  rw [sum_ite_eq]
  rw [if_pos (mem_range.mpr (by omega))]

/-- Sums over `Composition n` are sums over `comps n` of the blocks. -/
lemma sum_composition {M : Type*} [AddCommMonoid M] (n : ℕ) (g : List ℕ → M) :
    ∑ c : Composition n, g c.blocks = ∑ l ∈ comps n, g l := by
  refine sum_bij (fun c _ => c.blocks) (fun c _ => ?_) (fun c _ d _ h => Composition.ext h)
    (fun l hl => ?_) (fun _ _ => rfl)
  · rw [mem_comps]; exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rw [mem_comps] at hl
    exact ⟨⟨l, fun hx => hl.1 _ hx, hl.2⟩, mem_univ _, rfl⟩

end A156100c2Gf

namespace A156100c2Gf

open PowerSeries Finset OMA.S_oeis_a156100_c2

lemma logCoeff_eq (n : ℕ) : logCoeff n =
    ∑ l ∈ comps n, (((l.map partWeight).prod ^ l.length : ℕ) : ℝ) / (l.length : ℝ) :=
  sum_composition n (fun l => (((l.map partWeight).prod ^ l.length : ℕ) : ℝ) / (l.length : ℝ))

lemma term_eq (n : ℕ) : term n =
    ∑ l ∈ comps n, (l.map logCoeff).prod / (l.length.factorial : ℝ) :=
  sum_composition n (fun l => (l.map logCoeff).prod / (l.length.factorial : ℝ))

lemma cast_prod_pow (m : ℕ) (l : List ℕ) :
    (((l.map partWeight).prod ^ m : ℕ) : ℝ) = (l.map fun i => (partWeight i : ℝ) ^ m).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, mul_pow, Nat.cast_mul, ih]; push_cast; ring

lemma ser_weight (m : ℕ) (hm : 1 ≤ m) :
    ser (fun i => (partWeight i : ℝ) ^ m) = X + C ((2 : ℝ) ^ m) * X ^ 2 := by
  ext i
  rw [map_add, coeff_C_mul_X_pow, coeff_X]
  have : m ≠ 0 := by omega
  rcases i with _ | _ | _ | i <;> simp [ser, partWeight, zero_pow this]

lemma range_succ_eq (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext k; simp; omega

lemma coeff_Lg (n : ℕ) : coeff n Lg = logCoeff n := by
  rw [logCoeff_eq, sum_comps_by_length n
    (fun k l => (((l.map partWeight).prod ^ k : ℕ) : ℝ) / (k : ℝ)), range_succ_eq,
    sum_insert (by simp)]
  rw [sum_eq_zero (s := comps n) (fun l _ => by split_ifs <;> simp), zero_add, Lg, coeff_mk]
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have e : (1 + C ((2 : ℝ) ^ m) * X) ^ m * X ^ m = ser (fun i => (partWeight i : ℝ) ^ m) ^ m := by
    rw [ser_weight m hm1, ← mul_pow]; ring
  rw [e, coeff_ser_pow, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [cast_prod_pow]; ring
  · simp

lemma cc_Lg : constantCoeff Lg = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Lg, coeff_mk]; simp

lemma Lg_eq : Lg = ser logCoeff := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, cc_Lg]; simp [ser]
  · rw [coeff_Lg]; simp [ser]

theorem coeff_gf (n : ℕ) : coeff n gf = term n := by
  have hs : HasSubst Lg := HasSubst.of_constantCoeff_zero cc_Lg
  rw [gf, coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [term_eq, sum_comps_by_length n (fun k l => (l.map logCoeff).prod / (k.factorial : ℝ))]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_exp, Lg_eq, coeff_ser_pow, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs
    · simp [div_eq_inv_mul]
    · simp
  · intro d hd
    rw [Function.mem_support] at hd
    by_contra hdn
    apply hd
    rw [Lg_eq, coeff_ser_pow, sum_eq_zero, smul_zero]
    intro l hl
    rw [mem_comps] at hl
    have := length_le_sum l hl.1
    rw [if_neg]
    simp at hdn
    omega

end A156100c2Gf

theorem OMA.solution : type_of% @OMA.S_oeis_a156100_c2.main := by
  have h := A156100c2Parent.parent_main
  refine ⟨h, A156100c2Gf.coeff_gf, ?_⟩
  simpa only [A156100c2Gf.coeff_gf] using h
