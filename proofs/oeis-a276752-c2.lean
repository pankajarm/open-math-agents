import OMAStatements.S_oeis_a276752_c2
import Mathlib

-- Proof of the A276752 edition (oeis-a276752-c2).
-- Part (i): the argument from here to `parent_main` is reused unchanged (apart from the opened
-- namespace and the final theorem's name) from @KoaOkano's merged proof of oeis-a276752 (PR #15723).
-- Part (ii), the g.f. of the name, is proved after it.


open OMA.S_oeis_a276752_c2 Filter Topology Finset

namespace A276752c2Proof

private def area (n : ℕ) := n^2/4

private lemma rectangle (a b : ℕ) : a*b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma areaAdd (a b : ℕ) : area a + area b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  unfold area
  nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)]

private lemma pointwise (k : ℕ) : k*2 ≤ 2^k := by
  cases k with
  | zero => decide
  | succ k => rw [pow_succ];have := Nat.lt_two_pow_self (n:=k);omega

private lemma listBound (L : List ℕ) : L.prod*2^L.length ≤ 2^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    simp only [List.prod_cons,List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (k*2)*(L.prod*2^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul (pointwise k) ih

private lemma weightUpper {n : ℕ} (c : Composition n) : weight c ≤ 4^area n := by
  have le := c.length_le
  have P : c.blocks.prod ≤ 2^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using listBound c.blocks
  have R : (n-c.length)*c.length ≤ area n := by
    simpa only [Nat.sub_add_cancel le] using rectangle (n-c.length) c.length
  calc
    weight c ≤ (2^(n-c.length))^(2*c.length) := Nat.pow_le_pow_left P _
    _ = 2^((n-c.length)*(2*c.length)) := (pow_mul _ _ _).symm
    _ ≤ 2^(2*area n) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [R]
    _ = _ := by rw [pow_mul]; rfl

private lemma witness (n : ℕ) : ∃ c : Composition n, 4^area n ≤ 4^n*weight c := by
  -- Split into twos and at most one singleton.
  refine ⟨⟨List.replicate (n/2) 2 ++ List.replicate (n%2) 1,by simp;grind,by simp;omega⟩,?_⟩
  simp only [weight,Composition.length,List.prod_append,List.prod_replicate,one_pow,mul_one,
    List.length_append,List.length_replicate]
  rw [show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h : n^2 = (2*(n/2)+n%2)^2 := congrArg (·^2) (by omega)
  have u : n%2 ≤ 1 := by omega
  have e := Nat.mul_le_mul_left (n%2) u
  unfold area
  nlinarith [Nat.div_mul_le_self (n^2) 4]

private lemma bounded {n : ℕ} {M : ℝ} {w : Composition n → ℝ} (h : 0 ≤ M)
    (hw : ∀ c, w c ≤ M) : ∑ c, w c ≤ 2^n*M := by
  calc
    _ ≤ ∑ _c : Composition n, M := sum_le_sum fun i _ => hw i
    _ = (2:ℝ)^(n-1)*M := by simp [composition_card]
    _ ≤ _ := by gcongr <;> norm_num <;> omega

private lemma logNonneg (n : ℕ) : 0 ≤ logCoeff n := by
  unfold logCoeff
  exact sum_nonneg (fun _ _ => by positivity)

private lemma logBounds (n : ℕ) :
    logCoeff n ≤ (2:ℝ)^n*4^area n ∧
    (0<n → (4:ℝ)^area n ≤ (4:ℝ)^(2*n)*logCoeff n) := by
  classical
  have upper (c : Composition n) : (weight c:ℝ)/c.length ≤ (4:ℝ)^area n := by
    by_cases h : c.length=0
    · simp [h]
    · have hlen : (1:ℝ)≤c.length := by exact_mod_cast (Nat.pos_of_ne_zero h)
      exact (div_le_self (by positivity) hlen).trans (by exact_mod_cast weightUpper c)
  constructor
  · exact bounded (by positivity) upper
  · intro hn
    obtain ⟨c,hc⟩ := witness n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have size : (c.length:ℝ) ≤ (4:ℝ)^n := by
      exact_mod_cast (c.length_le.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2≤4) n)))
    have sub : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    rw [two_mul,pow_add,mul_assoc]
    refine le_trans (show (4:ℝ)^area n ≤ 4^n*(weight c:ℝ) by exact_mod_cast hc) ?_
    have w := (div_le_iff₀ p).mp sub
    rw [mul_comm (logCoeff n)] at w
    exact mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right size (logNonneg n))) (by positivity)

private lemma prodNN (l : List ℕ) : 0 ≤ (l.map logCoeff).prod :=
  List.prod_nonneg fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact logNonneg i

private lemma outerBound (L : List ℕ) :
    (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*4^area L.sum := by
  induction L with
  | nil => norm_num [area]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((2:ℝ)^k*4^area k)*((2:ℝ)^L.sum*4^area L.sum) :=
        mul_le_mul (logBounds k).1 ih
          (prodNN _)
          (by positivity)
      _ = (2:ℝ)^(k+L.sum)*4^(area k+area L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (areaAdd k L.sum)) (by positivity)

private lemma coefficientBounds (n : ℕ) (hn : 0<n) :
    (4:ℝ)^area n ≤ (4:ℝ)^(2*n)*term n ∧ term n ≤ (4:ℝ)^n*4^area n ∧ 0 ≤ term n := by
  classical
  have nonneg (c : Composition n) := prodNN c.blocks
  have onePart : logCoeff n ≤ term n := by
    let c : Composition n := ⟨[n],by simpa using hn,by simp⟩
    have h := single_le_sum (f:=fun d : Composition n =>
      (d.blocks.map logCoeff).prod/(d.length.factorial:ℝ))
      (fun d _ => div_nonneg (nonneg d) (by positivity)) (mem_univ c)
    simpa [c,Composition.length,term] using h
  refine ⟨((logBounds n).2 hn).trans (mul_le_mul_of_nonneg_left onePart (by positivity)),?_,?_⟩
  · have h (c : Composition n) : (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ) ≤
        (2:ℝ)^n*4^area n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (nonneg c) fact).trans (by simpa using outerBound c.blocks)
    have hb := bounded (by positivity) h
    rw [← mul_assoc,← mul_pow] at hb
    norm_num at hb
    exact hb
  · exact (logNonneg n).trans onePart

private lemma asymptotic : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop
    (𝓝 ((4:ℝ)^((1:ℝ)/4))) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have p := Real.continuous_const_rpow (by norm_num : (4:ℝ)≠0)
  have low := (p.tendsto _).comp
    (((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub (inv.const_mul 2))
  have high := ((p.tendsto _).comp inv).mul_const ((4:ℝ)^((1:ℝ)/4))
  simp only [Function.comp_def, zero_pow (by decide : (2:ℕ)≠0), mul_zero, sub_zero,
    Real.rpow_zero, one_mul] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have baseLo : (4:ℝ)^((area n:ℝ)-((2*n:ℕ):ℝ)) ≤ term n := by
      rw [Real.rpow_sub (by norm_num),Real.rpow_natCast,Real.rpow_natCast,div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using (coefficientBounds n hn).1
    have h := Real.rpow_le_rpow (by positivity) baseLo (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤4)] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2 < (area n+1)*4 := by unfold area; omega
    have remR : (n:ℝ)^2 < ((area n:ℝ)+1)*4 := by exact_mod_cast rem
    push_cast
    field_simp
    nlinarith only [remR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := coefficientBounds n hn
    have h := Real.rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [← pow_add,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)] at h
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<4)]
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) _)
    have remR : (area n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (n^2) 4
    push_cast;field_simp;linarith

end A276752c2Proof

theorem A276752c2Proof.parent_main :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 (Real.sqrt 2)) := by
  have E : (4:ℝ)^((1:ℝ)/4) = Real.sqrt 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_eq_rpow]
    norm_num
  rw [←E]
  exact A276752c2Proof.asymptotic

/-! ## Part (ii): the coefficients of the g.f. -/

namespace A276752c2Proof

open PowerSeries

/-- All lists of positive integers with sum `s` (the compositions of `s`, as lists); from the
`compositions_first_part` tool of the writer kit. -/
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

lemma length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]; omega

lemma length_le_of_mem {n : ℕ} {l : List ℕ} (hl : l ∈ comps n) : l.length ≤ n := by
  obtain ⟨h1, h2⟩ := (mem_comps n l).1 hl
  exact h2 ▸ length_le_sum l h1

/-- Sums over Mathlib's `Composition n` are sums over `comps n`. -/
lemma sum_composition (n : ℕ) (h : List ℕ → ℝ) :
    ∑ c : Composition n, h c.blocks = ∑ l ∈ comps n, h l := by
  refine Finset.sum_bij (fun c _ => c.blocks) ?_ ?_ ?_ ?_
  · intro c _
    exact (mem_comps n _).2 ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · intro c _ d _ hcd
    exact Composition.ext hcd
  · intro l hl
    obtain ⟨h1, h2⟩ := (mem_comps n l).1 hl
    exact ⟨⟨l, fun {i} hi => h1 i hi, h2⟩, Finset.mem_univ _, rfl⟩
  · intro c _; rfl

/-- The coefficient of `x^n` in `F^m`, for `F` with constant coefficient `0`, is the sum over the
compositions of `n` into `m` parts of the product of the coefficients of `F` at the parts. -/
lemma coeff_pow_comps (F : ℝ⟦X⟧) (h0 : coeff 0 F = 0) :
    ∀ m n : ℕ, coeff n (F ^ m) =
      ∑ l ∈ (comps n).filter (fun l => l.length = m), (l.map fun k => coeff k F).prod := by
  intro m
  induction m with
  | zero =>
    intro n
    rcases n with _ | s
    · simp [comps, Finset.filter_singleton]
    · rw [pow_zero, coeff_one, if_neg (by omega)]
      symm
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_filter] at hl
      obtain ⟨hl, hlen⟩ := hl
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      have := ((mem_comps _ _).1 hl).2
      simp at this
  | succ m ih =>
    intro n
    rw [pow_succ', coeff_mul]
    rcases n with _ | s
    · simp [h0, comps, Finset.filter_singleton]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j (F ^ m)),
        Finset.sum_range_succ', h0, zero_mul, add_zero, comps_succ, Finset.filter_biUnion,
        Finset.sum_biUnion]
      · rw [← Fin.sum_univ_eq_sum_range (fun q => coeff (q + 1) F * coeff (s + 1 - (q + 1)) (F ^ m))]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [show s + 1 - ((q : ℕ) + 1) = s - q by omega, ih, Finset.mul_sum, Finset.filter_image,
          Finset.sum_image (fun x _ y _ hxy => List.cons_injective hxy)]
        refine Finset.sum_congr ?_ fun l _ => ?_
        · ext l; simp
        · simp
      · intro q _ r _ hqr
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l h1 h2
        simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
        obtain ⟨⟨a, _, rfl⟩, _⟩ := h1
        obtain ⟨⟨b, _, hb⟩, _⟩ := h2
        simp only [List.cons.injEq] at hb
        exact hqr (Fin.ext (by omega))

lemma filter_empty {n m : ℕ} (h : n < m) : (comps n).filter (fun l => l.length = m) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun l hl hlen => ?_
  have := length_le_of_mem hl
  omega

/-- Splitting a sum over the compositions of `n` by the number of parts. -/
lemma sum_by_length (n : ℕ) (w : List ℕ → ℝ) :
    ∑ l ∈ comps n, w l =
      ∑ r ∈ Finset.range (n + 1), ∑ l ∈ (comps n).filter (fun l => l.length = r), w l := by
  rw [Finset.sum_fiberwise_of_maps_to]
  intro l hl
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (length_le_of_mem hl))

lemma coeff_gser (r k : ℕ) : coeff k (gser r) = (k : ℝ) ^ (2 * r) := by
  simp [gser]

lemma coeff_gser_zero (r : ℕ) : coeff 0 (gser (r + 1)) = 0 := by
  simp [gser]

lemma prod_map_pow (l : List ℕ) (e : ℕ) :
    (l.map fun k : ℕ => (k : ℝ) ^ e).prod = ((l.prod : ℕ) : ℝ) ^ e := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, mul_pow, ih]

lemma logCoeff_eq (n : ℕ) :
    logCoeff n = ∑ r ∈ Finset.range (n + 1), ∑ l ∈ (comps n).filter (fun l => l.length = r),
      ((l.prod ^ (2 * l.length) : ℕ) : ℝ) / (l.length : ℝ) := by
  rw [← sum_by_length, ← sum_composition n (fun l => ((l.prod ^ (2 * l.length) : ℕ) : ℝ) /
    (l.length : ℝ))]
  rfl

lemma coeff_logTerm (r n : ℕ) :
    coeff n (logTerm r) = ∑ l ∈ (comps n).filter (fun l => l.length = r + 1),
      ((l.prod ^ (2 * l.length) : ℕ) : ℝ) / (l.length : ℝ) := by
  rw [logTerm, coeff_smul, coeff_pow_comps _ (coeff_gser_zero r), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_filter] at hl
  simp only [coeff_gser]
  rw [prod_map_pow, hl.2]
  push_cast
  ring

lemma logCoeff_zero : logCoeff 0 = 0 := by
  rw [logCoeff_eq]; simp [comps, Finset.filter_singleton]

open PowerSeries.WithPiTopology in
lemma hasSum_logTerm : HasSum logTerm (PowerSeries.mk logCoeff) := by
  rw [hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_mk]
  have hz : ∀ r ∉ Finset.range d, coeff d (logTerm r) = 0 := by
    intro r hr
    rw [Finset.mem_range, not_lt] at hr
    rw [coeff_logTerm, filter_empty (by omega), Finset.sum_empty]
  have key : ∑ r ∈ Finset.range d, coeff d (logTerm r) = logCoeff d := by
    rw [logCoeff_eq, Finset.sum_range_succ']
    simp only [coeff_logTerm]
    have h0 : ∑ l ∈ (comps d).filter (fun l => l.length = 0),
        ((l.prod ^ (2 * l.length) : ℕ) : ℝ) / (l.length : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_filter] at hl
      simp [hl.2]
    rw [h0, add_zero]
  exact key ▸ hasSum_sum_of_ne_finset_zero hz

open PowerSeries.WithPiTopology in
theorem gf_part : Summable logTerm ∧
    ∀ n : ℕ, coeff n ((exp ℝ).subst (∑' r, logTerm r)) = term n := by
  refine ⟨hasSum_logTerm.summable, fun n => ?_⟩
  rw [hasSum_logTerm.tsum_eq]
  set L : ℝ⟦X⟧ := PowerSeries.mk logCoeff with hL
  have hL0 : coeff 0 L = 0 := by rw [hL, coeff_mk, logCoeff_zero]
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hL0)
  rw [coeff_subst' hs]
  have hsupp : (Function.support fun d : ℕ => coeff d (exp ℝ) • coeff n (L ^ d)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    simp only
    rw [coeff_pow_comps L hL0, filter_empty (by omega), Finset.sum_empty, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, term,
    sum_composition n (fun l => (l.map logCoeff).prod / (l.length.factorial : ℝ)), sum_by_length]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_pow_comps L hL0, coeff_exp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_filter] at hl
  have hm : (l.map fun k => coeff k L) = l.map logCoeff := by
    simp [hL]
  rw [hm, hl.2, Algebra.smul_def]
  simp [div_eq_inv_mul]

end A276752c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276752_c2.main :=
  ⟨A276752c2Proof.parent_main, A276752c2Proof.gf_part⟩
