import OMAStatements.S_oeis_a292502_c2
import Mathlib.Tactic

/-
Proof of OMA.S_oeis_a292502_c2.main.
Conjunct (i): the merged proof of oeis-a292502 by @KoaOkano (PR #15335), copied with its namespace
renamed (LogarithmicCoefficients -> A292502c2Proof) and its final theorem turned into `parent_main`.
Conjuncts (ii), (iii): coefficient extraction in the l.g.f. The Finset `comps` of lists of positive
integers with a given sum, its membership lemma and its first-part split are adapted from the
compositions tool from writer_kit (compositions_first_part.lean).
-/

open OMA.S_oeis_a292502_c2 Filter Topology Finset

namespace A292502c2Proof

private lemma oddBound (k : ℕ) : (2*k-1)*3 ≤ 3^k := by
  cases k with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega

private lemma productBound (L : List ℕ) :
    oddProduct L * 3^L.length ≤ 3^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    change ((2*k-1)*oddProduct L)*3^(L.length+1) ≤ 3^(k+L.sum)
    rw [pow_succ,pow_add]
    calc
      _ = ((2*k-1)*3)*(oddProduct L*3^L.length) := by ring
      _ ≤ _ := Nat.mul_le_mul (oddBound k) ih

private lemma rectangle (a b : ℕ) : a*b ≤ (a+b)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
  have h : (a:ℤ)*b*4 ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

private lemma coefficientBounds (n : ℕ) (hn : 0 < n) :
    (3:ℝ)^(n^2/4) ≤ term n ∧ term n ≤ (4:ℝ)^n*3^(n^2/4) := by
  classical
  have single (c : Composition n) : (oddProduct c.blocks:ℝ)^c.length ≤ term n := by
    have pos : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have len : (c.length:ℝ)≤n := by exact_mod_cast c.length_le
    calc
      _ ≤ (n:ℝ)/c.length*(oddProduct c.blocks:ℝ)^c.length :=
        le_mul_of_one_le_left (by positivity) ((one_le_div pos).mpr len)
      _ ≤ _ := single_le_sum (f:=fun d : Composition n =>
          (n:ℝ)/d.length*(oddProduct d.blocks:ℝ)^d.length) (fun _ _ => by positivity) (mem_univ c)
  constructor
  · obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' n
    · subst n
      let c : Composition (2*k) := ⟨List.replicate k 2,by simp,by simp [mul_comm]⟩
      have e := single c
      have E : (2*k)^2/4 = k*k := by rw [show (2*k)^2=4*(k*k) by ring]; omega
      simpa [c,Composition.length,oddProduct,E,Nat.cast_pow,←pow_mul] using e
    · subst n
      let c : Composition (2*k+1) := ⟨1::List.replicate k 2,by simp,by simp [mul_comm,add_comm]⟩
      have e := single c
      have E : (2*k+1)^2/4 = k*(k+1) := by rw [show (2*k+1)^2=4*(k*(k+1))+1 by ring]; omega
      simpa [c,Composition.length,oddProduct,E,Nat.cast_pow,←pow_mul] using e
  · have contribution (c : Composition n) :
        (n:ℝ)/c.length*(oddProduct c.blocks:ℝ)^c.length ≤ (n:ℝ)*3^(n^2/4) := by
      have le := c.length_le
      have P : oddProduct c.blocks ≤ 3^(n-c.length) := by
        apply Nat.le_of_mul_le_mul_right (c:=3^c.length) _ (by positivity)
        rw [←pow_add,Nat.sub_add_cancel le]
        simpa [Composition.blocks_length] using productBound c.blocks
      have R : (n-c.length)*c.length ≤ n^2/4 := by
        simpa only [Nat.sub_add_cancel le] using rectangle (n-c.length) c.length
      have X : oddProduct c.blocks ^ c.length ≤ 3^(n^2/4) := by
        calc
          _ ≤ (3^(n-c.length))^c.length := Nat.pow_le_pow_left P _
          _ = _ := (pow_mul _ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) R
      apply mul_le_mul _ (by exact_mod_cast X) (by positivity) (by positivity)
      exact div_le_self (by positivity) (by exact_mod_cast c.length_pos_of_pos hn)
    have top := Finset.sum_le_sum (s:=(univ : Finset (Composition n))) (fun c _ => contribution c)
    have small : ((2:ℝ)^(n-1)) * n ≤ (4:ℝ)^n := by
      calc
        _ ≤ (2:ℝ)^n * 2^n := mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (by exact_mod_cast (Nat.lt_two_pow_self.le : n≤2^n)) (by positivity) (by positivity)
        _ = _ := by rw [←mul_pow]; norm_num
    unfold term
    calc
      _ ≤ _ := top
      _ = ((2:ℝ)^(n-1)*n)*3^(n^2/4) := by simp [composition_card]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)

private lemma asymptotic : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop
    (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have low : Tendsto (fun n : ℕ => (3:ℝ)^((1:ℝ)/4-(1/(n:ℝ))^2)) atTop (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := (tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)
    simpa [Function.comp_def] using
      (Real.continuous_const_rpow (by norm_num : (3:ℝ)≠0)).continuousAt.tendsto.comp e
  have high : Tendsto (fun n : ℕ => (4:ℝ)^(1/(n:ℝ))*3^((1:ℝ)/4)) atTop (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := (Real.continuous_const_rpow (by norm_num : (4:ℝ)≠0)).continuousAt.tendsto.comp inv
    simpa using e.mul_const ((3:ℝ)^((1:ℝ)/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,_⟩ := coefficientBounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := Real.rpow_le_rpow (by positivity) lo (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2 < (n^2/4+1)*4 := by omega
    have remR : (n:ℝ)^2 < (((n^2/4:ℕ):ℝ)+1)*4 := by exact_mod_cast rem
    field_simp [hp.ne']
    nlinarith only [remR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,hi⟩ := coefficientBounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := Real.rpow_le_rpow (le_trans (by positivity) lo) hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2/4*4 ≤ n^2 := by omega
    have remR : ((n^2/4:ℕ):ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast rem
    field_simp [hp.ne']
    linarith


theorem parent_main : Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop
    (𝓝 ((3:ℝ)^((1:ℝ)/4))) := asymptotic

/-! ### Lists of positive integers with a given sum -/

/-- All lists of positive integers with sum `s`. -/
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

/-- Summing over the lists with sum `s + 1` by their first part. -/
lemma sum_comps_succ (s : ℕ) (g : List ℕ → ℝ) :
    ∑ l ∈ comps (s + 1), g l =
      ∑ q ∈ Finset.range (s + 1), ∑ l ∈ comps (s - q), g ((q + 1) :: l) := by
  rw [comps_succ, Finset.sum_biUnion]
  · rw [← Fin.sum_univ_eq_sum_range (fun q => ∑ l ∈ comps (s - q), g ((q + 1) :: l))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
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
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]; omega

/-! ### Coefficients of powers of a power series without constant term -/

lemma coeff_pow_eq (f : ℕ → ℝ) (hf : f 0 = 0) (r n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk f) ^ r) =
      ∑ l ∈ comps n, if l.length = r then (l.map f).prod else 0 := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases n with
    | zero => simp [comps]
    | succ s =>
      simp only [Nat.succ_ne_zero, if_false]
      symm
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [mem_comps] at hl
      have : l ≠ [] := by rintro rfl; simp at hl
      simp [List.length_eq_zero_iff, this]
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    simp_rw [ih]
    cases n with
    | zero =>
      simp [comps, hf]
    | succ s =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk f) *
          ∑ l ∈ comps j, if l.length = r then (l.map f).prod else 0),
        Finset.sum_range_succ', sum_comps_succ]
      simp only [PowerSeries.coeff_mk, hf, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [show s + 1 - (q + 1) = s - q by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [List.length_cons, add_left_inj, List.map_cons, List.prod_cons]
      split_ifs <;> simp

/-! ### The terms of the l.g.f. -/

lemma prod_odd (r : ℕ) (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    (l.map (fun k => if k = 0 then (0 : ℝ) else ((2 * k - 1 : ℕ) : ℝ) ^ r)).prod =
      ((oddProduct l : ℕ) : ℝ) ^ r := by
  induction l with
  | nil => simp [oddProduct]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    have e : oddProduct (x :: l) = (2 * x - 1) * oddProduct l := by
      simp [oddProduct]
    rw [List.map_cons, List.prod_cons, this, e, if_neg (by omega)]
    push_cast [mul_pow]
    ring

lemma coeff_lgfTerm (r n : ℕ) :
    PowerSeries.coeff n (lgfTerm (r + 1)) =
      ((r : ℝ) + 1)⁻¹ * ∑ l ∈ comps n,
        if l.length = r + 1 then ((oddProduct l : ℕ) : ℝ) ^ (r + 1) else 0 := by
  rw [lgfTerm, PowerSeries.coeff_smul, smul_eq_mul, oddSeries, coeff_pow_eq _ (by simp)]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [prod_odd _ _ ((mem_comps _ _).1 hl).1]

lemma coeff_lgfTerm_eq_zero (r n : ℕ) (hr : r ∉ Finset.range n) :
    PowerSeries.coeff n (lgfTerm (r + 1)) = 0 := by
  rw [coeff_lgfTerm]
  rw [Finset.mem_range, not_lt] at hr
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl => ?_)
  rw [mem_comps] at hl
  have := length_le_sum l hl.1
  rw [if_neg (by omega)]

open scoped PowerSeries.WithPiTopology

theorem summable_lgf : Summable (fun r : ℕ => lgfTerm (r + 1)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  exact summable_of_ne_finset_zero (s := Finset.range d) fun r hr => coeff_lgfTerm_eq_zero r d hr

lemma sum_blocks (n : ℕ) (g : List ℕ → ℝ) :
    ∑ c : Composition n, g c.blocks = ∑ l ∈ comps n, g l := by
  refine Finset.sum_bij (fun c _ => c.blocks) ?_ ?_ ?_ ?_
  · intro c _
    rw [mem_comps]
    exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · intro a _ b _ h
    exact Composition.ext h
  · intro l hl
    rw [mem_comps] at hl
    exact ⟨⟨l, fun {i} hi => hl.1 i hi, hl.2⟩, Finset.mem_univ _, rfl⟩
  · intro c _
    rfl

theorem lgf_coeff (A : PowerSeries ℝ) (hA : HasSum (fun r : ℕ => lgfTerm (r + 1)) A)
    (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) * PowerSeries.coeff n A = term n := by
  have h1 := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℝ).1 hA n
  have h2 : HasSum (fun r : ℕ => PowerSeries.coeff n (lgfTerm (r + 1)))
      (∑ r ∈ Finset.range n, PowerSeries.coeff n (lgfTerm (r + 1))) :=
    hasSum_sum_of_ne_finset_zero (fun r hr => coeff_lgfTerm_eq_zero r n hr)
  rw [h1.unique h2]
  simp_rw [coeff_lgfTerm]
  rw [term, sum_blocks n (fun l => (n:ℝ)/(l.length:ℝ)*(oddProduct l:ℝ)^l.length),
    Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mem_comps] at hl
  have hlen := length_le_sum l hl.1
  have hpos : 1 ≤ l.length := by
    rcases l with _ | ⟨x, l⟩
    · simp at hl; omega
    · simp
  rw [Finset.sum_eq_single (l.length - 1)]
  · rw [if_pos (by omega)]
    have : ((l.length - 1 : ℕ) : ℝ) + 1 = (l.length : ℝ) := by
      rw [Nat.cast_sub hpos]; ring
    rw [this, show l.length - 1 + 1 = l.length by omega]
    ring
  · intro r _ hr
    rw [if_neg (by omega)]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end A292502c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a292502_c2.main :=
  ⟨A292502c2Proof.parent_main, A292502c2Proof.summable_lgf, A292502c2Proof.lgf_coeff⟩
