import OMAStatements.S_oeis_a292500_c2
import Mathlib

/-!
Proof of the A292500 edition (oeis-a292500-c2).
Part (i): reused unchanged from @KoaOkano's merged proof of oeis-a292500 (PR #15584), wrapped in the
namespace A292500c2Proof, with its final theorem renamed to `parent_main`.
Parts (ii)-(iv): the coefficients of (P m)^m and of exp(L) as composition sums (namespaces ExpComp and
A292500c2GF, new here).
-/

namespace A292500c2Proof
open OMA.S_oeis_a292500_c2 Filter Topology Finset Real



def q (n : ℕ) := n^2/4

lemma r1 (a b : ℕ) : a*b ≤ q (a+b) :=
  (Nat.le_div_iff_mul_le (by decide)).2 (by nlinarith [sq_nonneg ((a:ℤ)-b)])

lemma r2 (a b : ℕ) : q a + q b ≤ q (a+b) :=
  (Nat.le_div_iff_mul_le (by decide)).2 (by
    unfold q; nlinarith only [Nat.div_mul_le_self (a^2) 4,Nat.div_mul_le_self (b^2) 4,Nat.zero_le (a*b)])

lemma r3 : ∀ k, (2*k-1)*3 ≤ 3^k
  | 0 | 1 => by decide
  | k+2 => by have := r3 (k+1); rw [pow_succ]; omega

lemma r4 (L : List ℕ) : (L.map (2*·-1)).prod * 3^L.length ≤ 3^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, pow_succ, pow_add]
    have := Nat.mul_le_mul (r3 k) ih
    linarith

lemma wu {n : ℕ} (c : Composition n) : weight c ≤ 3^q n := by
  have le := c.length_le
  have P : (c.blocks.map (fun k => 2*k-1)).prod ≤ 3^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=3^c.length) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel le]
    simpa [Composition.blocks_length] using r4 c.blocks
  have R : (n-c.length)*c.length ≤ q n := by
    simpa only [Nat.sub_add_cancel le] using r1 (n-c.length) c.length
  calc
    weight c ≤ (3^(n-c.length))^c.length := Nat.pow_le_pow_left P _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) R

lemma wi (n : ℕ) : ∃ c : Composition n, 3^q n ≤ 3^n*weight c := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> [refine ⟨⟨List.replicate k 2, by simp, by simp [mul_comm]⟩, ?_⟩;
    refine ⟨⟨1::List.replicate k 2, by simp, by simp [mul_comm, add_comm]⟩, ?_⟩] <;>
  simp [weight, Composition.length, ← pow_mul, ← pow_add, q] <;> exact Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)

lemma lN (n : ℕ) : 0 ≤ logCoeff n := sum_nonneg fun _ _ => by positivity

lemma pn (L : List ℕ) : 0 ≤ (L.map logCoeff).prod := List.prod_nonneg (by simp [lN])

lemma lb (n : ℕ) :
    logCoeff n ≤ (2:ℝ)^n*3^q n ∧
    (0<n → (3:ℝ)^q n ≤ (3:ℝ)^(2*n)*logCoeff n) := by
  have up (c : Composition n) : (weight c:ℝ)/c.length ≤ (3:ℝ)^q n := by
    rcases c.length.eq_zero_or_pos with h | h
    · simp [h]
    exact (div_le_self (by positivity) (by exact_mod_cast h)).trans (by exact_mod_cast wu c)
  constructor
  · calc
      logCoeff n ≤ ∑ _c : Composition n, (3:ℝ)^q n := sum_le_sum fun c _ => up c
      _ = (2:ℝ)^(n-1)*3^q n := by simp [composition_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  · intro hn
    obtain ⟨c,hc⟩ := wi n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have sz : (c.length:ℝ) ≤ (3:ℝ)^n := by
      exact_mod_cast c.length_le.trans (Nat.lt_pow_self (by decide)).le
    have sub : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    have W : (weight c:ℝ) ≤ (3:ℝ)^n*logCoeff n := by
      calc
        _ = (c.length:ℝ)*((weight c:ℝ)/c.length) := by field_simp
        _ ≤ _ := mul_le_mul sz sub (by positivity) (by positivity)
    calc
      (3:ℝ)^q n ≤ (3:ℝ)^n*(weight c:ℝ) := by exact_mod_cast hc
      _ ≤ (3:ℝ)^n*((3:ℝ)^n*logCoeff n) := mul_le_mul_of_nonneg_left W (by positivity)
      _ = _ := by rw [two_mul,pow_add]; ring

lemma ob (L : List ℕ) :
    (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*3^q L.sum := by
  induction L with
  | nil => norm_num [q]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ ((2:ℝ)^k*3^q k)*((2:ℝ)^L.sum*3^q L.sum) :=
        mul_le_mul (lb k).1 ih (pn L) (by positivity)
      _ = (2:ℝ)^(k+L.sum)*3^(q k+q L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (r2 k L.sum)) (by positivity)

lemma cb (n : ℕ) (hn : 0<n) :
    (3:ℝ)^q n ≤ (3:ℝ)^(2*n)*term n ∧ term n ≤ (4:ℝ)^n*3^q n ∧ 0 ≤ term n := by
  have o1 : logCoeff n ≤ term n := by
    let c : Composition n := ⟨[n],by simpa using hn,by simp⟩
    have h := single_le_sum (f:=fun d : Composition n =>
      (d.blocks.map logCoeff).prod/(d.length.factorial:ℝ))
      (fun d _ => div_nonneg (pn _) (by positivity)) (mem_univ c)
    simpa [c,Composition.length,term] using h
  refine ⟨((lb n).2 hn).trans (mul_le_mul_of_nonneg_left o1 (by positivity)),?_,?_⟩
  · have h (c : Composition n) : (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ) ≤
        (2:ℝ)^n*3^q n := by
      have fact : (1:ℝ) ≤ c.length.factorial := by exact_mod_cast Nat.factorial_pos c.length
      exact (div_le_self (pn _) fact).trans (by simpa using ob c.blocks)
    calc
      term n ≤ ∑ _c : Composition n, (2:ℝ)^n*3^q n := sum_le_sum fun c _ => h c
      _ = (2:ℝ)^(n-1)*((2:ℝ)^n*3^q n) := by simp [composition_card]
      _ ≤ (2:ℝ)^n*((2:ℝ)^n*3^q n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num
  · exact (lN n).trans o1

theorem parent_main :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have low : Tendsto (fun n : ℕ => (3:ℝ)^((1:ℝ)/4-(1/(n:ℝ))^2-2*(1/(n:ℝ)))) atTop
      (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := ((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub (inv.const_mul 2)
    simpa [Function.comp_def] using
      (continuous_const_rpow (by norm_num : (3:ℝ)≠0)).continuousAt.tendsto.comp e
  have high : Tendsto (fun n : ℕ => (4:ℝ)^(1/(n:ℝ))*3^((1:ℝ)/4)) atTop
      (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by
    have e := (continuous_const_rpow (by norm_num : (4:ℝ)≠0)).continuousAt.tendsto.comp inv
    simpa using e.mul_const ((3:ℝ)^((1:ℝ)/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,_,_⟩ := cb n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have bL : (3:ℝ)^((q n:ℝ)-((2*n:ℕ):ℝ)) ≤ term n := by
      rw [rpow_sub (by norm_num),rpow_natCast,rpow_natCast,div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using lo
    have h := rpow_le_rpow (by positivity) bL (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←rpow_mul (by norm_num : (0:ℝ)≤3)] at h
    apply le_trans _ h
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have rR : (n:ℝ)^2 < ((q n:ℝ)+1)*4 := by exact_mod_cast (by unfold q; omega : n^2 < (q n+1)*4)
    push_cast
    field_simp [hp.ne']
    nlinarith only [rR]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := cb n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [mul_rpow (by positivity) (by positivity),
        ←rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
        ←rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have rR : (q n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast (by unfold q; omega : q n*4 ≤ n^2)
    field_simp [hp.ne']
    linarith


end A292500c2Proof

section ExpCompSec
open PowerSeries Finset


namespace ExpComp

noncomputable def S (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Composition n)).map ⟨Composition.blocks, fun _ _ h => Composition.ext h⟩

lemma mem_S {n : ℕ} {l : List ℕ} : l ∈ S n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  constructor
  · intro h
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp h
    exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_map.mpr ⟨⟨l, fun hx => h1 _ hx, h2⟩, Finset.mem_univ _, rfl⟩

lemma sum_comp_eq {n : ℕ} (F : List ℕ → ℝ) :
    ∑ c : Composition n, F c.blocks = ∑ l ∈ S n, F l := by
  rw [S, Finset.sum_map]; rfl

lemma coeff_pow_eq (P : ℝ⟦X⟧) (hP : constantCoeff P = 0) :
    ∀ m n : ℕ, coeff n (P ^ m) =
      ∑ l ∈ (S n).filter (fun l => l.length = m), (l.map (fun k => coeff k P)).prod
  | 0, n => by
    rw [pow_zero, coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [if_pos rfl, Finset.sum_eq_single_of_mem []]
      · simp
      · simp [mem_S]
      · intro l hl hne
        simp only [Finset.mem_filter, List.length_eq_zero_iff] at hl
        exact absurd hl.2 hne
    · rw [if_neg (by omega), Finset.sum_eq_zero]
      intro l hl
      simp only [Finset.mem_filter, List.length_eq_zero_iff, mem_S] at hl
      obtain ⟨⟨-, hs⟩, rfl⟩ := hl
      simp at hs; omega
  | m + 1, n => by
    rw [pow_succ', coeff_mul]
    simp_rw [coeff_pow_eq P hP m, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.1 :: x.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, l⟩ h1 h2
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, mem_S] at h1 ⊢
      have hi : i ≠ 0 := by
        rintro rfl; apply h2; simp [coeff_zero_eq_constantCoeff_apply, hP]
      obtain ⟨hij, ⟨hpos, hsum⟩, hlen⟩ := h1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hpos x hx
      · simp [hsum]; omega
      · simp [hlen]
    · rintro ⟨⟨i, j⟩, l⟩ h1 _ ⟨⟨i', j'⟩, l'⟩ h1' _ he
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h1 h1'
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have : j = j' := by omega
      subst this
      rfl
    · intro l hl hne
      simp only [Finset.mem_filter, mem_S] at hl
      obtain ⟨⟨hpos, hsum⟩, hlen⟩ := hl
      match l, hpos, hsum, hlen with
      | a :: l, hpos, hsum, hlen =>
        refine ⟨⟨(a, n - a), l⟩, ?_, ?_, rfl⟩
        · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, mem_S]
          simp at hsum hlen
          refine ⟨by omega, ⟨fun x hx => hpos x (List.mem_cons_of_mem _ hx), by omega⟩, hlen⟩
        · simpa using hne
    · rintro ⟨⟨i, j⟩, l⟩ _ _
      simp


lemma length_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: l, h => by
    have := length_le_sum l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp; omega

lemma length_le_of_mem_S {n : ℕ} {l : List ℕ} (h : l ∈ S n) : l.length ≤ n := by
  obtain ⟨h1, h2⟩ := mem_S.mp h
  rw [← h2]; exact length_le_sum l h1

lemma coeff_exp_subst (L : ℝ⟦X⟧) (hL : constantCoeff L = 0) (n : ℕ) :
    coeff n ((exp ℝ).subst L) =
      ∑ c : Composition n, (c.blocks.map (fun k => coeff k L)).prod / (c.length.factorial : ℝ) := by
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero' hL
  rw [coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) ?_]
  · rw [sum_comp_eq (fun l => (l.map (fun k => coeff k L)).prod / (l.length.factorial : ℝ))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range (n + 1))
      (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (length_le_of_mem_S hl)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_pow_eq L hL, coeff_exp, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2]
    simp [div_eq_inv_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    rw [coeff_pow_eq L hL, Finset.sum_eq_zero, smul_zero]
    intro l hl
    have := length_le_of_mem_S (Finset.mem_filter.mp hl).1
    rw [(Finset.mem_filter.mp hl).2] at this
    omega

end ExpComp

end ExpCompSec

namespace A292500c2GF
open OMA.S_oeis_a292500_c2 PowerSeries

lemma P_cc (e : ℕ) : constantCoeff (P e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, P, coeff_mk, if_pos rfl]

lemma prod_P (e : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) →
    (l.map (fun k => coeff k (P e))).prod = (((l.map (fun k => 2 * k - 1)).prod ^ e : ℕ) : ℝ)
  | [], _ => by simp
  | a :: l, h => by
    have ih := prod_P e l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, mul_pow, Nat.cast_mul,
      P, coeff_mk, if_neg (by omega)]
    congr 1
    rw [Nat.cast_pow, Nat.cast_sub (by omega)]
    push_cast; ring

lemma coeff_logSeries (n : ℕ) : coeff n logSeries = logCoeff n := by
  rw [logSeries, coeff_mk]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range n) ?_]
  · have hw : logCoeff n = ∑ l ∈ ExpComp.S n,
        (((l.map (fun k => 2 * k - 1)).prod ^ l.length : ℕ) : ℝ) / (l.length : ℝ) := by
      rw [logCoeff, ← ExpComp.sum_comp_eq]; rfl
    rw [hw, ← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range (n + 1))
      (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (ExpComp.length_le_of_mem_S hl))),
      Finset.sum_range_succ']
    have h0 : ∑ l ∈ ExpComp.S n with l.length = 0,
        (((l.map (fun k => 2 * k - 1)).prod ^ l.length : ℕ) : ℝ) / (l.length : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [(Finset.mem_filter.mp hl).2]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ExpComp.coeff_pow_eq _ (P_cc (m + 1)), Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_filter.mp hl
    rw [hl'.2, prod_P (m + 1) l (ExpComp.mem_S.mp hl'.1).1]
    push_cast; ring
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hmn
    apply hm
    rw [ExpComp.coeff_pow_eq _ (P_cc (m + 1)), Finset.sum_eq_zero, zero_div]
    intro l hl
    have := ExpComp.length_le_of_mem_S (Finset.mem_filter.mp hl).1
    rw [(Finset.mem_filter.mp hl).2] at this
    omega

lemma coeff_gf (n : ℕ) : coeff n gf = term n := by
  have h0 : constantCoeff logSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries, logCoeff]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : c.length = 0 := by have := c.length_le; omega
    rw [hc]; simp
  rw [gf, ExpComp.coeff_exp_subst logSeries h0 n, term]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  exact List.map_congr_left fun k _ => coeff_logSeries k

end A292500c2GF

open OMA.S_oeis_a292500_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a292500_c2.main := by
  have hgf : (fun n : ℕ => (PowerSeries.coeff n gf)^(1/(n:ℝ)^2)) =
      (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) := by
    funext n; rw [A292500c2GF.coeff_gf]
  refine ⟨A292500c2Proof.parent_main, ?_, A292500c2GF.coeff_gf, A292500c2GF.coeff_logSeries⟩
  rw [hgf]; exact A292500c2Proof.parent_main
