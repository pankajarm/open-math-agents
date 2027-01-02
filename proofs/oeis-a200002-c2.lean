import OMAStatements.S_oeis_a200002_c2
import Mathlib

/-!
Proof of the A200002 edition (oeis-a200002-c2).
Part (i): Paul D. Hanna's sequence and Vaclav Kotesovec's limit; the proof below is reused unchanged
from @cjchaffin's merged proof of oeis-a200002 (PR #17726; namespace renamed to A200002c2Proof and its
final theorem renamed to `parent_main`). Its header read: "First proof PR #17726. Statement PR #13303 and
independent argument in desk note #75711. A composition other than the single block uses only smaller
central binomial coefficients."
Parts (ii) and (iii): the coefficient of x^n in exp(L) is the composition sum (namespace ExpComp, new here).
-/
open OMA.S_oeis_a200002_c2 Finset Filter Topology


namespace A200002c2Proof

private abbrev B (n : ℕ) : ℝ := n.centralBinom

private lemma posB (n : ℕ) : 0 < B n := by exact_mod_cast Nat.centralBinom_pos n

private lemma coeff (n : ℕ) : logCoeff n = (B n / 2)^n / n := by
  simp [logCoeff, B, div_pow, div_div]

private noncomputable def weight {n : ℕ} (c : Composition n) :=
  (c.blocks.map logCoeff).prod / (c.length.factorial : ℝ)

private lemma weight_nn {n : ℕ} (c : Composition n) : 0 ≤ weight c := by
  apply div_nonneg _ (by positivity)
  apply List.prod_nonneg
  simpa using fun i (_ : i ∈ c.blocks) => (show 0 ≤ logCoeff i by unfold logCoeff; positivity)

private lemma small {n m : ℕ} (c : Composition n) (h : ∀ i, c.blocksFun i ≤ m) :
    weight c ≤ (B m / 2)^n := by
  unfold weight
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  apply (div_le_self (Finset.prod_nonneg fun i _ => by dsimp [Function.comp_def, logCoeff]; positivity)
    (by exact_mod_cast Nat.factorial_pos c.length)).trans
  conv_rhs => rw [← c.sum_blocksFun, ← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i _; dsimp [Function.comp_def, logCoeff]; positivity
  · intro i _
    rw [Function.comp_apply, coeff]
    apply (div_le_self (by positivity [posB]) (by exact_mod_cast c.one_le_blocksFun i)).trans
    have : B (c.blocksFun i) ≤ B m := by exact_mod_cast Nat.centralBinom_strictMono.monotone (h i)
    gcongr

/-- All compositions other than the single block together contribute at most B(m)^n / 2,
where n = m+1. -/
private lemma remainder {n : ℕ} (hn : n ≠ 0) :
    0 ≤ term n - logCoeff n ∧ term n - logCoeff n ≤ B (n-1)^n / 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  classical
  let s := Composition.single (m+1) (by omega)
  have hs : weight s = logCoeff (m+1) := by simp [s, weight]
  have e := sum_erase_add (s := univ) weight (mem_univ s)
  change _ + weight s = term (m+1) at e
  rw [hs] at e
  rw [← e, add_sub_cancel_right]
  refine ⟨sum_nonneg fun c _ => weight_nn c, ?_⟩
  calc
    _ ≤ ∑ _c ∈ univ.erase s, (B m / 2)^(m+1) := by
      apply sum_le_sum
      intro c hc
      exact small c fun i => Nat.le_of_lt_succ ((Composition.ne_single_iff _).mp (ne_of_mem_erase hc) i)
    _ ≤ ∑ _c : Composition (m+1), (B m / 2)^(m+1) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity [posB])
    _ = _ := by simp [composition_card, div_pow, pow_succ]; field_simp

theorem bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < term n ∧ Real.log 4 - 3 * (Real.log n / n) ≤ Real.log (term n) / (n:ℝ)^2 ∧
    Real.log (term n) / (n:ℝ)^2 ≤ Real.log 4 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hb := posB n
  have hc : 0 < logCoeff n := by rw [coeff]; positivity
  obtain ⟨lo,hi⟩ := remainder (show n ≠ 0 by omega)
  have ht : 0 < term n := by linarith
  have hlow := Real.log_le_log hc (sub_nonneg.mp lo)
  rw [coeff, Real.log_div (by positivity) hp.ne', Real.log_pow,
      Real.log_div hb.ne' (by norm_num)] at hlow
  have bin : (4:ℝ)^n ≤ n * B n := by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le
  have hbin := Real.log_le_log (by positivity) bin
  rw [Real.log_pow, Real.log_mul hp.ne' hb.ne'] at hbin
  have lc : logCoeff n ≤ B n^n / 2 := by
    unfold logCoeff
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  have hm : B (n-1)^n ≤ B n^n := by
    apply pow_le_pow_left₀ (posB _).le
    exact_mod_cast Nat.centralBinom_strictMono.monotone (Nat.sub_le n 1)
  have upper : term n ≤ (4:ℝ)^(n*n) := by
    rw [pow_mul]
    apply le_trans (b := B n^n) (by linarith)
    apply pow_le_pow_left₀ hb.le
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have hu := Real.log_le_log ht upper
  rw [Real.log_pow, Nat.cast_mul] at hu
  refine ⟨ht, ?_, (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by nlinarith)⟩
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  field_simp
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ n by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hbin hp.le, mul_le_mul_of_nonneg_left h2 hp.le,
      mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (Real.log_natCast_nonneg n)]

end A200002c2Proof

theorem A200002c2Proof.parent_main :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 4) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lo : Tendsto (fun n : ℕ => Real.log 4 - 3 * (Real.log n / n)) atTop (𝓝 (Real.log 4)) := by
    simpa [Function.comp_def] using tendsto_const_nhds (x := Real.log 4) |>.sub
      (tendsto_const_nhds (x := (3:ℝ)) |>.mul h)
  have lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    ((eventually_ge_atTop 4).mono fun _ hn => (A200002c2Proof.bounds hn).2.1)
    ((eventually_ge_atTop 4).mono fun _ hn => (A200002c2Proof.bounds hn).2.2)
  have e := Real.continuous_exp.continuousAt.tendsto.comp lim
  rw [Real.exp_log (by norm_num : (0:ℝ) < 4)] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  simp [Real.rpow_def_of_pos (A200002c2Proof.bounds hn).1, div_eq_mul_inv]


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

namespace A200002c2GF
open PowerSeries

lemma coeff_logSeries (k : ℕ) : coeff k logSeries = logCoeff k := by
  rw [logSeries, coeff_mk, logCoeff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega), Nat.centralBinom_eq_two_mul_choose, div_div]

lemma coeff_gf (n : ℕ) : coeff n gf = term n := by
  have h0 : constantCoeff logSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]; simp [logCoeff]
  rw [gf, ExpComp.coeff_exp_subst logSeries h0 n, term]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  exact List.map_congr_left fun k _ => coeff_logSeries k

end A200002c2GF

theorem OMA.solution : type_of% @OMA.S_oeis_a200002_c2.main := by
  have hgf : (fun n : ℕ => (PowerSeries.coeff n gf)^(1/(n:ℝ)^2)) =
      (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) := by
    funext n; rw [A200002c2GF.coeff_gf]
  refine ⟨A200002c2Proof.parent_main, ?_, A200002c2GF.coeff_gf⟩
  rw [hgf]; exact A200002c2Proof.parent_main
