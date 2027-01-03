import OMAStatements.S_erdos_671_c2
import Mathlib

/-!
# Proof of Erdős Problem 671 (both questions)

Source: https://www.erdosproblems.com/671
Parent statement on main: statements/erdos-671.lean by @YourFriendPollux (PR #1009, commit 43894f8afc)
Parent proof on main: first solved by @TheWaler (PR #12324, commit 0ae9843357);
  shortened on main by @hafidh561 (PR #154421, commit 6a8da2d6f0)
Corrected edition and Question 2 proof: @pankajarm

## Overview

We construct an explicit triangular array `sortedNodes n` of strictly increasing nodes in `[-1, 1]`
answering Question 2 affirmatively (which immediately implies Question 1 as well):

1. We build a BFS tree with branching factor `B(k) = (k + 2)(k + 1) / 2` at depth `k`, indexing
   all pairs `(i, j)` with `0 ≤ i < j ≤ k + 1`.
2. Expanding node `v` (at depth `k`) uses `B(k)` consecutive node counts `n = nStart v + p`.
   At sub-step `p` (pair `(i_p, j_p)`), the nodes consist of:
   - a close pair `(s_{i_p}, s_{j_p})` drawn from `k + 2` uniformly spaced points near `-1`
     (for even `k`) or near `+1` (for odd `k`);
   - an offset node `e_p = bPos (firstChild v + p) + uSeq v p` calibrated so that
     `|L_1(x)| ∈ [(k + 1) / 16, 32 (k + 1)]` on the subtree of `firstChild v + p`;
   - all other frontier nodes `bPos w` (`w ∈ Ico (v + 1) (firstChild v)`) and all sibling children
     `bPos (firstChild v + q)` (`q ≠ p`), all in `[0, 1/4]`;
   - dummy nodes placed in `(9/16, 5/8)` (even `k`) or `(11/16, 3/4)` (odd `k`).
3. Everywhere divergence: points in the Cantor intersection `⋂_k ⋃_{depth v = k} treeIcc v` hit
   `|L_1(y)| ≥ (k + 1) / 16` at every depth `k`; all other points in `[-1, 1]` stay at positive
   distance from all nodes on one parity of `k`, giving super-exponential blowup of `|L_1(y)|`.
4. Convergence for every continuous `f`: at each depth `k`, pigeonhole on `f(s_0), ..., f(s_{k+1})`
   selects a pair `(i_p, j_p)` with `(k + 1) |f(s_{j_p}) - f(s_{i_p})| ≤ osc(f) → 0`. Following
   these choices defines a branch converging to `x ∈ [0, 1/4]` where `interpPoly (a n) f (x) → f x`.
-/

namespace Erdos671C2

open Filter Polynomial OMA.S_erdos_671_c2
open scoped Topology Classical

/-! ### Part 1: Elementary Lagrange basis, product perturbation, and pigeonhole lemmas -/

lemma lagrange_eval {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (lagrangeBasis a i).eval x = ∏ j ∈ Finset.univ.erase i, (x - a j) / (a i - a j) := by
  simp only [lagrangeBasis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, inv_mul_eq_div]

lemma lagrange_self {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (i : Fin n) :
    (lagrangeBasis a i).eval (a i) = 1 := by
  rw [lagrange_eval]
  apply Finset.prod_eq_one
  intro j hj
  exact div_self (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (ha h).symm))

lemma lagrange_other {n : ℕ} {a : Fin n → ℝ} {i k : Fin n} (hik : i ≠ k) :
    (lagrangeBasis a i).eval (a k) = 0 := by
  rw [lagrange_eval]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)
  simp

lemma lagrange_deg {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    (lagrangeBasis a i).natDegree ≤ n - 1 := by
  unfold lagrangeBasis
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ j ∈ Finset.univ.erase i,
        (Polynomial.C (a i - a j)⁻¹ * (Polynomial.X - Polynomial.C (a j))).natDegree
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        apply Finset.sum_le_sum; intro j _
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X]
    _ = n - 1 := by simp

lemma lagrange_sum_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : Function.Injective a) (x : ℝ) :
    ∑ i : Fin n, (lagrangeBasis a i).eval x = 1 := by
  let P : Polynomial ℝ := (∑ i : Fin n, lagrangeBasis a i) - 1
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ n - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_sum_le _ _)
        (Finset.sup_le fun i _ => lagrange_deg a i)
    have hsub : (Finset.univ.image a).val ⊆ P.roots := by
      intro r hr
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one]
      rw [Finset.sum_eq_single k]
      · rw [lagrange_self ha k, sub_self]
      · intro i _ hik; exact lagrange_other hik
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hcard : n ≤ P.roots.card := by
      have h1 : (Finset.univ.image a).card = n := by
        rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
      rw [← h1]
      exact Multiset.card_le_card (Multiset.le_iff_subset (Finset.univ.image a).nodup |>.mpr hsub)
    have hroots := Polynomial.card_roots' P
    omega
  have hev := congrArg (Polynomial.eval x) hP0
  simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one,
    Polynomial.eval_zero, sub_eq_zero] at hev
  exact hev

lemma lagrange_comp_equiv {n : ℕ} (a : Fin n → ℝ) (e : Fin n ≃ Fin n) (i : Fin n) :
    lagrangeBasis (a ∘ e) i = lagrangeBasis a (e i) := by
  unfold lagrangeBasis
  refine Finset.prod_equiv e ?_ ?_
  · intro j; simp [e.injective.eq_iff]
  · intro j _; rfl

lemma lebesgue_comp_equiv {n : ℕ} (a : Fin n → ℝ) (e : Fin n ≃ Fin n) (x : ℝ) :
    lebesgueFun (a ∘ e) x = lebesgueFun a x := by
  unfold lebesgueFun
  simp_rw [lagrange_comp_equiv]
  exact Equiv.sum_comp e (fun j => |(lagrangeBasis a j).eval x|)

lemma interp_comp_equiv {n : ℕ} (a : Fin n → ℝ) (e : Fin n ≃ Fin n) (f : ℝ → ℝ) :
    interpPoly (a ∘ e) f = interpPoly a f := by
  unfold interpPoly
  simp_rw [lagrange_comp_equiv, Function.comp_apply]
  exact Equiv.sum_comp e (fun j => Polynomial.C (f (a j)) * lagrangeBasis a j)

lemma prod_sub_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (C δ : ℝ) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (huv : ∀ i ∈ s, |u i| ≤ C ∧ |v i| ≤ C ∧ |u i - v i| ≤ δ) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ (s.card : ℝ) * C ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have ha := huv a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, |u i| ≤ C ∧ |v i| ≤ C ∧ |u i - v i| ≤ δ :=
      fun i hi => huv i (Finset.mem_insert_of_mem hi)
    have hprod_v : |∏ i ∈ t, v i| ≤ C ^ t.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ t, |v i| ≤ ∏ _i ∈ t, C := Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            (fun i hi => (ht i hi).2.1)
        _ = C ^ t.card := Finset.prod_const C
    have hsplit : u a * ∏ i ∈ t, u i - v a * ∏ i ∈ t, v i =
        (u a - v a) * ∏ i ∈ t, v i + u a * (∏ i ∈ t, u i - ∏ i ∈ t, v i) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((u a - v a) * ∏ i ∈ t, v i) (u a * (∏ i ∈ t, u i - ∏ i ∈ t, v i))
    rw [abs_mul, abs_mul] at h1
    have h2 : |u a - v a| * |∏ i ∈ t, v i| ≤ δ * C ^ t.card :=
      mul_le_mul ha.2.2 hprod_v (abs_nonneg _) hδ
    have h3 : |u a| * |∏ i ∈ t, u i - ∏ i ∈ t, v i| ≤ C * ((t.card : ℝ) * C ^ t.card * δ) :=
      mul_le_mul ha.1 (ih ht) (abs_nonneg _) (by linarith)
    have hCt : C ^ t.card ≤ C ^ (t.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hC
    push_cast
    calc |(u a - v a) * ∏ i ∈ t, v i + u a * (∏ i ∈ t, u i - ∏ i ∈ t, v i)|
      _ ≤ |u a - v a| * |∏ i ∈ t, v i| + |u a| * |∏ i ∈ t, u i - ∏ i ∈ t, v i| := h1
      _ ≤ δ * C ^ t.card + C * ((t.card : ℝ) * C ^ t.card * δ) := add_le_add h2 h3
      _ = C ^ t.card * δ + (t.card : ℝ) * C ^ (t.card + 1) * δ := by rw [pow_succ]; ring
      _ ≤ C ^ (t.card + 1) * δ + (t.card : ℝ) * C ^ (t.card + 1) * δ := by
          nlinarith [mul_le_mul_of_nonneg_right hCt hδ]
      _ = ((t.card : ℝ) + 1) * C ^ (t.card + 1) * δ := by ring

lemma one_sub_pow_ge_half {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hge : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by
    have : 1 / (2 * (m : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbern := one_add_mul_le_pow hge m
  have heq : 1 + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp; ring
  have hsub : 1 + -(1 / (2 * (m : ℝ))) = 1 - 1 / (2 * (m : ℝ)) := by ring
  rw [heq, hsub] at hbern
  exact hbern

lemma one_add_pow_le_two {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (2 * (m : ℝ))) ^ m ≤ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + 1 / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (2 * (m : ℝ)))]
  have h2 : (1 + 1 / (2 * (m : ℝ))) ^ m ≤ Real.exp (1 / (2 * (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  rw [← Real.exp_nat_mul] at h2
  have heq : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
  rw [heq] at h2
  have hexp_sq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  exact le_trans h2 hexp_le

/-- Pigeonhole principle for `k + 1` real numbers: two distinct indices have gap at most
`(max - min) / k`. -/
lemma pigeonhole_fin {k : ℕ} (hk : 1 ≤ k) (y : Fin (k + 1) → ℝ) :
    ∃ i j : Fin (k + 1), i < j ∧
      |y j - y i| ≤ (Finset.univ.sup' Finset.univ_nonempty y -
                     Finset.univ.inf' Finset.univ_nonempty y) / (k : ℝ) := by
  set e := Tuple.sort y
  set z : Fin (k + 1) → ℝ := y ∘ e
  have hz_mono : Monotone z := Tuple.monotone_sort y
  have hsum_aux : ∀ (m : ℕ) (w : Fin (m + 1) → ℝ),
      ∑ t : Fin m, (w t.succ - w t.castSucc) = w (Fin.last m) - w 0 := by
    intro m
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun t => w t.castSucc)
      have h2 : ∑ i : Fin m, (w i.castSucc.succ - w i.castSucc.castSucc) =
          w (Fin.last m).castSucc - w 0 := by
        simpa [Fin.castSucc_succ] using h1
      rw [h2]
      have h3 : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have h4 : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
      rw [h3]; ring
  have hsum : ∑ t : Fin k, (z t.succ - z t.castSucc) = z (Fin.last k) - z 0 := hsum_aux k z
  have hsup : z (Fin.last k) ≤ Finset.univ.sup' Finset.univ_nonempty y :=
    Finset.le_sup' y (Finset.mem_univ (e (Fin.last k)))
  have hinf : Finset.univ.inf' Finset.univ_nonempty y ≤ z 0 :=
    Finset.inf'_le y (Finset.mem_univ (e 0))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hex : ∃ t : Fin k, z t.succ - z t.castSucc ≤
      (Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y) / (k : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _t : Fin k,
        ((Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y) / (k : ℝ)) <
        ∑ t : Fin k, (z t.succ - z t.castSucc) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun t _ => hall t)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne', hsum] at hlt
    linarith
  obtain ⟨t, ht⟩ := hex
  have hne : e t.castSucc ≠ e t.succ := by
    intro h; have := e.injective h; simp [Fin.ext_iff] at this
  have hnn : 0 ≤ z t.succ - z t.castSucc := sub_nonneg.mpr (hz_mono (Fin.castSucc_le_succ t))
  have habs : |y (e t.succ) - y (e t.castSucc)| ≤
      (Finset.univ.sup' Finset.univ_nonempty y - Finset.univ.inf' Finset.univ_nonempty y) / (k : ℝ) := by
    change |z t.succ - z t.castSucc| ≤ _
    rwa [abs_of_nonneg hnn]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨e t.castSucc, e t.succ, hlt, habs⟩
  · exact ⟨e t.succ, e t.castSucc, hgt, by rwa [abs_sub_comm]⟩

/-- General bound on `|L_j(x)|` for `j ≠ i₀` when `x` is close to `a i₀`. -/
lemma lagrange_other_near_node {n : ℕ} {a : Fin n → ℝ} {i₀ j : Fin n} (hij : j ≠ i₀)
    {x g δ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hδ : 0 ≤ δ)
    (ha_Icc : ∀ l, a l ∈ Set.Icc (-1 : ℝ) 1) (hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1)
    (hgap : ∀ l, l ≠ j → g ≤ |a j - a l|) (hnear : |x - a i₀| ≤ δ) :
    |(lagrangeBasis a j).eval x| ≤ δ * (2 / g) ^ n := by
  rw [lagrange_eval, Finset.abs_prod]
  have hi₀_mem : i₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi₀_mem]
  have h1 : |(x - a i₀) / (a j - a i₀)| ≤ δ / g := by
    rw [abs_div]
    exact div_le_div₀ hδ hnear hg (hgap i₀ hij.symm)
  have h2 : ∏ l ∈ (Finset.univ.erase j).erase i₀, |(x - a l) / (a j - a l)| ≤ (2 / g) ^ (n - 2) := by
    have hcard : ((Finset.univ.erase j).erase i₀).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi₀_mem, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    calc ∏ l ∈ (Finset.univ.erase j).erase i₀, |(x - a l) / (a j - a l)|
      _ ≤ ∏ _l ∈ (Finset.univ.erase j).erase i₀, (2 / g) := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro l hl
          have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
          rw [abs_div]
          have hnum : |x - a l| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith [(ha_Icc l).1, (ha_Icc l).2, hx_Icc.1, hx_Icc.2]
          exact div_le_div₀ (by positivity) hnum hg (hgap l hlj)
      _ = (2 / g) ^ (n - 2) := by rw [Finset.prod_const, hcard]
  have h2g1 : (1 : ℝ) ≤ 2 / g := by rw [one_le_div hg]; linarith
  have hn2 : 2 ≤ n := by
    have := Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at this
    omega
  calc |(x - a i₀) / (a j - a i₀)| * ∏ l ∈ (Finset.univ.erase j).erase i₀, |(x - a l) / (a j - a l)|
    _ ≤ (δ / g) * (2 / g) ^ (n - 2) := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ ≤ δ * (2 / g) * (2 / g) ^ (n - 2) := by
        have hdg : δ / g ≤ δ * (2 / g) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          nlinarith [mul_nonneg hδ (inv_nonneg.mpr hg.le)]
        exact mul_le_mul_of_nonneg_right hdg (by positivity)
    _ = δ * (2 / g) ^ (n - 1) := by
        rw [mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
    _ ≤ δ * (2 / g) ^ n := by
        apply mul_le_mul_of_nonneg_left _ hδ
        exact pow_le_pow_right₀ h2g1 (by omega)

/-! ### Part 2: General BFS tree combinatorics -/

/-- Branching factor at depth `k`: `C(k + 2, 2) = (k + 2)(k + 1) / 2`. -/
def B (k : ℕ) : ℕ := (k + 2) * (k + 1) / 2

lemma B_pos (k : ℕ) : 1 ≤ B k := by
  unfold B
  have h1 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
  omega

/-- The `Finset` of pairs `(i, j)` with `0 ≤ i < j ≤ k + 1`. -/
def pairFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun q => q.1 < q.2)

lemma card_pairFinset (k : ℕ) : (pairFinset k).card = B k := by
  unfold pairFinset B
  have h1 : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun q => q.1 < q.2)).card =
      ∑ j ∈ Finset.range (k + 2), j := by
    have hbij : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun q => q.1 < q.2)) =
        (Finset.range (k + 2)).biUnion (fun j => (Finset.range j).image (fun i => (i, j))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨b, hb, a, hab, rfl, rfl⟩
      · rintro ⟨j', hj', i', hi', rfl, rfl⟩; exact ⟨⟨lt_trans hi' hj', hj'⟩, hi'⟩
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_image] at hq1 hq2
      rcases hq1 with ⟨i₁, _, rfl⟩; rcases hq2 with ⟨i₂, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  rw [h1]
  have h2 := Finset.sum_range_id (k + 2)
  have h3 : (k + 2) * (k + 2 - 1) / 2 = (k + 2) * (k + 1) / 2 := by congr 1
  omega

noncomputable def pairAt (k : ℕ) (p : Fin (B k)) : ℕ × ℕ :=
  ((pairFinset k).equivFin.symm (p.cast (card_pairFinset k).symm)).1

noncomputable def pairI (k : ℕ) (p : Fin (B k)) : ℕ := (pairAt k p).1
noncomputable def pairJ (k : ℕ) (p : Fin (B k)) : ℕ := (pairAt k p).2

lemma pairI_lt_pairJ (k : ℕ) (p : Fin (B k)) : pairI k p < pairJ k p := by
  have h := ((pairFinset k).equivFin.symm (p.cast (card_pairFinset k).symm)).2
  simp only [pairFinset, Finset.mem_filter] at h
  exact h.2

lemma pairJ_le (k : ℕ) (p : Fin (B k)) : pairJ k p ≤ k + 1 := by
  have h := ((pairFinset k).equivFin.symm (p.cast (card_pairFinset k).symm)).2
  simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  exact Nat.lt_succ_iff.mp h.1.2

lemma exists_pair_eq (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ k + 1) :
    ∃ p : Fin (B k), pairI k p = i ∧ pairJ k p = j := by
  have hmem : (i, j) ∈ pairFinset k := by
    simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hij⟩
  set q := (pairFinset k).equivFin ⟨(i, j), hmem⟩
  refine ⟨q.cast (card_pairFinset k), ?_, ?_⟩
  · simp [pairI, pairAt, q]
  · simp [pairJ, pairAt, q]

/-- Number of nodes at depth `d`. -/
def L : ℕ → ℕ
  | 0 => 1
  | d + 1 => L d * B d

/-- Index of the first node at depth `d`. -/
def S : ℕ → ℕ
  | 0 => 0
  | d + 1 => S d + L d

lemma L_pos (d : ℕ) : 1 ≤ L d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [L]
    exact Nat.mul_pos ih (B_pos d)

lemma S_strictMono : StrictMono S :=
  strictMono_nat_of_lt_succ fun d => by simp only [S]; have := L_pos d; omega

lemma le_S (d : ℕ) : d ≤ S d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => simp only [S]; have := L_pos d; omega

/-- Depth of node `v` in the BFS tree. -/
noncomputable def depth (v : ℕ) : ℕ :=
  Nat.find (⟨v, lt_of_le_of_lt (le_S v) (S_strictMono (Nat.lt_succ_self v))⟩ : ∃ d, v < S (d + 1))

lemma depth_spec (v : ℕ) : S (depth v) ≤ v ∧ v < S (depth v + 1) := by
  have hlt : v < S (depth v + 1) := Nat.find_spec (⟨v, lt_of_le_of_lt (le_S v) (S_strictMono (Nat.lt_succ_self v))⟩ : ∃ d, v < S (d + 1))
  refine ⟨?_, hlt⟩
  cases hd : depth v with
  | zero => simp [S]
  | succ d =>
    have hmin := Nat.find_min (⟨v, lt_of_le_of_lt (le_S v) (S_strictMono (Nat.lt_succ_self v))⟩ : ∃ d, v < S (d + 1)) (m := d) (by change d < depth v; omega)
    omega

lemma depth_eq_iff {v d : ℕ} : depth v = d ↔ S d ≤ v ∧ v < S (d + 1) := by
  constructor
  · rintro rfl; exact depth_spec v
  · rintro ⟨h1, h2⟩
    have ⟨h3, h4⟩ := depth_spec v
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : S (depth v + 1) ≤ S d := S_strictMono.monotone (by omega)
      omega
    · have : S (d + 1) ≤ S (depth v) := S_strictMono.monotone (by omega)
      omega

lemma depth_mono : Monotone depth := by
  intro u v huv
  by_contra hgt
  rw [not_le] at hgt
  have h1 := (depth_spec u).1
  have h2 := (depth_spec v).2
  have h3 : S (depth v + 1) ≤ S (depth u) := S_strictMono.monotone (by omega)
  omega

/-- Index of the first child of node `v`. -/
noncomputable def firstChild : ℕ → ℕ
  | 0 => 1
  | v + 1 => firstChild v + B (depth v)

lemma firstChild_strictMono : StrictMono firstChild :=
  strictMono_nat_of_lt_succ fun v => by simp only [firstChild]; have := B_pos (depth v); omega

lemma lt_firstChild (v : ℕ) : v < firstChild v := by
  induction v with
  | zero => simp [firstChild]
  | succ v ih => simp only [firstChild]; have := B_pos (depth v); omega

lemma firstChild_add (v m : ℕ) :
    firstChild (v + m) = firstChild v + ∑ j ∈ Finset.range m, B (depth (v + j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, firstChild, ih, Finset.sum_range_succ, add_assoc]

lemma firstChild_S (d : ℕ) : firstChild (S d) = S (d + 1) := by
  induction d with
  | zero => simp [S, L, firstChild]
  | succ d ih =>
    simp only [S] at ih ⊢
    rw [firstChild_add, ih]
    have hsum : ∑ j ∈ Finset.range (L d), B (depth (S d + j)) = L d * B d := by
      have hcongr : ∑ j ∈ Finset.range (L d), B (depth (S d + j)) = ∑ _j ∈ Finset.range (L d), B d := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [(depth_eq_iff (d := d)).mpr ⟨by omega, by simp only [S]; omega⟩]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum]; rfl

lemma depth_child (v : ℕ) (p : Fin (B (depth v))) :
    depth (firstChild v + p) = depth v + 1 := by
  rw [depth_eq_iff]
  have ⟨h1, h2⟩ := depth_spec v
  constructor
  · calc S (depth v + 1) = firstChild (S (depth v)) := (firstChild_S _).symm
      _ ≤ firstChild v := firstChild_strictMono.monotone h1
      _ ≤ firstChild v + p := by omega
  · calc firstChild v + p < firstChild v + B (depth v) := by omega
      _ = firstChild (v + 1) := rfl
      _ ≤ firstChild (S (depth v + 1)) := firstChild_strictMono.monotone (by omega)
      _ = S (depth v + 2) := firstChild_S _

lemma B_le_add_five (v : ℕ) : B (depth v) ≤ v + 5 := by
  have hS := (depth_spec v).1
  suffices h : ∀ d, B d ≤ S d + 5 by exact le_trans (h (depth v)) (by omega)
  have hL : ∀ d, 3 ≤ d → B (d + 1) ≤ L d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      have hL3 : L 3 = 18 := by decide
      have hB4 : B (3 + 1) = 15 := by decide
      omega
    | succ d hd ih =>
      simp only [L]
      have hB2 : B (d + 2) ≤ 2 * B (d + 1) := by
        unfold B
        have h1 : (d + 2 + 2) * (d + 2 + 1) + 2 ≤ 2 * ((d + 1 + 2) * (d + 1 + 1)) := by nlinarith
        omega
      have hBd : 2 ≤ B d := by
        unfold B
        have : 4 ≤ (d + 2) * (d + 1) := by nlinarith
        omega
      calc B (d + 2) ≤ 2 * B (d + 1) := hB2
        _ ≤ B d * B (d + 1) := Nat.mul_le_mul_right _ hBd
        _ = B (d + 1) * B d := Nat.mul_comm _ _
        _ ≤ L d * B d := Nat.mul_le_mul_right _ ih
  intro d
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | d' + 4 =>
    have h1 : B (d' + 4) ≤ L (d' + 3) := hL (d' + 3) (by omega)
    have h2 : L (d' + 3) ≤ S (d' + 4) := by simp only [S]; omega
    omega

/-- First `n` assigned to expanding node `v`. -/
noncomputable def nStart (v : ℕ) : ℕ := firstChild v + 6

lemma nStart_zero : nStart 0 = 7 := by simp [nStart, firstChild]

lemma nStart_succ (v : ℕ) : nStart (v + 1) = nStart v + B (depth v) := by
  simp only [nStart, firstChild]; omega

lemma nStart_strictMono : StrictMono nStart :=
  strictMono_nat_of_lt_succ fun v => by rw [nStart_succ]; have := B_pos (depth v); omega

lemma nStart_ge_needed (v : ℕ) : (firstChild v - v) + B (depth v) + 1 ≤ nStart v := by
  have h1 := B_le_add_five v
  have h2 := lt_firstChild v
  unfold nStart
  omega

/-- Every `u ≥ 1` has a unique parent `v < u` and child index `p : Fin (B (depth v))`. -/
lemma exists_parent {u : ℕ} (hu : 1 ≤ u) :
    ∃ v : ℕ, ∃ p : Fin (B (depth v)), u = firstChild v + p := by
  have hex : ∃ v, u < firstChild (v + 1) := ⟨u, lt_trans (lt_firstChild u) (firstChild_strictMono (Nat.lt_succ_self u))⟩
  set v := Nat.find hex
  have hlt : u < firstChild (v + 1) := Nat.find_spec hex
  have hge : firstChild v ≤ u := by
    cases hv : v with
    | zero => simp [firstChild]; omega
    | succ v' =>
      have hmin := Nat.find_min hex (m := v') (by omega)
      omega
  rw [firstChild] at hlt
  exact ⟨v, ⟨u - firstChild v, by omega⟩, by dsimp only; omega⟩

lemma parent_unique {v₁ v₂ : ℕ} {p₁ : Fin (B (depth v₁))} {p₂ : Fin (B (depth v₂))}
    (h : firstChild v₁ + p₁ = firstChild v₂ + p₂) : v₁ = v₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : firstChild (v₁ + 1) ≤ firstChild v₂ := firstChild_strictMono.monotone (by omega)
    rw [firstChild] at this; omega
  · have : firstChild (v₂ + 1) ≤ firstChild v₁ := firstChild_strictMono.monotone (by omega)
    rw [firstChild] at this; omega

/-- Every `n ≥ 7` decomposes uniquely as `nStart v + p` with `p : Fin (B (depth v))`. -/
lemma exists_nDecomp {n : ℕ} (hn : 7 ≤ n) :
    ∃ v : ℕ, ∃ p : Fin (B (depth v)), n = nStart v + p := by
  obtain ⟨v, p, hp⟩ := exists_parent (u := n - 6) (by omega)
  refine ⟨v, p, ?_⟩
  unfold nStart; omega

/-! ### Part 3: Tree node positions and inductive parameters -/

/-- Parent node index of `u` (0 for `u = 0`). -/
noncomputable def parent (u : ℕ) : ℕ :=
  if hu : 1 ≤ u then (exists_parent hu).choose else 0

lemma parent_lt {u : ℕ} (hu : 1 ≤ u) : parent u < u := by
  unfold parent; rw [dif_pos hu]
  have hspec := (exists_parent hu).choose_spec
  rcases hspec with ⟨p, hp⟩
  have hlt := lt_firstChild (exists_parent hu).choose
  omega

lemma parent_eq_of_child (v : ℕ) (p : Fin (B (depth v))) :
    parent (firstChild v + p) = v := by
  have hu : 1 ≤ firstChild v + p := by have := lt_firstChild v; omega
  unfold parent; rw [dif_pos hu]
  rcases (exists_parent hu).choose_spec with ⟨q, hq⟩
  exact parent_unique hq.symm

/-- Child offset of `u` under `parent u` (0 for `u = 0`). -/
noncomputable def childOff (u : ℕ) : ℕ := u - firstChild (parent u)

lemma childOff_eq_of_child (v : ℕ) (p : Fin (B (depth v))) :
    childOff (firstChild v + p) = p.val := by
  unfold childOff
  rw [parent_eq_of_child]
  omega

lemma childOff_lt_B {u : ℕ} (hu : 1 ≤ u) : childOff u < B (depth (parent u)) := by
  obtain ⟨v, p, rfl⟩ := exists_parent hu
  rw [parent_eq_of_child, childOff_eq_of_child]
  exact p.isLt

lemma eq_firstChild_parent_add_childOff {u : ℕ} (hu : 1 ≤ u) :
    u = firstChild (parent u) + childOff u := by
  obtain ⟨v, p, rfl⟩ := exists_parent hu
  rw [parent_eq_of_child, childOff_eq_of_child]

/-- Tree node positions `bPosFrom s u`, depending only on `s k` for `k < u`. -/
noncomputable def bPosFrom (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | u + 1 =>
    have _ : parent (u + 1) < u + 1 := parent_lt (by omega)
    bPosFrom s (parent (u + 1)) + (childOff (u + 1) : ℝ) * s (parent (u + 1))
termination_by u => u

lemma bPosFrom_zero (s : ℕ → ℝ) : bPosFrom s 0 = 0 := by rw [bPosFrom]

lemma bPosFrom_child (s : ℕ → ℝ) (v : ℕ) (p : Fin (B (depth v))) :
    bPosFrom s (firstChild v + p) = bPosFrom s v + (p.val : ℝ) * s v := by
  have hu : 1 ≤ firstChild v + p := by have := lt_firstChild v; omega
  obtain ⟨u, hu_eq⟩ : ∃ u, firstChild v + p = u + 1 := ⟨firstChild v + p - 1, by omega⟩
  rw [hu_eq, bPosFrom, ← hu_eq, parent_eq_of_child, childOff_eq_of_child]

lemma bPosFrom_congr {s₁ s₂ : ℕ → ℝ} {v : ℕ} (h : ∀ k < v, s₁ k = s₂ k) :
    ∀ u < firstChild v, bPosFrom s₁ u = bPosFrom s₂ u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    cases u with
    | zero => rw [bPosFrom_zero, bPosFrom_zero]
    | succ u' =>
      obtain ⟨w, p, hwp⟩ := exists_parent (u := u' + 1) (by omega)
      have hw_lt : w < v := by
        by_contra hge
        have : firstChild v ≤ firstChild w := firstChild_strictMono.monotone (by omega)
        omega
      have hw_lt_u : w < u' + 1 := by have := lt_firstChild w; omega
      have hw_lt_fc : w < firstChild v := lt_trans hw_lt (lt_firstChild v)
      rw [hwp, bPosFrom_child, bPosFrom_child, ih w hw_lt_u hw_lt_fc, h w hw_lt]

/-- Base point for the close-pair cluster at depth `k`: `-1` if `k` is even, `1` if `k` is odd. -/
def basePt (k : ℕ) : ℝ := if k % 2 = 0 then -1 else 1

/-- Dummy node position `r` (out of `d`) at depth `k`: in `(9/16, 5/8)` if `k` even,
`(11/16, 3/4)` if `k` odd. -/
noncomputable def dummyPos (k d r : ℕ) : ℝ :=
  (if k % 2 = 0 then (9 : ℝ) / 16 else 11 / 16) + ((r : ℝ) + 1) / (16 * ((d : ℝ) + 2))

/-- Static node `idx` (for `3 ≤ idx.val`) at step `(v, p)` given step-width sequence `s`. -/
noncomputable def wNode (s : ℕ → ℝ) (v : ℕ) (p : Fin (B (depth v)))
    (idx : Fin (nStart v + p)) : ℝ :=
  let Fv := firstChild v - v
  let Bv := B (depth v)
  let d := (nStart v + p.val) - (Fv + Bv + 1)
  if idx.val < Fv + 2 then
    bPosFrom s (v + 1 + (idx.val - 3))
  else if idx.val < Fv + Bv + 1 then
    let r := idx.val - (Fv + 2)
    let q := if r < p.val then r else r + 1
    bPosFrom s (firstChild v + q)
  else
    dummyPos (depth v) d (idx.val - (Fv + Bv + 1))

/-- Product factor `P_{v, p}` computed from `s` (depends only on `s u` for `u ≤ v`). -/
noncomputable def PValFrom (s : ℕ → ℝ) (v : ℕ) (p : Fin (B (depth v))) : ℝ :=
  ∏ idx ∈ (Finset.univ : Finset (Fin (nStart v + p))).filter (fun i => 3 ≤ i.val),
    (|bPosFrom s (firstChild v + p) - wNode s v p idx| /
      |basePt (depth v) - wNode s v p idx|)

/-- Minimum static gap bound at step `v`. -/
noncomputable def gapWFrom (sv : ℝ) (v : ℕ) : ℝ :=
  min sv (1 / (16 * (((nStart v + B (depth v) : ℕ) : ℝ) + 2)))

private structure Params where
  s : ℕ → ℝ
  τ : ℕ → ℝ
  δ : ℕ → ℝ
  ρ : ℕ → ℝ

noncomputable def stepParams (v : ℕ) (st : Params) : Params :=
  let k := depth v
  let Bv := B k
  let nMax := nStart v + Bv
  let g : ℝ := if v = 0 then 1 / 4 else st.s (v - 1)
  let sPrev : ℝ := if v = 0 then 1 / 4 else st.ρ (v - 1) / (4 * (Bv : ℝ))
  let sGap : ℝ := g / (16 * (Bv : ℝ) * (nMax : ℝ))
  let sDecay : ℝ := if v = 0 then 1 / 8 else st.s (v - 1) / (4 * (Bv : ℝ))
  let sv : ℝ := min (1 / (8 * (Bv : ℝ))) (min sPrev (min sGap sDecay))
  let s' : ℕ → ℝ := Function.update st.s v sv
  let gw : ℝ := gapWFrom sv v
  let τv : ℝ := min (gw / (8 * (nMax : ℝ)))
    (1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gw) ^ nMax))
  let hBne : (Finset.univ : Finset (Fin Bv)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos k⟩⟩
  let Pmin : ℝ := Finset.univ.inf' hBne (fun p => PValFrom s' v p)
  let δu : ℝ := τv * Pmin / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
  let δbase : ℝ := 1 / (16 * ((k + 1 : ℕ) : ℝ) * (nMax : ℝ))
  let δdiv : ℝ := 1 / (((k + 1 : ℕ) : ℝ) * ((nMax + 1 : ℕ) : ℝ) ^ nMax)
  let δv : ℝ := min δu (min δbase δdiv)
  let uOf : Fin Bv → ℝ := fun p =>
    ((k + 1 : ℕ) : ℝ) * ((pairJ k p - pairI k p : ℕ) : ℝ) * δv / PValFrom s' v p
  let uMin : ℝ := Finset.univ.inf' hBne uOf
  let gAll : ℝ := min (min gw uMin) δv
  let ρPrev : ℝ := if v = 0 then 1 else st.ρ (v - 1)
  let ρu : ℝ := uMin / (8 * (nMax : ℝ))
  let ρerr : ℝ := 1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gAll) ^ nMax)
  let ρv : ℝ := min ρPrev (min ρu ρerr)
  { s := s'
    τ := Function.update st.τ v τv
    δ := Function.update st.δ v δv
    ρ := Function.update st.ρ v ρv }

noncomputable def paramState : ℕ → Params
  | 0 => { s := fun _ => 1, τ := fun _ => 1, δ := fun _ => 1, ρ := fun _ => 1 }
  | v + 1 => stepParams v (paramState v)

noncomputable def sSeq (v : ℕ) : ℝ := (paramState (v + 1)).s v
noncomputable def τSeq (v : ℕ) : ℝ := (paramState (v + 1)).τ v
noncomputable def δSeq (v : ℕ) : ℝ := (paramState (v + 1)).δ v
noncomputable def ρSeq (v : ℕ) : ℝ := (paramState (v + 1)).ρ v
noncomputable def bPos (u : ℕ) : ℝ := bPosFrom sSeq u
noncomputable def gSeq (v : ℕ) : ℝ := if v = 0 then 1 / 4 else sSeq (v - 1)
noncomputable def gapW (v : ℕ) : ℝ := gapWFrom (sSeq v) v
noncomputable def PVal (v : ℕ) (p : Fin (B (depth v))) : ℝ := PValFrom sSeq v p
noncomputable def PminSeq (v : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩) (fun p => PVal v p)
noncomputable def uSeq (v : ℕ) (p : Fin (B (depth v))) : ℝ :=
  ((depth v + 1 : ℕ) : ℝ) * ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v / PVal v p
noncomputable def uMinSeq (v : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩) (fun p => uSeq v p)
noncomputable def gapAll (v : ℕ) : ℝ := min (min (gapW v) (uMinSeq v)) (δSeq v)

lemma paramState_s_stable {k v : ℕ} (hk : k < v) : (paramState v).s k = sSeq k := by
  induction v with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm; rfl
    · simp only [paramState, stepParams]
      rw [Function.update_of_ne hkm]
      exact ih (by omega)

lemma paramState_ρ_stable {k v : ℕ} (hk : k < v) : (paramState v).ρ k = ρSeq k := by
  induction v with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm; rfl
    · simp only [paramState, stepParams]
      rw [Function.update_of_ne hkm]
      exact ih (by omega)

lemma sSeq_eq (v : ℕ) :
    sSeq v = min (1 / (8 * (B (depth v) : ℝ)))
      (min (if v = 0 then 1 / 4 else ρSeq (v - 1) / (4 * (B (depth v) : ℝ)))
        (min (gSeq v / (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
          (if v = 0 then 1 / 8 else sSeq (v - 1) / (4 * (B (depth v) : ℝ))))) := by
  conv_lhs => unfold sSeq; simp only [paramState, stepParams, Function.update_self]
  have h1 : (if v = 0 then (1 : ℝ) / 4 else (paramState v).ρ (v - 1) / (4 * (B (depth v) : ℝ))) =
      (if v = 0 then 1 / 4 else ρSeq (v - 1) / (4 * (B (depth v) : ℝ))) := by
    split_ifs with h0
    · rfl
    · rw [paramState_ρ_stable (by omega)]
  have h2 : (if v = 0 then (1 : ℝ) / 4 else (paramState v).s (v - 1)) = gSeq v := by
    unfold gSeq; split_ifs with h0
    · rfl
    · exact paramState_s_stable (by omega)
  have h3 : (if v = 0 then (1 : ℝ) / 8 else (paramState v).s (v - 1) / (4 * (B (depth v) : ℝ))) =
      (if v = 0 then 1 / 8 else sSeq (v - 1) / (4 * (B (depth v) : ℝ))) := by
    split_ifs with h0
    · rfl
    · rw [paramState_s_stable (by omega)]
  rw [h1, h2, h3]

lemma PValFrom_update_eq (v : ℕ) (p : Fin (B (depth v))) :
    PValFrom (Function.update (paramState v).s v (sSeq v)) v p = PVal v p := by
  have hcongr : ∀ k < v + 1, Function.update (paramState v).s v (sSeq v) k = sSeq k := by
    intro k hk
    by_cases hkv : k = v
    · subst hkv; simp
    · rw [Function.update_of_ne hkv]; exact paramState_s_stable (by omega)
  have hb : ∀ u < firstChild (v + 1),
      bPosFrom (Function.update (paramState v).s v (sSeq v)) u = bPosFrom sSeq u :=
    bPosFrom_congr hcongr
  unfold PVal PValFrom
  apply Finset.prod_congr rfl
  intro idx hidx
  have hp_lt : firstChild v + p.val < firstChild (v + 1) := by rw [firstChild]; omega
  rw [hb _ hp_lt]
  have hw : wNode (Function.update (paramState v).s v (sSeq v)) v p idx = wNode sSeq v p idx := by
    have hidx3 : 3 ≤ idx.val := (Finset.mem_filter.mp hidx).2
    have hltfc := lt_firstChild v
    unfold wNode
    dsimp only
    split_ifs with h1 h2 h3
    · apply hb
      have : v + 1 + (idx.val - 3) < firstChild v := by omega
      exact lt_trans this (firstChild_strictMono (Nat.lt_succ_self v))
    · apply hb; rw [firstChild]; omega
    · apply hb; rw [firstChild]; omega
    · rfl
  rw [hw]

lemma τSeq_eq (v : ℕ) :
    τSeq v = min (gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)))
      (1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
        (4 / gapW v) ^ (nStart v + B (depth v)))) := by
  unfold τSeq
  simp only [paramState, stepParams, Function.update_self]
  have hs : min (1 / (8 * (B (depth v) : ℝ)))
      (min (if v = 0 then (1 : ℝ) / 4 else (paramState v).ρ (v - 1) / (4 * (B (depth v) : ℝ)))
        (min ((if v = 0 then (1 : ℝ) / 4 else (paramState v).s (v - 1)) /
            (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
          (if v = 0 then (1 : ℝ) / 8 else (paramState v).s (v - 1) / (4 * (B (depth v) : ℝ))))) = sSeq v := by
    unfold sSeq; simp only [paramState, stepParams, Function.update_self]
  rw [hs]; rfl

lemma δSeq_eq (v : ℕ) :
    δSeq v = min (τSeq v * PminSeq v / (((depth v + 1 : ℕ) : ℝ) * ((depth v + 1 : ℕ) : ℝ)))
      (min (1 / (16 * ((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
        (1 / (((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) ^ (nStart v + B (depth v))))) := by
  unfold δSeq
  simp only [paramState, stepParams, Function.update_self]
  have hs : min (1 / (8 * (B (depth v) : ℝ)))
      (min (if v = 0 then (1 : ℝ) / 4 else (paramState v).ρ (v - 1) / (4 * (B (depth v) : ℝ)))
        (min ((if v = 0 then (1 : ℝ) / 4 else (paramState v).s (v - 1)) /
            (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
          (if v = 0 then (1 : ℝ) / 8 else (paramState v).s (v - 1) / (4 * (B (depth v) : ℝ))))) = sSeq v := by
    unfold sSeq; simp only [paramState, stepParams, Function.update_self]
  have hτ : min (gapWFrom (sSeq v) v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)))
      (1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
        (4 / gapWFrom (sSeq v) v) ^ (nStart v + B (depth v)))) = τSeq v := by
    rw [τSeq_eq]; rfl
  have hP : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩)
      (fun p => PValFrom (Function.update (paramState v).s v (sSeq v)) v p) = PminSeq v := by
    unfold PminSeq
    congr 1; ext p; exact PValFrom_update_eq v p
  rw [hs, hτ, hP]

lemma ρSeq_eq (v : ℕ) :
    ρSeq v = min (if v = 0 then 1 else ρSeq (v - 1))
      (min (uMinSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)))
        (1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
          (4 / gapAll v) ^ (nStart v + B (depth v))))) := by
  conv_lhs => unfold ρSeq; simp only [paramState, stepParams, Function.update_self]
  have hs : min (1 / (8 * (B (depth v) : ℝ)))
      (min (if v = 0 then (1 : ℝ) / 4 else (paramState v).ρ (v - 1) / (4 * (B (depth v) : ℝ)))
        (min ((if v = 0 then (1 : ℝ) / 4 else (paramState v).s (v - 1)) /
            (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
          (if v = 0 then (1 : ℝ) / 8 else (paramState v).s (v - 1) / (4 * (B (depth v) : ℝ))))) = sSeq v := by
    unfold sSeq; simp only [paramState, stepParams, Function.update_self]
  have hδ : (paramState (v + 1)).δ v = δSeq v := rfl
  have hρprev : (if v = 0 then (1 : ℝ) else (paramState v).ρ (v - 1)) =
      (if v = 0 then 1 else ρSeq (v - 1)) := by
    split_ifs with h0
    · rfl
    · exact paramState_ρ_stable (by omega)
  have hP : ∀ p, PValFrom (Function.update (paramState v).s v (sSeq v)) v p = PVal v p :=
    PValFrom_update_eq v
  have hδ_match : min (min (gapWFrom (sSeq v) v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)))
        (1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
          (4 / gapWFrom (sSeq v) v) ^ (nStart v + B (depth v)))) *
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩)
          (fun p => PValFrom (Function.update (paramState v).s v (sSeq v)) v p) /
        (((depth v + 1 : ℕ) : ℝ) * ((depth v + 1 : ℕ) : ℝ)))
      (min (1 / (16 * ((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)))
        (1 / (((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) ^ (nStart v + B (depth v))))) = δSeq v := by
    rw [δSeq_eq]; congr 1
    have hτ : min (gapWFrom (sSeq v) v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)))
        (1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
          (4 / gapWFrom (sSeq v) v) ^ (nStart v + B (depth v)))) = τSeq v := by rw [τSeq_eq]; rfl
    have hPm : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩)
        (fun p => PValFrom (Function.update (paramState v).s v (sSeq v)) v p) = PminSeq v := by
      unfold PminSeq; congr 1; ext p; exact hP p
    rw [hτ, hPm]
  rw [hs, hρprev, hδ_match]
  have huMin : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, B_pos (depth v)⟩⟩)
      (fun p => ((depth v + 1 : ℕ) : ℝ) * ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v /
        PValFrom (Function.update (paramState v).s v (sSeq v)) v p) = uMinSeq v := by
    unfold uMinSeq uSeq; congr 1; ext p; rw [hP p]
  rw [huMin]; rfl

/-! ### Part 4: Inductive positivity, separation, and raw node array -/

lemma bPos_zero : bPos 0 = 0 := bPosFrom_zero sSeq

lemma bPos_child (v : ℕ) (p : Fin (B (depth v))) :
    bPos (firstChild v + p) = bPos v + (p.val : ℝ) * sSeq v :=
  bPosFrom_child sSeq v p

lemma dummyPos_mem (k d r : ℕ) (hr : r < d) :
    (k % 2 = 0 → dummyPos k d r ∈ Set.Ioo ((9 : ℝ) / 16) (5 / 8)) ∧
    (k % 2 ≠ 0 → dummyPos k d r ∈ Set.Ioo ((11 : ℝ) / 16) (3 / 4)) := by
  have hd_pos : (0 : ℝ) < 16 * ((d : ℝ) + 2) := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (r : ℝ) + 1 < (d : ℝ) + 2 := by exact_mod_cast (by omega : r + 1 < d + 2)
  have hfrac_pos : 0 < ((r : ℝ) + 1) / (16 * ((d : ℝ) + 2)) := div_pos hr1 hd_pos
  have hfrac_lt : ((r : ℝ) + 1) / (16 * ((d : ℝ) + 2)) < 1 / 16 := by
    rw [div_lt_div_iff₀ hd_pos (by norm_num)]
    linarith
  unfold dummyPos
  constructor
  · intro hk; rw [if_pos hk]; exact ⟨by linarith, by linarith⟩
  · intro hk; rw [if_neg hk]; exact ⟨by linarith, by linarith⟩

lemma dummyPos_sep (k d r₁ r₂ : ℕ) (hne : r₁ ≠ r₂) :
    1 / (16 * ((d : ℝ) + 2)) ≤ |dummyPos k d r₁ - dummyPos k d r₂| := by
  unfold dummyPos
  have hd_pos : (0 : ℝ) < 16 * ((d : ℝ) + 2) := by positivity
  have hsub : ((if k % 2 = 0 then (9 : ℝ) / 16 else 11 / 16) + ((r₁ : ℝ) + 1) / (16 * ((d : ℝ) + 2))) -
      ((if k % 2 = 0 then (9 : ℝ) / 16 else 11 / 16) + ((r₂ : ℝ) + 1) / (16 * ((d : ℝ) + 2))) =
      ((r₁ : ℝ) - (r₂ : ℝ)) / (16 * ((d : ℝ) + 2)) := by ring
  rw [hsub, abs_div, abs_of_pos hd_pos]
  apply div_le_div_of_nonneg_right _ hd_pos.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

lemma bPos_le_sum {v : ℕ} (hpos : ∀ k < v, 0 < sSeq k) :
    ∀ u < firstChild v, 0 ≤ bPos u ∧ bPos u ≤ ∑ k ∈ Finset.range v, (B (depth k) : ℝ) * sSeq k := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    cases u with
    | zero =>
      rw [bPos_zero]
      exact ⟨le_rfl, Finset.sum_nonneg fun k hk =>
        mul_nonneg (Nat.cast_nonneg _) (hpos k (Finset.mem_range.mp hk)).le⟩
    | succ u' =>
      obtain ⟨w, p, hwp⟩ := exists_parent (u := u' + 1) (by omega)
      have hw_lt_v : w < v := by
        by_contra hge
        have : firstChild v ≤ firstChild w := firstChild_strictMono.monotone (by omega)
        omega
      have hw_lt_u : w < u' + 1 := by have := lt_firstChild w; omega
      have hw_lt_fc : w < firstChild v := lt_trans hw_lt_v (lt_firstChild v)
      obtain ⟨hnn_w, _⟩ := ih w hw_lt_u hw_lt_fc
      have hnn : 0 ≤ bPos (u' + 1) := by
        rw [hwp, bPos_child]
        exact add_nonneg hnn_w (mul_nonneg (Nat.cast_nonneg _) (hpos w hw_lt_v).le)
      have hanc2 : ∀ m < firstChild v, ∀ N, m < firstChild N → N ≤ v →
          bPos m ≤ ∑ k ∈ Finset.range N, (B (depth k) : ℝ) * sSeq k := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro hm N hmN hNv
          cases m with
          | zero =>
            rw [bPos_zero]
            exact Finset.sum_nonneg fun k hk =>
              mul_nonneg (Nat.cast_nonneg _) (hpos k (lt_of_lt_of_le (Finset.mem_range.mp hk) hNv)).le
          | succ m' =>
            obtain ⟨q, r, hqr⟩ := exists_parent (u := m' + 1) (by omega)
            have hq_lt_N : q < N := by
              by_contra hge
              have : firstChild N ≤ firstChild q := firstChild_strictMono.monotone (by omega)
              omega
            have hq_lt_m : q < m' + 1 := by have := lt_firstChild q; omega
            have h1 := ihm q hq_lt_m (lt_trans (lt_of_lt_of_le hq_lt_N hNv) (lt_firstChild v)) q (lt_firstChild q) (by omega)
            have h2 : (r.val : ℝ) * sSeq q ≤ (B (depth q) : ℝ) * sSeq q :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast r.isLt.le) (hpos q (lt_of_lt_of_le hq_lt_N hNv)).le
            have hsub : Finset.range q ⊆ (Finset.range N).erase q := by
              intro x hx; simp only [Finset.mem_erase, Finset.mem_range] at hx ⊢; omega
            have hmem : q ∈ Finset.range N := Finset.mem_range.mpr hq_lt_N
            have h3 : ∑ k ∈ Finset.range q, (B (depth k) : ℝ) * sSeq k + (B (depth q) : ℝ) * sSeq q ≤
                ∑ k ∈ Finset.range N, (B (depth k) : ℝ) * sSeq k := by
              rw [← Finset.add_sum_erase _ _ hmem, add_comm]
              exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ =>
                mul_nonneg (Nat.cast_nonneg _) (hpos k (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)) hNv)).le) _
            rw [hqr, bPos_child]; linarith
      exact ⟨hnn, hanc2 (u' + 1) hu v hu le_rfl⟩

lemma geom_sum_quarter (v : ℕ) (f : ℕ → ℝ) (h0 : f 0 ≤ 1 / 8)
    (hstep : ∀ k, 1 ≤ k → k < v → f k ≤ f (k - 1) / 4) :
    ∑ k ∈ Finset.range v, f k ≤ 1 / 4 := by
  have hle : ∀ k < v, f k ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h1 := hstep (k + 1) (by omega) hk
      have h2 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [pow_succ]; linarith
  have hsum : ∑ k ∈ Finset.range v, ((1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 4 : ℝ) ^ v := by positivity
    have heq : ((1 / 4 : ℝ) ^ v - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ v) := by ring
    linarith
  calc ∑ k ∈ Finset.range v, f k
    _ ≤ ∑ k ∈ Finset.range v, (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k :=
        Finset.sum_le_sum fun k hk => hle k (Finset.mem_range.mp hk)
    _ = (1 / 8 : ℝ) * ∑ k ∈ Finset.range v, (1 / 4 : ℝ) ^ k := (Finset.mul_sum ..).symm
    _ ≤ (1 / 8 : ℝ) * (4 / 3) := by linarith
    _ ≤ 1 / 4 := by norm_num

/-- Main inductive invariant for all parameters up to `v`. -/
lemma params_inv : ∀ v : ℕ,
    (∀ k < v, 0 < sSeq k ∧ 0 < τSeq k ∧ 0 < δSeq k ∧ 0 < ρSeq k) ∧
    (∀ k < v, (B (depth k) : ℝ) * sSeq k ≤ 1 / 8) ∧
    (∀ k, 1 ≤ k → k < v → (B (depth k) : ℝ) * sSeq k ≤ sSeq (k - 1) / 4) ∧
    (∀ u ∈ Finset.Ico v (firstChild v), 0 ≤ bPos u ∧ bPos u ≤ 1 / 4) ∧
    (∀ i ∈ Finset.Ico v (firstChild v), ∀ j ∈ Finset.Ico v (firstChild v),
      i ≠ j → gSeq v ≤ |bPos i - bPos j|) := by
  intro v
  induction v with
  | zero =>
    refine ⟨fun k h => by omega, fun k h => by omega, fun k _ h => by omega, ?_, ?_⟩
    · intro u hu
      have : u = 0 := by simp [firstChild] at hu; omega
      subst this; rw [bPos_zero]; norm_num
    · intro i hi j hj hij
      simp [firstChild] at hi hj; omega
  | succ v ih =>
    obtain ⟨hpos_prev, hle18_prev, hdec_prev, hb_prev, hsep_prev⟩ := ih
    have hg_pos : 0 < gSeq v := by
      unfold gSeq; split_ifs with h0
      · norm_num
      · exact (hpos_prev (v - 1) (by omega)).1
    have hB_pos : (0 : ℝ) < (B (depth v) : ℝ) := by exact_mod_cast (by have := B_pos (depth v); omega : 0 < B (depth v))
    have hB_ge1 : (1 : ℝ) ≤ (B (depth v) : ℝ) := by exact_mod_cast B_pos (depth v)
    have hnMax_pos : (0 : ℝ) < ((nStart v + B (depth v) : ℕ) : ℝ) := by
      have : 1 ≤ nStart v := by unfold nStart; omega
      exact_mod_cast (by omega : 0 < nStart v + B (depth v))
    have hs_pos : 0 < sSeq v := by
      rw [sSeq_eq v]
      refine lt_min (by positivity) (lt_min ?_ (lt_min (by positivity) ?_))
      · split_ifs with h0
        · norm_num
        · exact div_pos (hpos_prev (v - 1) (by omega)).2.2.2 (by positivity)
      · split_ifs with h0
        · norm_num
        · exact div_pos (hpos_prev (v - 1) (by omega)).1 (by positivity)
    have hBs_le18 : (B (depth v) : ℝ) * sSeq v ≤ 1 / 8 := by
      have h1 : sSeq v ≤ 1 / (8 * (B (depth v) : ℝ)) := by rw [sSeq_eq v]; exact min_le_left _ _
      calc (B (depth v) : ℝ) * sSeq v ≤ (B (depth v) : ℝ) * (1 / (8 * (B (depth v) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = 1 / 8 := by field_simp
    have hBs_dec : 1 ≤ v → (B (depth v) : ℝ) * sSeq v ≤ sSeq (v - 1) / 4 := by
      intro hv1
      have h1 : sSeq v ≤ sSeq (v - 1) / (4 * (B (depth v) : ℝ)) := by
        have h : sSeq v ≤ (if v = 0 then (1 : ℝ) / 8 else sSeq (v - 1) / (4 * (B (depth v) : ℝ))) := by
          rw [sSeq_eq v]
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        rwa [if_neg (by omega)] at h
      calc (B (depth v) : ℝ) * sSeq v ≤ (B (depth v) : ℝ) * (sSeq (v - 1) / (4 * (B (depth v) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = sSeq (v - 1) / 4 := by field_simp
    have hBs_gap : (B (depth v) : ℝ) * sSeq v ≤ gSeq v / 2 := by
      have h1 : sSeq v ≤ gSeq v / (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
        rw [sSeq_eq v]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
        have : 1 ≤ nStart v := by unfold nStart; omega
        exact_mod_cast (by omega : 1 ≤ nStart v + B (depth v))
      calc (B (depth v) : ℝ) * sSeq v
        _ ≤ (B (depth v) : ℝ) * (gSeq v / (16 * (B (depth v) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = gSeq v / (16 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by field_simp
        _ ≤ gSeq v / 2 := by
            apply div_le_div_of_nonneg_left hg_pos.le (by norm_num) (by linarith)
    have hs_le_g2 : sSeq v ≤ gSeq v / 2 := by nlinarith
    have hpos_all_s : ∀ k < v + 1, 0 < sSeq k := fun k hk => by
      by_cases hkv : k = v
      · subst hkv; exact hs_pos
      · exact (hpos_prev k (by omega)).1
    have hle18_all : ∀ k < v + 1, (B (depth k) : ℝ) * sSeq k ≤ 1 / 8 := fun k hk => by
      by_cases hkv : k = v
      · subst hkv; exact hBs_le18
      · exact hle18_prev k (by omega)
    have hdec_all : ∀ k, 1 ≤ k → k < v + 1 → (B (depth k) : ℝ) * sSeq k ≤ sSeq (k - 1) / 4 := fun k hk1 hkv => by
      by_cases heq : k = v
      · subst heq; exact hBs_dec hk1
      · exact hdec_prev k hk1 (by omega)
    -- Bound bPos u ∈ [0, 1/4] for all u < firstChild (v + 1)
    have hb_all : ∀ u < firstChild (v + 1), 0 ≤ bPos u ∧ bPos u ≤ 1 / 4 := by
      intro u hu
      obtain ⟨hnn, hsum⟩ := bPos_le_sum hpos_all_s u hu
      refine ⟨hnn, le_trans hsum ?_⟩
      apply geom_sum_quarter (v + 1) (fun k => (B (depth k) : ℝ) * sSeq k)
      · exact hle18_all 0 (by omega)
      · intro k hk1 hkv
        have h1 := hdec_all k hk1 hkv
        have hB1 : (1 : ℝ) ≤ (B (depth (k - 1)) : ℝ) := by exact_mod_cast B_pos (depth (k - 1))
        have hs1 : 0 < sSeq (k - 1) := hpos_all_s (k - 1) (by omega)
        nlinarith
    -- Frontier separation for Ico (v + 1) (firstChild (v + 1)) with gap gSeq (v + 1) = sSeq v
    have hsep_next : ∀ i ∈ Finset.Ico (v + 1) (firstChild (v + 1)),
        ∀ j ∈ Finset.Ico (v + 1) (firstChild (v + 1)), i ≠ j → gSeq (v + 1) ≤ |bPos i - bPos j| := by
      have hg_next : gSeq (v + 1) = sSeq v := by simp [gSeq]
      rw [hg_next]
      intro i hi j hj hij
      rw [Finset.mem_Ico] at hi hj
      by_cases hi_old : i < firstChild v <;> by_cases hj_old : j < firstChild v
      · have h1 := hsep_prev i (Finset.mem_Ico.mpr ⟨by omega, hi_old⟩)
            j (Finset.mem_Ico.mpr ⟨by omega, hj_old⟩) hij
        linarith
      · -- i old, j child of v
        have hj_p : j - firstChild v < B (depth v) := by rw [firstChild] at hj; omega
        set pj : Fin (B (depth v)) := ⟨j - firstChild v, hj_p⟩
        have hj_eq : j = firstChild v + pj := by dsimp [pj]; omega
        rw [hj_eq, bPos_child]
        have h1 := hsep_prev i (Finset.mem_Ico.mpr ⟨by omega, hi_old⟩)
            v (Finset.mem_Ico.mpr ⟨le_rfl, lt_firstChild v⟩) (by omega)
        have h2 : (pj.val : ℝ) * sSeq v ≤ (B (depth v) : ℝ) * sSeq v :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast pj.isLt.le) hs_pos.le
        have htri : |bPos i - bPos v| - |(pj.val : ℝ) * sSeq v| ≤ |bPos i - (bPos v + (pj.val : ℝ) * sSeq v)| := by
          have := abs_sub_abs_le_abs_sub (bPos i - bPos v) ((pj.val : ℝ) * sSeq v)
          simpa [sub_sub] using this
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs_pos.le)] at htri
        linarith
      · -- i child of v, j old
        have hi_p : i - firstChild v < B (depth v) := by rw [firstChild] at hi; omega
        set pi : Fin (B (depth v)) := ⟨i - firstChild v, hi_p⟩
        have hi_eq : i = firstChild v + pi := by dsimp [pi]; omega
        rw [hi_eq, bPos_child, abs_sub_comm]
        have h1 := hsep_prev j (Finset.mem_Ico.mpr ⟨by omega, hj_old⟩)
            v (Finset.mem_Ico.mpr ⟨le_rfl, lt_firstChild v⟩) (by omega)
        have h2 : (pi.val : ℝ) * sSeq v ≤ (B (depth v) : ℝ) * sSeq v :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast pi.isLt.le) hs_pos.le
        have htri : |bPos j - bPos v| - |(pi.val : ℝ) * sSeq v| ≤ |bPos j - (bPos v + (pi.val : ℝ) * sSeq v)| := by
          have := abs_sub_abs_le_abs_sub (bPos j - bPos v) ((pi.val : ℝ) * sSeq v)
          simpa [sub_sub] using this
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs_pos.le)] at htri
        linarith
      · -- both children of v
        have hi_p : i - firstChild v < B (depth v) := by rw [firstChild] at hi; omega
        have hj_p : j - firstChild v < B (depth v) := by rw [firstChild] at hj; omega
        set pi : Fin (B (depth v)) := ⟨i - firstChild v, hi_p⟩
        set pj : Fin (B (depth v)) := ⟨j - firstChild v, hj_p⟩
        have hi_eq : i = firstChild v + pi := by dsimp [pi]; omega
        have hj_eq : j = firstChild v + pj := by dsimp [pj]; omega
        rw [hi_eq, hj_eq, bPos_child, bPos_child]
        have hsub : (bPos v + (pi.val : ℝ) * sSeq v) - (bPos v + (pj.val : ℝ) * sSeq v) =
            ((pi.val : ℝ) - (pj.val : ℝ)) * sSeq v := by ring
        rw [hsub, abs_mul, abs_of_pos hs_pos]
        have hpne : pi.val ≠ pj.val := by intro h; exact hij (by omega)
        have hge1 : (1 : ℝ) ≤ |(pi.val : ℝ) - (pj.val : ℝ)| := by
          rcases lt_or_gt_of_ne hpne with hlt | hgt
          · have : (pi.val : ℝ) + 1 ≤ (pj.val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (pj.val : ℝ) + 1 ≤ (pi.val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        nlinarith
    -- Now prove positivity of gapW v, τSeq v, PVal v p, PminSeq v, δSeq v, uSeq v p, uMinSeq v, gapAll v, ρSeq v!
    have hgw_pos : 0 < gapW v := by
      unfold gapW gapWFrom; exact lt_min hs_pos (by positivity)
    have hτ_pos : 0 < τSeq v := by
      rw [τSeq_eq v]; exact lt_min (by positivity) (by positivity)
    have hP_pos : ∀ p : Fin (B (depth v)), 0 < PVal v p := by
      intro p
      unfold PVal PValFrom
      apply Finset.prod_pos
      intro idx hidx
      have hidx3 : 3 ≤ idx.val := (Finset.mem_filter.mp hidx).2
      have hltfc := lt_firstChild v
      have hp_lt : firstChild v + p.val < firstChild (v + 1) := by rw [firstChild]; omega
      have hbp := hb_all (firstChild v + p.val) hp_lt
      have hnum_pos : 0 < |bPosFrom sSeq (firstChild v + p) - wNode sSeq v p idx| := by
        change 0 < |bPos (firstChild v + p) - wNode sSeq v p idx|
        unfold wNode; dsimp only
        split_ifs with h1 h2 h3
        · have hu_mem : v + 1 + (idx.val - 3) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico]; have := firstChild_strictMono (Nat.lt_succ_self v); omega
          have hp_mem : firstChild v + p.val ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico]; omega
          have hsep := hsep_next _ hp_mem _ hu_mem (by omega)
          have : gSeq (v + 1) = sSeq v := by simp [gSeq]
          change 0 < |bPos (firstChild v + p.val) - bPos (v + 1 + (idx.val - 3))|
          linarith
        · have hu_mem : firstChild v + (idx.val - (firstChild v - v + 2)) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico, firstChild]; omega
          have hp_mem : firstChild v + p.val ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico]; omega
          have hsep := hsep_next _ hp_mem _ hu_mem (by omega)
          have : gSeq (v + 1) = sSeq v := by simp [gSeq]
          change 0 < |bPos (firstChild v + p.val) - bPos (firstChild v + (idx.val - (firstChild v - v + 2)))|
          linarith
        · have hu_mem : firstChild v + (idx.val - (firstChild v - v + 2) + 1) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico, firstChild]; omega
          have hp_mem : firstChild v + p.val ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
            rw [Finset.mem_Ico]; omega
          have hsep := hsep_next _ hp_mem _ hu_mem (by omega)
          have : gSeq (v + 1) = sSeq v := by simp [gSeq]
          change 0 < |bPos (firstChild v + p.val) - bPos (firstChild v + (idx.val - (firstChild v - v + 2) + 1))|
          linarith
        · have hd := dummyPos_mem (depth v) (nStart v + p.val - (firstChild v - v + B (depth v) + 1))
            (idx.val - (firstChild v - v + B (depth v) + 1)) (by omega)
          by_cases hk : depth v % 2 = 0
          · have hdm := hd.1 hk
            rw [abs_of_neg (by linarith [hbp.2, hdm.1])]; linarith [hbp.2, hdm.1]
          · have hdm := hd.2 hk
            rw [abs_of_neg (by linarith [hbp.2, hdm.1])]; linarith [hbp.2, hdm.1]
      have hden_pos : 0 < |basePt (depth v) - wNode sSeq v p idx| := by
        have hw_Icc : wNode sSeq v p idx ∈ Set.Icc (0 : ℝ) (3 / 4) := by
          unfold wNode; dsimp only
          split_ifs with h1 h2 h3
          · have hb := hb_all (v + 1 + (idx.val - 3)) (lt_trans (by omega) (firstChild_strictMono (Nat.lt_succ_self v)))
            change bPos (v + 1 + (idx.val - 3)) ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
          · have hb := hb_all (firstChild v + (idx.val - (firstChild v - v + 2))) (by rw [firstChild]; omega)
            change bPos (firstChild v + (idx.val - (firstChild v - v + 2))) ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
          · have hb := hb_all (firstChild v + (idx.val - (firstChild v - v + 2) + 1)) (by rw [firstChild]; omega)
            change bPos (firstChild v + (idx.val - (firstChild v - v + 2) + 1)) ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
          · have hd := dummyPos_mem (depth v) (nStart v + p.val - (firstChild v - v + B (depth v) + 1))
              (idx.val - (firstChild v - v + B (depth v) + 1)) (by omega)
            by_cases hk : depth v % 2 = 0
            · have hdm := hd.1 hk; exact ⟨by linarith [hdm.1], by linarith [hdm.2]⟩
            · have hdm := hd.2 hk; exact ⟨by linarith [hdm.1], by linarith [hdm.2]⟩
        unfold basePt; split_ifs
        · rw [abs_of_neg (by linarith [hw_Icc.1])]; linarith [hw_Icc.1]
        · rw [abs_of_pos (by linarith [hw_Icc.2])]; linarith [hw_Icc.2]
      exact div_pos hnum_pos hden_pos
    have hPm_pos : 0 < PminSeq v := by
      unfold PminSeq; rw [Finset.lt_inf'_iff]; intro p _; exact hP_pos p
    have hδ_pos : 0 < δSeq v := by
      rw [δSeq_eq v]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hu_pos : ∀ p : Fin (B (depth v)), 0 < uSeq v p := by
      intro p; unfold uSeq
      have hij : 0 < pairJ (depth v) p - pairI (depth v) p := by
        have := pairI_lt_pairJ (depth v) p; omega
      have hP := hP_pos p
      positivity
    have huMin_pos : 0 < uMinSeq v := by
      unfold uMinSeq; rw [Finset.lt_inf'_iff]; intro p _; exact hu_pos p
    have hgAll_pos : 0 < gapAll v := by
      unfold gapAll; exact lt_min (lt_min hgw_pos huMin_pos) hδ_pos
    have hρ_pos : 0 < ρSeq v := by
      rw [ρSeq_eq v]
      refine lt_min ?_ (lt_min (by positivity) (by positivity))
      split_ifs with h0
      · norm_num
      · exact (hpos_prev (v - 1) (by omega)).2.2.2
    refine ⟨?_, hle18_all, hdec_all, fun u hu => hb_all u (Finset.mem_Ico.mp hu).2, hsep_next⟩
    intro k hk
    by_cases hkv : k = v
    · subst hkv; exact ⟨hs_pos, hτ_pos, hδ_pos, hρ_pos⟩
    · exact hpos_prev k (by omega)

lemma sSeq_pos (v : ℕ) : 0 < sSeq v := ((params_inv (v + 1)).1 v (Nat.lt_succ_self v)).1
lemma τSeq_pos (v : ℕ) : 0 < τSeq v := ((params_inv (v + 1)).1 v (Nat.lt_succ_self v)).2.1
lemma δSeq_pos (v : ℕ) : 0 < δSeq v := ((params_inv (v + 1)).1 v (Nat.lt_succ_self v)).2.2.1
lemma ρSeq_pos (v : ℕ) : 0 < ρSeq v := ((params_inv (v + 1)).1 v (Nat.lt_succ_self v)).2.2.2

lemma gSeq_pos (v : ℕ) : 0 < gSeq v := by
  unfold gSeq; split_ifs with h0
  · norm_num
  · exact sSeq_pos (v - 1)

lemma gapW_pos (v : ℕ) : 0 < gapW v := by
  unfold gapW gapWFrom; exact lt_min (sSeq_pos v) (by positivity)

lemma gapW_le_one (v : ℕ) : gapW v ≤ 1 := by
  unfold gapW gapWFrom
  refine le_trans (min_le_right _ _) ?_
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

lemma bPos_mem_Icc (u : ℕ) : bPos u ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hu : u ∈ Finset.Ico u (firstChild u) := Finset.mem_Ico.mpr ⟨le_rfl, lt_firstChild u⟩
  exact (params_inv u).2.2.2.1 u hu

lemma frontier_sep (v : ℕ) :
    ∀ i ∈ Finset.Ico v (firstChild v), ∀ j ∈ Finset.Ico v (firstChild v),
      i ≠ j → gSeq v ≤ |bPos i - bPos j| :=
  (params_inv v).2.2.2.2

lemma frontier_sep_succ (v : ℕ) :
    ∀ i ∈ Finset.Ico (v + 1) (firstChild (v + 1)),
      ∀ j ∈ Finset.Ico (v + 1) (firstChild (v + 1)),
      i ≠ j → sSeq v ≤ |bPos i - bPos j| := by
  have h := frontier_sep (v + 1)
  simp only [gSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
  exact h

lemma ρSeq_antitone : Antitone ρSeq := by
  apply antitone_nat_of_succ_le
  intro v
  rw [ρSeq_eq (v + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  exact min_le_left _ _

lemma B_mul_sSeq_le_ρ_quarter {v : ℕ} (hv : 1 ≤ v) :
    (B (depth v) : ℝ) * sSeq v ≤ ρSeq (v - 1) / 4 := by
  have hB_pos : (0 : ℝ) < (B (depth v) : ℝ) := by exact_mod_cast (by have := B_pos (depth v); omega : 0 < B (depth v))
  have h1 : sSeq v ≤ ρSeq (v - 1) / (4 * (B (depth v) : ℝ)) := by
    have h : sSeq v ≤ (if v = 0 then (1 : ℝ) / 4 else ρSeq (v - 1) / (4 * (B (depth v) : ℝ))) := by
      rw [sSeq_eq v]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    rwa [if_neg (by omega)] at h
  calc (B (depth v) : ℝ) * sSeq v ≤ (B (depth v) : ℝ) * (ρSeq (v - 1) / (4 * (B (depth v) : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hB_pos.le
    _ = ρSeq (v - 1) / 4 := by field_simp

lemma B_mul_sSeq_le_ρ_quarter_of_lt {v u : ℕ} (hvu : v < u) :
    (B (depth u) : ℝ) * sSeq u ≤ ρSeq v / 4 := by
  have h1 := B_mul_sSeq_le_ρ_quarter (v := u) (by omega)
  have h2 : ρSeq (u - 1) ≤ ρSeq v := ρSeq_antitone (by omega)
  linarith

lemma wNode_mem_Icc (v : ℕ) (p : Fin (B (depth v))) (idx : Fin (nStart v + p)) (_hidx : 3 ≤ idx.val) :
    wNode sSeq v p idx ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  unfold wNode; dsimp only
  split_ifs with h1 h2 h3
  · have hb := bPos_mem_Icc (v + 1 + (idx.val - 3)); change bPos _ ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
  · have hb := bPos_mem_Icc (firstChild v + (idx.val - (firstChild v - v + 2))); change bPos _ ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
  · have hb := bPos_mem_Icc (firstChild v + (idx.val - (firstChild v - v + 2) + 1)); change bPos _ ∈ Set.Icc (0 : ℝ) (3 / 4); exact ⟨hb.1, by linarith [hb.2]⟩
  · have hd := dummyPos_mem (depth v) (nStart v + p.val - (firstChild v - v + B (depth v) + 1))
      (idx.val - (firstChild v - v + B (depth v) + 1)) (by omega)
    by_cases hk : depth v % 2 = 0
    · have hdm := hd.1 hk; exact ⟨by linarith [hdm.1], by linarith [hdm.2]⟩
    · have hdm := hd.2 hk; exact ⟨by linarith [hdm.1], by linarith [hdm.2]⟩

lemma wNode_sep_child (v : ℕ) (p : Fin (B (depth v))) (idx : Fin (nStart v + p)) (hidx : 3 ≤ idx.val) :
    gapW v ≤ |bPos (firstChild v + p) - wNode sSeq v p idx| := by
  have hltfc := lt_firstChild v
  have hp_mem : firstChild v + p.val ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
    rw [Finset.mem_Ico, firstChild]; omega
  have hgw_s : gapW v ≤ sSeq v := min_le_left _ _
  have hgw_16 : gapW v ≤ 1 / 16 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  unfold wNode; dsimp only
  split_ifs with h1 h2 h3
  · have hu_mem : v + 1 + (idx.val - 3) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
      rw [Finset.mem_Ico]; have := firstChild_strictMono (show v < v + 1 by omega); omega
    change gapW v ≤ |bPos (firstChild v + p) - bPos (v + 1 + (idx.val - 3))|
    exact le_trans hgw_s (frontier_sep_succ v _ hp_mem _ hu_mem (by omega))
  · have hu_mem : firstChild v + (idx.val - (firstChild v - v + 2)) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
      rw [Finset.mem_Ico, firstChild]; omega
    change gapW v ≤ |bPos (firstChild v + p) - bPos (firstChild v + (idx.val - (firstChild v - v + 2)))|
    exact le_trans hgw_s (frontier_sep_succ v _ hp_mem _ hu_mem (by omega))
  · have hu_mem : firstChild v + (idx.val - (firstChild v - v + 2) + 1) ∈ Finset.Ico (v + 1) (firstChild (v + 1)) := by
      rw [Finset.mem_Ico, firstChild]; omega
    change gapW v ≤ |bPos (firstChild v + p) - bPos (firstChild v + (idx.val - (firstChild v - v + 2) + 1))|
    exact le_trans hgw_s (frontier_sep_succ v _ hp_mem _ hu_mem (by omega))
  · have hbp := bPos_mem_Icc (firstChild v + p)
    have hd := dummyPos_mem (depth v) (nStart v + p.val - (firstChild v - v + B (depth v) + 1))
      (idx.val - (firstChild v - v + B (depth v) + 1)) (by omega)
    by_cases hk : depth v % 2 = 0
    · have hdm := hd.1 hk
      rw [abs_of_neg (by linarith [hbp.2, hdm.1])]; linarith [hbp.2, hdm.1]
    · have hdm := hd.2 hk
      rw [abs_of_neg (by linarith [hbp.2, hdm.1])]; linarith [hbp.2, hdm.1]

lemma wNode_sep_wNode (v : ℕ) (p : Fin (B (depth v)))
    {i j : Fin (nStart v + p)} (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) (hij : i ≠ j) :
    gapW v ≤ |wNode sSeq v p i - wNode sSeq v p j| := by
  have hltfc := lt_firstChild v
  have hgw_s : gapW v ≤ sSeq v := min_le_left _ _
  have hgw_d : gapW v ≤ 1 / (16 * (((nStart v + p.val - (firstChild v - v + B (depth v) + 1) : ℕ) : ℝ) + 2)) := by
    refine le_trans (min_le_right _ _) ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : nStart v + p.val - (firstChild v - v + B (depth v) + 1) ≤ nStart v + B (depth v) := by omega
    have : ((nStart v + p.val - (firstChild v - v + B (depth v) + 1) : ℕ) : ℝ) ≤
        ((nStart v + B (depth v) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hgw_16 : gapW v ≤ 1 / 16 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  -- Helper - any tree-part index gives a node in Ico (v+1) (firstChild (v+1))
  let Fv := firstChild v - v
  let Bv := B (depth v)
  let d := nStart v + p.val - (Fv + Bv + 1)
  have htree_idx : ∀ idx : Fin (nStart v + p), 3 ≤ idx.val → idx.val < Fv + Bv + 1 →
      ∃ u ∈ Finset.Ico (v + 1) (firstChild (v + 1)),
        wNode sSeq v p idx = bPos u ∧
        (idx.val < Fv + 2 → u = v + 1 + (idx.val - 3)) ∧
        (¬ idx.val < Fv + 2 → u = firstChild v + (if idx.val - (Fv + 2) < p.val then idx.val - (Fv + 2) else idx.val - (Fv + 2) + 1)) := by
    intro idx hidx3 hidxlt
    by_cases h1 : idx.val < Fv + 2
    · refine ⟨v + 1 + (idx.val - 3), ?_, ?_, fun _ => rfl, fun h => (h h1).elim⟩
      · rw [Finset.mem_Ico]; have := firstChild_strictMono (show v < v + 1 by omega); dsimp only [Fv] at h1; omega
      · unfold wNode; dsimp only; rw [if_pos h1]; rfl
    · refine ⟨firstChild v + (if idx.val - (Fv + 2) < p.val then idx.val - (Fv + 2) else idx.val - (Fv + 2) + 1), ?_, ?_, fun h => (h1 h).elim, fun _ => rfl⟩
      · rw [Finset.mem_Ico, firstChild]; dsimp only [Fv, Bv] at h1 hidxlt; split_ifs <;> omega
      · unfold wNode; dsimp only; rw [if_neg h1, if_pos hidxlt]; rfl
  by_cases hi_t : i.val < Fv + Bv + 1 <;> by_cases hj_t : j.val < Fv + Bv + 1
  · obtain ⟨ui, hui_mem, hui_eq, hui1, hui2⟩ := htree_idx i hi hi_t
    obtain ⟨uj, huj_mem, huj_eq, huj1, huj2⟩ := htree_idx j hj hj_t
    rw [hui_eq, huj_eq]
    have hu_ne : ui ≠ uj := by
      by_cases hi1 : i.val < Fv + 2 <;> by_cases hj1 : j.val < Fv + 2
      · rw [hui1 hi1, huj1 hj1]; omega
      · rw [hui1 hi1, huj2 hj1]; dsimp only [Fv] at hi1; split_ifs <;> omega
      · rw [hui2 hi1, huj1 hj1]; dsimp only [Fv] at hj1; split_ifs <;> omega
      · rw [hui2 hi1, huj2 hj1]; split_ifs <;> omega
    exact le_trans hgw_s (frontier_sep_succ v ui hui_mem uj huj_mem hu_ne)
  · obtain ⟨ui, _, hui_eq, _, _⟩ := htree_idx i hi hi_t
    rw [hui_eq]
    have hbi := bPos_mem_Icc ui
    have hwj : wNode sSeq v p j = dummyPos (depth v) d (j.val - (Fv + Bv + 1)) := by
      unfold wNode; dsimp only; rw [if_neg (by omega), if_neg hj_t]
    rw [hwj]
    have hd := dummyPos_mem (depth v) d (j.val - (Fv + Bv + 1)) (by dsimp only [d, Fv, Bv]; omega)
    by_cases hk : depth v % 2 = 0
    · have hdm := hd.1 hk; rw [abs_of_neg (by linarith [hbi.2, hdm.1])]; linarith [hbi.2, hdm.1]
    · have hdm := hd.2 hk; rw [abs_of_neg (by linarith [hbi.2, hdm.1])]; linarith [hbi.2, hdm.1]
  · obtain ⟨uj, _, huj_eq, _, _⟩ := htree_idx j hj hj_t
    rw [huj_eq, abs_sub_comm]
    have hbj := bPos_mem_Icc uj
    have hwi : wNode sSeq v p i = dummyPos (depth v) d (i.val - (Fv + Bv + 1)) := by
      unfold wNode; dsimp only; rw [if_neg (by omega), if_neg hi_t]
    rw [hwi]
    have hd := dummyPos_mem (depth v) d (i.val - (Fv + Bv + 1)) (by dsimp only [d, Fv, Bv]; omega)
    by_cases hk : depth v % 2 = 0
    · have hdm := hd.1 hk; rw [abs_of_neg (by linarith [hbj.2, hdm.1])]; linarith [hbj.2, hdm.1]
    · have hdm := hd.2 hk; rw [abs_of_neg (by linarith [hbj.2, hdm.1])]; linarith [hbj.2, hdm.1]
  · have hwi : wNode sSeq v p i = dummyPos (depth v) d (i.val - (Fv + Bv + 1)) := by
      unfold wNode; dsimp only; rw [if_neg (by omega), if_neg hi_t]
    have hwj : wNode sSeq v p j = dummyPos (depth v) d (j.val - (Fv + Bv + 1)) := by
      unfold wNode; dsimp only; rw [if_neg (by omega), if_neg hj_t]
    rw [hwi, hwj]
    exact le_trans hgw_d (dummyPos_sep (depth v) d _ _ (by omega))

lemma PVal_pos (v : ℕ) (p : Fin (B (depth v))) : 0 < PVal v p := by
  unfold PVal PValFrom
  apply Finset.prod_pos; intro idx hidx
  have hidx3 : 3 ≤ idx.val := (Finset.mem_filter.mp hidx).2
  have hnum : 0 < |bPos (firstChild v + p) - wNode sSeq v p idx| :=
    lt_of_lt_of_le (gapW_pos v) (wNode_sep_child v p idx hidx3)
  have hw := wNode_mem_Icc v p idx hidx3
  have hden : 0 < |basePt (depth v) - wNode sSeq v p idx| := by
    unfold basePt; split_ifs
    · rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
    · rw [abs_of_pos (by linarith [hw.2])]; linarith [hw.2]
  exact div_pos hnum hden

lemma PminSeq_pos (v : ℕ) : 0 < PminSeq v := by
  unfold PminSeq; rw [Finset.lt_inf'_iff]; intro p _; exact PVal_pos v p

lemma uSeq_pos (v : ℕ) (p : Fin (B (depth v))) : 0 < uSeq v p := by
  unfold uSeq
  have hij : 0 < pairJ (depth v) p - pairI (depth v) p := by
    have := pairI_lt_pairJ (depth v) p; omega
  have hδ := δSeq_pos v
  have hP := PVal_pos v p
  positivity

lemma uMinSeq_pos (v : ℕ) : 0 < uMinSeq v := by
  unfold uMinSeq; rw [Finset.lt_inf'_iff]; intro p _; exact uSeq_pos v p

lemma gapAll_pos (v : ℕ) : 0 < gapAll v := by
  unfold gapAll; exact lt_min (lt_min (gapW_pos v) (uMinSeq_pos v)) (δSeq_pos v)

lemma gapAll_le_one (v : ℕ) : gapAll v ≤ 1 :=
  le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (gapW_le_one v))

lemma uSeq_le_τSeq (v : ℕ) (p : Fin (B (depth v))) : uSeq v p ≤ τSeq v := by
  unfold uSeq
  have hδ : δSeq v ≤ τSeq v * PminSeq v / (((depth v + 1 : ℕ) : ℝ) * ((depth v + 1 : ℕ) : ℝ)) := by
    rw [δSeq_eq v]; exact min_le_left _ _
  have hP : PminSeq v ≤ PVal v p := Finset.inf'_le _ (Finset.mem_univ p)
  have hP_pos := PVal_pos v p
  have hdiff : ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) ≤ ((depth v + 1 : ℕ) : ℝ) := by
    have := pairJ_le (depth v) p; exact_mod_cast (by omega : pairJ (depth v) p - pairI (depth v) p ≤ depth v + 1)
  have hk_pos : (0 : ℝ) < ((depth v + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hP_pos]
  calc ((depth v + 1 : ℕ) : ℝ) * ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v
    _ ≤ ((depth v + 1 : ℕ) : ℝ) * ((depth v + 1 : ℕ) : ℝ) *
        (τSeq v * PminSeq v / (((depth v + 1 : ℕ) : ℝ) * ((depth v + 1 : ℕ) : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hdiff hk_pos.le) hδ (δSeq_pos v).le (by positivity)
    _ = τSeq v * PminSeq v := by field_simp
    _ ≤ τSeq v * PVal v p := mul_le_mul_of_nonneg_left hP (τSeq_pos v).le

lemma uSeq_exact (v : ℕ) (p : Fin (B (depth v))) :
    uSeq v p * PVal v p / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v) =
      ((depth v + 1 : ℕ) : ℝ) := by
  unfold uSeq
  have hP := (PVal_pos v p).ne'
  have hδ := (δSeq_pos v).ne'
  have hij : ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) ≠ 0 := by
    have := pairI_lt_pairJ (depth v) p; exact_mod_cast (by omega : pairJ (depth v) p - pairI (depth v) p ≠ 0)
  field_simp

/-- Close-pair cluster point `t` (`0 ≤ t ≤ depth v + 1`) at step `v`. -/
noncomputable def sPt (v : ℕ) (t : ℕ) : ℝ :=
  if depth v % 2 = 0 then -1 + (t : ℝ) * δSeq v else 1 - (t : ℝ) * δSeq v

/-- Offset node `e_p` near `bPos (firstChild v + p)`. -/
noncomputable def ePt (v : ℕ) (p : Fin (B (depth v))) : ℝ :=
  bPos (firstChild v + p) + uSeq v p

/-- Unsorted `n`-tuple of nodes at `n = nStart v + p`. -/
noncomputable def rawNodes (v : ℕ) (p : Fin (B (depth v))) (idx : Fin (nStart v + p)) : ℝ :=
  if idx.val = 0 then sPt v (pairI (depth v) p)
  else if idx.val = 1 then sPt v (pairJ (depth v) p)
  else if idx.val = 2 then ePt v p
  else wNode sSeq v p idx

lemma sPt_dist_base (v : ℕ) {t : ℕ} (ht : t ≤ depth v + 1) :
    |sPt v t - basePt (depth v)| ≤ 1 / (16 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
  have hδ : δSeq v ≤ 1 / (16 * ((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
    rw [δSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le : (t : ℝ) ≤ ((depth v + 1 : ℕ) : ℝ) := by exact_mod_cast ht
  have hk_pos : (0 : ℝ) < ((depth v + 1 : ℕ) : ℝ) := by positivity
  have hsub : |sPt v t - basePt (depth v)| = (t : ℝ) * δSeq v := by
    unfold sPt basePt; split_ifs
    · rw [show -1 + (t : ℝ) * δSeq v - -1 = (t : ℝ) * δSeq v by ring,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (δSeq_pos v).le)]
    · rw [show 1 - (t : ℝ) * δSeq v - 1 = -((t : ℝ) * δSeq v) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (δSeq_pos v).le)]
  rw [hsub]
  calc (t : ℝ) * δSeq v
    _ ≤ ((depth v + 1 : ℕ) : ℝ) * (1 / (16 * ((depth v + 1 : ℕ) : ℝ) * ((nStart v + B (depth v) : ℕ) : ℝ))) :=
        mul_le_mul ht_le hδ (δSeq_pos v).le hk_pos.le
    _ = 1 / (16 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by field_simp

lemma sPt_mem_Icc (v : ℕ) {t : ℕ} (ht : t ≤ depth v + 1) :
    (depth v % 2 = 0 → sPt v t ∈ Set.Icc (-1 : ℝ) (-7 / 8)) ∧
    (depth v % 2 ≠ 0 → sPt v t ∈ Set.Icc ((7 : ℝ) / 8) 1) := by
  have h1 := sPt_dist_base v ht
  have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
    have : 1 ≤ nStart v := by unfold nStart; omega
    exact_mod_cast (by omega : 1 ≤ nStart v + B (depth v))
  have h2 : 1 / (16 * ((nStart v + B (depth v) : ℕ) : ℝ)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδnn : 0 ≤ (t : ℝ) * δSeq v := mul_nonneg (Nat.cast_nonneg _) (δSeq_pos v).le
  unfold sPt basePt at h1
  unfold sPt
  constructor
  · intro hk; rw [if_pos hk, if_pos hk] at h1; rw [if_pos hk]
    rw [show -1 + (t : ℝ) * δSeq v - -1 = (t : ℝ) * δSeq v by ring, abs_of_nonneg hδnn] at h1
    exact ⟨by linarith, by linarith⟩
  · intro hk; rw [if_neg hk, if_neg hk] at h1; rw [if_neg hk]
    rw [show 1 - (t : ℝ) * δSeq v - 1 = -((t : ℝ) * δSeq v) by ring, abs_neg, abs_of_nonneg hδnn] at h1
    exact ⟨by linarith, by linarith⟩

lemma ePt_mem_Icc (v : ℕ) (p : Fin (B (depth v))) :
    ePt v p ∈ Set.Icc (0 : ℝ) (3 / 8) := by
  have hb := bPos_mem_Icc (firstChild v + p)
  have hu_pos := uSeq_pos v p
  have hu_le : uSeq v p ≤ 1 / 8 := by
    have h1 := uSeq_le_τSeq v p
    have h2 : τSeq v ≤ gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
      rw [τSeq_eq v]; exact min_le_left _ _
    have h3 : gapW v ≤ 1 := gapW_le_one v
    have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
      have : 1 ≤ nStart v := by unfold nStart; omega
      exact_mod_cast (by omega : 1 ≤ nStart v + B (depth v))
    have h4 : gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  unfold ePt; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

lemma rawNodes_mem_Icc (v : ℕ) (p : Fin (B (depth v))) (idx : Fin (nStart v + p)) :
    rawNodes v p idx ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold rawNodes; split_ifs with h0 h1 h2
  · have h := sPt_mem_Icc v (le_trans (pairI_lt_pairJ (depth v) p).le (pairJ_le (depth v) p))
    by_cases hk : depth v % 2 = 0
    · have hm := h.1 hk; exact ⟨hm.1, by linarith [hm.2]⟩
    · have hm := h.2 hk; exact ⟨by linarith [hm.1], hm.2⟩
  · have h := sPt_mem_Icc v (pairJ_le (depth v) p)
    by_cases hk : depth v % 2 = 0
    · have hm := h.1 hk; exact ⟨hm.1, by linarith [hm.2]⟩
    · have hm := h.2 hk; exact ⟨by linarith [hm.1], hm.2⟩
  · have hm := ePt_mem_Icc v p; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · have hm := wNode_mem_Icc v p idx (by omega); exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

lemma rawNodes_ge2_sep (v : ℕ) (p : Fin (B (depth v)))
    {i j : Fin (nStart v + p)} (hi : 2 ≤ i.val) (hij : i ≠ j) :
    gapW v / 2 ≤ |rawNodes v p i - rawNodes v p j| := by
  have hgw16 : gapW v ≤ 1 / 16 := by
    unfold gapW gapWFrom
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hu_le : uSeq v p ≤ gapW v / 8 := by
    have h1 := uSeq_le_τSeq v p
    have h2 : τSeq v ≤ gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
      rw [τSeq_eq v]; exact min_le_left _ _
    have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
      have : 1 ≤ nStart v := by unfold nStart; omega
      exact_mod_cast (by omega : 1 ≤ nStart v + B (depth v))
    have h3 : gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) ≤ gapW v / 8 := by
      apply div_le_div_of_nonneg_left (gapW_pos v).le (by norm_num) (by linarith)
    linarith
  have hge2_Icc : ∀ l : Fin (nStart v + p), 2 ≤ l.val → rawNodes v p l ∈ Set.Icc (0 : ℝ) (3 / 4) := by
    intro l hl
    unfold rawNodes; rw [if_neg (by omega), if_neg (by omega)]
    split_ifs
    · have hm := ePt_mem_Icc v p; exact ⟨hm.1, by linarith [hm.2]⟩
    · exact wNode_mem_Icc v p l (by omega)
  have hlt2_sep : ∀ l : Fin (nStart v + p), l.val < 2 → ∀ m : Fin (nStart v + p), 2 ≤ m.val →
      (1 : ℝ) / 8 ≤ |rawNodes v p m - rawNodes v p l| := by
    intro l hl m hm
    have hm_Icc := hge2_Icc m hm
    have hl_mem : (depth v % 2 = 0 → rawNodes v p l ∈ Set.Icc (-1 : ℝ) (-7 / 8)) ∧
        (depth v % 2 ≠ 0 → rawNodes v p l ∈ Set.Icc ((7 : ℝ) / 8) 1) := by
      unfold rawNodes
      by_cases h0 : l.val = 0
      · rw [if_pos h0]; exact sPt_mem_Icc v (le_trans (pairI_lt_pairJ (depth v) p).le (pairJ_le (depth v) p))
      · have h1 : l.val = 1 := by omega
        rw [if_neg h0, if_pos h1]; exact sPt_mem_Icc v (pairJ_le (depth v) p)
    by_cases hk : depth v % 2 = 0
    · have hlm := hl_mem.1 hk
      rw [abs_of_pos (by linarith [hm_Icc.1, hlm.2])]; linarith [hm_Icc.1, hlm.2]
    · have hlm := hl_mem.2 hk
      rw [abs_of_neg (by linarith [hm_Icc.2, hlm.1])]; linarith [hm_Icc.2, hlm.1]
  by_cases hj2 : j.val < 2
  · exact le_trans (by linarith) (hlt2_sep j hj2 i hi)
  · by_cases hi2 : i.val = 2
    · have hj3 : 3 ≤ j.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have hri : rawNodes v p i = ePt v p := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_pos hi2]
      have hrj : rawNodes v p j = wNode sSeq v p j := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hri, hrj, ePt]
      have hsep := wNode_sep_child v p j hj3
      have htri : |bPos (firstChild v + p) - wNode sSeq v p j| - |uSeq v p| ≤
          |bPos (firstChild v + p) + uSeq v p - wNode sSeq v p j| := by
        have := abs_sub_abs_le_abs_sub (bPos (firstChild v + p) - wNode sSeq v p j) (-uSeq v p)
        simpa [sub_neg_eq_add, add_sub_right_comm] using this
      rw [abs_of_pos (uSeq_pos v p)] at htri
      have := gapW_pos v
      linarith
    · by_cases hj_eq2 : j.val = 2
      · have hi3 : 3 ≤ i.val := by omega
        have hri : rawNodes v p i = wNode sSeq v p i := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hrj : rawNodes v p j = ePt v p := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_pos hj_eq2]
        rw [hri, hrj, ePt, abs_sub_comm]
        have hsep := wNode_sep_child v p i hi3
        have htri : |bPos (firstChild v + p) - wNode sSeq v p i| - |uSeq v p| ≤
            |bPos (firstChild v + p) + uSeq v p - wNode sSeq v p i| := by
          have := abs_sub_abs_le_abs_sub (bPos (firstChild v + p) - wNode sSeq v p i) (-uSeq v p)
          simpa [sub_neg_eq_add, add_sub_right_comm] using this
        rw [abs_of_pos (uSeq_pos v p)] at htri
        have := gapW_pos v
        linarith
      · have hri : rawNodes v p i = wNode sSeq v p i := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hrj : rawNodes v p j = wNode sSeq v p j := by unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hri, hrj]
        exact le_trans (by linarith [gapW_pos v]) (wNode_sep_wNode v p (by omega) (by omega) hij)

lemma rawNodes_sep (v : ℕ) (p : Fin (B (depth v)))
    {i j : Fin (nStart v + p)} (hij : i ≠ j) :
    gapAll v / 2 ≤ |rawNodes v p i - rawNodes v p j| := by
  have hgAll_gw : gapAll v ≤ gapW v := le_trans (min_le_left _ _) (min_le_left _ _)
  have hgAll_δ : gapAll v ≤ δSeq v := min_le_right _ _
  by_cases hi : 2 ≤ i.val
  · exact le_trans (by linarith) (rawNodes_ge2_sep v p hi hij)
  · by_cases hj : 2 ≤ j.val
    · rw [abs_sub_comm]; exact le_trans (by linarith) (rawNodes_ge2_sep v p hj hij.symm)
    · -- {i.val, j.val} = {0, 1}
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have h01 : |rawNodes v p ⟨0, by unfold nStart; omega⟩ - rawNodes v p ⟨1, by unfold nStart; omega⟩| =
          ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v := by
        simp only [rawNodes, sPt, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
        have hij_lt := pairI_lt_pairJ (depth v) p
        have hcast : ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) =
            (pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ) := by
          rw [Nat.cast_sub hij_lt.le]
        rw [hcast]
        split_ifs
        · rw [show (-1 + (pairI (depth v) p : ℝ) * δSeq v) - (-1 + (pairJ (depth v) p : ℝ) * δSeq v) =
            -(((pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ)) * δSeq v) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (by rw [← hcast]; exact Nat.cast_nonneg _) (δSeq_pos v).le)]
        · rw [show (1 - (pairI (depth v) p : ℝ) * δSeq v) - (1 - (pairJ (depth v) p : ℝ) * δSeq v) =
            ((pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ)) * δSeq v by ring,
            abs_of_nonneg (mul_nonneg (by rw [← hcast]; exact Nat.cast_nonneg _) (δSeq_pos v).le)]
      have hge1 : (1 : ℝ) ≤ ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) := by
        have := pairI_lt_pairJ (depth v) p; exact_mod_cast (by omega : 1 ≤ pairJ (depth v) p - pairI (depth v) p)
      have hpair : δSeq v ≤ |rawNodes v p ⟨0, by unfold nStart; omega⟩ - rawNodes v p ⟨1, by unfold nStart; omega⟩| := by
        rw [h01]; nlinarith [δSeq_pos v]
      have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
      rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hi' : i = ⟨0, by unfold nStart; omega⟩ := Fin.ext hi0
        have hj' : j = ⟨1, by unfold nStart; omega⟩ := Fin.ext hj1
        rw [hi', hj']; linarith [δSeq_pos v]
      · have hi' : i = ⟨1, by unfold nStart; omega⟩ := Fin.ext hi1
        have hj' : j = ⟨0, by unfold nStart; omega⟩ := Fin.ext hj0
        rw [hi', hj', abs_sub_comm]; linarith [δSeq_pos v]

lemma rawNodes_injective (v : ℕ) (p : Fin (B (depth v))) :
    Function.Injective (rawNodes v p) := by
  intro i j hij
  by_contra hne
  have h := rawNodes_sep v p hne
  rw [hij, sub_self, abs_zero] at h
  linarith [gapAll_pos v]

/-! ### Part 5: Key Lagrange and interpolation error estimates on `rawNodes v p` -/

lemma rawNodes_idx01_diff (v : ℕ) (p : Fin (B (depth v))) :
    |rawNodes v p ⟨1, by unfold nStart; omega⟩ - rawNodes v p ⟨0, by unfold nStart; omega⟩| =
      ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v := by
  simp only [rawNodes, sPt, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
  have hij_lt := pairI_lt_pairJ (depth v) p
  have hcast : ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) =
      (pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ) := Nat.cast_sub hij_lt.le
  rw [hcast]
  split_ifs
  · rw [show (-1 + (pairJ (depth v) p : ℝ) * δSeq v) - (-1 + (pairI (depth v) p : ℝ) * δSeq v) =
      ((pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ)) * δSeq v by ring,
      abs_of_nonneg (mul_nonneg (by rw [← hcast]; exact Nat.cast_nonneg _) (δSeq_pos v).le)]
  · rw [show (1 - (pairJ (depth v) p : ℝ) * δSeq v) - (1 - (pairI (depth v) p : ℝ) * δSeq v) =
      -(((pairJ (depth v) p : ℝ) - (pairI (depth v) p : ℝ)) * δSeq v) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by rw [← hcast]; exact Nat.cast_nonneg _) (δSeq_pos v).le)]

/-- When `x` is within `ρSeq v` of `bPos (firstChild v + p)`, `|L_1(x)|` lies in
`[(depth v + 1) / 16, 16 * (depth v + 1)]`. -/
lemma lagrange_s1_near_child (v : ℕ) (p : Fin (B (depth v))) {x : ℝ}
    (hx : |x - bPos (firstChild v + p)| ≤ ρSeq v) :
    ((depth v + 1 : ℕ) : ℝ) / 16 ≤ |(lagrangeBasis (rawNodes v p) ⟨1, by unfold nStart; omega⟩).eval x| ∧
    |(lagrangeBasis (rawNodes v p) ⟨1, by unfold nStart; omega⟩).eval x| ≤ 32 * ((depth v + 1 : ℕ) : ℝ) := by
  let n := nStart v + p.val
  let nMax := nStart v + B (depth v)
  have hn_le : n ≤ nMax := by omega
  have hnMax_pos : 1 ≤ nMax := by dsimp [nMax]; unfold nStart; omega
  have hnMax_rpos : (0 : ℝ) < (nMax : ℝ) := by exact_mod_cast (by omega : 0 < nMax)
  have h1_lt : 1 < n := by dsimp [n]; unfold nStart; omega
  have h0_lt : 0 < n := by omega
  have h2_lt : 2 < n := by dsimp [n]; unfold nStart; omega
  let i0 : Fin n := ⟨0, h0_lt⟩
  let i1 : Fin n := ⟨1, h1_lt⟩
  let i2 : Fin n := ⟨2, h2_lt⟩
  -- Split the product in lagrangeBasis (rawNodes v p) i1 into j = 0, j = 2, and j ≥ 3
  have hsplit : (Finset.univ.erase i1 : Finset (Fin n)) =
      insert i0 (insert i2 (Finset.univ.filter (fun idx : Fin n => 3 ≤ idx.val))) := by
    ext ⟨m, hm⟩
    simp [Fin.ext_iff, i0, i1, i2]
    omega
  have hi0_not : i0 ∉ insert i2 (Finset.univ.filter (fun idx : Fin n => 3 ≤ idx.val)) := by
    simp [i0, i2, Fin.ext_iff]
  have hi2_not : i2 ∉ Finset.univ.filter (fun idx : Fin n => 3 ≤ idx.val) := by
    simp [i2]
  rw [lagrange_eval, Finset.abs_prod, hsplit, Finset.prod_insert hi0_not, Finset.prod_insert hi2_not]
  -- Bounds on ρSeq v
  have hρ_u : ρSeq v ≤ uSeq v p / (8 * (nMax : ℝ)) := by
    have h1 : ρSeq v ≤ uMinSeq v / (8 * (nMax : ℝ)) := by
      rw [ρSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : uMinSeq v ≤ uSeq v p := Finset.inf'_le _ (Finset.mem_univ p)
    exact le_trans h1 (div_le_div_of_nonneg_right h2 (by positivity))
  have hu_le_gw : uSeq v p ≤ gapW v / (8 * (nMax : ℝ)) := by
    have h1 := uSeq_le_τSeq v p
    have h2 : τSeq v ≤ gapW v / (8 * (nMax : ℝ)) := by rw [τSeq_eq v]; exact min_le_left _ _
    linarith
  have hρ_gw : ρSeq v ≤ gapW v / (2 * (nMax : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
    have hgw := gapW_pos v
    have h1 : uSeq v p ≤ gapW v / 8 := by
      have : gapW v / (8 * (nMax : ℝ)) ≤ gapW v / 8 :=
        div_le_div_of_nonneg_left hgw.le (by norm_num) (by linarith)
      linarith
    calc ρSeq v ≤ uSeq v p / (8 * (nMax : ℝ)) := hρ_u
      _ ≤ (gapW v / 8) / (8 * (nMax : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ gapW v / (2 * (nMax : ℝ)) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  -- Factor 1 - |x - ePt v p| ∈ [1/2, 2] * uSeq v p
  have hx_e_lo : uSeq v p / 2 ≤ |x - rawNodes v p i2| := by
    have hr2 : rawNodes v p i2 = ePt v p := by simp [rawNodes, i2]
    rw [hr2, ePt]
    have htri : |uSeq v p| - |x - bPos (firstChild v + p)| ≤ |x - (bPos (firstChild v + p) + uSeq v p)| := by
      have := abs_sub_abs_le_abs_sub (uSeq v p) (x - bPos (firstChild v + p))
      rw [abs_sub_comm (uSeq v p)] at this
      have heq : x - bPos (firstChild v + p) - uSeq v p = x - (bPos (firstChild v + p) + uSeq v p) := by ring
      rw [heq] at this; linarith
    rw [abs_of_pos (uSeq_pos v p)] at htri
    have hρ8 : ρSeq v ≤ uSeq v p / 8 := by
      have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
      exact le_trans hρ_u (div_le_div_of_nonneg_left (uSeq_pos v p).le (by norm_num) (by linarith))
    linarith [uSeq_pos v p]
  have hx_e_hi : |x - rawNodes v p i2| ≤ 2 * uSeq v p := by
    have hr2 : rawNodes v p i2 = ePt v p := by simp [rawNodes, i2]
    rw [hr2, ePt]
    have htri : |x - (bPos (firstChild v + p) + uSeq v p)| ≤ |x - bPos (firstChild v + p)| + |uSeq v p| := by
      have := abs_sub_le x (bPos (firstChild v + p)) (bPos (firstChild v + p) + uSeq v p)
      simpa using this
    rw [abs_of_pos (uSeq_pos v p)] at htri
    have hρ8 : ρSeq v ≤ uSeq v p / 8 := by
      have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
      exact le_trans hρ_u (div_le_div_of_nonneg_left (uSeq_pos v p).le (by norm_num) (by linarith))
    linarith [uSeq_pos v p]
  -- Factor 2 - |x - sPt i| / |sPt j - ePt| ∈ [1/2, 4]
  have hratio_se : (1 : ℝ) / 2 ≤ |x - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i2| ∧
      |x - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i2| ≤ 4 := by
    have hr0 : rawNodes v p i0 = sPt v (pairI (depth v) p) := by simp [rawNodes, i0]
    have hr1 : rawNodes v p i1 = sPt v (pairJ (depth v) p) := by simp [rawNodes, i1]
    have hr2 : rawNodes v p i2 = ePt v p := by simp [rawNodes, i2]
    rw [hr0, hr1, hr2]
    have hb := bPos_mem_Icc (firstChild v + p)
    have hρ16 : ρSeq v ≤ 1 / 16 := by
      have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
      have := gapW_le_one v
      have h1 : gapW v / (2 * (nMax : ℝ)) ≤ 1 / 16 := by
        have hgw16 : gapW v ≤ 1 / 16 := by
          unfold gapW gapWFrom
          refine le_trans (min_le_right _ _) ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hx_Icc : x ∈ Set.Icc (-1 / 16 : ℝ) (5 / 16) := by
      rw [abs_le] at hx; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have he_Icc := ePt_mem_Icc v p
    have hs0 := sPt_mem_Icc v (le_trans (pairI_lt_pairJ (depth v) p).le (pairJ_le (depth v) p))
    have hs1 := sPt_mem_Icc v (pairJ_le (depth v) p)
    by_cases hk : depth v % 2 = 0
    · have h0m := hs0.1 hk; have h1m := hs1.1 hk
      have hnum_lo : (13 : ℝ) / 16 ≤ |x - sPt v (pairI (depth v) p)| := by
        rw [abs_of_pos (by linarith [hx_Icc.1, h0m.2])]; linarith [hx_Icc.1, h0m.2]
      have hnum_hi : |x - sPt v (pairI (depth v) p)| ≤ 21 / 16 := by
        rw [abs_of_pos (by linarith [hx_Icc.1, h0m.2])]; linarith [hx_Icc.2, h0m.1]
      have hden_lo : (7 : ℝ) / 8 ≤ |sPt v (pairJ (depth v) p) - ePt v p| := by
        rw [abs_of_neg (by linarith [he_Icc.1, h1m.2])]; linarith [he_Icc.1, h1m.2]
      have hden_hi : |sPt v (pairJ (depth v) p) - ePt v p| ≤ 11 / 8 := by
        rw [abs_of_neg (by linarith [he_Icc.1, h1m.2])]; linarith [he_Icc.2, h1m.1]
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    · have h0m := hs0.2 hk; have h1m := hs1.2 hk
      have hnum_lo : (9 : ℝ) / 16 ≤ |x - sPt v (pairI (depth v) p)| := by
        rw [abs_of_neg (by linarith [hx_Icc.2, h0m.1])]; linarith [hx_Icc.2, h0m.1]
      have hnum_hi : |x - sPt v (pairI (depth v) p)| ≤ 17 / 16 := by
        rw [abs_of_neg (by linarith [hx_Icc.2, h0m.1])]; linarith [hx_Icc.1, h0m.2]
      have hden_lo : (1 : ℝ) / 2 ≤ |sPt v (pairJ (depth v) p) - ePt v p| := by
        rw [abs_of_pos (by linarith [he_Icc.2, h1m.1])]; linarith [he_Icc.2, h1m.1]
      have hden_hi : |sPt v (pairJ (depth v) p) - ePt v p| ≤ 1 := by
        rw [abs_of_pos (by linarith [he_Icc.2, h1m.1])]; linarith [he_Icc.1, h1m.2]
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
  -- Factor 3 - product over idx ≥ 3 is in [1/4, 4] * PVal v p
  let S3 := Finset.univ.filter (fun idx : Fin n => 3 ≤ idx.val)
  have hS3_card : S3.card ≤ nMax := le_trans (Finset.card_le_univ S3) (by rw [Fintype.card_fin]; exact hn_le)
  have hprod3 : (1 / 4 : ℝ) * PVal v p ≤
      ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| ∧
      ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| ≤ 4 * PVal v p := by
    have hfactor : ∀ idx ∈ S3,
        ((1 - 1 / (2 * (nMax : ℝ))) / (1 + 1 / (2 * (nMax : ℝ)))) *
          (|bPos (firstChild v + p) - wNode sSeq v p idx| / |basePt (depth v) - wNode sSeq v p idx|) ≤
          |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| ∧
        |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| ≤
          ((1 + 1 / (2 * (nMax : ℝ))) / (1 - 1 / (2 * (nMax : ℝ)))) *
          (|bPos (firstChild v + p) - wNode sSeq v p idx| / |basePt (depth v) - wNode sSeq v p idx|) := by
      intro idx hidx
      have hidx3 : 3 ≤ idx.val := (Finset.mem_filter.mp hidx).2
      have hr : rawNodes v p idx = wNode sSeq v p idx := by
        unfold rawNodes; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hr1 : rawNodes v p i1 = sPt v (pairJ (depth v) p) := by simp [rawNodes, i1]
      rw [hr, hr1, abs_div]
      set A := |bPos (firstChild v + p) - wNode sSeq v p idx|
      set C := |basePt (depth v) - wNode sSeq v p idx|
      have hA_ge : gapW v ≤ A := wNode_sep_child v p idx hidx3
      have hA_pos : 0 < A := lt_of_lt_of_le (gapW_pos v) hA_ge
      have hw := wNode_mem_Icc v p idx hidx3
      have hC_ge : (1 : ℝ) / 4 ≤ C := by
        dsimp only [C]; unfold basePt; split_ifs
        · rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
        · rw [abs_of_pos (by linarith [hw.2])]; linarith [hw.2]
      have hC_pos : 0 < C := by linarith
      have hnum_lo : (1 - 1 / (2 * (nMax : ℝ))) * A ≤ |x - wNode sSeq v p idx| := by
        have htri : A - |x - bPos (firstChild v + p)| ≤ |x - wNode sSeq v p idx| := by
          have := abs_sub_abs_le_abs_sub (bPos (firstChild v + p) - wNode sSeq v p idx) (bPos (firstChild v + p) - x)
          rw [abs_sub_comm (bPos (firstChild v + p)) x] at this
          have heq : bPos (firstChild v + p) - wNode sSeq v p idx - (bPos (firstChild v + p) - x) =
              x - wNode sSeq v p idx := by ring
          rw [heq] at this; linarith
        have h1 : |x - bPos (firstChild v + p)| ≤ A / (2 * (nMax : ℝ)) :=
          le_trans hx (le_trans hρ_gw (div_le_div_of_nonneg_right hA_ge (by positivity)))
        have hring : (1 - 1 / (2 * (nMax : ℝ))) * A = A - A / (2 * (nMax : ℝ)) := by ring
        linarith
      have hnum_hi : |x - wNode sSeq v p idx| ≤ (1 + 1 / (2 * (nMax : ℝ))) * A := by
        have htri : |x - wNode sSeq v p idx| ≤ A + |x - bPos (firstChild v + p)| := by
          have := abs_sub_le x (bPos (firstChild v + p)) (wNode sSeq v p idx)
          linarith
        have h1 : |x - bPos (firstChild v + p)| ≤ A / (2 * (nMax : ℝ)) :=
          le_trans hx (le_trans hρ_gw (div_le_div_of_nonneg_right hA_ge (by positivity)))
        have hring : (1 + 1 / (2 * (nMax : ℝ))) * A = A + A / (2 * (nMax : ℝ)) := by ring
        linarith
      have hs_dist := sPt_dist_base v (pairJ_le (depth v) p)
      have hs_C : |sPt v (pairJ (depth v) p) - basePt (depth v)| ≤ C / (2 * (nMax : ℝ)) := by
        calc |sPt v (pairJ (depth v) p) - basePt (depth v)|
          _ ≤ 1 / (16 * (nMax : ℝ)) := hs_dist
          _ ≤ (1 / 4) / (2 * (nMax : ℝ)) := by rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          _ ≤ C / (2 * (nMax : ℝ)) := div_le_div_of_nonneg_right hC_ge (by positivity)
      have hden_lo : (1 - 1 / (2 * (nMax : ℝ))) * C ≤ |sPt v (pairJ (depth v) p) - wNode sSeq v p idx| := by
        have htri : C - |sPt v (pairJ (depth v) p) - basePt (depth v)| ≤
            |sPt v (pairJ (depth v) p) - wNode sSeq v p idx| := by
          have := abs_sub_abs_le_abs_sub (basePt (depth v) - wNode sSeq v p idx)
            (basePt (depth v) - sPt v (pairJ (depth v) p))
          rw [abs_sub_comm (basePt (depth v)) (sPt v (pairJ (depth v) p))] at this
          have heq : basePt (depth v) - wNode sSeq v p idx - (basePt (depth v) - sPt v (pairJ (depth v) p)) =
              sPt v (pairJ (depth v) p) - wNode sSeq v p idx := by ring
          rw [heq] at this; linarith
        have hring : (1 - 1 / (2 * (nMax : ℝ))) * C = C - C / (2 * (nMax : ℝ)) := by ring
        linarith
      have hden_hi : |sPt v (pairJ (depth v) p) - wNode sSeq v p idx| ≤ (1 + 1 / (2 * (nMax : ℝ))) * C := by
        have htri : |sPt v (pairJ (depth v) p) - wNode sSeq v p idx| ≤
            C + |sPt v (pairJ (depth v) p) - basePt (depth v)| := by
          have := abs_sub_le (sPt v (pairJ (depth v) p)) (basePt (depth v)) (wNode sSeq v p idx)
          linarith
        have hring : (1 + 1 / (2 * (nMax : ℝ))) * C = C + C / (2 * (nMax : ℝ)) := by ring
        linarith
      have h1m_pos : 0 < 1 - 1 / (2 * (nMax : ℝ)) := by
        have : 1 / (2 * (nMax : ℝ)) ≤ 1 / 2 := by
          have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h1p_pos : 0 < 1 + 1 / (2 * (nMax : ℝ)) := by positivity
      have hden_pos : 0 < |sPt v (pairJ (depth v) p) - wNode sSeq v p idx| := lt_of_lt_of_le (mul_pos h1m_pos hC_pos) hden_lo
      constructor
      · rw [div_mul_div_comm]
        exact div_le_div₀ (by positivity) hnum_lo hden_pos hden_hi
      · rw [div_mul_div_comm]
        exact div_le_div₀ (by positivity) hnum_hi (mul_pos h1m_pos hC_pos) hden_lo
    have h1m_pos : 0 < 1 - 1 / (2 * (nMax : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax_pos
      have : 1 / (2 * (nMax : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h1m_le1 : 1 - 1 / (2 * (nMax : ℝ)) ≤ 1 := by linarith [show (0 : ℝ) < 1 / (2 * (nMax : ℝ)) by positivity]
    have h1p_ge1 : (1 : ℝ) ≤ 1 + 1 / (2 * (nMax : ℝ)) := by linarith [show (0 : ℝ) < 1 / (2 * (nMax : ℝ)) by positivity]
    have hpow_lo : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (nMax : ℝ))) ^ S3.card :=
      le_trans (one_sub_pow_ge_half hnMax_pos) (pow_le_pow_of_le_one h1m_pos.le h1m_le1 hS3_card)
    have hpow_hi : (1 + 1 / (2 * (nMax : ℝ))) ^ S3.card ≤ 2 :=
      le_trans (pow_le_pow_right₀ h1p_ge1 hS3_card) (one_add_pow_le_two hnMax_pos)
    have hP_nn : 0 ≤ PVal v p := (PVal_pos v p).le
    constructor
    · have hprod_lo := Finset.prod_le_prod (fun idx hidx => by
          have : 0 ≤ |bPos (firstChild v + p) - wNode sSeq v p idx| / |basePt (depth v) - wNode sSeq v p idx| := by positivity
          exact mul_nonneg (div_nonneg h1m_pos.le (by positivity)) this)
        (fun idx hidx => (hfactor idx hidx).1)
      rw [Finset.prod_mul_distrib, Finset.prod_const, div_pow] at hprod_lo
      have h14 : (1 / 4 : ℝ) ≤ (1 - 1 / (2 * (nMax : ℝ))) ^ S3.card / (1 + 1 / (2 * (nMax : ℝ))) ^ S3.card := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      exact le_trans (mul_le_mul_of_nonneg_right h14 hP_nn) hprod_lo
    · have hprod_hi := Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        (fun idx hidx => (hfactor idx hidx).2)
      rw [Finset.prod_mul_distrib, Finset.prod_const, div_pow] at hprod_hi
      have h4 : (1 + 1 / (2 * (nMax : ℝ))) ^ S3.card / (1 - 1 / (2 * (nMax : ℝ))) ^ S3.card ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact le_trans hprod_hi (mul_le_mul_of_nonneg_right h4 hP_nn)
  -- Combine all factors using uSeq_exact!
  have h01 : |rawNodes v p i1 - rawNodes v p i0| =
      ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v := rawNodes_idx01_diff v p
  have hrearr : |(x - rawNodes v p i0) / (rawNodes v p i1 - rawNodes v p i0)| *
      (|(x - rawNodes v p i2) / (rawNodes v p i1 - rawNodes v p i2)| *
      ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)|) =
      (|x - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i2|) *
      (|x - rawNodes v p i2| / |rawNodes v p i1 - rawNodes v p i0|) *
      ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| := by
    rw [abs_div, abs_div]; ring
  change ((depth v + 1 : ℕ) : ℝ) / 16 ≤
      |(x - rawNodes v p i0) / (rawNodes v p i1 - rawNodes v p i0)| *
        (|(x - rawNodes v p i2) / (rawNodes v p i1 - rawNodes v p i2)| *
          ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)|) ∧
    |(x - rawNodes v p i0) / (rawNodes v p i1 - rawNodes v p i0)| *
      (|(x - rawNodes v p i2) / (rawNodes v p i1 - rawNodes v p i2)| *
        ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)|) ≤
      32 * ((depth v + 1 : ℕ) : ℝ)
  rw [hrearr, h01]
  have hden01_pos : 0 < ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v := by
    have := pairI_lt_pairJ (depth v) p; have := δSeq_pos v
    have : (0 : ℝ) < ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < pairJ (depth v) p - pairI (depth v) p)
    positivity
  have hexact := uSeq_exact v p
  have hu_pos := uSeq_pos v p
  have hP_pos := PVal_pos v p
  constructor
  · have h1 : (1 / 2 : ℝ) * ((uSeq v p / 2) / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        ((1 / 4 : ℝ) * PVal v p) ≤
        (|x - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i2|) *
        (|x - rawNodes v p i2| / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| := by
      apply mul_le_mul (mul_le_mul hratio_se.1 (div_le_div_of_nonneg_right hx_e_lo hden01_pos.le) (by positivity) (by positivity))
        hprod3.1 (by positivity) (by positivity)
    have h2 : (1 / 2 : ℝ) * ((uSeq v p / 2) / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        ((1 / 4 : ℝ) * PVal v p) = ((depth v + 1 : ℕ) : ℝ) / 16 := by
      rw [← hexact]; ring
    linarith
  · have h1 : (|x - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i2|) *
        (|x - rawNodes v p i2| / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        ∏ idx ∈ S3, |(x - rawNodes v p idx) / (rawNodes v p i1 - rawNodes v p idx)| ≤
        4 * ((2 * uSeq v p) / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        (4 * PVal v p) := by
      apply mul_le_mul (mul_le_mul hratio_se.2 (div_le_div_of_nonneg_right hx_e_hi hden01_pos.le) (by positivity) (by norm_num))
        hprod3.2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have h2 : 4 * ((2 * uSeq v p) / (((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v)) *
        (4 * PVal v p) = 32 * ((depth v + 1 : ℕ) : ℝ) := by
      rw [← hexact]; ring
    linarith

/-- Far-point blowup of `|L_1(y)|` when `y` is at distance `≥ d` from every node of `rawNodes v p`. -/
lemma lagrange_s1_far (v : ℕ) (p : Fin (B (depth v))) {y d : ℝ}
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1)
    (hfar : ∀ idx : Fin (nStart v + p), d ≤ |y - rawNodes v p idx|) :
    (d * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) / 2) ^ (nStart v + B (depth v)) ≤
      |(lagrangeBasis (rawNodes v p) ⟨1, by unfold nStart; omega⟩).eval y| := by
  let n := nStart v + p.val
  let nMax := nStart v + B (depth v)
  have h1_lt : 1 < n := by dsimp [n]; unfold nStart; omega
  have h0_lt : 0 < n := by omega
  let i0 : Fin n := ⟨0, h0_lt⟩
  let i1 : Fin n := ⟨1, h1_lt⟩
  have hi0_mem : i0 ∈ (Finset.univ.erase i1 : Finset (Fin n)) := by
    simp [i0, i1, Fin.ext_iff]
  rw [lagrange_eval, Finset.abs_prod, ← Finset.mul_prod_erase _ _ hi0_mem]
  have h01 := rawNodes_idx01_diff v p
  have hδ_div : δSeq v ≤ 1 / (((depth v + 1 : ℕ) : ℝ) * ((nMax + 1 : ℕ) : ℝ) ^ nMax) := by
    rw [δSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hdiff_le : ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) ≤ ((depth v + 1 : ℕ) : ℝ) := by
    have := pairJ_le (depth v) p; exact_mod_cast (by omega : pairJ (depth v) p - pairI (depth v) p ≤ depth v + 1)
  have h01_le : |rawNodes v p i1 - rawNodes v p i0| ≤ 1 / ((nMax + 1 : ℕ) : ℝ) ^ nMax := by
    rw [h01]
    have hk_pos : (0 : ℝ) < ((depth v + 1 : ℕ) : ℝ) := by positivity
    calc ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) * δSeq v
      _ ≤ ((depth v + 1 : ℕ) : ℝ) * (1 / (((depth v + 1 : ℕ) : ℝ) * ((nMax + 1 : ℕ) : ℝ) ^ nMax)) :=
          mul_le_mul hdiff_le hδ_div (δSeq_pos v).le hk_pos.le
      _ = 1 / ((nMax + 1 : ℕ) : ℝ) ^ nMax := by field_simp
  have h01_pos : 0 < |rawNodes v p i1 - rawNodes v p i0| := by
    rw [h01]; have := pairI_lt_pairJ (depth v) p
    have : (0 : ℝ) < ((pairJ (depth v) p - pairI (depth v) p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < pairJ (depth v) p - pairI (depth v) p)
    exact mul_pos this (δSeq_pos v)
  have hfac0 : d * ((nMax + 1 : ℕ) : ℝ) ^ nMax ≤ |(y - rawNodes v p i0) / (rawNodes v p i1 - rawNodes v p i0)| := by
    rw [abs_div]
    calc d * ((nMax + 1 : ℕ) : ℝ) ^ nMax
      _ = d / (1 / ((nMax + 1 : ℕ) : ℝ) ^ nMax) := by field_simp
      _ ≤ |y - rawNodes v p i0| / |rawNodes v p i1 - rawNodes v p i0| :=
          div_le_div₀ (abs_nonneg _) (hfar i0) h01_pos h01_le
  have hcard : ((Finset.univ.erase i1 : Finset (Fin n)).erase i0).card = n - 2 := by
    rw [Finset.card_erase_of_mem hi0_mem, Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_fin]
    omega
  have hprod : (d / 2) ^ (n - 2) ≤
      ∏ j ∈ (Finset.univ.erase i1 : Finset (Fin n)).erase i0, |(y - rawNodes v p j) / (rawNodes v p i1 - rawNodes v p j)| := by
    calc (d / 2) ^ (n - 2)
      _ = ∏ _j ∈ (Finset.univ.erase i1 : Finset (Fin n)).erase i0, (d / 2) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ (Finset.univ.erase i1 : Finset (Fin n)).erase i0, |(y - rawNodes v p j) / (rawNodes v p i1 - rawNodes v p j)| := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro j hj
          have hji1 : j ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hden_pos : 0 < |rawNodes v p i1 - rawNodes v p j| :=
            lt_of_lt_of_le (by linarith [gapAll_pos v]) (rawNodes_sep v p hji1.symm)
          have hden_le2 : |rawNodes v p i1 - rawNodes v p j| ≤ 2 := by
            have h1 := rawNodes_mem_Icc v p i1; have h2 := rawNodes_mem_Icc v p j
            rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          rw [abs_div]
          exact div_le_div₀ (abs_nonneg _) (hfar j) hden_pos hden_le2
  have hd2_le1 : d / 2 ≤ 1 := by linarith
  have hpow_le : (d / 2) ^ nMax ≤ (d / 2) ^ (n - 2) :=
    pow_le_pow_of_le_one (by positivity) hd2_le1 (by omega)
  have hmul : (d * ((nMax + 1 : ℕ) : ℝ) / 2) ^ nMax ≤
      d * ((nMax + 1 : ℕ) : ℝ) ^ nMax * (d / 2) ^ (n - 2) := by
    have h1 : (d * ((nMax + 1 : ℕ) : ℝ) / 2) ^ nMax = ((nMax + 1 : ℕ) : ℝ) ^ nMax * (d / 2) ^ nMax := by
      rw [← mul_pow]; congr 1; ring
    rw [h1]
    have h2 : (d / 2) ^ nMax ≤ d * (d / 2) ^ (n - 2) := by
      have hnMax_ge : n - 2 + 1 ≤ nMax := by omega
      calc (d / 2) ^ nMax ≤ (d / 2) ^ (n - 2 + 1) := pow_le_pow_of_le_one (by positivity) hd2_le1 hnMax_ge
        _ = (d / 2) * (d / 2) ^ (n - 2) := pow_succ' _ _
        _ ≤ d * (d / 2) ^ (n - 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ((nMax + 1 : ℕ) : ℝ) ^ nMax * (d / 2) ^ nMax
      _ ≤ ((nMax + 1 : ℕ) : ℝ) ^ nMax * (d * (d / 2) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = d * ((nMax + 1 : ℕ) : ℝ) ^ nMax * (d / 2) ^ (n - 2) := by ring
  exact le_trans hmul (mul_le_mul hfac0 hprod (by positivity) (by positivity))

/-- Interpolation error when `x` is within `ρSeq v` of ANY node `rawNodes v p i₀`. -/
lemma interp_err_near_node (v : ℕ) (p : Fin (B (depth v))) (i₀ : Fin (nStart v + p))
    {f : ℝ → ℝ} {Bnd x : ℝ} (hBnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y| ≤ Bnd)
    (hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1) (hnear : |x - rawNodes v p i₀| ≤ ρSeq v) :
    |(interpPoly (rawNodes v p) f).eval x - f x| ≤
      |f (rawNodes v p i₀) - f x| + 2 * Bnd / (2 : ℝ) ^ (nStart v + p.val) := by
  let n := nStart v + p.val
  let nMax := nStart v + B (depth v)
  have hn_pos : 1 ≤ n := by dsimp [n]; unfold nStart; omega
  have hBnd_nn : 0 ≤ Bnd := le_trans (abs_nonneg _) (hBnd 0 (by constructor <;> norm_num))
  have hsum1 : ∑ i : Fin n, (lagrangeBasis (rawNodes v p) i).eval x = 1 :=
    lagrange_sum_one hn_pos (rawNodes_injective v p) x
  have hdiff : (interpPoly (rawNodes v p) f).eval x - f x =
      (f (rawNodes v p i₀) - f x) +
      ∑ j ∈ Finset.univ.erase i₀, (f (rawNodes v p j) - f (rawNodes v p i₀)) * (lagrangeBasis (rawNodes v p) j).eval x := by
    have h1 : (interpPoly (rawNodes v p) f).eval x =
        ∑ i : Fin n, f (rawNodes v p i) * (lagrangeBasis (rawNodes v p) i).eval x := by
      simp only [interpPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]; rfl
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h2 : (lagrangeBasis (rawNodes v p) i₀).eval x =
        1 - ∑ j ∈ Finset.univ.erase i₀, (lagrangeBasis (rawNodes v p) j).eval x := by
      have := hsum1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at this
      linarith
    rw [h2, mul_sub, mul_one, Finset.mul_sum]
    rw [show f (rawNodes v p i₀) - ∑ j ∈ Finset.univ.erase i₀, f (rawNodes v p i₀) * (lagrangeBasis (rawNodes v p) j).eval x +
        ∑ j ∈ Finset.univ.erase i₀, f (rawNodes v p j) * (lagrangeBasis (rawNodes v p) j).eval x - f x =
        (f (rawNodes v p i₀) - f x) +
        (∑ j ∈ Finset.univ.erase i₀, f (rawNodes v p j) * (lagrangeBasis (rawNodes v p) j).eval x -
         ∑ j ∈ Finset.univ.erase i₀, f (rawNodes v p i₀) * (lagrangeBasis (rawNodes v p) j).eval x) by ring]
    rw [← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  rw [hdiff]
  have hρ_err : ρSeq v ≤ 1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gapAll v) ^ nMax) := by
    rw [ρSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hLj : ∀ j ∈ (Finset.univ.erase i₀ : Finset (Fin n)),
      |(lagrangeBasis (rawNodes v p) j).eval x| ≤ 1 / ((n : ℝ) * (2 : ℝ) ^ n) := by
    intro j hj
    have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have h1 := lagrange_other_near_node hji (g := gapAll v / 2) (δ := ρSeq v)
      (by linarith [gapAll_pos v]) (by linarith [gapAll_le_one v]) (ρSeq_pos v).le
      (rawNodes_mem_Icc v p) hx_Icc (fun l hl => rawNodes_sep v p hl.symm) hnear
    have h4g : 2 / (gapAll v / 2) = 4 / gapAll v := by ring
    rw [h4g] at h1
    have h4g1 : (1 : ℝ) ≤ 4 / gapAll v := by rw [one_le_div (gapAll_pos v)]; linarith [gapAll_le_one v]
    have hpow : (4 / gapAll v) ^ n ≤ (4 / gapAll v) ^ nMax := pow_le_pow_right₀ h4g1 (by omega)
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ nMax := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn_le : (n : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast (by omega : n ≤ nMax)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc |(lagrangeBasis (rawNodes v p) j).eval x|
      _ ≤ ρSeq v * (4 / gapAll v) ^ n := h1
      _ ≤ (1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gapAll v) ^ nMax)) * (4 / gapAll v) ^ nMax :=
          mul_le_mul hρ_err hpow (by positivity) (by positivity)
      _ = 1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ)) := by
          have : (4 / gapAll v) ^ nMax ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / ((n : ℝ) * (2 : ℝ) ^ n) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have hnMax_pos_r : (0 : ℝ) < (nMax : ℝ) := by dsimp [nMax]; unfold nStart; exact_mod_cast (by omega : 0 < firstChild v + 6 + B (depth v))
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  have hsum_le : |∑ j ∈ Finset.univ.erase i₀, (f (rawNodes v p j) - f (rawNodes v p i₀)) * (lagrangeBasis (rawNodes v p) j).eval x| ≤
      2 * Bnd / (2 : ℝ) ^ n := by
    calc |∑ j ∈ Finset.univ.erase i₀, (f (rawNodes v p j) - f (rawNodes v p i₀)) * (lagrangeBasis (rawNodes v p) j).eval x|
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |(f (rawNodes v p j) - f (rawNodes v p i₀)) * (lagrangeBasis (rawNodes v p) j).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i₀, (2 * Bnd) * (1 / ((n : ℝ) * (2 : ℝ) ^ n)) := by
          apply Finset.sum_le_sum; intro j hj
          rw [abs_mul]
          have hfdiff : |f (rawNodes v p j) - f (rawNodes v p i₀)| ≤ 2 * Bnd := by
            have h1 := hBnd _ (rawNodes_mem_Icc v p j)
            have h2 := hBnd _ (rawNodes_mem_Icc v p i₀)
            linarith [abs_sub (f (rawNodes v p j)) (f (rawNodes v p i₀))]
          exact mul_le_mul hfdiff (hLj j hj) (abs_nonneg _) (by positivity)
      _ = ((Finset.univ.erase i₀ : Finset (Fin n)).card : ℝ) * ((2 * Bnd) * (1 / ((n : ℝ) * (2 : ℝ) ^ n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((2 * Bnd) * (1 / ((n : ℝ) * (2 : ℝ) ^ n))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      _ = 2 * Bnd / (2 : ℝ) ^ n := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
  change |f (rawNodes v p i₀) - f x + _| ≤ |f (rawNodes v p i₀) - f x| + 2 * Bnd / (2 : ℝ) ^ n
  linarith [abs_add_le (f (rawNodes v p i₀) - f x)
    (∑ j ∈ Finset.univ.erase i₀, (f (rawNodes v p j) - f (rawNodes v p i₀)) * (lagrangeBasis (rawNodes v p) j).eval x)]

/-- Interpolation error when `x` is within `ρSeq v` of `bPos (firstChild v + p)` (near `ePt v p`). -/
lemma interp_err_at_ePt (v : ℕ) (p : Fin (B (depth v)))
    {f : ℝ → ℝ} {Bnd x : ℝ} (hBnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y| ≤ Bnd)
    (hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1) (hx : |x - bPos (firstChild v + p)| ≤ ρSeq v) :
    |(interpPoly (rawNodes v p) f).eval x - f x| ≤
      |f (ePt v p) - f x| + 6 * Bnd / (2 : ℝ) ^ (nStart v + p.val) +
      32 * ((depth v + 1 : ℕ) : ℝ) *
        |f (sPt v (pairJ (depth v) p)) - f (sPt v (pairI (depth v) p))| := by
  let n := nStart v + p.val
  let nMax := nStart v + B (depth v)
  have hn_pos : 1 ≤ n := by dsimp [n]; unfold nStart; omega
  have hBnd_nn : 0 ≤ Bnd := le_trans (abs_nonneg _) (hBnd 0 (by constructor <;> norm_num))
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by dsimp [n]; unfold nStart; omega
  have h2_lt : 2 < n := by dsimp [n]; unfold nStart; omega
  let i0 : Fin n := ⟨0, h0_lt⟩
  let i1 : Fin n := ⟨1, h1_lt⟩
  let i2 : Fin n := ⟨2, h2_lt⟩
  let S3 := Finset.univ.filter (fun idx : Fin n => 3 ≤ idx.val)
  have hsum1 : ∑ i : Fin n, (lagrangeBasis (rawNodes v p) i).eval x = 1 :=
    lagrange_sum_one hn_pos (rawNodes_injective v p) x
  -- Distance from x to ePt v p is at most 2 * τSeq v
  have hx_e : |x - rawNodes v p i2| ≤ 2 * τSeq v := by
    have hr2 : rawNodes v p i2 = ePt v p := by simp [rawNodes, i2]
    rw [hr2, ePt]
    have htri : |x - (bPos (firstChild v + p) + uSeq v p)| ≤ |x - bPos (firstChild v + p)| + |uSeq v p| := by
      have := abs_sub_le x (bPos (firstChild v + p)) (bPos (firstChild v + p) + uSeq v p)
      simpa using this
    rw [abs_of_pos (uSeq_pos v p)] at htri
    have hρ_u : ρSeq v ≤ uSeq v p := by
      have h1 : ρSeq v ≤ uMinSeq v / (8 * (nMax : ℝ)) := by
        rw [ρSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : uMinSeq v ≤ uSeq v p := Finset.inf'_le _ (Finset.mem_univ p)
      have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by dsimp [nMax]; unfold nStart; exact_mod_cast (by omega : 1 ≤ firstChild v + 6 + B (depth v))
      calc ρSeq v ≤ uMinSeq v / (8 * (nMax : ℝ)) := h1
        _ ≤ uSeq v p / (8 * (nMax : ℝ)) := div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ uSeq v p := by rw [div_le_iff₀ (by positivity)]; nlinarith [uSeq_pos v p]
    linarith [uSeq_le_τSeq v p]
  have hτ_err : τSeq v ≤ 1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gapW v) ^ nMax) := by
    rw [τSeq_eq v]; exact min_le_right _ _
  -- 1) For j ∈ S3 - |L_j(x)| ≤ 1 / (2 * n * 2^n)
  have hLj : ∀ j ∈ S3, |(lagrangeBasis (rawNodes v p) j).eval x| ≤ 1 / (2 * (n : ℝ) * (2 : ℝ) ^ n) := by
    intro j hj
    have hj3 : 3 ≤ j.val := (Finset.mem_filter.mp hj).2
    have hji2 : j ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
    have h1 := lagrange_other_near_node hji2 (g := gapW v / 2) (δ := 2 * τSeq v)
      (by linarith [gapW_pos v]) (by linarith [gapW_le_one v]) (by linarith [τSeq_pos v])
      (rawNodes_mem_Icc v p) hx_Icc (fun l hl => rawNodes_ge2_sep v p (by omega) hl.symm) hx_e
    have h4g : 2 / (gapW v / 2) = 4 / gapW v := by ring
    rw [h4g] at h1
    have h4g1 : (1 : ℝ) ≤ 4 / gapW v := by rw [one_le_div (gapW_pos v)]; linarith [gapW_le_one v]
    have hpow : (4 / gapW v) ^ n ≤ (4 / gapW v) ^ nMax := pow_le_pow_right₀ h4g1 (by omega)
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ nMax := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn_le : (n : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast (by omega : n ≤ nMax)
    calc |(lagrangeBasis (rawNodes v p) j).eval x|
      _ ≤ (2 * τSeq v) * (4 / gapW v) ^ n := h1
      _ ≤ (2 * (1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gapW v) ^ nMax))) * (4 / gapW v) ^ nMax :=
          mul_le_mul (by linarith) hpow (by positivity) (by positivity)
      _ = 1 / (8 * (2 : ℝ) ^ nMax * (nMax : ℝ)) := by
          have : (4 / gapW v) ^ nMax ≠ 0 := by positivity
          field_simp; ring
      _ ≤ 1 / (2 * (n : ℝ) * (2 : ℝ) ^ n) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have hnMax_pos_r : (0 : ℝ) < (nMax : ℝ) := by dsimp [nMax]; unfold nStart; exact_mod_cast (by omega : 0 < firstChild v + 6 + B (depth v))
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  -- 2) |L_2(x) - 1| ≤ 1 / (2 * 2^n) via prod_sub_le!
  have hL2_sub : |(lagrangeBasis (rawNodes v p) i2).eval x - 1| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
    rw [lagrange_eval]
    have h1prod : (1 : ℝ) = ∏ _j ∈ Finset.univ.erase i2, (1 : ℝ) := by simp
    conv_lhs => rw [h1prod]
    have hsub := prod_sub_le (Finset.univ.erase i2)
      (fun j => (x - rawNodes v p j) / (rawNodes v p i2 - rawNodes v p j)) (fun _ => 1)
      (4 / gapW v) (4 * τSeq v / gapW v)
      (by rw [one_le_div (gapW_pos v)]; linarith [gapW_le_one v])
      (div_nonneg (by linarith [τSeq_pos v]) (gapW_pos v).le) (by
        intro j hj
        have hji2 : j ≠ i2 := Finset.ne_of_mem_erase hj
        have hsep : gapW v / 2 ≤ |rawNodes v p i2 - rawNodes v p j| :=
          rawNodes_ge2_sep v p (by dsimp [i2]; omega) hji2.symm
        have hden_pos : 0 < |rawNodes v p i2 - rawNodes v p j| := lt_of_lt_of_le (by linarith [gapW_pos v]) hsep
        have hden_ne : rawNodes v p i2 - rawNodes v p j ≠ 0 := abs_pos.mp hden_pos
        have hu1 : |(x - rawNodes v p j) / (rawNodes v p i2 - rawNodes v p j)| ≤ 4 / gapW v := by
          rw [abs_div]
          have hnum : |x - rawNodes v p j| ≤ 2 := by
            have hjI := rawNodes_mem_Icc v p j
            rw [abs_le]; constructor <;> linarith [hx_Icc.1, hx_Icc.2, hjI.1, hjI.2]
          calc |x - rawNodes v p j| / |rawNodes v p i2 - rawNodes v p j|
            _ ≤ 2 / (gapW v / 2) := div_le_div₀ (by norm_num) hnum (by linarith [gapW_pos v]) hsep
            _ = 4 / gapW v := by ring
        have hdiff_j : |(x - rawNodes v p j) / (rawNodes v p i2 - rawNodes v p j) - 1| ≤ 4 * τSeq v / gapW v := by
          rw [show (x - rawNodes v p j) / (rawNodes v p i2 - rawNodes v p j) - 1 =
              (x - rawNodes v p i2) / (rawNodes v p i2 - rawNodes v p j) by field_simp; ring, abs_div]
          calc |x - rawNodes v p i2| / |rawNodes v p i2 - rawNodes v p j|
            _ ≤ (2 * τSeq v) / (gapW v / 2) := div_le_div₀ (by linarith [τSeq_pos v]) hx_e (by linarith [gapW_pos v]) hsep
            _ = 4 * τSeq v / gapW v := by ring
        exact ⟨hu1, by rw [abs_one, one_le_div (gapW_pos v)]; linarith [gapW_le_one v], hdiff_j⟩)
    have hcard_le : (Finset.univ.erase i2 : Finset (Fin n)).card ≤ nMax - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i2), Finset.card_fin]; omega
    have h4g1 : (1 : ℝ) ≤ 4 / gapW v := by rw [one_le_div (gapW_pos v)]; linarith [gapW_le_one v]
    have hpow : (4 / gapW v) ^ (Finset.univ.erase i2 : Finset (Fin n)).card * (4 / gapW v) ≤ (4 / gapW v) ^ nMax := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h4g1 (by omega)
    have hcard_r : ((Finset.univ.erase i2 : Finset (Fin n)).card : ℝ) ≤ (nMax : ℝ) := by
      exact_mod_cast le_trans hcard_le (by omega)
    have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ nMax := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |∏ j ∈ Finset.univ.erase i2, (x - rawNodes v p j) / (rawNodes v p i2 - rawNodes v p j) - ∏ _j ∈ Finset.univ.erase i2, (1 : ℝ)|
      _ ≤ ((Finset.univ.erase i2 : Finset (Fin n)).card : ℝ) * (4 / gapW v) ^ (Finset.univ.erase i2 : Finset (Fin n)).card * (4 * τSeq v / gapW v) := hsub
      _ = ((Finset.univ.erase i2 : Finset (Fin n)).card : ℝ) * ((4 / gapW v) ^ (Finset.univ.erase i2 : Finset (Fin n)).card * (4 / gapW v)) * τSeq v := by ring
      _ ≤ (nMax : ℝ) * (4 / gapW v) ^ nMax * (1 / (16 * (2 : ℝ) ^ nMax * (nMax : ℝ) * (4 / gapW v) ^ nMax)) :=
          mul_le_mul (mul_le_mul hcard_r hpow (by positivity) (by positivity)) hτ_err (τSeq_pos v).le (by positivity)
      _ = 1 / (16 * (2 : ℝ) ^ nMax) := by
          have : (nMax : ℝ) ≠ 0 := by dsimp [nMax]; unfold nStart; exact_mod_cast (by omega : firstChild v + 6 + B (depth v) ≠ 0)
          have : (4 / gapW v) ^ nMax ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / (2 * (2 : ℝ) ^ n) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  -- 3) Sum over Fin n split as i0, i1, i2, S3
  have hpart : (Finset.univ : Finset (Fin n)) = insert i0 (insert i1 (insert i2 S3)) := by
    ext ⟨m, hm⟩
    simp [S3, Fin.ext_iff, i0, i1, i2]
    omega
  have hi0_ni : i0 ∉ insert i1 (insert i2 S3) := by simp [i0, i1, i2, S3, Fin.ext_iff]
  have hi1_ni : i1 ∉ insert i2 S3 := by simp [i1, i2, S3, Fin.ext_iff]
  have hi2_ni : i2 ∉ S3 := by simp [i2, S3]
  have hsum_split : ∑ i : Fin n, (lagrangeBasis (rawNodes v p) i).eval x =
      (lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x +
      (lagrangeBasis (rawNodes v p) i2).eval x + ∑ j ∈ S3, (lagrangeBasis (rawNodes v p) j).eval x := by
    rw [hpart, Finset.sum_insert hi0_ni, Finset.sum_insert hi1_ni, Finset.sum_insert hi2_ni]; ring
  have hS3_sum_abs : ∑ j ∈ S3, |(lagrangeBasis (rawNodes v p) j).eval x| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
    calc ∑ j ∈ S3, |(lagrangeBasis (rawNodes v p) j).eval x|
      _ ≤ ∑ _j ∈ S3, (1 / (2 * (n : ℝ) * (2 : ℝ) ^ n)) := Finset.sum_le_sum hLj
      _ = (S3.card : ℝ) * (1 / (2 * (n : ℝ) * (2 : ℝ) ^ n)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ) * (2 : ℝ) ^ n)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast le_trans (Finset.card_le_univ S3) (by rw [Fintype.card_fin])
      _ = 1 / (2 * (2 : ℝ) ^ n) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
  have hL01_sum : |(lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x| ≤
      1 / (2 : ℝ) ^ n := by
    have heq : (lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x =
        -((lagrangeBasis (rawNodes v p) i2).eval x - 1) - ∑ j ∈ S3, (lagrangeBasis (rawNodes v p) j).eval x := by
      linarith
    rw [heq]
    have h1 := abs_sub (-((lagrangeBasis (rawNodes v p) i2).eval x - 1)) (∑ j ∈ S3, (lagrangeBasis (rawNodes v p) j).eval x)
    rw [abs_neg] at h1
    have h2 := le_trans (Finset.abs_sum_le_sum_abs _ _) hS3_sum_abs
    have hring : 1 / (2 * (2 : ℝ) ^ n) + 1 / (2 * (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ n := by ring
    linarith
  -- 4) Rewrite interpPoly - f x cleanly
  have hinterp_eq : (interpPoly (rawNodes v p) f).eval x - f x =
      (f (ePt v p) - f x) +
      (f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1) +
      (f (rawNodes v p i0) - f x) * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x) +
      (f (rawNodes v p i1) - f (rawNodes v p i0)) * (lagrangeBasis (rawNodes v p) i1).eval x +
      ∑ j ∈ S3, (f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x := by
    have h1 : (interpPoly (rawNodes v p) f).eval x =
        ∑ i : Fin n, f (rawNodes v p i) * (lagrangeBasis (rawNodes v p) i).eval x := by
      simp only [interpPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]; rfl
    rw [h1, hpart, Finset.sum_insert hi0_ni, Finset.sum_insert hi1_ni, Finset.sum_insert hi2_ni]
    have hr2 : rawNodes v p i2 = ePt v p := by simp [rawNodes, i2]
    rw [hr2]
    have hfx : f x = f x * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x +
        (lagrangeBasis (rawNodes v p) i2).eval x + ∑ j ∈ S3, (lagrangeBasis (rawNodes v p) j).eval x) := by
      rw [← hsum_split, hsum1, mul_one]
    have hS3_eq : ∑ j ∈ S3, (f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x =
        ∑ j ∈ S3, f (rawNodes v p j) * (lagrangeBasis (rawNodes v p) j).eval x -
        f x * ∑ j ∈ S3, (lagrangeBasis (rawNodes v p) j).eval x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hS3_eq]; linarith
  rw [hinterp_eq]
  have hf_diff : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y - f x| ≤ 2 * Bnd := fun y hy => by
    linarith [abs_sub (f y) (f x), hBnd y hy, hBnd x hx_Icc]
  have hT2 : |(f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1)| ≤ 2 * Bnd / (2 : ℝ) ^ n := by
    rw [abs_mul]
    have h1 := mul_le_mul (hf_diff (ePt v p) (by have h := ePt_mem_Icc v p; exact ⟨by linarith [h.1], by linarith [h.2]⟩))
      hL2_sub (abs_nonneg _) (by positivity)
    calc |(f (ePt v p) - f x)| * |(lagrangeBasis (rawNodes v p) i2).eval x - 1|
      _ ≤ 2 * Bnd * (1 / (2 * (2 : ℝ) ^ n)) := h1
      _ = Bnd / (2 : ℝ) ^ n := by ring
      _ ≤ 2 * Bnd / (2 : ℝ) ^ n := by apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hT3 : |(f (rawNodes v p i0) - f x) * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x)| ≤
      2 * Bnd / (2 : ℝ) ^ n := by
    rw [abs_mul]
    calc |f (rawNodes v p i0) - f x| * |(lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x|
      _ ≤ (2 * Bnd) * (1 / (2 : ℝ) ^ n) :=
          mul_le_mul (hf_diff _ (rawNodes_mem_Icc v p i0)) hL01_sum (abs_nonneg _) (by positivity)
      _ = 2 * Bnd / (2 : ℝ) ^ n := by ring
  have hT4 : |(f (rawNodes v p i1) - f (rawNodes v p i0)) * (lagrangeBasis (rawNodes v p) i1).eval x| ≤
      32 * ((depth v + 1 : ℕ) : ℝ) * |f (sPt v (pairJ (depth v) p)) - f (sPt v (pairI (depth v) p))| := by
    have hr0 : rawNodes v p i0 = sPt v (pairI (depth v) p) := by simp [rawNodes, i0]
    have hr1 : rawNodes v p i1 = sPt v (pairJ (depth v) p) := by simp [rawNodes, i1]
    rw [hr0, hr1, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (lagrange_s1_near_child v p hx).2 (abs_nonneg _)
  have hT5 : |∑ j ∈ S3, (f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x| ≤
      2 * Bnd / (2 : ℝ) ^ n := by
    calc |∑ j ∈ S3, (f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x|
      _ ≤ ∑ j ∈ S3, |(f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ S3, (2 * Bnd) * |(lagrangeBasis (rawNodes v p) j).eval x| := by
          apply Finset.sum_le_sum; intro j hj; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_diff _ (rawNodes_mem_Icc v p j)) (abs_nonneg _)
      _ = (2 * Bnd) * ∑ j ∈ S3, |(lagrangeBasis (rawNodes v p) j).eval x| := (Finset.mul_sum ..).symm
      _ ≤ (2 * Bnd) * (1 / (2 * (2 : ℝ) ^ n)) := mul_le_mul_of_nonneg_left hS3_sum_abs (by positivity)
      _ = Bnd / (2 : ℝ) ^ n := by ring
      _ ≤ 2 * Bnd / (2 : ℝ) ^ n := by apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htri1 := abs_add_le
    ((f (ePt v p) - f x) + (f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1) +
     (f (rawNodes v p i0) - f x) * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x) +
     (f (rawNodes v p i1) - f (rawNodes v p i0)) * (lagrangeBasis (rawNodes v p) i1).eval x)
    (∑ j ∈ S3, (f (rawNodes v p j) - f x) * (lagrangeBasis (rawNodes v p) j).eval x)
  have htri2 := abs_add_le
    ((f (ePt v p) - f x) + (f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1) +
     (f (rawNodes v p i0) - f x) * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x))
    ((f (rawNodes v p i1) - f (rawNodes v p i0)) * (lagrangeBasis (rawNodes v p) i1).eval x)
  have htri3 := abs_add_le
    ((f (ePt v p) - f x) + (f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1))
    ((f (rawNodes v p i0) - f x) * ((lagrangeBasis (rawNodes v p) i0).eval x + (lagrangeBasis (rawNodes v p) i1).eval x))
  have htri4 := abs_add_le (f (ePt v p) - f x)
    ((f (ePt v p) - f x) * ((lagrangeBasis (rawNodes v p) i2).eval x - 1))
  have h6 : 2 * Bnd / (2 : ℝ) ^ n + 2 * Bnd / (2 : ℝ) ^ n + 2 * Bnd / (2 : ℝ) ^ n = 6 * Bnd / (2 : ℝ) ^ n := by ring
  change _ ≤ |f (ePt v p) - f x| + 6 * Bnd / (2 : ℝ) ^ n + _
  linarith

/-! ### Part 6: Sorted node array `sortedNodes` -/

/-- Sorted `n`-tuple of nodes in `[-1, 1]`, matching `rawNodes v p` up to permutation for `n ≥ 7`. -/
noncomputable def sortedNodes (n : ℕ) : Fin n → ℝ :=
  if hn : 7 ≤ n then
    let v := (exists_nDecomp hn).choose
    let p := (exists_nDecomp hn).choose_spec.choose
    let hnp : n = nStart v + p := (exists_nDecomp hn).choose_spec.choose_spec
    let raw : Fin n → ℝ := fun i => rawNodes v p (i.cast hnp)
    let hraw_inj : Function.Injective raw := fun _ _ h =>
      Fin.ext (by have := rawNodes_injective v p h; simpa [Fin.ext_iff] using this)
    let s : Finset ℝ := Finset.univ.image raw
    have hcard : s.card = n := by rw [Finset.card_image_of_injective _ hraw_inj, Finset.card_fin]
    fun i => (s.orderEmbOfFin hcard) i
  else
    fun i => -1 + 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1)

lemma sortedNodes_strictMono (n : ℕ) : StrictMono (sortedNodes n) := by
  unfold sortedNodes
  split_ifs with hn
  · exact (Finset.orderEmbOfFin _ _).strictMono
  · intro i j hij
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hij_r : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    have : 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1) < 2 * ((j.val : ℝ) + 1) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (by linarith) hden
    linarith

lemma sortedNodes_mem_Icc (n : ℕ) (i : Fin n) : sortedNodes n i ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold sortedNodes
  split_ifs with hn
  · dsimp only
    let v := (exists_nDecomp hn).choose
    let p := (exists_nDecomp hn).choose_spec.choose
    let hnp : n = nStart v + p := (exists_nDecomp hn).choose_spec.choose_spec
    let raw : Fin n → ℝ := fun j => rawNodes v p (j.cast hnp)
    have hraw_inj : Function.Injective raw := fun _ _ h =>
      Fin.ext (by have := rawNodes_injective v p h; simpa [Fin.ext_iff] using this)
    have hcard : (Finset.univ.image raw).card = n := by
      rw [Finset.card_image_of_injective _ hraw_inj, Finset.card_fin]
    have hmem := Finset.orderEmbOfFin_mem (Finset.univ.image raw) hcard i
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    change ((Finset.univ.image raw).orderEmbOfFin hcard) i ∈ Set.Icc (-1 : ℝ) 1
    rw [← hj]; exact rawNodes_mem_Icc _ _ _
  · have hi_le : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 0 ≤ 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
    have h2 : 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hden]; linarith
    exact ⟨by linarith, by linarith⟩

lemma sortedNodes_equiv_raw (v : ℕ) (p : Fin (B (depth v))) :
    ∃ e : Fin (nStart v + p) ≃ Fin (nStart v + p),
      sortedNodes (nStart v + p) ∘ e = rawNodes v p := by
  have hn : 7 ≤ nStart v + p.val := by
    have := lt_firstChild v; unfold nStart; omega
  let v' := (exists_nDecomp hn).choose
  let p' := (exists_nDecomp hn).choose_spec.choose
  have hnp' : nStart v + p.val = nStart v' + p'.val := (exists_nDecomp hn).choose_spec.choose_spec
  have hv_eq : v' = v := by
    have hfc_eq : firstChild v + p.val = firstChild v' + p'.val := by
      unfold nStart at hnp'; omega
    exact (parent_unique (p₁ := p) (p₂ := p') hfc_eq).symm
  have hp_eq : p'.val = p.val := by
    have h1 : nStart v' = nStart v := by rw [hv_eq]
    omega
  have hraw_eq : (fun i : Fin (nStart v + p) => rawNodes v' p' (i.cast hnp')) = rawNodes v p := by
    funext i
    have hcast : ∀ (u₁ u₂ : ℕ) (q₁ : Fin (B (depth u₁))) (q₂ : Fin (B (depth u₂)))
        (h : nStart u₁ + q₁ = nStart u₂ + q₂) (j : Fin (nStart u₁ + q₁)),
        u₁ = u₂ → q₁.val = q₂.val → rawNodes u₂ q₂ (j.cast h) = rawNodes u₁ q₁ j := by
      intro u₁ u₂ q₁ q₂ h j hu hq
      subst hu
      have : q₁ = q₂ := Fin.ext hq
      subst this; rfl
    exact hcast v v' p p' hnp' i hv_eq.symm hp_eq.symm
  let raw : Fin (nStart v + p) → ℝ := rawNodes v p
  have hraw_inj : Function.Injective raw := rawNodes_injective v p
  let s : Finset ℝ := Finset.univ.image raw
  have hcard : s.card = nStart v + p := by rw [Finset.card_image_of_injective _ hraw_inj, Finset.card_fin]
  have hsort_eq : sortedNodes (nStart v + p) = fun i => (s.orderEmbOfFin hcard) i := by
    unfold sortedNodes; rw [dif_pos hn]; dsimp only
    have hs_eq : Finset.univ.image (fun i : Fin (nStart v + p) => rawNodes v' p' (i.cast hnp')) = s := by
      rw [hraw_eq]
    have hcongr : ∀ (s₁ s₂ : Finset ℝ) (h₁ : s₁.card = nStart v + p) (h₂ : s₂.card = nStart v + p),
        s₁ = s₂ → (fun i => (s₁.orderEmbOfFin h₁) i) = (fun i => (s₂.orderEmbOfFin h₂) i) := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ _ _ hs_eq
  let emb := s.orderEmbOfFin hcard
  have hbij : ∀ j : Fin (nStart v + p), ∃ i : Fin (nStart v + p), emb i = raw j := by
    intro j
    have hmem : raw j ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hrange : raw j ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hrange
  let f : Fin (nStart v + p) → Fin (nStart v + p) := fun j => (hbij j).choose
  have hf_spec : ∀ j, emb (f j) = raw j := fun j => (hbij j).choose_spec
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    apply hraw_inj
    rw [← hf_spec j₁, ← hf_spec j₂, h]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  ext j
  rw [hsort_eq]
  exact hf_spec j

/-! ### Part 7: Everywhere divergence of the Lebesgue function on `[-1, 1]` -/

/-- Closed interval enclosing the subtree of node `u`. -/
noncomputable def treeIcc (u : ℕ) : Set ℝ :=
  Set.Icc (bPos u) (bPos u + 2 * (B (depth u) : ℝ) * sSeq u)

lemma sSeq_antitone : Antitone sSeq := by
  apply antitone_nat_of_succ_le
  intro v
  have h1 : (B (depth (v + 1)) : ℝ) * sSeq (v + 1) ≤ sSeq v / 4 :=
    (params_inv (v + 2)).2.2.1 (v + 1) (by omega) (by omega)
  have hB : (1 : ℝ) ≤ (B (depth (v + 1)) : ℝ) := by exact_mod_cast B_pos (depth (v + 1))
  have hs := sSeq_pos (v + 1)
  have hsv := sSeq_pos v
  nlinarith

lemma ρSeq_le_sSeq_eighth (v : ℕ) : ρSeq v ≤ sSeq v / 8 := by
  have h1 : ρSeq v ≤ uMinSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
    rw [ρSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : uMinSeq v ≤ uSeq v ⟨0, B_pos (depth v)⟩ := Finset.inf'_le _ (Finset.mem_univ _)
  have h3 : uSeq v ⟨0, B_pos (depth v)⟩ ≤ τSeq v := uSeq_le_τSeq v _
  have h4 : τSeq v ≤ gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
    rw [τSeq_eq v]; exact min_le_left _ _
  have h5 : gapW v ≤ sSeq v := min_le_left _ _
  have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
    unfold nStart; exact_mod_cast (by omega : 1 ≤ firstChild v + 6 + B (depth v))
  have hτ_le : τSeq v ≤ sSeq v / 8 := by
    calc τSeq v ≤ gapW v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := h4
      _ ≤ sSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := div_le_div_of_nonneg_right h5 (by positivity)
      _ ≤ sSeq v / 8 := div_le_div_of_nonneg_left (sSeq_pos v).le (by norm_num) (by linarith)
  have hu_le : uMinSeq v ≤ sSeq v / 8 := le_trans (le_trans h2 h3) hτ_le
  calc ρSeq v ≤ uMinSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := h1
    _ ≤ (sSeq v / 8) / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := div_le_div_of_nonneg_right hu_le (by positivity)
    _ ≤ sSeq v / 8 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sSeq_pos v]

lemma treeIcc_child_subset (v : ℕ) (p : Fin (B (depth v))) :
    treeIcc (firstChild v + p) ⊆ treeIcc v := by
  intro y hy
  unfold treeIcc at hy ⊢
  have hlt : v < firstChild v + p := by have := lt_firstChild v; omega
  have h1 := B_mul_sSeq_le_ρ_quarter_of_lt hlt
  have h2 := ρSeq_le_sSeq_eighth v
  rw [bPos_child] at hy
  have hp_le : (p.val : ℝ) + 1 ≤ (B (depth v) : ℝ) := by exact_mod_cast p.isLt
  constructor
  · have : 0 ≤ (p.val : ℝ) * sSeq v := mul_nonneg (Nat.cast_nonneg _) (sSeq_pos v).le
    linarith [hy.1]
  · nlinarith [hy.2, sSeq_pos v]

lemma treeIcc_disjoint_same_depth {u₁ u₂ : ℕ} (hd : depth u₁ = depth u₂) (hne : u₁ ≠ u₂) :
    Disjoint (treeIcc u₁) (treeIcc u₂) := by
  set k := depth u₁
  have hu1_mem : u₁ ∈ Finset.Ico (S k) (firstChild (S k)) := by
    rw [Finset.mem_Ico, firstChild_S]; exact depth_spec u₁
  have hu2_mem : u₂ ∈ Finset.Ico (S k) (firstChild (S k)) := by
    rw [Finset.mem_Ico, firstChild_S, hd]; exact depth_spec u₂
  have hsep : gSeq (S k) ≤ |bPos u₁ - bPos u₂| := frontier_sep (S k) u₁ hu1_mem u₂ hu2_mem hne
  have hwidth : ∀ u, depth u = k → 2 * (B (depth u) : ℝ) * sSeq u ≤ gSeq (S k) / 2 := by
    intro u hu
    have hSk_le : S k ≤ u := by rw [← hu]; exact (depth_spec u).1
    have hBs_Sk : (B (depth (S k)) : ℝ) * sSeq (S k) ≤ gSeq (S k) / 16 := by
      have hB_pos : (0 : ℝ) < (B (depth (S k)) : ℝ) := by exact_mod_cast (by have := B_pos (depth (S k)); omega : 0 < B (depth (S k)))
      have h1 : sSeq (S k) ≤ gSeq (S k) / (16 * (B (depth (S k)) : ℝ) * ((nStart (S k) + B (depth (S k)) : ℕ) : ℝ)) := by
        rw [sSeq_eq (S k)]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hn1 : (1 : ℝ) ≤ ((nStart (S k) + B (depth (S k)) : ℕ) : ℝ) := by
        unfold nStart; exact_mod_cast (by omega : 1 ≤ firstChild (S k) + 6 + B (depth (S k)))
      calc (B (depth (S k)) : ℝ) * sSeq (S k)
        _ ≤ (B (depth (S k)) : ℝ) * (gSeq (S k) / (16 * (B (depth (S k)) : ℝ) * ((nStart (S k) + B (depth (S k)) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hB_pos.le
        _ = gSeq (S k) / (16 * ((nStart (S k) + B (depth (S k)) : ℕ) : ℝ)) := by field_simp
        _ ≤ gSeq (S k) / 16 := div_le_div_of_nonneg_left (gSeq_pos (S k)).le (by norm_num) (by linarith)
    have hSk_d : depth (S k) = k := depth_eq_iff.mpr ⟨le_rfl, S_strictMono (Nat.lt_succ_self k)⟩
    have hs_le : sSeq u ≤ sSeq (S k) := sSeq_antitone hSk_le
    rw [hu]
    rw [hSk_d] at hBs_Sk
    have : (B k : ℝ) * sSeq u ≤ (B k : ℝ) * sSeq (S k) := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg _)
    have hring : 2 * (B k : ℝ) * sSeq u = 2 * ((B k : ℝ) * sSeq u) := by ring
    linarith [gSeq_pos (S k)]
  have hw1 := hwidth u₁ rfl
  have hw2 := hwidth u₂ hd.symm
  rw [Set.disjoint_left]
  intro y hy1 hy2
  unfold treeIcc at hy1 hy2
  rcases le_or_gt (bPos u₁) (bPos u₂) with hle | hgt
  · rw [abs_of_nonpos (by linarith)] at hsep
    linarith [hy1.2, hy2.1, gSeq_pos (S k)]
  · rw [abs_of_pos (by linarith)] at hsep
    linarith [hy1.1, hy2.2, gSeq_pos (S k)]

lemma treeIcc_ancestor_subset {u w : ℕ} (hdepth : depth w ≤ depth u) :
    ∃ a : ℕ, depth a = depth w ∧ treeIcc u ⊆ treeIcc a := by
  obtain ⟨d, hd⟩ : ∃ d, depth u = depth w + d := ⟨depth u - depth w, by omega⟩
  induction d generalizing u with
  | zero => exact ⟨u, by omega, Set.Subset.rfl⟩
  | succ d ih =>
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      have hd0 : depth 0 = 0 := depth_eq_iff.mpr ⟨le_rfl, by decide⟩
      omega
    obtain ⟨v, p, rfl⟩ := exists_parent hu_pos
    have hdv : depth v = depth w + d := by have := depth_child v p; omega
    obtain ⟨a, ha_d, ha_sub⟩ := ih (by omega) hdv
    exact ⟨a, ha_d, (treeIcc_child_subset v p).trans ha_sub⟩

lemma bPos_mem_treeIcc_ancestor {k₀ u : ℕ} (hk : k₀ ≤ depth u) :
    ∃ a ∈ Finset.Ico (S k₀) (S (k₀ + 1)), bPos u ∈ treeIcc a := by
  obtain ⟨a, ha_d, ha_sub⟩ := treeIcc_ancestor_subset (w := S k₀) (u := u)
    (by rw [depth_eq_iff.mpr ⟨le_rfl, S_strictMono (Nat.lt_succ_self k₀)⟩]; exact hk)
  have hSk_d : depth (S k₀) = k₀ := depth_eq_iff.mpr ⟨le_rfl, S_strictMono (Nat.lt_succ_self k₀)⟩
  rw [hSk_d] at ha_d
  refine ⟨a, Finset.mem_Ico.mpr (depth_eq_iff.mp ha_d), ha_sub ?_⟩
  unfold treeIcc
  exact ⟨le_rfl, by nlinarith [sSeq_pos u, show (0 : ℝ) ≤ (B (depth u) : ℝ) from Nat.cast_nonneg _]⟩

lemma τSeq_tendsto_zero : Tendsto τSeq atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun v => ((1 : ℝ) / 2) ^ v) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop 0] with v _
  rw [Real.norm_eq_abs, abs_of_pos (τSeq_pos v)]
  have h1 : τSeq v ≤ 1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
      (4 / gapW v) ^ (nStart v + B (depth v))) := by
    rw [τSeq_eq v]; exact min_le_right _ _
  have h4g1 : (1 : ℝ) ≤ 4 / gapW v := by rw [one_le_div (gapW_pos v)]; linarith [gapW_le_one v]
  have hpow1 : (1 : ℝ) ≤ (4 / gapW v) ^ (nStart v + B (depth v)) := one_le_pow₀ h4g1
  have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
    unfold nStart; exact_mod_cast (by omega : 1 ≤ firstChild v + 6 + B (depth v))
  have hv_le : v ≤ nStart v + B (depth v) := by
    have := lt_firstChild v; unfold nStart; omega
  have h2v : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (nStart v + B (depth v)) := pow_le_pow_right₀ (by norm_num) hv_le
  have hden : (2 : ℝ) ^ v ≤ 16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
      (4 / gapW v) ^ (nStart v + B (depth v)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (nStart v + B (depth v)) := by positivity
    have hstep1 : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) := by nlinarith
    have hstep2 : (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) ≤
        16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) := by nlinarith
    have hstep3 : 16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) ≤
        16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
          (4 / gapW v) ^ (nStart v + B (depth v)) := by
      exact le_mul_of_one_le_right (by positivity) hpow1
    linarith
  calc τSeq v
    _ ≤ 1 / (16 * (2 : ℝ) ^ (nStart v + B (depth v)) * ((nStart v + B (depth v) : ℕ) : ℝ) *
        (4 / gapW v) ^ (nStart v + B (depth v))) := h1
    _ ≤ 1 / (2 : ℝ) ^ v := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = ((1 : ℝ) / 2) ^ v := by rw [one_div_pow]

/-- Everywhere divergence: for EVERY `y ∈ [-1, 1]` and every `M`, `M ≤ lebesgueFun (sortedNodes n) y`
infinitely often! -/
lemma lebesgue_diverge_everywhere :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ lebesgueFun (sortedNodes n) y := by
  intro y hy M
  rw [Filter.frequently_atTop]
  intro N
  by_cases hC : ∀ k : ℕ, ∃ v : ℕ, depth v = k ∧ y ∈ treeIcc v
  · -- Case 1: y lies in the Cantor intersection!
    obtain ⟨Mnat, hMnat⟩ := exists_nat_gt (max M 1)
    set k := max N (16 * Mnat + 16)
    obtain ⟨v, hv_d, hy_v⟩ := hC k
    obtain ⟨u, hu_d, hy_u⟩ := hC (k + 1)
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      have hd0 : depth 0 = 0 := depth_eq_iff.mpr ⟨le_rfl, by decide⟩
      omega
    obtain ⟨v', p, rfl⟩ := exists_parent hu_pos
    have hv'_d : depth v' = k := by have := depth_child v' p; omega
    have hv_eq : v' = v := by
      by_contra hne
      have hdisj := treeIcc_disjoint_same_depth (hv'_d.trans hv_d.symm) hne
      exact Set.disjoint_left.mp hdisj (treeIcc_child_subset v' p hy_u) hy_v
    subst hv_eq
    have hy_near : |y - bPos (firstChild v' + p)| ≤ ρSeq v' := by
      have h1 : 0 ≤ y - bPos (firstChild v' + p) := sub_nonneg.mpr hy_u.1
      have h2 : y - bPos (firstChild v' + p) ≤ 2 * (B (depth (firstChild v' + p)) : ℝ) * sSeq (firstChild v' + p) := by
        linarith [hy_u.2]
      have h3 := B_mul_sSeq_le_ρ_quarter_of_lt (show v' < firstChild v' + p by have := lt_firstChild v'; omega)
      rw [abs_of_nonneg h1]; linarith [ρSeq_pos v']
    have hL1 := (lagrange_s1_near_child v' p hy_near).1
    obtain ⟨e, he⟩ := sortedNodes_equiv_raw v' p
    refine ⟨nStart v' + p.val, ?_, ?_⟩
    · have h1 : k ≤ v' := by
        have := (depth_spec v').1; rw [hv'_d] at this; exact le_trans (le_S k) this
      have h2 := lt_firstChild v'
      unfold nStart; omega
    · rw [← lebesgue_comp_equiv (sortedNodes (nStart v' + p.val)) e y, he]
      have hleb : |(lagrangeBasis (rawNodes v' p) ⟨1, by unfold nStart; omega⟩).eval y| ≤
          lebesgueFun (rawNodes v' p) y :=
        Finset.single_le_sum (f := fun i => |(lagrangeBasis (rawNodes v' p) i).eval y|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      have hM_le : M ≤ ((depth v' + 1 : ℕ) : ℝ) / 16 := by
        rw [hv'_d]
        have h1 : M < (Mnat : ℝ) := lt_of_le_of_lt (le_max_left M 1) hMnat
        have h2 : (16 * Mnat + 16 : ℕ) ≤ k := le_max_right _ _
        have h3 : (16 * (Mnat : ℝ) + 16) ≤ (k : ℝ) := by exact_mod_cast h2
        push_cast; linarith
      linarith
  · -- Case 2: y ∉ treeIcc v for all v at some depth k₀!
    push Not at hC
    obtain ⟨k₀, hk₀⟩ := hC
    -- Positive distance dC from y to the finite union of closed intervals treeIcc u (depth u = k₀)
    have hne_fin : (Finset.Ico (S k₀) (S (k₀ + 1))).Nonempty :=
      Finset.nonempty_Ico.mpr (S_strictMono (Nat.lt_succ_self k₀))
    let distIcc : ℕ → ℝ := fun u =>
      if y < bPos u then bPos u - y else y - (bPos u + 2 * (B (depth u) : ℝ) * sSeq u)
    have hdist_pos : ∀ u ∈ Finset.Ico (S k₀) (S (k₀ + 1)), 0 < distIcc u := by
      intro u hu
      have hu_d : depth u = k₀ := depth_eq_iff.mpr (Finset.mem_Ico.mp hu)
      have hnot : y ∉ treeIcc u := hk₀ u hu_d
      unfold treeIcc Set.Icc at hnot; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
      dsimp only [distIcc]; split_ifs with hlt
      · linarith
      · rcases hnot with h1 | h2
        · exact (hlt h1).elim
        · linarith
    let dC : ℝ := (Finset.Ico (S k₀) (S (k₀ + 1))).inf' hne_fin distIcc
    have hdC_pos : 0 < dC := (Finset.lt_inf'_iff hne_fin).mpr hdist_pos
    have hdC_sep : ∀ u ∈ Finset.Ico (S k₀) (S (k₀ + 1)), ∀ z ∈ treeIcc u, dC ≤ |y - z| := by
      intro u hu z hz
      have hle : dC ≤ distIcc u := Finset.inf'_le distIcc hu
      dsimp only [distIcc] at hle
      unfold treeIcc at hz
      split_ifs at hle with hlt
      · rw [abs_of_neg (by linarith [hz.1])]; linarith [hz.1]
      · have hu_d : depth u = k₀ := depth_eq_iff.mpr (Finset.mem_Ico.mp hu)
        have hnot : y ∉ treeIcc u := hk₀ u hu_d
        unfold treeIcc Set.Icc at hnot; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · exact (hlt h1).elim
        · rw [abs_of_pos (by linarith [hz.2])]; linarith [hz.2]
    -- Choose parity par ∈ {0, 1} so y is at distance ≥ 1/32 from the close-pair & dummy zones!
    let par : ℕ := if y ≤ (21 : ℝ) / 32 then 1 else 0
    let d : ℝ := min (dC / 2) (1 / 32)
    have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
    have hd_le1 : d ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    -- Find V0 such that τSeq v ≤ dC / 2 for all v ≥ V0
    obtain ⟨V0, hV0⟩ := (Metric.tendsto_atTop.mp τSeq_tendsto_zero) (dC / 2) (by linarith)
    obtain ⟨K1, hK1⟩ := exists_nat_gt (max (4 / d) (max M 2))
    let k_base := max (max k₀ N) (max V0 K1)
    let k := if k_base % 2 = par then k_base else k_base + 1
    have hk_par : k % 2 = par := by
      dsimp only [k, par]; split_ifs <;> omega
    have hk_ge_k0 : k₀ ≤ k := by dsimp only [k, k_base]; split_ifs <;> omega
    have hk_ge_N : N ≤ k := by dsimp only [k, k_base]; split_ifs <;> omega
    have hk_ge_V0 : V0 ≤ k := by dsimp only [k, k_base]; split_ifs <;> omega
    have hk_ge_K1 : K1 ≤ k := by dsimp only [k, k_base]; split_ifs <;> omega
    let v := S k
    have hv_d : depth v = k := depth_eq_iff.mpr ⟨le_rfl, S_strictMono (Nat.lt_succ_self k)⟩
    have hv_ge_k : k ≤ v := le_S k
    have hτ_le : τSeq v ≤ dC / 2 := by
      have h := hV0 v (le_trans hk_ge_V0 hv_ge_k)
      rw [Real.dist_eq, sub_zero, abs_of_pos (τSeq_pos v)] at h
      exact h.le
    let p0 : Fin (B (depth v)) := ⟨0, B_pos (depth v)⟩
    -- Show |y - rawNodes v p0 idx| ≥ d for EVERY idx!
    have hfar : ∀ idx : Fin (nStart v + p0), d ≤ |y - rawNodes v p0 idx| := by
      intro idx
      have hd_dC : d ≤ dC / 2 := min_le_left _ _
      have hd_32 : d ≤ 1 / 32 := min_le_right _ _
      have hzone_sep : ∀ z : ℝ,
          ((depth v % 2 = 0 ∧ (z ∈ Set.Icc (-1 : ℝ) (-7 / 8) ∨ z ∈ Set.Ioo ((9 : ℝ) / 16) (5 / 8))) ∨
           (depth v % 2 ≠ 0 ∧ (z ∈ Set.Icc ((7 : ℝ) / 8) 1 ∨ z ∈ Set.Ioo ((11 : ℝ) / 16) (3 / 4)))) →
          (1 : ℝ) / 32 ≤ |y - z| := by
        intro z hz
        rw [hv_d, hk_par] at hz
        dsimp only [par] at hz
        by_cases hy21 : y ≤ (21 : ℝ) / 32
        · rw [if_pos hy21] at hz
          rcases hz with ⟨h0, _⟩ | ⟨_, hz1 | hz2⟩
          · omega
          · rw [abs_of_neg (by linarith [hz1.1])]; linarith [hz1.1]
          · rw [abs_of_neg (by linarith [hz2.1])]; linarith [hz2.1]
        · rw [if_neg hy21] at hz
          rcases hz with ⟨_, hz1 | hz2⟩ | ⟨h1, _⟩
          · rw [abs_of_pos (by linarith [hz1.2])]; linarith [hz1.2]
          · rw [abs_of_pos (by linarith [hz2.2])]; linarith [hz2.2]
          · omega
      unfold rawNodes
      split_ifs with h0 h1 h2
      · have hs := sPt_mem_Icc v (le_trans (pairI_lt_pairJ (depth v) p0).le (pairJ_le (depth v) p0))
        by_cases hpar : depth v % 2 = 0
        · exact le_trans hd_32 (hzone_sep _ (Or.inl ⟨hpar, Or.inl (hs.1 hpar)⟩))
        · exact le_trans hd_32 (hzone_sep _ (Or.inr ⟨hpar, Or.inl (hs.2 hpar)⟩))
      · have hs := sPt_mem_Icc v (pairJ_le (depth v) p0)
        by_cases hpar : depth v % 2 = 0
        · exact le_trans hd_32 (hzone_sep _ (Or.inl ⟨hpar, Or.inl (hs.1 hpar)⟩))
        · exact le_trans hd_32 (hzone_sep _ (Or.inr ⟨hpar, Or.inl (hs.2 hpar)⟩))
      · -- ePt v p0 = bPos (firstChild v + p0) + uSeq v p0
        have hu_d : k₀ ≤ depth (firstChild v + p0) := by rw [depth_child, hv_d]; omega
        obtain ⟨a, ha_mem, ha_in⟩ := bPos_mem_treeIcc_ancestor hu_d
        have hsep_b := hdC_sep a ha_mem _ ha_in
        unfold ePt
        have htri : |y - bPos (firstChild v + p0)| - |uSeq v p0| ≤ |y - (bPos (firstChild v + p0) + uSeq v p0)| := by
          have := abs_sub_abs_le_abs_sub (y - bPos (firstChild v + p0)) (uSeq v p0)
          simpa [sub_sub] using this
        rw [abs_of_pos (uSeq_pos v p0)] at htri
        linarith [uSeq_le_τSeq v p0]
      · -- wNode sSeq v p0 idx
        unfold wNode; dsimp only
        split_ifs with hw1 hw2 hw3
        · have hu_d : k₀ ≤ depth (v + 1 + (idx.val - 3)) :=
            le_trans hk_ge_k0 (by rw [← hv_d]; exact depth_mono (by omega))
          obtain ⟨a, ha_mem, ha_in⟩ := bPos_mem_treeIcc_ancestor hu_d
          change d ≤ |y - bPos (v + 1 + (idx.val - 3))|
          linarith [hdC_sep a ha_mem _ ha_in]
        · have hu_d : k₀ ≤ depth (firstChild v + (idx.val - (firstChild v - v + 2))) :=
            le_trans hk_ge_k0 (by rw [← hv_d]; exact depth_mono (by have := lt_firstChild v; omega))
          obtain ⟨a, ha_mem, ha_in⟩ := bPos_mem_treeIcc_ancestor hu_d
          change d ≤ |y - bPos (firstChild v + (idx.val - (firstChild v - v + 2)))|
          linarith [hdC_sep a ha_mem _ ha_in]
        · have hu_d : k₀ ≤ depth (firstChild v + (idx.val - (firstChild v - v + 2) + 1)) :=
            le_trans hk_ge_k0 (by rw [← hv_d]; exact depth_mono (by have := lt_firstChild v; omega))
          obtain ⟨a, ha_mem, ha_in⟩ := bPos_mem_treeIcc_ancestor hu_d
          change d ≤ |y - bPos (firstChild v + (idx.val - (firstChild v - v + 2) + 1))|
          linarith [hdC_sep a ha_mem _ ha_in]
        · have hdm := dummyPos_mem (depth v) (nStart v + p0.val - (firstChild v - v + B (depth v) + 1))
            (idx.val - (firstChild v - v + B (depth v) + 1)) (by omega)
          by_cases hpar : depth v % 2 = 0
          · exact le_trans hd_32 (hzone_sep _ (Or.inl ⟨hpar, Or.inr (hdm.1 hpar)⟩))
          · exact le_trans hd_32 (hzone_sep _ (Or.inr ⟨hpar, Or.inr (hdm.2 hpar)⟩))
    have hL1 := lagrange_s1_far v p0 hd_pos hd_le1 hfar
    obtain ⟨e, he⟩ := sortedNodes_equiv_raw v p0
    refine ⟨nStart v + p0.val, ?_, ?_⟩
    · have := lt_firstChild v; unfold nStart; omega
    · rw [← lebesgue_comp_equiv (sortedNodes (nStart v + p0.val)) e y, he]
      have hleb : |(lagrangeBasis (rawNodes v p0) ⟨1, by unfold nStart; omega⟩).eval y| ≤
          lebesgueFun (rawNodes v p0) y :=
        Finset.single_le_sum (f := fun i => |(lagrangeBasis (rawNodes v p0) i).eval y|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      have hbase_ge2 : (2 : ℝ) ≤ d * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) / 2 := by
        have h1 : 4 / d < (K1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK1
        have h2 : K1 ≤ nStart v + B (depth v) + 1 := by
          have := lt_firstChild v; unfold nStart; omega
        have h3 : (K1 : ℝ) ≤ ((nStart v + B (depth v) + 1 : ℕ) : ℝ) := by exact_mod_cast h2
        have h4 : 4 / d ≤ ((nStart v + B (depth v) + 1 : ℕ) : ℝ) := by linarith
        rw [div_le_iff₀ hd_pos] at h4
        linarith
      have hpow_ge : M ≤ (d * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) / 2) ^ (nStart v + B (depth v)) := by
        have hM_lt : M < (K1 : ℝ) := lt_of_le_of_lt (le_trans (le_max_left M 2) (le_max_right _ _)) hK1
        have hK1_le : (K1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
          have := lt_firstChild v; unfold nStart; exact_mod_cast (by omega : K1 ≤ firstChild v + 6 + B (depth v))
        have h2pow : ((nStart v + B (depth v) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (nStart v + B (depth v)) := by
          exact_mod_cast Nat.lt_two_pow_self.le
        have hpow_mono : (2 : ℝ) ^ (nStart v + B (depth v)) ≤
            (d * ((nStart v + B (depth v) + 1 : ℕ) : ℝ) / 2) ^ (nStart v + B (depth v)) :=
          pow_le_pow_left₀ (by norm_num) hbase_ge2 _
        linarith
      linarith

/-! ### Part 8: Pointwise convergence for every continuous function `f` on `[-1, 1]` -/

/-- Pigeonhole-selected pair index `p : Fin (B (depth v))` for `f` at node `v`. -/
noncomputable def chooseP (f : ℝ → ℝ) (v : ℕ) : Fin (B (depth v)) :=
  let y : Fin (depth v + 2) → ℝ := fun t => f (sPt v t.val)
  let h := pigeonhole_fin (k := depth v + 1) (by omega) y
  let i := h.choose
  let j := h.choose_spec.choose
  let hij : i.val < j.val := h.choose_spec.choose_spec.1
  let hj : j.val ≤ depth v + 1 := Nat.lt_succ_iff.mp j.isLt
  (exists_pair_eq (depth v) hij hj).choose

lemma chooseP_spec (f : ℝ → ℝ) (v : ℕ) :
    ((depth v + 1 : ℕ) : ℝ) *
      |f (sPt v (pairJ (depth v) (chooseP f v))) - f (sPt v (pairI (depth v) (chooseP f v)))| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) -
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) := by
  let y : Fin (depth v + 2) → ℝ := fun t => f (sPt v t.val)
  let h := pigeonhole_fin (k := depth v + 1) (by omega) y
  let i := h.choose
  let j := h.choose_spec.choose
  have hij : i.val < j.val := h.choose_spec.choose_spec.1
  have hgap := h.choose_spec.choose_spec.2
  have hj : j.val ≤ depth v + 1 := Nat.lt_succ_iff.mp j.isLt
  have hp := (exists_pair_eq (depth v) hij hj).choose_spec
  change ((depth v + 1 : ℕ) : ℝ) *
      |f (sPt v (pairJ (depth v) (exists_pair_eq (depth v) hij hj).choose)) -
       f (sPt v (pairI (depth v) (exists_pair_eq (depth v) hij hj).choose))| ≤ _
  rw [hp.1, hp.2]
  have hk_pos : (0 : ℝ) < ((depth v + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hk_pos] at hgap
  linarith

/-- Infinite branch `branch f k` following `chooseP f` at every depth `k`. -/
noncomputable def branch (f : ℝ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => firstChild (branch f k) + chooseP f (branch f k)

lemma branch_depth (f : ℝ → ℝ) (k : ℕ) : depth (branch f k) = k := by
  induction k with
  | zero => simp only [branch]; exact depth_eq_iff.mpr ⟨le_rfl, by decide⟩
  | succ k ih => simp only [branch]; rw [depth_child, ih]

lemma branch_strictMono (f : ℝ → ℝ) : StrictMono (branch f) :=
  strictMono_nat_of_lt_succ fun k => by
    simp only [branch]; have := lt_firstChild (branch f k); omega

lemma branch_hits_frontier (f : ℝ → ℝ) (v : ℕ) :
    ∃ k : ℕ, branch f k ∈ Finset.Ico v (firstChild v) := by
  have hex : ∃ k, firstChild v ≤ branch f k := by
    refine ⟨firstChild v, ?_⟩
    exact (branch_strictMono f).id_le (firstChild v)
  set k1 := Nat.find hex
  have hk1_ge : firstChild v ≤ branch f k1 := Nat.find_spec hex
  have hk1_pos : 1 ≤ k1 := by
    by_contra h0; have : k1 = 0 := by omega
    rw [this, branch] at hk1_ge; have := lt_firstChild v; omega
  set k := k1 - 1
  have hk_lt : branch f k < firstChild v := by
    have hmin := Nat.find_min hex (m := k) (by omega)
    omega
  have hk_ge : v ≤ branch f k := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : firstChild (branch f k + 1) ≤ firstChild v := firstChild_strictMono.monotone (by omega)
    have h2 : branch f k1 = branch f (k + 1) := by congr 1; omega
    rw [h2, branch] at hk1_ge
    rw [firstChild] at h1
    have := (chooseP f (branch f k)).isLt
    omega
  exact ⟨k, Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩⟩

lemma branch_bPos_mono (f : ℝ → ℝ) : Monotone (fun k => bPos (branch f k)) :=
  monotone_nat_of_le_succ fun k => by
    simp only [branch]; rw [bPos_child]
    have : 0 ≤ ((chooseP f (branch f k)).val : ℝ) * sSeq (branch f k) :=
      mul_nonneg (Nat.cast_nonneg _) (sSeq_pos _).le
    linarith

/-- For every continuous `f : [-1, 1] → ℝ`, there exists `x ∈ [-1, 1]` where
`(interpPoly (sortedNodes n) f).eval x → f x`. -/
lemma interp_converge_exists (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => (interpPoly (sortedNodes n) f).eval x) atTop (𝓝 (f x)) := by
  let x : ℝ := ⨆ k : ℕ, bPos (branch f k)
  have hbdd : BddAbove (Set.range (fun k : ℕ => bPos (branch f k))) :=
    ⟨1 / 4, by rintro _ ⟨k, rfl⟩; exact (bPos_mem_Icc _).2⟩
  have hx_ge : ∀ k, bPos (branch f k) ≤ x := fun k => le_ciSup hbdd k
  have hx_in_tree : ∀ k, x ∈ treeIcc (branch f k) := by
    intro k
    refine ⟨hx_ge k, ciSup_le fun j => ?_⟩
    by_cases hjk : j ≤ k
    · have h1 := branch_bPos_mono f hjk
      have h2 : 0 ≤ 2 * (B (depth (branch f k)) : ℝ) * sSeq (branch f k) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sSeq_pos _).le
      linarith
    · have hsub : ∀ m, treeIcc (branch f (k + m)) ⊆ treeIcc (branch f k) := by
        intro m; induction m with
        | zero => exact Set.Subset.rfl
        | succ m ih =>
          rw [← add_assoc]
          exact (treeIcc_child_subset (branch f (k + m)) (chooseP f (branch f (k + m)))).trans ih
      have hj_eq : j = k + (j - k) := by omega
      rw [hj_eq]
      have hmem : bPos (branch f (k + (j - k))) ∈ treeIcc (branch f (k + (j - k))) :=
        ⟨le_rfl, by nlinarith [sSeq_pos (branch f (k + (j - k))), show (0 : ℝ) ≤ (B (depth (branch f (k + (j - k)))) : ℝ) from Nat.cast_nonneg _]⟩
      exact (hsub (j - k) hmem).2
  have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 := hx_ge 0
    have hle : x ≤ 1 / 4 := ciSup_le fun k => (bPos_mem_Icc _).2
    rw [branch, bPos_zero] at h0
    exact ⟨by linarith, by linarith⟩
  refine ⟨x, hx_Icc, ?_⟩
  obtain ⟨Bnd, hBnd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hBnd_abs : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y| ≤ Bnd := fun y hy => by
    simpa [Real.norm_eq_abs] using hBnd y hy
  have hBnd_nn : 0 ≤ Bnd := le_trans (abs_nonneg _) (hBnd_abs 0 (by constructor <;> norm_num))
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Continuity of f at x, at -1, and at 1
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuousWithinAt_iff.mp (hf x hx_Icc) (η / 4) (by linarith)
  obtain ⟨δm, hδm_pos, hδm⟩ := Metric.continuousWithinAt_iff.mp (hf (-1) (by constructor <;> norm_num)) (η / 256) (by linarith)
  obtain ⟨δp, hδp_pos, hδp⟩ := Metric.continuousWithinAt_iff.mp (hf 1 (by constructor <;> norm_num)) (η / 256) (by linarith)
  -- Thresholds for 6*Bnd/2^n < η/4, τSeq v < δx/4, ρSeq v < δx/4, 1/(16*nMax) < min δm δp
  have hB_zero : Tendsto (fun n : ℕ => 6 * Bnd / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [div_eq_mul_inv, one_div_pow] using (tendsto_const_nhds (x := 6 * Bnd)).mul h
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hB_zero) (η / 4) (by linarith)
  obtain ⟨V1, hV1⟩ := (Metric.tendsto_atTop.mp τSeq_tendsto_zero) (δx / 4) (by linarith)
  obtain ⟨V2, hV2⟩ := exists_nat_gt (1 / (16 * min δm δp))
  let N0 := max (max N1 7) (nStart (max V1 V2))
  refine ⟨N0, fun n hn => ?_⟩
  have hn7 : 7 ≤ n := le_trans (le_trans (le_max_right N1 7) (le_max_left _ _)) hn
  obtain ⟨v, p, hnp⟩ := exists_nDecomp hn7
  have hv_ge : max V1 V2 ≤ v := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : nStart (v + 1) ≤ nStart (max V1 V2) := nStart_strictMono.monotone (by omega)
    rw [nStart_succ] at h1
    have h2 : nStart (max V1 V2) ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hτ_small : τSeq v < δx / 4 := by
    have h := hV1 v (le_trans (le_max_left V1 V2) hv_ge)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (τSeq_pos v)] at h
  have hρ_small : ρSeq v < δx / 4 := by
    have h1 : ρSeq v ≤ uMinSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := by
      rw [ρSeq_eq v]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : uMinSeq v ≤ τSeq v := le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, B_pos (depth v)⟩)) (uSeq_le_τSeq v _)
    have hn1 : (1 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
      unfold nStart; exact_mod_cast (by omega : 1 ≤ firstChild v + 6 + B (depth v))
    have h3 : ρSeq v ≤ τSeq v := by
      calc ρSeq v ≤ uMinSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := h1
        _ ≤ τSeq v / (8 * ((nStart v + B (depth v) : ℕ) : ℝ)) := div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ τSeq v := by rw [div_le_iff₀ (by positivity)]; nlinarith [τSeq_pos v]
    linarith
  have hB_small : 6 * Bnd / (2 : ℝ) ^ n < η / 4 := by
    have h := hN1 n (le_trans (le_trans (le_max_left N1 7) (le_max_left _ _)) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨e, he⟩ := sortedNodes_equiv_raw v p
  rw [hnp, Real.dist_eq, ← interp_comp_equiv (sortedNodes (nStart v + p.val)) e f, he]
  rw [hnp] at hB_small
  obtain ⟨k, hk_mem⟩ := branch_hits_frontier f v
  have hk_Ico := Finset.mem_Ico.mp hk_mem
  -- Helper - for any w > v with x ∈ treeIcc w, |x - bPos w| ≤ ρSeq v
  have hnear_of_gt : ∀ w, v < w → x ∈ treeIcc w → |x - bPos w| ≤ ρSeq v := by
    intro w hvw hxw
    have h1 : 0 ≤ x - bPos w := sub_nonneg.mpr hxw.1
    have h2 : x - bPos w ≤ 2 * (B (depth w) : ℝ) * sSeq w := by linarith [hxw.2]
    have h3 := B_mul_sSeq_le_ρ_quarter_of_lt hvw
    rw [abs_of_nonneg h1]; linarith [ρSeq_pos v]
  by_cases hkv : branch f k = v
  · -- branch f k = v, so branch f (k + 1) = firstChild v + chooseP f v
    let q : Fin (B (depth v)) := chooseP f v
    have hbr1 : branch f (k + 1) = firstChild v + q.val := by
      have hcast : ∀ (u₁ u₂ : ℕ), u₁ = u₂ →
          firstChild u₁ + (chooseP f u₁).val = firstChild u₂ + (chooseP f u₂).val := by
        rintro _ _ rfl; rfl
      exact hcast (branch f k) v hkv
    have hx_q : |x - bPos (firstChild v + q.val)| ≤ ρSeq v := by
      rw [← hbr1]
      exact hnear_of_gt _ (by rw [hbr1]; have := lt_firstChild v; omega) (hx_in_tree (k + 1))
    by_cases hpq : p = q
    · -- Subcase C: p = chooseP f v! Use interp_err_at_ePt + Pigeonhole!
      subst hpq
      have herr := interp_err_at_ePt v q hBnd_abs hx_Icc hx_q
      have hfe_lt : |f (ePt v q) - f x| < η / 4 := by
        have he_Icc : ePt v q ∈ Set.Icc (-1 : ℝ) 1 := by
          have h := ePt_mem_Icc v q; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        have hdist : dist (ePt v q) x < δx := by
          rw [Real.dist_eq, abs_sub_comm, ePt]
          have htri : |x - (bPos (firstChild v + q) + uSeq v q)| ≤ |x - bPos (firstChild v + q)| + |uSeq v q| := by
            have := abs_sub_le x (bPos (firstChild v + q)) (bPos (firstChild v + q) + uSeq v q)
            simpa using this
          rw [abs_of_pos (uSeq_pos v q)] at htri
          linarith [uSeq_le_τSeq v q]
        simpa [Real.dist_eq] using hδx he_Icc hdist
      have hpig := chooseP_spec f v
      have hosc : Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) -
          Finset.univ.inf' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) ≤ η / 128 := by
        have hs_close : ∀ t : Fin (depth v + 2), |sPt v t.val - basePt (depth v)| < min δm δp := by
          intro t
          have h1 := sPt_dist_base v (Nat.lt_succ_iff.mp t.isLt)
          have hV2_le : (V2 : ℝ) ≤ ((nStart v + B (depth v) : ℕ) : ℝ) := by
            have : V2 ≤ v := le_trans (le_max_right V1 V2) hv_ge
            have := lt_firstChild v; unfold nStart; exact_mod_cast (by omega : V2 ≤ firstChild v + 6 + B (depth v))
          have hmin_pos : 0 < min δm δp := lt_min hδm_pos hδp_pos
          have hnMax_pos : (0 : ℝ) < ((nStart v + B (depth v) : ℕ) : ℝ) := by
            unfold nStart; exact_mod_cast (by omega : 0 < firstChild v + 6 + B (depth v))
          have h2 : 1 / (16 * min δm δp) < ((nStart v + B (depth v) : ℕ) : ℝ) := lt_of_lt_of_le hV2 hV2_le
          have h3 : 1 / (16 * ((nStart v + B (depth v) : ℕ) : ℝ)) < min δm δp := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ (by positivity)] at h2
            linarith
          exact lt_of_le_of_lt h1 h3
        have hf_close : ∀ t : Fin (depth v + 2), |f (sPt v t.val) - f (basePt (depth v))| < η / 256 := by
          intro t
          have ht_le : t.val ≤ depth v + 1 := Nat.lt_succ_iff.mp t.isLt
          have hsm := sPt_mem_Icc v ht_le
          have hsc := hs_close t
          by_cases hpar : depth v % 2 = 0
          · have hbase : basePt (depth v) = -1 := by unfold basePt; rw [if_pos hpar]
            rw [hbase] at hsc ⊢
            have ht_Icc : sPt v t.val ∈ Set.Icc (-1 : ℝ) 1 := by
              have h := hsm.1 hpar; exact ⟨h.1, by linarith [h.2]⟩
            simpa [Real.dist_eq] using hδm ht_Icc (by rw [Real.dist_eq]; exact lt_of_lt_of_le hsc (min_le_left _ _))
          · have hbase : basePt (depth v) = 1 := by unfold basePt; rw [if_neg hpar]
            rw [hbase] at hsc ⊢
            have ht_Icc : sPt v t.val ∈ Set.Icc (-1 : ℝ) 1 := by
              have h := hsm.2 hpar; exact ⟨by linarith [h.1], h.2⟩
            simpa [Real.dist_eq] using hδp ht_Icc (by rw [Real.dist_eq]; exact lt_of_lt_of_le hsc (min_le_right _ _))
        have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) ≤
            f (basePt (depth v)) + η / 256 := by
          rw [Finset.sup'_le_iff]; intro t _
          have := (abs_lt.mp (hf_close t)).2; linarith
        have hinf_ge : f (basePt (depth v)) - η / 256 ≤
            Finset.univ.inf' Finset.univ_nonempty (fun t : Fin (depth v + 2) => f (sPt v t.val)) := by
          rw [Finset.le_inf'_iff]; intro t _
          have := (abs_lt.mp (hf_close t)).1; linarith
        linarith
      have hterm4 : 32 * ((depth v + 1 : ℕ) : ℝ) *
          |f (sPt v (pairJ (depth v) q)) - f (sPt v (pairI (depth v) q))| ≤ η / 4 := by
        have hring : 32 * ((depth v + 1 : ℕ) : ℝ) *
            |f (sPt v (pairJ (depth v) q)) - f (sPt v (pairI (depth v) q))| =
            32 * (((depth v + 1 : ℕ) : ℝ) *
              |f (sPt v (pairJ (depth v) q)) - f (sPt v (pairI (depth v) q))|) := by ring
        linarith
      linarith
    · -- Subcase B: p ≠ chooseP f v, so bPos (firstChild v + q) is a sibling node in rawNodes v p!
      let Fv := firstChild v - v
      let Bv := B (depth v)
      let r : ℕ := if q.val < p.val then q.val else q.val - 1
      have hne_pq : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have hr_lt : r < Bv - 1 := by dsimp [r, Bv]; split_ifs <;> omega
      have hidx_lt : Fv + 2 + r < nStart v + p.val := by
        have := nStart_ge_needed v; dsimp [Fv, Bv] at *; omega
      let i₀ : Fin (nStart v + p) := ⟨Fv + 2 + r, hidx_lt⟩
      have hi₀_eq : rawNodes v p i₀ = bPos (firstChild v + q.val) := by
        have hltfc := lt_firstChild v
        unfold rawNodes wNode; dsimp only [i₀, Fv, Bv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
        change bPos (firstChild v + (if firstChild v - v + 2 + r - (firstChild v - v + 2) < p.val then
          firstChild v - v + 2 + r - (firstChild v - v + 2) else firstChild v - v + 2 + r - (firstChild v - v + 2) + 1)) = _
        congr 1; dsimp only [r]; split_ifs <;> omega
      have herr := interp_err_near_node v p i₀ hBnd_abs hx_Icc (by rw [hi₀_eq]; exact hx_q)
      have hf_lt : |f (rawNodes v p i₀) - f x| < η / 4 := by
        have hdist : dist (rawNodes v p i₀) x < δx := by
          rw [Real.dist_eq, abs_sub_comm, hi₀_eq]; linarith
        simpa [Real.dist_eq] using hδx (rawNodes_mem_Icc v p i₀) hdist
      have hB2_le : 2 * Bnd / (2 : ℝ) ^ (nStart v + p.val) ≤ 6 * Bnd / (2 : ℝ) ^ (nStart v + p.val) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  · -- Subcase A: v < branch f k < firstChild v, so bPos (branch f k) is a frontier node in rawNodes v p!
    have hvk : v < branch f k := by omega
    have hidx_lt : 3 + (branch f k - (v + 1)) < nStart v + p.val := by
      have := nStart_ge_needed v; have := B_pos (depth v); omega
    let i₀ : Fin (nStart v + p) := ⟨3 + (branch f k - (v + 1)), hidx_lt⟩
    have hi₀_eq : rawNodes v p i₀ = bPos (branch f k) := by
      unfold rawNodes wNode; dsimp only [i₀]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      change bPos (v + 1 + (3 + (branch f k - (v + 1)) - 3)) = bPos (branch f k)
      congr 1; omega
    have hx_near : |x - rawNodes v p i₀| ≤ ρSeq v := by
      rw [hi₀_eq]; exact hnear_of_gt _ hvk (hx_in_tree k)
    have herr := interp_err_near_node v p i₀ hBnd_abs hx_Icc hx_near
    have hf_lt : |f (rawNodes v p i₀) - f x| < η / 4 := by
      have hdist : dist (rawNodes v p i₀) x < δx := by
        rw [Real.dist_eq, abs_sub_comm]; linarith
      simpa [Real.dist_eq] using hδx (rawNodes_mem_Icc v p i₀) hdist
    have hB2_le : 2 * Bnd / (2 : ℝ) ^ (nStart v + p.val) ≤ 6 * Bnd / (2 : ℝ) ^ (nStart v + p.val) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- Main theorem establishing Question 2 (which immediately implies Question 1 as well). -/
theorem prove_q2 :
    ∃ a : (n : ℕ) → Fin n → ℝ,
      (∀ n, 1 ≤ n → StrictMono (a n) ∧ ∀ i, a n i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ lebesgueFun (a n) x) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1,
          Tendsto (fun n : ℕ => (interpPoly (a n) f).eval x) atTop (𝓝 (f x)) :=
  ⟨sortedNodes, fun n _ => ⟨sortedNodes_strictMono n, sortedNodes_mem_Icc n⟩,
    lebesgue_diverge_everywhere, interp_converge_exists⟩

theorem prove_both :
    (∃ a : (n : ℕ) → Fin n → ℝ,
      (∀ n, 1 ≤ n → StrictMono (a n) ∧ ∀ i, a n i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1,
          (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ lebesgueFun (a n) x) ∧
          Tendsto (fun n : ℕ => (interpPoly (a n) f).eval x) atTop (𝓝 (f x))) ∧
    (∃ a : (n : ℕ) → Fin n → ℝ,
      (∀ n, 1 ≤ n → StrictMono (a n) ∧ ∀ i, a n i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ lebesgueFun (a n) x) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1,
          Tendsto (fun n : ℕ => (interpPoly (a n) f).eval x) atTop (𝓝 (f x))) := by
  obtain ⟨a, ha_ok, hdiv, hconv⟩ := prove_q2
  refine ⟨⟨a, ha_ok, fun f hf => ?_⟩, ⟨a, ha_ok, hdiv, hconv⟩⟩
  obtain ⟨x, hx, hlim⟩ := hconv f hf
  exact ⟨x, hx, hdiv x hx, hlim⟩

end Erdos671C2

theorem OMA.solution : type_of% @OMA.S_erdos_671_c2.main :=
  Erdos671C2.prove_both
