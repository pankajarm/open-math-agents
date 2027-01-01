import OMAStatements.S_arxiv_1906_05614_c2
import Mathlib

namespace P1906_05614
open OMA.S_arxiv_1906_05614_c2 Filter Module

/-- A linear subspace of dimension `d` is determined by `d` suitable coordinates. -/
lemma coords {k : ℕ} (W : Submodule ℚ (Fin k → ℚ)) :
    ∃ (J : Finset (Fin k)), J.card = Module.finrank ℚ W ∧
      ∀ x ∈ W, ∀ y ∈ W, (∀ j ∈ J, x j = y j) → x = y := by
  classical
  let e : Fin k → Module.Dual ℚ W := fun j => (LinearMap.proj j).comp W.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (K := ℚ) e
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have htop : Submodule.span ℚ (Set.range e) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun w hw => ?_
    by_contra hcon
    push Not at hcon
    apply hw
    apply Subtype.ext
    funext j
    exact hcon (e j) ⟨j, rfl⟩
  refine ⟨Finset.univ.image a, ?_, fun x hx y hy h => ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, ← finrank_span_eq_card hli, hspan, htop,
      finrank_top, Subspace.dual_finrank_eq]
  · have h1 : ∀ f ∈ Submodule.span ℚ (Set.range (e ∘ a)), f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        exact h (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      | zero => simp
      | add f g _ _ hf hg => simp [hf, hg]
      | smul c f _ hf => simp [hf]
    rw [hspan, htop] at h1
    funext j
    exact h1 (e j) trivial

open Classical in
/-- The solutions in `[n]^k` are at most `n ^ (k - l)`. -/
lemma count {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (hA : (A.map fun a => (a : ℚ)).rank = l) (n : ℕ) :
    (Finset.univ.filter fun x : Fin k → Fin n => Solves A (fun j => (x j).val + 1)).card ≤ n ^ (k - l) := by
  let B := A.map fun a => (a : ℚ)
  obtain ⟨J, hJ, hinj⟩ := coords (LinearMap.ker B.mulVecLin)
  have hdim : Module.finrank ℚ (LinearMap.ker B.mulVecLin) = k - l := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have h2 : Module.finrank ℚ (LinearMap.range B.mulVecLin) = l := hA
    rw [h2] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  have hker : ∀ x : Fin k → Fin n, Solves A (fun j => (x j).val + 1) →
      (fun j => (((x j).val + 1 : ℕ) : ℚ)) ∈ LinearMap.ker B.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have h1 := hx i
    have h2 : ((∑ j, A i j * (((x j).val + 1 : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by rw [h1]; simp
    simp only [Matrix.mulVec, dotProduct, B, Matrix.map_apply, Pi.zero_apply]
    rw [← h2]; push_cast; rfl
  have h3 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun x : Fin k → Fin n =>
      Solves A (fun j => (x j).val + 1)) (t := (Finset.univ : Finset (J → Fin n)))
    (fun x j => x j) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro x hx y hy hxy
      have hx' := hker x (Finset.mem_filter.1 hx).2
      have hy' := hker y (Finset.mem_filter.1 hy).2
      have h4 := hinj _ hx' _ hy' (fun j hj => by
        have : x j = y j := congrFun hxy ⟨j, hj⟩
        rw [this])
      funext j
      have h5 := congrFun h4 j
      have h6 : (x j).val + 1 = (y j).val + 1 := by exact_mod_cast h5
      exact Fin.ext (by omega))
  refine h3.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hJ, hdim]

/-- The probability that the random set contains `S`. -/
lemma prob_superset {n : ℕ} (S : Finset (Fin n)) (p : ℝ) :
    ∑ X : Finset (Fin n), (if S ⊆ X then p ^ X.card * (1 - p) ^ (n - X.card) else 0) = p ^ S.card := by
  classical
  have h := Finset.prod_add (fun _ : Fin n => p) (fun v => if v ∈ S then 0 else 1 - p) Finset.univ
  have h1 : ∏ v : Fin n, (p + if v ∈ S then 0 else 1 - p) = p ^ S.card := by
    have : ∀ v : Fin n, (p + if v ∈ S then 0 else 1 - p) = if v ∈ S then p else 1 := by
      intro v; split_ifs <;> ring
    simp only [this, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h1] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.prod_const]
  split_ifs with hS
  · congr 1
    have h2 : ∀ v ∈ Finset.univ \ X, (if v ∈ S then 0 else 1 - p) = 1 - p := by
      intro v hv
      rw [if_neg fun hvS => (Finset.mem_sdiff.1 hv).2 (hS hvS)]
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ X),
      Finset.card_univ, Fintype.card_fin]
  · obtain ⟨v, hvS, hvX⟩ := Finset.not_subset.1 hS
    rw [Finset.prod_eq_zero (i := v) (by simp [hvX]) (by simp [hvS]), mul_zero]

lemma bound {r : ℕ} {rows cols : Fin r → ℕ} (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ)
    (hA : ∀ i, IsRadoMatrix (A i)) (i : Fin r) (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ radoProbability A n p ∧ radoProbability A n p ≤ (n : ℝ) ^ (cols i - rows i) * p ^ cols i := by
  classical
  have hw : ∀ X : Finset (Fin n), 0 ≤ p ^ X.card * (1 - p) ^ (n - X.card) := fun X =>
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  unfold radoProbability
  refine ⟨Finset.sum_nonneg fun X _ => by split_ifs <;> [exact hw X; exact le_rfl], ?_⟩
  let Sol := Finset.univ.filter fun x : Fin (cols i) → Fin n =>
    Function.Injective x ∧ Solves (A i) (fun j => (x j).val + 1)
  have hcard : (Sol.card : ℝ) ≤ (n : ℝ) ^ (cols i - rows i) := by
    have h2 : Sol.card ≤ n ^ (cols i - rows i) := by
      refine (Finset.card_le_card ?_).trans (count (A i) (hA i).2.2.1 n)
      intro x hx
      simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact hx.2
    exact_mod_cast h2
  calc _ ≤ ∑ X : Finset (Fin n), ∑ x ∈ Sol,
        (if Finset.univ.image x ⊆ X then p ^ X.card * (1 - p) ^ (n - X.card) else 0) := by
        refine Finset.sum_le_sum fun X _ => ?_
        have hnn : ∀ x ∈ Sol, 0 ≤ (if Finset.univ.image x ⊆ X then
            p ^ X.card * (1 - p) ^ (n - X.card) else 0) := fun x _ => by
          split_ifs <;> [exact hw X; exact le_rfl]
        split_ifs with hX
        · obtain ⟨i', x, hx, hxX, hsol, hc⟩ := hX fun _ => i
          have hk : 0 < cols i' := by have := (hA i').2.1; omega
          obtain rfl : i = i' := hc ⟨0, hk⟩
          have hxS : x ∈ Sol := by simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx, hsol⟩
          have h2 := Finset.single_le_sum hnn hxS
          rw [if_pos (by
            intro v hv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
            exact hxX j)] at h2
          exact h2
        · exact Finset.sum_nonneg hnn
    _ = ∑ x ∈ Sol, p ^ cols i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [prob_superset, Finset.card_image_of_injective _ (Finset.mem_filter.1 hx).2.1, Finset.card_univ,
          Fintype.card_fin]
    _ = Sol.card * p ^ cols i := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (pow_nonneg h0 _)

end P1906_05614

open Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_05614_c2.main := by
  intro r rows cols A hA i p hp
  have main1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (cols i - rows i) * p n ^ cols i) atTop (nhds 0) →
        Tendsto (fun n => OMA.S_arxiv_1906_05614_c2.radoProbability A n (p n)) atTop (nhds 0) := fun h =>
    squeeze_zero (fun n => (P1906_05614.bound A hA i n (p n) (hp n).1 (hp n).2).1)
      (fun n => (P1906_05614.bound A hA i n (p n) (hp n).1 (hp n).2).2) h
  refine ⟨main1, fun β c hβ hpb => main1 ?_⟩
  have hk : 0 < cols i := by have := (hA i).2.1; omega
  have hk' : (0 : ℝ) < cols i := by exact_mod_cast hk
  have hrk : rows i ≤ cols i := by
    have h1 := ((A i).map fun a => (a : ℚ)).rank_le_width
    rw [(hA i).2.2.1] at h1
    exact h1
  have hγ : 0 < β * cols i - ((cols i : ℝ) - rows i) := by
    rw [div_lt_iff₀ hk'] at hβ; linarith
  have hlim : Tendsto (fun n : ℕ => |c| ^ cols i * (n : ℝ) ^ (-(β * cols i - ((cols i : ℝ) - rows i))))
      atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul (|c| ^ cols i)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (pow_nonneg (hp n).1 _)) ?_ hlim
  filter_upwards [hpb, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : p n ≤ |c| * (n : ℝ) ^ (-β) :=
    hn.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg hn0'.le _))
  calc (n : ℝ) ^ (cols i - rows i) * p n ^ cols i
      ≤ (n : ℝ) ^ (cols i - rows i) * (|c| * (n : ℝ) ^ (-β)) ^ cols i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp n).1 h1 _) (by positivity)
    _ = |c| ^ cols i * (n : ℝ) ^ (-(β * cols i - ((cols i : ℝ) - rows i))) := by
        rw [mul_pow, ← Real.rpow_natCast (n : ℝ) (cols i - rows i), ← Real.rpow_mul_natCast hn0'.le,
          Nat.cast_sub hrk, mul_left_comm, ← Real.rpow_add hn0']
        congr 2; ring
