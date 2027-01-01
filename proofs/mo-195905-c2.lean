import OMAStatements.S_mo_195905_c2
import Mathlib

namespace NeighLift
open OMA.S_mo_195905_c2

private lemma dot (c : Fin 4 → ℝ) (p : ℝ × ℝ) (z w : ℝ) :
    ∑ t, c t * lift p z w t = c 0 * p.1 + c 1 * p.2 + c 2 * z + c 3 * w := by
  simp [Fin.sum_univ_four, lift]

/-- If no nonzero linear functional is constant on the points, they affinely span the space. -/
private lemma span_top {n : ℕ} (hn : 0 < n) (P : Fin n → Fin 4 → ℝ)
    (h : ∀ (c : Fin 4 → ℝ) (d : ℝ), (∀ i, ∑ t, c t * P i t = d) → c = 0) :
    affineSpan ℝ (Set.range P) = ⊤ := by
  let i0 : Fin n := ⟨0, hn⟩
  have mem : ∀ i, P i ∈ affineSpan ℝ (Set.range P) := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨P i0, mem i0⟩]
  by_contra hne
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hf' : ∀ v, f v = ∑ t, f (fun j => if t = j then 1 else 0) * v t := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, mul_comm]
  have hc := h (fun t => f (fun j => if t = j then 1 else 0)) (f (P i0)) (fun i => by
    rw [← hf']
    have h1 := hk (AffineSubspace.vsub_mem_direction (mem i) (mem i0))
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h1
    exact h1)
  apply hf
  refine LinearMap.ext fun v => ?_
  rw [hf' v]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [congrFun hc t, Pi.zero_apply, zero_mul]

/-- Conversely, a linear functional constant on an affinely spanning set is zero. -/
private lemma zero_of_top {n : ℕ} (P : Fin n → Fin 4 → ℝ) (h : affineSpan ℝ (Set.range P) = ⊤)
    (c : Fin 4 → ℝ) (d : ℝ) (hc : ∀ i, ∑ t, c t * P i t = d) : c = 0 := by
  have hall : ∀ v : Fin 4 → ℝ, ∑ t, c t * v t = d := by
    intro v
    have hv : v ∈ affineSpan ℝ (Set.range P) := by rw [h]; trivial
    refine affineSpan_induction (p := fun v => ∑ t, c t * v t = d) hv ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact hc i
    · intro a u v w hu hv hw
      have : ∑ t, c t * (a • (u -ᵥ v) +ᵥ w) t = a * (∑ t, c t * u t - ∑ t, c t * v t) + ∑ t, c t * w t := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [this, hu, hv, hw]; ring
  have h0 : d = 0 := by rw [← hall 0]; simp
  funext t
  have := hall (Pi.single t 1)
  simpa [Pi.single_apply, h0] using this

private lemma not_lift {n : ℕ} (p : Fin n → ℝ × ℝ) (h : Collinear ℝ (Set.range p)) : ¬ Lifts p := by
  rintro ⟨z, w, htop, -⟩
  obtain ⟨p0, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  have key : ∀ a b : ℝ, a * v.1 + b * v.2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 := zero_of_top _ htop ![a, b, 0, 0] (a * p0.1 + b * p0.2) (fun i => by
      obtain ⟨r, hr⟩ := hv (p i) ⟨i, rfl⟩
      rw [dot, hr]
      simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Matrix.cons_val]
      linear_combination r * hab)
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩
  obtain ⟨h1, h2⟩ := key (-v.2) v.1 (by ring)
  have := (key 1 0 (by rw [h2]; ring)).1
  norm_num at this

/-- The main reduction: coordinates in which every pair has a supporting functional and no functional is constant. -/
private lemma lifts_of {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ × ℝ) (z w : Fin n → ℝ)
    (h1 : ∀ a b c d e : ℝ, (∀ i, a * (p i).1 + b * (p i).2 + c * z i + d * w i = e) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (h2 : ∀ i j : Fin n, i ≠ j → ∃ a b c d e : ℝ, ∃ g : Fin n → ℝ, g i = 0 ∧ g j = 0 ∧
      (∀ k, k ≠ i → k ≠ j → g k < 0) ∧ ∀ k, a * (p k).1 + b * (p k).2 + c * z k + d * w k = e + g k) : Lifts p := by
  refine ⟨z, w, span_top hn _ fun c d hc => ?_, fun i j hij => ?_⟩
  · simp only [dot] at hc
    obtain ⟨a0, a1, a2, a3⟩ := h1 _ _ _ _ _ hc
    funext t; fin_cases t <;> assumption
  · obtain ⟨a, b, c, d, e, g, gi, gj, gk, h⟩ := h2 i j hij
    have hd : ∀ k, ∑ t, (![a, b, c, d] : Fin 4 → ℝ) t * lift (p k) (z k) (w k) t = e + g k := by
      intro k; rw [dot, ← h k]; simp
    refine ⟨![a, b, c, d], by rw [hd, hd, gi, gj], fun k hi hj => ?_⟩
    rw [hd, hd, gi]; linarith [gk k hi hj]

private lemma five (p : Fin 5 → ℝ × ℝ) (h : ¬ Collinear ℝ (Set.range p)) : Lifts p := by
  have hli : LinearIndependent ℝ ![(fun _ => 1 : Fin 5 → ℝ), (fun i => (p i).1), (fun i => (p i).2)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ i, g 0 + g 1 * (p i).1 + g 2 * (p i).2 = 0 := by
      intro i
      have := congrFun hg i
      simpa [Fin.sum_univ_three] using this
    have h12 : g 1 = 0 ∧ g 2 = 0 := by
      by_contra hne
      have hpos : g 1 ^ 2 + g 2 ^ 2 ≠ 0 := by
        intro h0
        exact hne ⟨by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)], by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]⟩
      apply h
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p 0, (-g 2, g 1), ?_⟩
      rintro _ ⟨i, rfl⟩
      have e : g 1 * ((p i).1 - (p 0).1) + g 2 * ((p i).2 - (p 0).2) = 0 := by linarith [hg' i, hg' 0]
      refine ⟨(g 1 * ((p i).2 - (p 0).2) - g 2 * ((p i).1 - (p 0).1)) / (g 1 ^ 2 + g 2 ^ 2), ?_⟩
      ext
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination g 1 * e
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination g 2 * e
    have h0 : g 0 = 0 := by have := hg' 0; rw [h12.1, h12.2] at this; linarith
    intro i; fin_cases i
    exacts [h0, h12.1, h12.2]
  obtain ⟨z, hz⟩ := exists_linearIndependent_cons_of_lt_finrank hli (by simp)
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank hz (by simp)
  have hsp := hw.span_eq_top_of_card_eq_finrank (by simp)
  refine lifts_of (by norm_num) p z w ?_ ?_
  · intro a b c d e he
    have := Fintype.linearIndependent_iff.1 hw ![d, c, -e, a, b] (by
      funext i
      have := he i
      simp [Fin.sum_univ_succ]
      linarith)
    exact ⟨by simpa using this 3, by simpa using this 4, by simpa using this 1, by simpa using this 0⟩
  · intro i j _
    let g : Fin 5 → ℝ := fun k => if k = i ∨ k = j then 0 else -1
    have hg : g ∈ Submodule.span ℝ (Set.range _) := hsp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
    refine ⟨c 3, c 4, c 1, c 0, -c 2, g, by simp [g], by simp [g], fun k h1 h2 => by simp [g, h1, h2], fun k => ?_⟩
    have := congrFun hc k
    rw [← this]
    simp [Fin.sum_univ_succ]
    ring

/-- A polynomial of degree at most 4 with five distinct roots is zero. -/
private lemma quartic {n : ℕ} (hn : 5 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) (a0 a1 a2 a3 a4 : ℝ)
    (h : ∀ i, a0 + a1 * x i + a2 * x i ^ 2 + a3 * x i ^ 3 + a4 * x i ^ 4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  open Polynomial in
  let q : ℝ[X] := C a4 * X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
  have hq : q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hx (fun i => ?_) ?_
    · simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      linarith [h i]
    · have : q.natDegree ≤ 4 := by simp only [q]; compute_degree
      rw [Fintype.card_fin]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [q, Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun q => Polynomial.coeff q 0) hq
  · simpa [q, Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun q => Polynomial.coeff q 1) hq
  · simpa [q, Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun q => Polynomial.coeff q 2) hq
  · simpa [q, Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun q => Polynomial.coeff q 3) hq
  · simpa [q, Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun q => Polynomial.coeff q 4) hq

private lemma tgt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i j : Fin n) :
    (fun k => -((x k - x i) ^ 2 * (x k - x j) ^ 2)) i = 0 ∧ (fun k => -((x k - x i) ^ 2 * (x k - x j) ^ 2)) j = 0 ∧
    ∀ k, k ≠ i → k ≠ j → (fun k => -((x k - x i) ^ 2 * (x k - x j) ^ 2)) k < 0 := by
  refine ⟨by simp, by simp, fun k h1 h2 => ?_⟩
  have := sub_ne_zero.2 (hx.ne h1)
  have := sub_ne_zero.2 (hx.ne h2)
  simp only [Left.neg_neg_iff]
  positivity

private lemma graph {n : ℕ} (hn : 5 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) (q : Polynomial ℝ)
    (h2 : 2 ≤ q.natDegree) (h4 : q.natDegree ≤ 4) : Lifts fun i => (x i, q.eval (x i)) := by
  set a0 := q.coeff 0
  set a1 := q.coeff 1
  set a2 := q.coeff 2 with e2
  set a3 := q.coeff 3 with e3
  set a4 := q.coeff 4 with e4
  have hq : ∀ i, q.eval (x i) = a0 + a1 * x i + a2 * x i ^ 2 + a3 * x i ^ 3 + a4 * x i ^ 4 := by
    intro i
    rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
    simp [Finset.sum_range_succ, a0, a1, a2, a3, a4]
  have hne : a4 ≠ 0 ∨ a3 ≠ 0 ∨ a2 ≠ 0 := by
    have hl : q.coeff q.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]; rintro rfl; simp at h2
    interval_cases q.natDegree <;> tauto
  have hn0 : 0 < n := by omega
  rcases hne with h | h | h
  · refine lifts_of hn0 _ (fun i => x i ^ 2) (fun i => x i ^ 3) (fun a b c d e he => ?_) fun i j _ => ?_
    · simp only [hq] at he
      obtain ⟨-, b1, b2, b3, b4⟩ := quartic hn hx (b * a0 - e) (a + b * a1) (c + b * a2) (d + b * a3) (b * a4)
        fun i => by linear_combination he i
      have hb : b = 0 := (mul_eq_zero.1 b4).resolve_right h
      subst hb
      exact ⟨by linarith, rfl, by linarith, by linarith⟩
    · obtain ⟨g1, g2, g3⟩ := tgt hx i j
      refine ⟨2 * x i * x j * (x i + x j) + a1 / a4, -1 / a4, -(x i ^ 2 + 4 * x i * x j + x j ^ 2) + a2 / a4,
        2 * (x i + x j) + a3 / a4, x i ^ 2 * x j ^ 2 - a0 / a4, _, g1, g2, g3, fun k => ?_⟩
      simp only [hq]; field_simp; ring
  · refine lifts_of hn0 _ (fun i => x i ^ 2) (fun i => x i ^ 4) (fun a b c d e he => ?_) fun i j _ => ?_
    · simp only [hq] at he
      obtain ⟨-, b1, b2, b3, b4⟩ := quartic hn hx (b * a0 - e) (a + b * a1) (c + b * a2) (b * a3) (d + b * a4)
        fun i => by linear_combination he i
      have hb : b = 0 := (mul_eq_zero.1 b3).resolve_right h
      subst hb
      exact ⟨by linarith, rfl, by linarith, by linarith⟩
    · obtain ⟨g1, g2, g3⟩ := tgt hx i j
      set s := 2 * (x i + x j)
      refine ⟨2 * x i * x j * (x i + x j) - s * a1 / a3, s / a3, -(x i ^ 2 + 4 * x i * x j + x j ^ 2) - s * a2 / a3,
        -1 - s * a4 / a3, x i ^ 2 * x j ^ 2 + s * a0 / a3, _, g1, g2, g3, fun k => ?_⟩
      simp only [hq]; field_simp; simp only [s]; ring
  · refine lifts_of hn0 _ (fun i => x i ^ 3) (fun i => x i ^ 4) (fun a b c d e he => ?_) fun i j _ => ?_
    · simp only [hq] at he
      obtain ⟨-, b1, b2, b3, b4⟩ := quartic hn hx (b * a0 - e) (a + b * a1) (b * a2) (c + b * a3) (d + b * a4)
        fun i => by linear_combination he i
      have hb : b = 0 := (mul_eq_zero.1 b2).resolve_right h
      subst hb
      exact ⟨by linarith, rfl, by linarith, by linarith⟩
    · obtain ⟨g1, g2, g3⟩ := tgt hx i j
      set s := -(x i ^ 2 + 4 * x i * x j + x j ^ 2) with hs
      refine ⟨2 * x i * x j * (x i + x j) - s * a1 / a2, s / a2, 2 * (x i + x j) - s * a3 / a2,
        -1 - s * a4 / a2, x i ^ 2 * x j ^ 2 + s * a0 / a2, _, g1, g2, g3, fun k => ?_⟩
      simp only [hq]; field_simp; simp only [hs]; ring

end NeighLift

open NeighLift in
theorem OMA.solution : type_of% @OMA.S_mo_195905_c2.main :=
  ⟨fun _ p h => not_lift p h, fun p => ⟨fun h hc => not_lift p hc h, five p⟩,
    fun _ _ q hn hx h2 h4 => graph hn hx q h2 h4⟩
