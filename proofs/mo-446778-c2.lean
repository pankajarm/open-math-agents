import OMAStatements.S_mo_446778_c2
import Mathlib

namespace MO446778

open Finset

/-- Closed form of the weighted binomial series. -/
noncomputable def cl {𝕜 : Type*} [Field 𝕜] (a b y : 𝕜) (N : ℕ) : 𝕜 :=
  a / (1 - y) ^ (N + 1) + b * ((N : 𝕜) + 1) * (1 / (1 - y) ^ (N + 2) - 1 / (1 - y) ^ (N + 1))

/-- `∑_k (a + b k) C(N + k, k) y^k` in closed form, for `‖y‖ < 1`. -/
lemma hasSum_weighted {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (a b y : 𝕜) (hy : ‖y‖ < 1) :
    HasSum (fun k : ℕ => (a + b * k) * (((N + k).choose k : ℕ) : 𝕜) * y ^ k) (cl a b y N) := by
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one N hy
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (N + 1) hy
  have h3 := (h1.mul_left a).add ((h2.sub h1).mul_left (b * ((N : 𝕜) + 1)))
  have hval : cl a b y N = a * (1 / (1 - y) ^ (N + 1)) +
      b * ((N : 𝕜) + 1) * (1 / (1 - y) ^ (N + 1 + 1) - 1 / (1 - y) ^ (N + 1)) := by
    unfold cl
    ring
  have hfun : (fun k : ℕ => (a + b * k) * (((N + k).choose k : ℕ) : 𝕜) * y ^ k) = fun k : ℕ =>
      a * (((k + N).choose N : ℕ) * y ^ k) + b * ((N : 𝕜) + 1) *
        (((k + (N + 1)).choose (N + 1) : ℕ) * y ^ k - ((k + N).choose N : ℕ) * y ^ k) := by
    funext k
    have e1 : (N + k).choose k = (k + N).choose N := by
      rw [add_comm N k, Nat.choose_symm_add]
    have e2 : (k + N + 1) * (k + N).choose N = (k + (N + 1)).choose (N + 1) * (N + 1) :=
      Nat.add_one_mul_choose_eq (k + N) N
    have e2' : ((k : 𝕜) + N + 1) * ((k + N).choose N : 𝕜) =
        ((k + (N + 1)).choose (N + 1) : 𝕜) * ((N : 𝕜) + 1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → 𝕜) e2
    rw [e1]
    linear_combination (b * y ^ k) * e2'
  rw [hval, hfun]
  exact h3

/-- Rearrangement of an absolutely summable double series along `m = p n + k`. -/
lemma rearr (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℕ → ℂ) (hf : Summable (fun z : ℕ × ℕ => f z.1 z.2)) :
    HasSum (fun m : ℕ => ∑ n ∈ (Finset.range (m + 1)).filter (fun n => p * n ≤ m), f n (m - p * n))
      (∑' n : ℕ, ∑' k : ℕ, f n k) := by
  classical
  let G : ℕ × ℕ → ℂ := fun z => if p * z.2 ≤ z.1 then f z.2 (z.1 - p * z.2) else 0
  let ι : ℕ × ℕ → ℕ × ℕ := fun z => (p * z.1 + z.2, z.1)
  have hι : Function.Injective ι := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    simpa using h1
  have hGι : G ∘ ι = fun z : ℕ × ℕ => f z.1 z.2 := by
    funext z
    simp [G, ι]
  have hsupp : ∀ z ∉ Set.range ι, G z = 0 := by
    rintro ⟨m, n⟩ hz
    by_contra hne
    have hle : p * n ≤ m := by
      by_contra hle
      exact hne (by simp [G, hle])
    exact hz ⟨(n, m - p * n), by simp [ι, Nat.add_sub_cancel' hle]⟩
  have hG : Summable G := (hι.summable_iff hsupp).mp (by rw [hGι]; exact hf)
  have hGsum : ∑' z, G z = ∑' n : ℕ, ∑' k : ℕ, f n k := by
    rw [← hι.tsum_eq (f := G) (fun z hz => by
      by_contra hnot
      exact hz (hsupp z hnot))]
    have : (fun c => G (ι c)) = fun z : ℕ × ℕ => f z.1 z.2 := hGι
    rw [this, hf.tsum_prod]
  rw [← hGsum]
  refine HasSum.prod_fiberwise hG.hasSum (fun m => ?_)
  have hfin : ∀ n ∉ (Finset.range (m + 1)).filter (fun n => p * n ≤ m), G (m, n) = 0 := by
    intro n hn
    simp only [G]
    rw [if_neg]
    intro hle
    apply hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hle⟩
    nlinarith [hp]
  have : HasSum (fun n => G (m, n))
      (∑ n ∈ (Finset.range (m + 1)).filter (fun n => p * n ≤ m), G (m, n)) :=
    hasSum_sum_of_ne_finset_zero hfin
  convert this using 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  simp only [G]
  rw [if_pos (Finset.mem_filter.mp hn).2]

/-- The transformation with general linear weight `c1 * m + c0`: the transformed series has the sum
`∑_n s1 n α^(-p n) cl(c0 + c1 p n, c1, y, 2 p n)` with `y = -r/α`. -/
lemma key (p : ℕ) (hp : 1 ≤ p) (r α c0 c1 y : ℂ) (hy : y = -r / α) (s1 : ℕ → ℂ)
    (hr : ‖r‖ < ‖α‖)
    (hs : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖s1 n‖ / (((‖α‖ - ‖r‖) ^ 2 / ‖α‖) ^ p) ^ n)) :
    Summable (fun n : ℕ => s1 n * α⁻¹ ^ (p * n) *
      cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n))) ∧
    HasSum (fun m : ℕ => OMA.S_mo_446778_c2.s2 p r s1 m * (c1 * m + c0) / α ^ m)
      (∑' n : ℕ, s1 n * α⁻¹ ^ (p * n) * cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n))) := by
  have hα0 : 0 < ‖α‖ := lt_of_le_of_lt (norm_nonneg r) hr
  have hα0' : ‖α‖ ≠ 0 := hα0.ne'
  have hα : α ≠ 0 := norm_pos_iff.mp hα0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖r‖ / ‖α‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hα0]; exact hr
  have hρn : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg hρ0]; exact hρ1
  have hny : ‖y‖ = ρ := by rw [hy, norm_div, norm_neg, hρ]
  have hy1 : ‖y‖ < 1 := by rw [hny]; exact hρ1
  let f : ℕ → ℕ → ℂ := fun n k => s1 n * α⁻¹ ^ (p * n) *
    ((c0 + c1 * ((p * n : ℕ) : ℂ) + c1 * k) * (((2 * (p * n) + k).choose k : ℕ) : ℂ) * y ^ k)
  have hfk : ∀ n, HasSum (fun k => f n k)
      (s1 n * α⁻¹ ^ (p * n) * cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n))) := fun n =>
    (hasSum_weighted (2 * (p * n)) (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y hy1).mul_left _
  let g : ℕ → ℕ → ℝ := fun n k => ‖s1 n‖ * ‖α‖⁻¹ ^ (p * n) *
    ((‖c0‖ + ‖c1‖ * ((p * n : ℕ) : ℝ) + ‖c1‖ * k) * (((2 * (p * n) + k).choose k : ℕ) : ℝ) * ρ ^ k)
  have hgk : ∀ n, HasSum (fun k => g n k)
      (‖s1 n‖ * ‖α‖⁻¹ ^ (p * n) * cl (‖c0‖ + ‖c1‖ * ((p * n : ℕ) : ℝ)) ‖c1‖ ρ (2 * (p * n))) := fun n =>
    (hasSum_weighted (2 * (p * n)) (‖c0‖ + ‖c1‖ * ((p * n : ℕ) : ℝ)) ‖c1‖ ρ hρn).mul_left _
  have hg0 : ∀ n k, 0 ≤ g n k := fun n k => by
    simp only [g]
    positivity
  have hfg : ∀ n k, ‖f n k‖ ≤ g n k := by
    intro n k
    have htri : ‖c0 + c1 * ((p * n : ℕ) : ℂ) + c1 * (k : ℂ)‖ ≤
        ‖c0‖ + ‖c1‖ * ((p * n : ℕ) : ℝ) + ‖c1‖ * k := by
      calc ‖c0 + c1 * ((p * n : ℕ) : ℂ) + c1 * (k : ℂ)‖
          ≤ ‖c0 + c1 * ((p * n : ℕ) : ℂ)‖ + ‖c1 * (k : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖c0‖ + ‖c1 * ((p * n : ℕ) : ℂ)‖ + ‖c1 * (k : ℂ)‖ := by
            gcongr
            exact norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    simp only [f, g, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, hny]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htri (by positivity)) (by positivity)) (by positivity)
  -- summability of the majorant
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 - ρ := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd0' : d ≠ 0 := hd0.ne'
  have hg : Summable (fun z : ℕ × ℕ => g z.1 z.2) := by
    rw [summable_prod_of_nonneg (fun z => hg0 z.1 z.2)]
    refine ⟨fun n => (hgk n).summable, ?_⟩
    show Summable (fun n => ∑' k, g n k)
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun k => hg0 n k)) (fun n => ?_)
      (hs.mul_left ((‖c0‖ + ‖c1‖ * p) * d⁻¹ + 2 * ‖c1‖ * p * d⁻¹ ^ 2))
    rw [(hgk n).tsum_eq]
    have hC0 : (((‖α‖ - ‖r‖) ^ 2 / ‖α‖) ^ p) ^ n = ‖α‖ ^ (p * n) * d ^ (2 * (p * n)) := by
      have : (‖α‖ - ‖r‖) ^ 2 / ‖α‖ = ‖α‖ * d ^ 2 := by
        rw [hd, hρ]
        field_simp
      rw [this, ← pow_mul, mul_pow, ← pow_mul]
    rw [hC0]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hv0 : 0 < d⁻¹ := inv_pos.mpr hd0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key1 : (‖c0‖ + ‖c1‖ * ((p : ℝ) * n)) * d⁻¹ +
        ‖c1‖ * (2 * ((p : ℝ) * n) + 1) * (d⁻¹ ^ 2 - d⁻¹) ≤
        ((‖c0‖ + ‖c1‖ * p) * d⁻¹ + 2 * ‖c1‖ * p * d⁻¹ ^ 2) * ((n : ℝ) + 1) := by
      have t1 : 0 ≤ (n : ℝ) * ‖c0‖ * d⁻¹ := by positivity
      have t2 : 0 ≤ ‖c1‖ * p * d⁻¹ := by positivity
      have t3 : 0 ≤ ‖c1‖ * ((p : ℝ) - 1) * d⁻¹ ^ 2 := by
        have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        positivity
      have t3' : 0 ≤ ‖c1‖ * (p : ℝ) * d⁻¹ ^ 2 := by positivity
      have t4 : 0 ≤ ‖c1‖ * (2 * ((p : ℝ) * n) + 1) * d⁻¹ := by positivity
      nlinarith [t1, t2, t3, t3', t4]
    have hE : (0 : ℝ) ≤ ‖s1 n‖ * (‖α‖ ^ (p * n) * d ^ (2 * (p * n)))⁻¹ := by positivity
    calc ‖s1 n‖ * ‖α‖⁻¹ ^ (p * n) * cl (‖c0‖ + ‖c1‖ * ((p * n : ℕ) : ℝ)) ‖c1‖ ρ (2 * (p * n))
        = (‖s1 n‖ * (‖α‖ ^ (p * n) * d ^ (2 * (p * n)))⁻¹) * ((‖c0‖ + ‖c1‖ * ((p : ℝ) * n)) * d⁻¹ +
            ‖c1‖ * (2 * ((p : ℝ) * n) + 1) * (d⁻¹ ^ 2 - d⁻¹)) := by
          unfold cl
          rw [← hd]
          push_cast
          rw [inv_pow]
          field_simp
          ring
      _ ≤ (‖s1 n‖ * (‖α‖ ^ (p * n) * d ^ (2 * (p * n)))⁻¹) *
            (((‖c0‖ + ‖c1‖ * p) * d⁻¹ + 2 * ‖c1‖ * p * d⁻¹ ^ 2) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left key1 hE
      _ = ((‖c0‖ + ‖c1‖ * p) * d⁻¹ + 2 * ‖c1‖ * p * d⁻¹ ^ 2) *
            (((n : ℝ) + 1) * ‖s1 n‖ / (‖α‖ ^ (p * n) * d ^ (2 * (p * n)))) := by
          field_simp
  have hf : Summable (fun z : ℕ × ℕ => f z.1 z.2) :=
    Summable.of_norm_bounded hg (fun z => hfg z.1 z.2)
  have hsum : Summable (fun n : ℕ => s1 n * α⁻¹ ^ (p * n) *
      cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n))) := by
    have h := hf.prod
    have e : (fun n : ℕ => ∑' k : ℕ, f n k) = fun n : ℕ => s1 n * α⁻¹ ^ (p * n) *
        cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n)) := funext fun n => (hfk n).tsum_eq
    rw [← e]
    exact h
  refine ⟨hsum, ?_⟩
  have hR := rearr p hp f hf
  have e : (fun n : ℕ => ∑' k : ℕ, f n k) = fun n : ℕ => s1 n * α⁻¹ ^ (p * n) *
      cl (c0 + c1 * ((p * n : ℕ) : ℂ)) c1 y (2 * (p * n)) := funext fun n => (hfk n).tsum_eq
  rw [e] at hR
  convert hR using 1
  funext m
  unfold OMA.S_mo_446778_c2.s2
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hle : p * n ≤ m := (Finset.mem_filter.mp hn).2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left, show p * n + k + p * n = 2 * (p * n) + k by ring]
  simp only [f]
  rw [hy, div_pow, pow_add, inv_pow]
  push_cast
  field_simp
  ring

end MO446778

theorem OMA.solution : type_of% @OMA.S_mo_446778_c2.main := by
  intro p hp r α A B s1 hr hs
  have hα0 : 0 < ‖α‖ := lt_of_le_of_lt (norm_nonneg r) hr
  have hα : α ≠ 0 := norm_pos_iff.mp hα0
  have hαr : α + r ≠ 0 := by
    intro h
    have : r = -α := by linear_combination h
    rw [this, norm_neg] at hr
    exact lt_irrefl _ hr
  have hαr' : α - r ≠ 0 := by
    intro h
    have : r = α := by linear_combination -h
    rw [this] at hr
    exact lt_irrefl _ hr
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨hsum, hhas⟩ := MO446778.key p hp r α (B + r * (A / p - 2 * B) / (α + r)) (A / p)
    (-r / α) rfl s1 hr hs
  have hterm : ∀ n : ℕ, s1 n * α⁻¹ ^ (p * n) * MO446778.cl
      (B + r * (A / p - 2 * B) / (α + r) + A / p * ((p * n : ℕ) : ℂ)) (A / p) (-r / α) (2 * (p * n)) =
      α * (α - r) / (α + r) ^ 2 * (s1 n * (A * n + B) / (((α + r) ^ 2 / α) ^ p) ^ n) := by
    intro n
    have h1y : 1 - -r / α = (α + r) / α := by
      field_simp
      ring
    obtain ⟨P, hP⟩ : ∃ P : ℂ, P = (α + r) ^ (p * n) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = α ^ (p * n) := ⟨_, rfl⟩
    have hP0 : P ≠ 0 := by rw [hP]; exact pow_ne_zero _ hαr
    have hQ0 : Q ≠ 0 := by rw [hQ]; exact pow_ne_zero _ hα
    have e1 : α⁻¹ ^ (p * n) = Q⁻¹ := by rw [hQ, inv_pow]
    have e2 : ((α + r) / α) ^ (2 * (p * n) + 1) = P ^ 2 / Q ^ 2 * ((α + r) / α) := by
      rw [hP, hQ, div_pow]
      field_simp
      ring
    have e3 : ((α + r) / α) ^ (2 * (p * n) + 2) = P ^ 2 / Q ^ 2 * ((α + r) / α) ^ 2 := by
      rw [hP, hQ, div_pow, div_pow]
      field_simp
      ring
    have e4 : (((α + r) ^ 2 / α) ^ p) ^ n = P ^ 2 / Q := by
      rw [hP, hQ, ← pow_mul, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 (p * n)]
    unfold MO446778.cl
    rw [h1y, e1, e2, e3, e4]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h2 := hsum.mul_left ((α + r) ^ 2 / α / (α - r))
    refine (summable_congr fun n => ?_).mpr h2
    rw [hterm n]
    field_simp
  · exact (summable_congr fun m => by ring).mpr hhas.summable
  · have e : (fun m : ℕ => OMA.S_mo_446778_c2.s2 p r s1 m *
        (A / p * m + B + r * (A / p - 2 * B) / (α + r)) / α ^ m) = fun m : ℕ =>
        OMA.S_mo_446778_c2.s2 p r s1 m * (A / p * m + (B + r * (A / p - 2 * B) / (α + r))) / α ^ m := by
      funext m
      ring
    rw [e, hhas.tsum_eq, ← tsum_mul_left]
    congr 1
    funext n
    rw [hterm n]
    field_simp
