import OMAStatements.S_arxiv_2609_06821_c2
import Mathlib

namespace RefinedTrop

open Polynomial OMA.S_arxiv_2609_06821_c2

/-- pairs (quantum integer, difference) as polynomials in `z²` -/
noncomputable def U (d : ℕ) : ℕ → ℕ[X] × ℕ[X]
  | 0 => (1, C d)
  | k + 1 => ((U d k).1 + ((U d k).2 + X * (U d k).1), (U d k).2 + X * (U d k).1)

/-- value at `x` -/
noncomputable def ev (p : ℕ[X]) (x : ℂ) : ℂ := (p.map (Nat.castRingHom ℂ)).eval x

@[simp] lemma ev_add (p q : ℕ[X]) (x : ℂ) : ev (p + q) x = ev p x + ev q x := by simp [ev]
@[simp] lemma ev_mul (p q : ℕ[X]) (x : ℂ) : ev (p * q) x = ev p x * ev q x := by simp [ev]
@[simp] lemma ev_X (x : ℂ) : ev X x = x := by simp [ev]
@[simp] lemma ev_one (x : ℂ) : ev 1 x = 1 := by simp [ev]
@[simp] lemma ev_C (d : ℕ) (x : ℂ) : ev (C d) x = d := by simp [ev]

lemma U_val (d r : ℕ) (c s w : ℂ) (hsw : s * w = 1) (h1 : (s - w) * c = s ^ (1 + r) - w ^ (1 + r))
    (h2 : c * d = s ^ r + w ^ r) (k : ℕ) :
    (s - w) * (c * ev (U d k).1 ((s - w) ^ 2)) = s ^ (2 * k + 1 + r) - w ^ (2 * k + 1 + r) ∧
    c * ev (U d k).2 ((s - w) ^ 2) = s ^ (2 * k + r) + w ^ (2 * k + r) := by
  induction k with
  | zero =>
    have : ev (C d) ((s - w) ^ 2) = (d : ℂ) := ev_C d _
    exact ⟨by simpa [U] using h1, by rw [show (U d 0).2 = C d from rfl, this]; simpa using h2⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have e2 : c * ev (U d (k+1)).2 ((s - w) ^ 2) = s ^ (2 * (k+1) + r) + w ^ (2 * (k+1) + r) := by
      have : c * ev (U d (k+1)).2 ((s - w) ^ 2) = c * ev (U d k).2 ((s - w) ^ 2)
          + (s - w) * ((s - w) * (c * ev (U d k).1 ((s - w) ^ 2))) := by
        simp [U]; ring
      rw [this, i1, i2]
      have a1 : s ^ (2 * (k+1) + r) = s ^ (2 * k + r) * s ^ 2 := by ring
      have a2 : w ^ (2 * (k+1) + r) = w ^ (2 * k + r) * w ^ 2 := by ring
      have a3 : s ^ (2 * k + 1 + r) = s ^ (2 * k + r) * s := by ring
      have a4 : w ^ (2 * k + 1 + r) = w ^ (2 * k + r) * w := by ring
      rw [a1, a2, a3, a4]
      linear_combination (- s ^ (2 * k + r) - w ^ (2 * k + r)) * hsw
    refine ⟨?_, e2⟩
    have : (s - w) * (c * ev (U d (k+1)).1 ((s - w) ^ 2)) = (s - w) * (c * ev (U d k).1 ((s - w) ^ 2))
        + (s - w) * (c * ev (U d (k+1)).2 ((s - w) ^ 2)) := by
      simp [U]; ring
    rw [this, e2, i1]
    have a1 : s ^ (2 * (k+1) + r) = s ^ (2 * k + r) * s ^ 2 := by ring
    have a2 : w ^ (2 * (k+1) + r) = w ^ (2 * k + r) * w ^ 2 := by ring
    have a3 : s ^ (2 * k + 1 + r) = s ^ (2 * k + r) * s := by ring
    have a4 : w ^ (2 * k + 1 + r) = w ^ (2 * k + r) * w := by ring
    have a5 : s ^ (2 * (k+1) + 1 + r) = s ^ (2 * k + r) * s ^ 3 := by ring
    have a6 : w ^ (2 * (k+1) + 1 + r) = w ^ (2 * k + r) * w ^ 3 := by ring
    rw [a1, a2, a3, a4, a5, a6]
    linear_combination (- s * s ^ (2 * k + r) + w * w ^ (2 * k + r)) * hsw

lemma U_coeff (d k : ℕ) : (U d k).1.coeff 0 = 1 + k * d ∧ (U d k).2.coeff 0 = d := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    simp [U, i1, i2]; ring

lemma U_deg (d k : ℕ) : (U d k).1.Monic ∧ (U d k).1.natDegree = k ∧ (U d k).2.natDegree ≤ k := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have m1 : (X * (U d k).1).Monic := monic_X.mul i1
    have n1 : (X * (U d k).1).natDegree = k + 1 := by rw [monic_X.natDegree_mul i1]; simp [i2, add_comm]
    have m2 : ((U d k).2 + X * (U d k).1).Monic := m1.add_of_right (by
      apply degree_lt_degree; omega)
    have n2 : ((U d k).2 + X * (U d k).1).natDegree = k + 1 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega), n1]
    refine ⟨m2.add_of_right (by apply degree_lt_degree; omega), ?_, n2.le⟩
    change ((U d k).1 + _).natDegree = _
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), n2]

/-- one vertex -/
lemma single (m : ℕ) (hm : 0 < m) : ∃ p : ℕ[X], p.Monic ∧ p.natDegree = (m - 1) / 2 ∧
    2 ^ ((m - 1) % 2) * p.coeff 0 = m ∧
    ∀ s : ℂ, s ≠ 0 → s ^ 2 ≠ 1 → qInt s m = (s + s⁻¹) ^ ((m - 1) % 2) * ev p ((s - s⁻¹) ^ 2) := by
  have hne : ∀ s : ℂ, s ≠ 0 → s ^ 2 ≠ 1 → s - s⁻¹ ≠ 0 := by
    intro s h0 h1 h
    apply h1
    have : s * (s - s⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ h0] at this
    linear_combination this
  rcases Nat.even_or_odd' (m - 1) with ⟨k, hk | hk⟩
  · have hmk : m = 2 * k + 1 := by omega
    subst hmk
    have e1 : (2 * k + 1 - 1) % 2 = 0 := by omega
    have e2 : (2 * k + 1 - 1) / 2 = k := by omega
    refine ⟨(U 2 k).1, (U_deg 2 k).1, by rw [e2]; exact (U_deg 2 k).2.1, by
      rw [e1, (U_coeff 2 k).1]; ring, fun s h0 h1 => ?_⟩
    have := (U_val 2 0 1 s s⁻¹ (mul_inv_cancel₀ h0) (by simp) (by norm_num) k).1
    rw [e1, pow_zero, qInt, div_eq_iff (hne s h0 h1), mul_comm _ (s - s⁻¹), this]
  · have hmk : m = 2 * k + 1 + 1 := by omega
    subst hmk
    have e1 : (2 * k + 1 + 1 - 1) % 2 = 1 := by omega
    have e2 : (2 * k + 1 + 1 - 1) / 2 = k := by omega
    refine ⟨(U 1 k).1, (U_deg 1 k).1, by rw [e2]; exact (U_deg 1 k).2.1, by
      rw [e1, (U_coeff 1 k).1]; ring, fun s h0 h1 => ?_⟩
    have := (U_val 1 1 (s + s⁻¹) s s⁻¹ (mul_inv_cancel₀ h0) (by ring) (by norm_num) k).1
    rw [e1, pow_one, qInt, div_eq_iff (hne s h0 h1), mul_comm _ (s - s⁻¹), this]

/-- one tree -/
lemma tree (T : List ℕ) : (∀ m ∈ T, 0 < m) → ∃ p : ℕ[X], p.Monic ∧ p.natDegree = excess T / 2 ∧
    2 ^ (excess T % 2) * p.coeff 0 = T.prod ∧
    ∀ s : ℂ, s ≠ 0 → s ^ 2 ≠ 1 →
      (T.map (qInt s)).prod = (s + s⁻¹) ^ (excess T % 2) * ev p ((s - s⁻¹) ^ 2) := by
  induction T with
  | nil => intro _; exact ⟨1, monic_one, by simp [excess], by simp [excess], by simp [excess]⟩
  | cons m T ih =>
    intro hT
    obtain ⟨p, p1, p2, p3, p4⟩ := ih fun m hm => hT m (List.mem_cons_of_mem _ hm)
    obtain ⟨q, q1, q2, q3, q4⟩ := single m (hT m List.mem_cons_self)
    have hex : excess (m :: T) = (m - 1) + excess T := by simp [excess]
    rw [hex]
    have X4 : (X + C 4 : ℕ[X]).Monic := monic_X_add_C 4
    have ht : ∀ s : ℂ, s ≠ 0 → (s + s⁻¹) * (s + s⁻¹) = (s - s⁻¹) ^ 2 + 4 := by
      intro s h0
      linear_combination 4 * mul_inv_cancel₀ h0
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (excess T) with h2 | h2 <;>
      rw [h1] at q3 q4 <;> rw [h2] at p3 p4
    · refine ⟨q * p, q1.mul p1, by rw [q1.natDegree_mul p1]; omega, ?_, fun s h0 hs => ?_⟩
      · rw [show (m - 1 + excess T) % 2 = 0 by omega, mul_coeff_zero, List.prod_cons, ← p3, ← q3]; ring
      · rw [show (m - 1 + excess T) % 2 = 0 by omega, List.map_cons, List.prod_cons, p4 s h0 hs,
          q4 s h0 hs, ev_mul]; ring
    · refine ⟨q * p, q1.mul p1, by rw [q1.natDegree_mul p1]; omega, ?_, fun s h0 hs => ?_⟩
      · rw [show (m - 1 + excess T) % 2 = 1 by omega, mul_coeff_zero, List.prod_cons, ← p3, ← q3]; ring
      · rw [show (m - 1 + excess T) % 2 = 1 by omega, List.map_cons, List.prod_cons, p4 s h0 hs,
          q4 s h0 hs, ev_mul]; ring
    · refine ⟨q * p, q1.mul p1, by rw [q1.natDegree_mul p1]; omega, ?_, fun s h0 hs => ?_⟩
      · rw [show (m - 1 + excess T) % 2 = 1 by omega, mul_coeff_zero, List.prod_cons, ← p3, ← q3]; ring
      · rw [show (m - 1 + excess T) % 2 = 1 by omega, List.map_cons, List.prod_cons, p4 s h0 hs,
          q4 s h0 hs, ev_mul]; ring
    · refine ⟨(X + C 4) * (q * p), X4.mul (q1.mul p1), ?_, ?_, fun s h0 hs => ?_⟩
      · rw [X4.natDegree_mul (q1.mul p1), q1.natDegree_mul p1, natDegree_X_add_C]; omega
      · rw [show (m - 1 + excess T) % 2 = 0 by omega, mul_coeff_zero, mul_coeff_zero, List.prod_cons,
          ← p3, ← q3]
        simp; ring
      · rw [show (m - 1 + excess T) % 2 = 0 by omega, List.map_cons, List.prod_cons, p4 s h0 hs,
          q4 s h0 hs, ev_mul, ev_mul, ev_add, ev_X, ev_C]
        push_cast
        linear_combination (ev q ((s - s⁻¹) ^ 2) * ev p ((s - s⁻¹) ^ 2)) * ht s h0

lemma uniq (R R' : ℕ[X]) (h : ∀ s : ℂ, s ≠ 0 → s ^ 2 ≠ 1 → ev R' ((s - s⁻¹) ^ 2) = ev R ((s - s⁻¹) ^ 2)) :
    R' = R := by
  apply Polynomial.map_injective (Nat.castRingHom ℂ) Nat.cast_injective
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.finite_singleton (0:ℂ)).infinite_compl)
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
  have hy0 : y ≠ 0 := by rintro rfl; apply hx0; rw [← hy]; norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 + 4) (n := 2) (by norm_num)
  set s := (y + r) / 2 with hs
  have hq : s * (s - y) = 1 := by rw [hs]; linear_combination hr / 4
  have hs0 : s ≠ 0 := by rintro h0; rw [h0] at hq; simp at hq
  have hinv : s⁻¹ = s - y := inv_eq_of_mul_eq_one_right hq
  have hz : s - s⁻¹ = y := by rw [hinv]; ring
  have hs1 : s ^ 2 ≠ 1 := by
    intro h1
    apply hy0
    have : s * y = 0 := by linear_combination h1 - hq
    exact (mul_eq_zero.1 this).resolve_left hs0
  have := h s hs0 hs1
  rw [hz, hy] at this
  exact this

end RefinedTrop

open RefinedTrop Polynomial OMA.S_arxiv_2609_06821_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821_c2.main := by
  intro L hL
  suffices h : ∃ R : ℕ[X], (∀ s : ℂ, s ≠ 0 → s ^ 2 ≠ 1 → refinedCount L s = ev R ((s - s⁻¹) ^ 2)) ∧
      R.coeff 0 = (L.map List.prod).sum ∧ ∀ g : ℕ, (∀ T ∈ L, excess T ≤ 2 * g) →
        R.natDegree ≤ g ∧ R.coeff g = L.countP fun T => excess T = 2 * g by
    obtain ⟨R, h1, h2, h3⟩ := h
    exact ⟨R, h1, fun R' h' => uniq R R' fun s h0 hs => (h' s h0 hs).symm.trans (h1 s h0 hs), h2, h3⟩
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp [refinedCount, ev], by simp, by simp⟩
  | cons T L ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih fun T hT => hL T (Multiset.mem_cons_of_mem hT)
    obtain ⟨hpos, hev⟩ := hL T (Multiset.mem_cons_self T L)
    obtain ⟨p, p1, p2, p3, p4⟩ := tree T hpos
    have he : excess T % 2 = 0 := Nat.even_iff.1 hev
    rw [he] at p3 p4
    refine ⟨p + R, fun s h0 hs => ?_, ?_, fun g hg => ?_⟩
    · have : refinedCount (T ::ₘ L) s = (T.map (qInt s)).prod + refinedCount L s := by simp [refinedCount]
      rw [this, p4 s h0 hs, h1 s h0 hs, ev_add]; ring
    · rw [coeff_add, h2]; simp [← p3]
    · obtain ⟨g1, g2⟩ := h3 g fun T hT => hg T (Multiset.mem_cons_of_mem hT)
      have g3 := hg T (Multiset.mem_cons_self T L)
      refine ⟨natDegree_add_le_of_degree_le (by omega) g1, ?_⟩
      rw [coeff_add, g2, Multiset.countP_cons, add_comm]
      congr 1
      split_ifs with h
      · have : g = p.natDegree := by omega
        rw [this]; exact p1
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
