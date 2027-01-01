import OMAStatements.S_mo_250993_c2
import Mathlib

/-!
Necessity: the Hodge index theorem moves from `H` to any `L` of positive square. Sufficiency: solve `(H + ∑ a_j D_j)·D_i = 0`
by negative definiteness; the negative part of `a` has nonnegative square, so it vanishes.
-/

namespace Blowdown
open OMA.S_mo_250993_c2 Finset

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {cl : ι → V} {H : V}

/-- The class of a combination of the curves in `D`. -/
def comb (cl : ι → V) (D : Finset ι) (x : ι → ℚ) : V := ∑ j ∈ D, x j • cl j

lemma B_comb_right (D : Finset ι) (x : ι → ℚ) (v : V) : B v (comb cl D x) = ∑ j ∈ D, x j * B v (cl j) := by
  simp [comb, map_sum]

lemma B_comb_left (D : Finset ι) (x : ι → ℚ) (v : V) : B (comb cl D x) v = ∑ j ∈ D, x j * B (cl j) v := by
  simp [comb, map_sum, LinearMap.sum_apply]

lemma quad (D : Finset ι) (x : ι → ℚ) :
    ∑ i ∈ D, ∑ j ∈ D, x i * x j * B (cl i) (cl j) = B (comb cl D x) (comb cl D x) := by
  rw [B_comb_left]
  refine sum_congr rfl fun i _ => ?_
  rw [B_comb_right, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The positive and negative parts of a combination meet nonnegatively. -/
lemma parts_nonneg (h : IsSurface B cl H) (D : Finset ι) (x y : ι → ℚ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i * y i = 0) : 0 ≤ B (comb cl D x) (comb cl D y) := by
  rw [B_comb_left]
  refine sum_nonneg fun i _ => ?_
  rw [B_comb_right, mul_sum]
  refine sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have := hxy i
    have e : x i * (y i * B (cl i) (cl i)) = (x i * y i) * B (cl i) (cl i) := by ring
    rw [e, this, zero_mul]
  · exact mul_nonneg (hx i) (mul_nonneg (hy j) (h.curves i j hij))

/-- The Hodge index theorem for a class `L` of positive square. -/
lemma hodge' (h : IsSurface B cl H) {L x : V} (hL : 0 < B L L) (hx : B L x = 0) :
    B x x ≤ 0 ∧ (B x x = 0 → ∀ y, B x y = 0) := by
  have hHL : B H L ≠ 0 := by
    intro h0
    have := h.hodge L h0 ⟨L, hL.ne'⟩
    linarith
  set w := B H x • L - B H L • x with hw
  have hw0 : B H w = 0 := by simp [hw]; ring
  have hx' : B x L = 0 := by rw [h.symm]; exact hx
  have hww : B w w = (B H x) ^ 2 * B L L + (B H L) ^ 2 * B x x := by
    simp [hw, hx, hx']; ring
  have hpos : 0 < (B H L) ^ 2 := by positivity
  have hwle : B w w ≤ 0 := by
    by_cases hy : ∃ y, B w y ≠ 0
    · exact (h.hodge w hw0 hy).le
    · push Not at hy
      exact (hy w).le
  have h1 : 0 ≤ (B H x) ^ 2 * B L L := by positivity
  refine ⟨?_, fun h0 y => ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos hpos hc]
  · have h2 : (B H x) ^ 2 * B L L = 0 := by rw [h0] at hww; nlinarith
    have h3 : B H x = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact pow_eq_zero_iff two_ne_zero |>.mp h3
      · exact absurd h3 hL.ne'
    by_contra hc
    have := h.hodge x h3 ⟨y, hc⟩
    linarith

lemma comb_pos (h : IsSurface B cl H) (D : Finset ι) (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i)
    (h0 : B H (comb cl D x) = 0) : ∀ i ∈ D, x i = 0 := by
  rw [B_comb_right] at h0
  intro i hi
  have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx j) (h.ample.2 j).le).mp h0 i hi
  exact (mul_eq_zero.mp this).resolve_right (h.ample.2 i).ne'

lemma split (D : Finset ι) (x : ι → ℚ) :
    comb cl D x = comb cl D (fun i => max (x i) 0) - comb cl D (fun i => max (-x i) 0) := by
  rw [comb, comb, comb, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  rcases le_total (x i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma split_mul (t : ℚ) : max t 0 * max (-t) 0 = 0 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (a := -t) (by linarith), mul_zero]

lemma neg_of_contracts (h : IsSurface B cl H) (D : Finset ι) {L : V} (hL : Contracts B cl D L) : NegDef B cl D := by
  intro x hx
  rw [quad]
  have orth : ∀ y : ι → ℚ, B L (comb cl D y) = 0 := fun y => by
    rw [B_comb_right]; exact sum_eq_zero fun j hj => by rw [hL.2.2 j hj, mul_zero]
  obtain ⟨hle, heq⟩ := hodge' h hL.1 (orth x)
  refine lt_of_le_of_ne hle fun h0 => ?_
  have hz := heq h0
  set p := fun i => max (x i) 0
  set m := fun i => max (-x i) 0
  have hs : comb cl D x = comb cl D p - comb cl D m := split D x
  have hpm := parts_nonneg h D p m (fun i => le_max_right _ _) (fun i => le_max_right _ _) fun i => split_mul (x i)
  have e1 : B (comb cl D p) (comb cl D p) = B (comb cl D p) (comb cl D m) := by
    have := hz (comb cl D p)
    rw [hs] at this
    simp at this
    rw [h.symm (comb cl D p) (comb cl D m)]; linarith
  have e2 : B (comb cl D m) (comb cl D m) = B (comb cl D p) (comb cl D m) := by
    have := hz (comb cl D m)
    rw [hs] at this
    simp at this
    linarith
  have hp := hodge' h hL.1 (orth p)
  have hm := hodge' h hL.1 (orth m)
  have p0 := comb_pos h D p (fun i => le_max_right _ _) (by rw [h.symm]; exact hp.2 (by linarith [hp.1]) H)
  have m0 := comb_pos h D m (fun i => le_max_right _ _) (by rw [h.symm]; exact hm.2 (by linarith [hm.1]) H)
  obtain ⟨i, hi, hne⟩ := hx
  have a1 : max (x i) 0 = 0 := p0 i hi
  have a2 : max (-x i) 0 = 0 := m0 i hi
  have := max_eq_right_iff.mp a1
  have := max_eq_right_iff.mp a2
  exact hne (by linarith)

/-- Negative definiteness solves the linear system for the coefficients. -/
lemma solve (D : Finset ι) (hN : NegDef B cl D) (c : ι → ℚ) :
    ∃ a : ι → ℚ, (∀ j, j ∉ D → a j = 0) ∧ ∀ i ∈ D, B (comb cl D a) (cl i) = c i := by
  classical
  let ext : (D → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun x i => if hi : i ∈ D then x ⟨i, hi⟩ else 0
      map_add' := fun x y => by ext i; by_cases hi : i ∈ D <;> simp [hi]
      map_smul' := fun r x => by ext i; by_cases hi : i ∈ D <;> simp [hi] }
  let T : (D → ℚ) →ₗ[ℚ] (D → ℚ) :=
    { toFun := fun x i => B (comb cl D (ext x)) (cl i)
      map_add' := fun x y => by
        ext i; simp [comb, map_add, add_smul, sum_add_distrib]
      map_smul' := fun r x => by
        ext i; simp [comb, mul_smul, ← smul_sum] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have := hN (ext x) ⟨i, i.2, by simpa [ext] using hi⟩
    rw [quad, B_comb_right] at this
    have hz : ∑ j ∈ D, ext x j * B (comb cl D (ext x)) (cl j) = 0 :=
      sum_eq_zero fun j hj => by
        have := congrFun hx ⟨j, hj⟩
        change B (comb cl D (ext x)) (cl j) = 0 at this
        rw [this, mul_zero]
    linarith
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) fun i => c i
  refine ⟨ext x, fun j hj => by simp [ext, hj], fun i hi => congrFun hx ⟨i, hi⟩⟩

lemma exists_of_neg (h : IsSurface B cl H) (D : Finset ι) (hN : NegDef B cl D) :
    ∃ a : ι → ℚ, (∀ j, 0 ≤ a j) ∧ Contracts B cl D (H + comb cl D a) ∧
      ∀ i, B (H + comb cl D a) (cl i) = 0 ↔ i ∈ D := by
  obtain ⟨a, ha0, ha⟩ := solve D hN fun i => -B H (cl i)
  have hpos : ∀ j, 0 ≤ a j := by
    set p := fun i => max (a i) 0
    set m := fun i => max (-a i) 0
    have hs : comb cl D a = comb cl D p - comb cl D m := split D a
    have hpm := parts_nonneg h D p m (fun i => le_max_right _ _) (fun i => le_max_right _ _) fun i => split_mul (a i)
    have e : B (comb cl D a) (comb cl D m) = -B H (comb cl D m) := by
      rw [B_comb_right, B_comb_right, ← sum_neg_distrib]
      exact sum_congr rfl fun j hj => by rw [ha j hj]; ring
    have hHm : 0 ≤ B H (comb cl D m) := by
      rw [B_comb_right]
      exact sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (h.ample.2 j).le
    have hmm : 0 ≤ B (comb cl D m) (comb cl D m) := by
      rw [hs] at e
      simp at e
      linarith
    intro j
    by_cases hj : j ∈ D
    · by_contra hc
      push Not at hc
      have := hN m ⟨j, hj, by
        change max (-a j) 0 ≠ 0
        rw [max_eq_left (by linarith)]; linarith⟩
      rw [quad] at this
      linarith
    · rw [ha0 j hj]
  have hin : ∀ i ∈ D, B (H + comb cl D a) (cl i) = 0 := fun i hi => by simp [ha i hi]
  have hout : ∀ i, i ∉ D → 0 < B (H + comb cl D a) (cl i) := fun i hi => by
    have : 0 ≤ B (comb cl D a) (cl i) := by
      rw [B_comb_left]
      exact sum_nonneg fun j hj => mul_nonneg (hpos j) (h.curves j i fun e => hi (e ▸ hj))
    have h2 := h.ample.2 i
    simp only [map_add, LinearMap.add_apply]
    linarith
  refine ⟨a, hpos, ⟨?_, fun i => ?_, hin⟩, fun i => ⟨fun h0 => ?_, hin i⟩⟩
  · have e1 : B (H + comb cl D a) (comb cl D a) = 0 := by
      rw [B_comb_right]; exact sum_eq_zero fun j hj => by rw [hin j hj, mul_zero]
    have e2 : 0 ≤ B (comb cl D a) H := by
      rw [h.symm, B_comb_right]; exact sum_nonneg fun j _ => mul_nonneg (hpos j) (h.ample.2 j).le
    have e3 := h.ample.1
    rw [map_add (B (H + comb cl D a)), e1]
    simp only [map_add, LinearMap.add_apply]
    linarith
  · by_cases hi : i ∈ D
    · exact (hin i hi).ge
    · exact (hout i hi).le
  · by_contra hi
    exact (hout i hi).ne' h0

end Blowdown

open OMA.S_mo_250993_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_250993_c2.main := by
  intro V ι _ _ B cl H h D
  refine ⟨⟨fun ⟨L, hL⟩ => Blowdown.neg_of_contracts h D hL, fun hN => ?_⟩, Blowdown.exists_of_neg h D, fun i => ?_⟩
  · obtain ⟨a, -, ha, -⟩ := Blowdown.exists_of_neg h D hN
    exact ⟨_, ha⟩
  · refine ⟨fun hN => by simpa using hN (fun _ => 1) ⟨i, by simp, one_ne_zero⟩, fun hi x ⟨j, hj, hx⟩ => ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    simp only [Finset.sum_singleton]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hx) hi
