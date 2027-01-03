import OMAStatements.S_mo_377077_c2
import Mathlib

/-!
# Proof of `mo-377077-c2`

Credit: @pankajarm; question asked on MathOverflow by cristi0p (MathOverflow 377077); parent
statement `statements/mo-377077.lean` by @caa1982 (PR #20791); first proof `proofs/mo-377077.lean`
by @caa1982 (PR #26328); shorter proof on main by @semyonfox.

Building on the orthocenter formula `H {a, b, c} = A a + A b + A c - 2 * O` and the injective
pairing of pairs of triangles sharing two vertices (from @caa1982 and @semyonfox):
* The left-hand side equals the sum of `‖H s - H t‖` over all ordered pairs `(s, t)` of
  3-element subsets with `(s ∩ t).card = 2`.
* Since every remaining term `‖H s - H t‖` is nonnegative, this immediately gives the inequality
  (conjunct 1).
* For equality (conjunct 2):
  - When `n = 4`, any two distinct 3-element subsets of `Fin 4` intersect in 2 elements, so every
    pair outside the image has `s = t` and contributes `0`, giving equality.
  - When `n ≥ 5`, equality forces `H s = H t` for all pairs `(s, t)` with `(s ∩ t).card ≤ 1`.
    Taking five distinct indices `a, b, c, d, e : Fin n`, the pairs `({a, b, c}, {a, d, e})` and
    `({a, b, d}, {a, c, e})` each intersect only in `{a}`, yielding
    `A b + A c = A d + A e` and `A b + A d = A c + A e`, hence `2 * A c = 2 * A d` and
    `A c = A d`, contradicting injectivity of `A`.
-/

namespace OMA.P377077C2

open Finset Complex OMA.S_mo_377077_c2

private lemma sq_add_sq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp hx, pow_eq_zero_iff (by norm_num) |>.mp hy⟩

private lemma core (w1 w2 d1 d2 e1 e2 : ℝ)
    (E1 : w1 ^ 2 + w2 ^ 2 - 2 * (e1 * w1 + e2 * w2) = 0)
    (E2 : d1 ^ 2 + d2 ^ 2 + 2 * (e1 * d1 + e2 * d2) = 0)
    (P' : d1 * w2 - d2 * w1 = 0) :
    (d1 = 0 ∧ d2 = 0) ∨ (w1 = 0 ∧ w2 = 0) ∨ (d1 + w1 = 0 ∧ d2 + w2 = 0) := by
  have key : (d1 * w1 + d2 * w2) * ((d1 * w1 + d2 * w2) + (w1 ^ 2 + w2 ^ 2)) = 0 := by
    linear_combination (w1 ^ 2 + w2 ^ 2) * E2 - (d1 * w2 - d2 * w1 + 2 * (e1 * w2 - e2 * w1)) * P'
      + (d1 * w1 + d2 * w2) * E1
  rcases mul_eq_zero.mp key with k | k
  · have : (d1 ^ 2 + d2 ^ 2) * (w1 ^ 2 + w2 ^ 2) = 0 := by
      linear_combination (d1 * w1 + d2 * w2) * k + (d1 * w2 - d2 * w1) * P'
    rcases mul_eq_zero.mp this with k2 | k2
    · exact Or.inl (sq_add_sq_zero k2)
    · exact Or.inr (Or.inl (sq_add_sq_zero k2))
  · have : ((d1 + w1) ^ 2 + (d2 + w2) ^ 2) * (w1 ^ 2 + w2 ^ 2) = 0 := by
      linear_combination ((d1 + w1) * w1 + (d2 + w2) * w2) * k + (d1 * w2 - d2 * w1) * P'
    rcases mul_eq_zero.mp this with k2 | k2
    · exact Or.inr (Or.inr (sq_add_sq_zero k2))
    · exact Or.inr (Or.inl (sq_add_sq_zero k2))

/-- Three distinct concyclic points of `ℂ` are not collinear. -/
private lemma noncollinear (a b c O : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ‖a - O‖ = ‖c - O‖) (h2 : ‖b - O‖ = ‖c - O‖) :
    (b - c).re * (c - a).im - (b - c).im * (c - a).re ≠ 0 := by
  intro P
  have s1 : ‖a - O‖ ^ 2 = ‖c - O‖ ^ 2 := by rw [h1]
  have s2 : ‖b - O‖ ^ 2 = ‖c - O‖ ^ 2 := by rw [h2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at s1 s2 P
  rcases core (c.re - a.re) (c.im - a.im) (b.re - c.re) (b.im - c.im) (c.re - O.re) (c.im - O.im)
    (by linear_combination s1) (by linear_combination s2) (by linear_combination P) with
    ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact hbc (ext (by linarith) (by linarith))
  · exact hac (ext (by linarith) (by linarith))
  · exact hab (ext (by linarith) (by linarith))

private lemma ortho_eq (a b c O H : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ‖a - O‖ = ‖c - O‖) (h2 : ‖b - O‖ = ‖c - O‖)
    (ca : ((H - a) * (starRingEnd ℂ) (b - c)).re = 0)
    (cb : ((H - b) * (starRingEnd ℂ) (c - a)).re = 0) :
    H = a + b + c - 2 * O := by
  have hX := noncollinear a b c O hab hac hbc h1 h2
  have s1 : ‖a - O‖ ^ 2 = ‖c - O‖ ^ 2 := by rw [h1]
  have s2 : ‖b - O‖ ^ 2 = ‖c - O‖ ^ 2 := by rw [h2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at s1 s2 hX
  simp only [mul_re, conj_re, conj_im, sub_re, sub_im] at ca cb
  set x := H.re - (a.re + b.re + c.re - 2 * O.re)
  set y := H.im - (a.im + b.im + c.im - 2 * O.im)
  have Eq1 : x * (b.re - c.re) + y * (b.im - c.im) = 0 := by
    simp only [x, y]; linear_combination ca - s2
  have Eq2 : x * (c.re - a.re) + y * (c.im - a.im) = 0 := by
    simp only [x, y]; linear_combination cb + s1
  have hx : x * ((b.re - c.re) * (c.im - a.im) - (b.im - c.im) * (c.re - a.re)) = 0 := by
    linear_combination (c.im - a.im) * Eq1 - (b.im - c.im) * Eq2
  have hy : y * ((b.re - c.re) * (c.im - a.im) - (b.im - c.im) * (c.re - a.re)) = 0 := by
    linear_combination (b.re - c.re) * Eq2 - (c.re - a.re) * Eq1
  have x0 : x = 0 := (mul_eq_zero.mp hx).resolve_right hX
  have y0 : y = 0 := (mul_eq_zero.mp hy).resolve_right hX
  apply Complex.ext
  · simp only [sub_re, add_re, mul_re]; norm_num; simp only [x] at x0; linarith
  · simp only [sub_im, add_im, mul_im]; norm_num; simp only [y] at y0; linarith

private theorem main_both (n : ℕ) (hn : 4 ≤ n) (A : Fin n → ℂ) (hA : Function.Injective A)
    (hconc : ∃ O : ℂ, ∃ r : ℝ, ∀ i, ‖A i - O‖ = r) (H : Finset (Fin n) → ℂ)
    (hH : ∀ t ∈ (univ : Finset (Fin n)).powersetCard 3, IsOrthocenter A t (H t)) :
    (((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * ∑ i, ∑ j, ‖A i - A j‖ ≤
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard 3,
        ∑ t ∈ (univ : Finset (Fin n)).powersetCard 3, ‖H s - H t‖) ∧
    ((((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * ∑ i, ∑ j, ‖A i - A j‖ =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard 3,
        ∑ t ∈ (univ : Finset (Fin n)).powersetCard 3, ‖H s - H t‖) ↔ n = 4) := by
  obtain ⟨O, r, hr⟩ := hconc
  set T := (univ : Finset (Fin n)).powersetCard 3 with hT
  have hform : ∀ i : Fin n, ∀ p : Finset (Fin n), p.card = 2 → i ∉ p →
      H (insert i p) = A i + ∑ x ∈ p, A x - 2 * O := by
    intro i p hp hi
    obtain ⟨k, l, hkl, rfl⟩ := card_eq_two.mp hp
    have hik : i ≠ k := fun h => hi (by simp [h])
    have hil : i ≠ l := fun h => hi (by simp [h])
    have hmem : insert i {k, l} ∈ T := by
      rw [hT, mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hi, hp]
    have hO := hH _ hmem
    have e := ortho_eq (A i) (A k) (A l) O (H (insert i {k, l}))
      (hA.ne hik) (hA.ne hil) (hA.ne hkl) (by rw [hr, hr]) (by rw [hr, hr])
      (hO i (by simp) k (by simp) l (by simp) hik hil hkl)
      (hO k (by simp) l (by simp) i (by simp) hkl hik.symm hil.symm)
    rw [e, sum_pair hkl]; ring
  have hdiff : ∀ i j : Fin n, ∀ p : Finset (Fin n), p.card = 2 → i ∉ p → j ∉ p →
      ‖H (insert i p) - H (insert j p)‖ = ‖A i - A j‖ := by
    intro i j p hp hi hj
    rw [hform i p hp hi, hform j p hp hj]; congr 1; ring
  set S := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter
    (fun x => x.1 ≠ x.2) with hS
  set P : Fin n × Fin n → Finset (Finset (Fin n)) :=
    fun x => ((univ : Finset (Fin n)) \ {x.1, x.2}).powersetCard 2 with hP
  have hcard : ∀ x ∈ S, ((P x).card : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 := by
    intro x hx
    have hne : x.1 ≠ x.2 := (mem_filter.mp hx).2
    simp only [hP, card_powersetCard]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair hne, Nat.cast_choose_two, Nat.cast_sub (by omega)]
    push_cast; ring
  have step1 : ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * ∑ i, ∑ j, ‖A i - A j‖ =
      ∑ x ∈ S, ∑ p ∈ P x, ‖A x.1 - A x.2‖ := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← sum_product' (f := fun i j => ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * ‖A i - A j‖)]
    rw [hS, sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rw [sum_const, nsmul_eq_mul, hcard x (by rw [hS]; simp [h])]
    · rw [show x.1 = x.2 from not_not.mp h]; simp
  have step2 : ∑ y ∈ S.sigma P, ‖A y.1.1 - A y.1.2‖ =
      ∑ y ∈ S.sigma P, ‖H (insert y.1.1 y.2) - H (insert y.1.2 y.2)‖ := by
    apply sum_congr rfl
    rintro ⟨x, p⟩ hy
    rw [mem_sigma] at hy
    obtain ⟨_, hp⟩ := hy
    simp only [hP, mem_powersetCard, subset_sdiff] at hp
    obtain ⟨⟨_, hdisj⟩, hpc⟩ := hp
    rw [hdiff x.1 x.2 p hpc]
    · exact fun h => disjoint_left.mp hdisj h (by simp)
    · exact fun h => disjoint_left.mp hdisj h (by simp)
  set φ : (Σ _ : Fin n × Fin n, Finset (Fin n)) → Finset (Fin n) × Finset (Fin n) :=
    fun y => (insert y.1.1 y.2, insert y.1.2 y.2) with hφ
  have hmemSP : ∀ y ∈ S.sigma P, y.1.1 ≠ y.1.2 ∧ y.1.1 ∉ y.2 ∧ y.1.2 ∉ y.2 ∧ y.2.card = 2 := by
    rintro ⟨x, p⟩ hy
    rw [mem_sigma] at hy
    obtain ⟨hx, hp⟩ := hy
    simp only [hP, mem_powersetCard, subset_sdiff] at hp
    obtain ⟨⟨_, hdisj⟩, hpc⟩ := hp
    refine ⟨(mem_filter.mp hx).2, ?_, ?_, hpc⟩
    · exact fun h => disjoint_left.mp hdisj h (by simp)
    · exact fun h => disjoint_left.mp hdisj h (by simp)
  have hinter : ∀ i j : Fin n, ∀ p : Finset (Fin n), i ≠ j → i ∉ p → j ∉ p →
      insert i p ∩ insert j p = p := by
    intro i j p hij hi hj
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.symm.trans h2) hij
      · exact h2
      · exact h1
      · exact h1
    · intro h; exact ⟨Or.inr h, Or.inr h⟩
  have hinj : Set.InjOn φ (S.sigma P) := by
    rintro ⟨⟨i, j⟩, p⟩ hy ⟨⟨i', j'⟩, p'⟩ hy' heq
    obtain ⟨h1, h2, h3, _⟩ := hmemSP _ hy
    obtain ⟨h1', h2', h3', _⟩ := hmemSP _ hy'
    simp only [hφ, Prod.mk.injEq] at heq h1 h2 h3 h1' h2' h3'
    obtain ⟨e1, e2⟩ := heq
    have hpp : p = p' := by
      rw [← hinter i j p h1 h2 h3, ← hinter i' j' p' h1' h2' h3', e1, e2]
    subst hpp
    have hi : i = i' := by
      have : i ∈ insert i' p := e1 ▸ mem_insert_self i p
      rcases mem_insert.mp this with h | h
      · exact h
      · exact absurd h h2
    have hj : j = j' := by
      have : j ∈ insert j' p := e2 ▸ mem_insert_self j p
      rcases mem_insert.mp this with h | h
      · exact h
      · exact absurd h h3
    subst hi; subst hj; rfl
  have himg : (S.sigma P).image φ ⊆ T ×ˢ T := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨_, h2, h3, h4⟩ := hmemSP y hy
    simp only [hφ, hT, mem_product, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, ⟨subset_univ _, ?_⟩⟩
    · rw [card_insert_of_notMem h2, h4]
    · rw [card_insert_of_notMem h3, h4]
  have hLHS : ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 * ∑ i, ∑ j, ‖A i - A j‖ =
      ∑ z ∈ (S.sigma P).image φ, ‖H z.1 - H z.2‖ := by
    rw [step1, sum_sigma', step2, sum_image hinj]
  have hRHS : ∑ s ∈ T, ∑ t ∈ T, ‖H s - H t‖ = ∑ z ∈ T ×ˢ T, ‖H z.1 - H z.2‖ := by
    rw [← sum_product']
  have hsplit : ∑ z ∈ T ×ˢ T, ‖H z.1 - H z.2‖ =
      ∑ z ∈ (S.sigma P).image φ, ‖H z.1 - H z.2‖ +
        ∑ z ∈ (T ×ˢ T) \ (S.sigma P).image φ, ‖H z.1 - H z.2‖ := by
    rw [sum_sdiff_eq_sub himg]
    ring
  have hdiff_nonneg : 0 ≤ ∑ z ∈ (T ×ˢ T) \ (S.sigma P).image φ, ‖H z.1 - H z.2‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hLHS, hRHS, hsplit]
    linarith
  · rw [hLHS, hRHS, hsplit]
    constructor
    · intro heq
      have hzero : ∑ z ∈ (T ×ˢ T) \ (S.sigma P).image φ, ‖H z.1 - H z.2‖ = 0 := by linarith
      have hall : ∀ z ∈ (T ×ˢ T) \ (S.sigma P).image φ, H z.1 = H z.2 := by
        intro z hz
        have hnz : ‖H z.1 - H z.2‖ = 0 :=
          (sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp hzero z hz
        exact sub_eq_zero.mp (norm_eq_zero.mp hnz)
      have himg_inter : ∀ z ∈ (S.sigma P).image φ, (z.1 ∩ z.2).card = 2 := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨h1, h2, h3, h4⟩ := hmemSP y hy
        simp only [hφ]
        rw [hinter _ _ _ h1 h2 h3, h4]
      by_contra hne4
      have hn5 : 5 ≤ n := by omega
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      let d : Fin n := ⟨3, by omega⟩
      let e : Fin n := ⟨4, by omega⟩
      have hab : a ≠ b := by simp [a, b]
      have hac : a ≠ c := by simp [a, c]
      have had : a ≠ d := by simp [a, d]
      have hae : a ≠ e := by simp [a, e]
      have hbc : b ≠ c := by simp [b, c]
      have hbd : b ≠ d := by simp [b, d]
      have hbe : b ≠ e := by simp [b, e]
      have hcd : c ≠ d := by simp [c, d]
      have hce : c ≠ e := by simp [c, e]
      have hde : d ≠ e := by simp [d, e]
      let s1 : Finset (Fin n) := insert a {b, c}
      let t1 : Finset (Fin n) := insert a {d, e}
      let s2 : Finset (Fin n) := insert a {b, d}
      let t2 : Finset (Fin n) := insert a {c, e}
      have hs1T : s1 ∈ T := by
        rw [hT, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      have ht1T : t1 ∈ T := by
        rw [hT, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem (by simp [had, hae]), card_pair hde]
      have hs2T : s2 ∈ T := by
        rw [hT, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
      have ht2T : t2 ∈ T := by
        rw [hT, mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem (by simp [hac, hae]), card_pair hce]
      have hinter1 : s1 ∩ t1 = {a} := by
        ext x
        simp only [s1, t1, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · rfl
          · rcases h with h | h | h
            · exact absurd h.symm hab
            · exact absurd h hbd
            · exact absurd h hbe
          · rcases h with h | h | h
            · exact absurd h.symm hac
            · exact absurd h hcd
            · exact absurd h hce
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      have hinter2 : s2 ∩ t2 = {a} := by
        ext x
        simp only [s2, t2, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · rfl
          · rcases h with h | h | h
            · exact absurd h.symm hab
            · exact absurd h hbc
            · exact absurd h hbe
          · rcases h with h | h | h
            · exact absurd h.symm had
            · exact absurd h hcd.symm
            · exact absurd h hde
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      have hnot1 : (s1, t1) ∉ (S.sigma P).image φ := by
        intro hmem
        have hc2 := himg_inter (s1, t1) hmem
        rw [hinter1, card_singleton] at hc2
        omega
      have hnot2 : (s2, t2) ∉ (S.sigma P).image φ := by
        intro hmem
        have hc2 := himg_inter (s2, t2) hmem
        rw [hinter2, card_singleton] at hc2
        omega
      have hEq1 : H s1 = H t1 :=
        hall (s1, t1) (mem_sdiff.mpr ⟨mem_product.mpr ⟨hs1T, ht1T⟩, hnot1⟩)
      have hEq2 : H s2 = H t2 :=
        hall (s2, t2) (mem_sdiff.mpr ⟨mem_product.mpr ⟨hs2T, ht2T⟩, hnot2⟩)
      rw [hform a {b, c} (card_pair hbc) (by simp [hab, hac]),
          hform a {d, e} (card_pair hde) (by simp [had, hae]),
          sum_pair hbc, sum_pair hde] at hEq1
      rw [hform a {b, d} (card_pair hbd) (by simp [hab, had]),
          hform a {c, e} (card_pair hce) (by simp [hac, hae]),
          sum_pair hbd, sum_pair hce] at hEq2
      have hAcAd : A c = A d := by
        have h2 : (2 : ℂ) * (A c - A d) = 0 := by linear_combination hEq1 - hEq2
        have hsub0 : A c - A d = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
        exact sub_eq_zero.mp hsub0
      exact hcd (hA hAcAd)
    · rintro rfl
      have hzero : ∑ z ∈ (T ×ˢ T) \ (S.sigma P).image φ, ‖H z.1 - H z.2‖ = 0 := by
        refine sum_eq_zero fun z hz => ?_
        obtain ⟨hTT, hnot⟩ := mem_sdiff.mp hz
        obtain ⟨hsT, htT⟩ := mem_product.mp hTT
        rw [hT, mem_powersetCard] at hsT htT
        by_cases hst : z.1 = z.2
        · rw [hst, sub_self, norm_zero]
        · exfalso
          apply hnot
          have hunion : (z.1 ∪ z.2).card ≤ 4 := by
            calc (z.1 ∪ z.2).card ≤ (univ : Finset (Fin 4)).card := card_le_card (subset_univ _)
              _ = 4 := by simp
          have hinter_ge : 2 ≤ (z.1 ∩ z.2).card := by
            have hcu := card_union_add_card_inter z.1 z.2
            omega
          have hinter_lt : (z.1 ∩ z.2).card < 3 := by
            by_contra hge
            have hcard_eq : (z.1 ∩ z.2).card = z.1.card := by
              have hle : (z.1 ∩ z.2).card ≤ z.1.card := card_le_card inter_subset_left
              omega
            have heq1 : z.1 ∩ z.2 = z.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
            have hsub12 : z.1 ⊆ z.2 := by rw [← heq1]; exact inter_subset_right
            exact hst (eq_of_subset_of_card_le hsub12 (by omega))
          have hp_card : (z.1 ∩ z.2).card = 2 := by omega
          have hsd1 : (z.1 \ (z.1 ∩ z.2)).card = 1 := by
            rw [card_sdiff_of_subset inter_subset_left, hsT.2, hp_card]
          have hsd2 : (z.2 \ (z.1 ∩ z.2)).card = 1 := by
            rw [card_sdiff_of_subset inter_subset_right, htT.2, hp_card]
          obtain ⟨i, hi_eq⟩ := card_eq_one.mp hsd1
          obtain ⟨j, hj_eq⟩ := card_eq_one.mp hsd2
          have hi_mem : i ∈ z.1 \ (z.1 ∩ z.2) := by rw [hi_eq]; exact mem_singleton_self i
          have hj_mem : j ∈ z.2 \ (z.1 ∩ z.2) := by rw [hj_eq]; exact mem_singleton_self j
          have hi_not : i ∉ z.1 ∩ z.2 := (mem_sdiff.mp hi_mem).2
          have hj_not : j ∉ z.1 ∩ z.2 := (mem_sdiff.mp hj_mem).2
          have hij : i ≠ j := by
            rintro rfl
            exact hi_not (mem_inter.mpr ⟨(mem_sdiff.mp hi_mem).1, (mem_sdiff.mp hj_mem).1⟩)
          have hz1_eq : insert i (z.1 ∩ z.2) = z.1 := by
            rw [← singleton_union, ← hi_eq, sdiff_union_of_subset inter_subset_left]
          have hz2_eq : insert j (z.1 ∩ z.2) = z.2 := by
            rw [← singleton_union, ← hj_eq, sdiff_union_of_subset inter_subset_right]
          refine mem_image.mpr ⟨⟨(i, j), z.1 ∩ z.2⟩, ?_, ?_⟩
          · rw [mem_sigma]
            refine ⟨by rw [hS]; simp [hij], ?_⟩
            simp only [hP, mem_powersetCard, subset_sdiff]
            refine ⟨⟨subset_univ _, ?_⟩, hp_card⟩
            rw [disjoint_right]
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hi_not
            · exact hj_not
          · simp only [hφ, hz1_eq, hz2_eq]
      linarith

end OMA.P377077C2

theorem OMA.solution : type_of% @OMA.S_mo_377077_c2.main :=
  ⟨fun n hn A hA hconc H hH => (OMA.P377077C2.main_both n hn A hA hconc H hH).1,
   fun n hn A hA hconc H hH => (OMA.P377077C2.main_both n hn A hA hconc H hH).2⟩
