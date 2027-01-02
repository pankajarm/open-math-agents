import OMAStatements.S_oeis_a080795_c2
import Mathlib

/-
Proof of the completing edition oeis-a080795-c2.

Part (2) is the parent's proof of Stephan's identity (statement credited to @rgoldman73-dev; proof
now on the upstream default branch, filed by @williamcao9854-cell, site receipt 11331, commit de27a987c229 of
2026-12-04), copied with credit into the namespace Parent080795 below; only
the statement namespace it opens is changed, and its theorem is named parent_main with the
parent's statement written out.

Part (1) is new (namespace Count080795). Root recursion: in a minimax tree on a label set S of
m + 1 elements the root is min S or max S (one choice when m = 0, two otherwise), and the two
subtrees are minimax trees on a subset L of the other m labels and on its complement. `build` is a
bijection from these pieces to the trees (build_bij), so the count is
f (m + 1) = c(m) * sum_k choose(m, k) f(k) f(m - k) with c(0) = 1, c(m) = 2 (count_T, tree_count).
On the series side the e.g.f. A = minimaxEGF satisfies A' = 2 A^2 - 1 with A(0) = 1 (ode, const_A),
which gives the same recursion for n! [x^n] A (coeff_A, minimaxCount_eq).
-/

namespace Parent080795

open PowerSeries OMA.S_oeis_a080795_c2

theorem parent_main : ∀ n : ℕ, 0 < n →
    minimaxCount (2 * n) = 2 ^ n * oddPartitionCount (2 * n) := by
  have hR : sqrtTwo ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ∀ t x : ℝ, rescale t (C x) = C x := fun t x => by
    ext k; cases k <;> simp [coeff_rescale, coeff_C]
  have hcc : ∀ t : ℝ, constantCoeff (rescale t (exp ℝ)) = 1 := fun t => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  set r : PowerSeries ℝ := C sqrtTwo
  set h : PowerSeries ℝ := C (1 / 2 : ℝ)
  set c : PowerSeries ℝ := C (3 - 2 * sqrtTwo)
  set e : PowerSeries ℝ := rescale sqrtTwo exponential
  set f : PowerSeries ℝ := rescale (-sqrtTwo) exponential
  set d₁ : PowerSeries ℝ := 1 - c * e ^ 2
  set d₂ : PowerSeries ℝ := 1 - c * f ^ 2
  set u₁ : PowerSeries ℝ := 1 - h * (e - f)
  set u₂ : PowerSeries ℝ := 1 + h * (e - f)
  set B : PowerSeries ℝ := rescale sqrtTwo oddPartitionEGF
  have hrc : r ^ 2 = 2 := by rw [← map_pow, hR]; exact map_ofNat C 2
  have h2h : 2 * h = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hce : c = 3 - 2 * r := by simp only [c, r, map_sub, map_mul, map_ofNat]
  have hhr : C (sqrtTwo / 2) = h * r := by rw [← map_mul]; congr 1; ring
  have hef : e * f = 1 := by simpa [e, f, exponential] using exp_mul_exp_eq_exp_add sqrtTwo (-sqrtTwo)
  have he2 : rescale (2 * sqrtTwo) exponential = e ^ 2 := by
    simpa [e, exponential, pow_two, two_mul] using (exp_mul_exp_eq_exp_add sqrtTwo sqrtTwo (A := ℝ)).symm
  have hd10 : constantCoeff d₁ ≠ 0 := by
    simp only [d₁, c, e, exponential, map_sub, map_mul, map_pow, map_one, constantCoeff_C, hcc]; nlinarith
  have hA1 : minimaxEGF * d₁ = h * r * (1 + c * e ^ 2) := by
    rw [show minimaxEGF = h * r * (1 + c * e ^ 2) * d₁⁻¹ by simp only [minimaxEGF, hhr, he2, c, d₁],
      mul_assoc, PowerSeries.inv_mul_cancel _ hd10, mul_one]
  have hA2 : rescale (-1 : ℝ) minimaxEGF * d₂ = h * r * (1 + c * f ^ 2) := by
    simpa [d₁, d₂, c, h, r, e, f, rescale_rescale, hC] using congrArg (rescale (-1 : ℝ)) hA1
  have hB0 : oddPartitionEGF * (1 - h * (exponential - rescale (-1 : ℝ) exponential)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [exponential, hcc])
  have hB1 : B * u₁ = 1 := by
    simpa [B, u₁, h, e, f, hC, rescale_rescale] using congrArg (rescale sqrtTwo) hB0
  have hB2 : rescale (-1 : ℝ) B * u₂ = 1 := by
    have h' := congrArg (rescale (-1 : ℝ)) hB1
    simp only [map_mul, map_sub, map_one, u₁, h, e, f, hC, rescale_rescale, mul_neg_one, neg_neg] at h'
    dsimp only [u₂, h, e, f]; linear_combination h'
  have hD : d₁ * d₂ * u₁ * u₂ ≠ 0 := fun h0 => by
    have := congrArg constantCoeff h0
    simp only [d₁, d₂, u₁, u₂, c, h, e, f, exponential, map_mul, map_sub, map_add, map_pow, map_one,
      map_zero, constantCoeff_C, hcc] at this
    nlinarith
  have heven : minimaxEGF + rescale (-1 : ℝ) minimaxEGF = B + rescale (-1 : ℝ) B := by
    apply mul_right_cancel₀ hD
    have hp : (1 + c * e ^ 2) * d₂ + (1 + c * f ^ 2) * d₁ = 2 * (1 - c ^ 2) := by
      dsimp only [d₁, d₂]; linear_combination -2 * c ^ 2 * (e * f + 1) * hef
    have hu : u₁ * u₂ = h ^ 2 * (6 - e ^ 2 - f ^ 2) := by
      dsimp only [u₁, u₂]; linear_combination -(2 * h + 1) * h2h + 2 * h ^ 2 * hef
    have hd : d₁ * d₂ = c * (6 - e ^ 2 - f ^ 2) := by
      dsimp only [d₁, d₂]
      linear_combination (c - 3 - 2 * r) * hce + 4 * hrc + c ^ 2 * (e * f + 1) * hef
    have hk : 2 * h ^ 3 * r * (1 - c ^ 2) = 2 * c := by
      linear_combination (-2 * h ^ 3 * r * (c + 3 - 2 * r) - 16 * h ^ 3) * hce +
        2 * h ^ 3 * (12 - 4 * r) * hrc + 2 * c * (4 * h ^ 2 + 2 * h + 1) * h2h
    have hu12 : u₁ + u₂ = 2 := by dsimp only [u₁, u₂]; ring
    calc (minimaxEGF + rescale (-1 : ℝ) minimaxEGF) * (d₁ * d₂ * u₁ * u₂)
        = h * r * ((1 + c * e ^ 2) * d₂ + (1 + c * f ^ 2) * d₁) * (u₁ * u₂) := by
          linear_combination d₂ * u₁ * u₂ * hA1 + d₁ * u₁ * u₂ * hA2
      _ = (2 * h ^ 3 * r * (1 - c ^ 2)) * (6 - e ^ 2 - f ^ 2) := by rw [hp, hu]; ring
      _ = 2 * (d₁ * d₂) := by rw [hk, hd]; ring
      _ = (B + rescale (-1 : ℝ) B) * (d₁ * d₂ * u₁ * u₂) := by
          linear_combination -d₁ * d₂ * u₂ * hB1 - d₁ * d₂ * u₁ * hB2 - d₁ * d₂ * hu12
  intro n _
  have hc := congrArg (coeff (2 * n)) heven
  simp only [map_add, B, coeff_rescale, pow_mul, hR] at hc
  norm_num at hc
  have hcoeff : coeff (2 * n) minimaxEGF = 2 ^ n * coeff (2 * n) oddPartitionEGF := by linarith
  simp only [minimaxCount, oddPartitionCount, hcoeff]; ring

end Parent080795

namespace Count080795

open PowerSeries OMA.S_oeis_a080795_c2

/-- The minimax numbers by the root recursion. -/
def f : ℕ → ℕ
  | 0 => 1
  | m + 1 => (if m = 0 then 1 else 2) *
      ∑ k ∈ (Finset.range (m + 1)).attach, (m.choose k) * f k * f (m - k)
decreasing_by all_goals (have := Finset.mem_range.mp k.2; omega)

theorem f_succ (m : ℕ) : f (m + 1) = (if m = 0 then 1 else 2) *
    ∑ k ∈ Finset.range (m + 1), (m.choose k) * f k * f (m - k) := by
  rw [f, Finset.sum_attach (Finset.range (m + 1)) (fun k => (m.choose k) * f k * f (m - k))]

theorem s2 : sqrtTwo * sqrtTwo = 2 := Real.mul_self_sqrt (by norm_num)

theorem deriv_E (k : ℝ) :
    d⁄dX ℝ (rescale k exponential) = C k * rescale k exponential := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, exponential, coeff_exp, coeff_exp]
  simp only [map_div₀, map_one]
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem ode : d⁄dX ℝ minimaxEGF = 2 * minimaxEGF ^ 2 - 1 := by
  set E := rescale (2 * sqrtTwo) exponential with hE
  set q : ℝ := 3 - 2 * sqrtTwo
  set I := (1 - C q * E)⁻¹ with hI
  have hc : constantCoeff (1 - C q * E) ≠ 0 := by
    rw [map_sub, map_one, map_mul, constantCoeff_C, hE, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, exponential, coeff_exp]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one, q]
    have := s2
    intro h
    nlinarith
  have hQI : (1 - C q * E) * I = 1 := PowerSeries.mul_inv_cancel _ hc
  have h1 : C (sqrtTwo / 2) * C (2 * sqrtTwo) = (2 : ℝ⟦X⟧) := by
    rw [← map_mul, show sqrtTwo / 2 * (2 * sqrtTwo) = 2 by linarith [s2]]; rfl
  have h2 : C (sqrtTwo / 2) * C (sqrtTwo / 2) * 2 = (1 : ℝ⟦X⟧) := by
    rw [← map_mul, show (2 : ℝ⟦X⟧) = C 2 from rfl, ← map_mul,
      show sqrtTwo / 2 * (sqrtTwo / 2) * 2 = 1 by linarith [s2]]; rfl
  have hd : d⁄dX ℝ minimaxEGF = C (sqrtTwo / 2) *
      (C q * (C (2 * sqrtTwo) * E) * I + (1 + C q * E) * (I ^ 2 * (C q * (C (2 * sqrtTwo) * E)))) := by
    have : minimaxEGF = C (sqrtTwo / 2) * (1 + C q * E) * I := rfl
    have hdE : d⁄dX ℝ E = C (2 * sqrtTwo) * E := deriv_E _
    rw [this]
    simp only [hdE, hI, Derivation.leibniz, smul_eq_mul, map_add, map_sub, derivative_one, derivative_C,
      derivative_inv']
    ring
  rw [hd, show minimaxEGF = C (sqrtTwo / 2) * (1 + C q * E) * I from rfl]
  linear_combination (C q * E * I * (1 + (1 + C q * E) * I)) * h1 -
    ((1 + C q * E) ^ 2 * I ^ 2) * h2 - (I * (1 + C q * E) + 1) * hQI

theorem const_A : constantCoeff minimaxEGF = 1 := by
  have hs := s2
  have hne : (1 : ℝ) - (3 - 2 * sqrtTwo) ≠ 0 := by intro h; nlinarith
  have hE : constantCoeff (rescale (2 * sqrtTwo) exponential) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, exponential, coeff_exp]; simp
  rw [minimaxEGF, map_mul, map_mul, constantCoeff_inv,
    map_add constantCoeff 1, map_sub constantCoeff 1, map_one, map_mul, constantCoeff_C,
    constantCoeff_C, hE, mul_one]
  rw [mul_inv_eq_one₀ hne]
  nlinarith

theorem choose_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((f k : ℝ) / k.factorial) * ((f (n - k) : ℝ) / (n - k).factorial)) =
      ((∑ k ∈ Finset.range (n + 1), (n.choose k) * f k * f (n - k) : ℕ) : ℝ) / n.factorial := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℝ hkn]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem coeff_A (n : ℕ) : coeff n minimaxEGF = (f n : ℝ) / n.factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, const_A, f]; simp
  | succ n =>
    have h := congrArg (coeff n) ode
    rw [coeff_derivative, map_sub, pow_two, show (2 : ℝ⟦X⟧) = C 2 from rfl,
      coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at h
    have hs : (∑ k ∈ Finset.range (n + 1), coeff (k, n - k).1 minimaxEGF *
        coeff (k, n - k).2 minimaxEGF) =
        ∑ k ∈ Finset.range (n + 1), ((f k : ℝ) / k.factorial) *
          ((f (n - k) : ℝ) / (n - k).factorial) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih k (by omega), ih (n - k) (by omega)]
    rw [hs, choose_sum] at h
    rw [f_succ, Nat.factorial_succ]
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    set T := ∑ k ∈ Finset.range (n + 1), (n.choose k) * f k * f (n - k)
    by_cases hn : n = 0
    · subst hn
      have hT : T = 1 := by simp [T, f]
      rw [hT] at h ⊢
      simp at h ⊢
      linarith
    · rw [if_neg hn] at h ⊢
      simp only [Nat.cast_mul, Nat.cast_ofNat, sub_zero] at h ⊢
      field_simp at h ⊢
      push_cast at h ⊢
      linarith

theorem minimaxCount_eq (n : ℕ) : minimaxCount n = f n := by
  rw [minimaxCount, coeff_A]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Count080795

namespace Count080795

open OMA.S_oeis_a080795_c2

/-- Minimax trees whose labels are distinct and form the set `S`. -/
def T (S : Finset ℕ) : Type :=
  {t : BTree // (labels t).Nodup ∧ (labels t).toFinset = S ∧ IsMinimax t}

/-- The admissible root labels: the least and the largest element. -/
noncomputable def roots (S : Finset ℕ) (h : S.Nonempty) : Finset ℕ := {S.min' h, S.max' h}

/-- The pieces of a minimax tree: root, left label set, left tree, right tree. -/
def Pieces (S : Finset ℕ) (h : S.Nonempty) : Type :=
  Σ a : roots S h, Σ L : (S.erase a).powerset, T L × T ((S.erase a) \ L)

theorem labels_sub {a : ℕ} {S L : Finset ℕ} {l r : BTree} (hL : L ⊆ S.erase a)
    (hl : (labels l).Nodup ∧ (labels l).toFinset = L)
    (hr : (labels r).Nodup ∧ (labels r).toFinset = S.erase a \ L) (ha : a ∈ S) :
    (labels (.node a l r)).Nodup ∧ (labels (.node a l r)).toFinset = S := by
  have hml : ∀ x ∈ labels l, x ∈ L := fun x hx => by rw [← hl.2]; simpa using hx
  have hmr : ∀ x ∈ labels r, x ∈ S.erase a \ L := fun x hx => by rw [← hr.2]; simpa using hx
  refine ⟨?_, ?_⟩
  · rw [labels, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hl.1, hr.1, ?_⟩
    · intro hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hL (hml a hx); simp at this
      · have := hmr a hx; simp at this
    · intro x hx y hy hxy
      subst hxy
      have := hmr x hy
      rw [Finset.mem_sdiff] at this
      exact this.2 (hml x hx)
  · ext x
    simp only [labels, List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
      Finset.mem_union]
    rw [hl.2, hr.2]
    constructor
    · rintro (rfl | hx | hx)
      · exact ha
      · exact Finset.mem_of_mem_erase (hL hx)
      · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        by_cases hxL : x ∈ L
        · exact Or.inl hxL
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, hxL⟩)

noncomputable def build (S : Finset ℕ) (h : S.Nonempty) : Pieces S h → T S :=
  fun ⟨⟨a, ha⟩, ⟨L, hL⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩ =>
    have haS : a ∈ S := by
      simp only [roots, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact S.min'_mem h
      · exact S.max'_mem h
    have hsub := labels_sub (Finset.mem_powerset.mp hL) ⟨hl.1, hl.2.1⟩ ⟨hr.1, hr.2.1⟩ haS
    ⟨.node a l r, hsub.1, hsub.2, by
      refine ⟨?_, hl.2.2, hr.2.2⟩
      have hb : ∀ b ∈ labels (.node a l r), b ∈ S := fun b hb => by
        rw [← hsub.2]; simpa using hb
      simp only [roots, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl fun b hb' => S.min'_le b (hb b hb')
      · exact Or.inr fun b hb' => S.le_max' b (hb b hb')⟩

theorem build_bij (S : Finset ℕ) (h : S.Nonempty) : Function.Bijective (build S h) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨L, hL⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩ ⟨⟨a', ha'⟩, ⟨L', hL'⟩, ⟨l', hl'⟩, ⟨r', hr'⟩⟩ e
    have e' := congrArg Subtype.val e
    simp only [build, BTree.node.injEq] at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    have : L = L' := hl.2.1.symm.trans hl'.2.1
    subst this
    rfl
  · rintro ⟨t, hn, hs, hm⟩
    cases t with
    | nil =>
      exfalso
      simp [labels] at hs
      subst hs
      simp at h
    | node a l r =>
      have hb : ∀ b ∈ labels (.node a l r), b ∈ S := fun b hb => by
        rw [← hs]; simpa using hb
      have haS : a ∈ S := hb a (by simp [labels])
      have ha : a ∈ roots S h := by
        simp only [roots, Finset.mem_insert, Finset.mem_singleton]
        rcases hm.1 with hmin | hmax
        · left
          apply le_antisymm (hmin _ (by rw [← List.mem_toFinset, hs]; exact S.min'_mem h))
          exact S.min'_le a haS
        · right
          apply le_antisymm (S.le_max' a haS)
          exact hmax _ (by rw [← List.mem_toFinset, hs]; exact S.max'_mem h)
      rw [labels, List.nodup_cons, List.nodup_append] at hn
      have hLsub : (labels l).toFinset ⊆ S.erase a := by
        intro x hx
        rw [List.mem_toFinset] at hx
        refine Finset.mem_erase.mpr ⟨?_, hb x (by simp [labels, hx])⟩
        rintro rfl; exact hn.1 (List.mem_append_left _ hx)
      have hR : (labels r).toFinset = S.erase a \ (labels l).toFinset := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_toFinset]
        constructor
        · intro hx
          refine ⟨⟨?_, hb x (by simp [labels, hx])⟩, fun hxl => hn.2.2.2 x hxl x hx rfl⟩
          rintro rfl; exact hn.1 (List.mem_append_right _ hx)
        · rintro ⟨⟨hxa, hxS⟩, hxl⟩
          rw [← hs] at hxS
          simp only [labels, List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
            Finset.mem_union, List.mem_toFinset] at hxS
          rcases hxS with h1 | h1 | h1
          · exact absurd h1 hxa
          · exact absurd h1 hxl
          · exact h1
      exact ⟨⟨⟨a, ha⟩, ⟨(labels l).toFinset, Finset.mem_powerset.mpr hLsub⟩,
        ⟨l, hn.2.1, rfl, hm.2.1⟩, ⟨r, hn.2.2.1, hR, hm.2.2⟩⟩, rfl⟩

theorem card_roots (S : Finset ℕ) (h : S.Nonempty) :
    (roots S h).card = if S.card = 1 then 1 else 2 := by
  unfold roots
  split_ifs with h1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp
  · have : 1 < S.card := by
      have := h.card_pos; omega
    rw [Finset.card_pair (ne_of_lt (S.min'_lt_max'_of_card this))]

theorem count_T (m : ℕ) : ∀ S : Finset ℕ, S.card = m → Finite (T S) ∧ Nat.card (T S) = f m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS
  cases m with
  | zero =>
    rw [Finset.card_eq_zero] at hS
    subst hS
    haveI : Unique (T ∅) :=
      { default := ⟨.nil, by simp [labels], by simp [labels], trivial⟩
        uniq := by
          rintro ⟨t, -, hs, -⟩
          cases t with
          | nil => rfl
          | node a l r => simp [labels] at hs }
    exact ⟨inferInstance, by rw [Nat.card_unique, f]⟩
  | succ m =>
    have h : S.Nonempty := by rw [← Finset.card_pos]; omega
    have hfin : ∀ L : Finset ℕ, L.card ≤ m → Finite (T L) ∧ Nat.card (T L) = f L.card :=
      fun L hL => ih L.card (by omega) L rfl
    have hcard : ∀ a ∈ S, (S.erase a).card = m := fun a ha => by
      rw [Finset.card_erase_of_mem ha, hS]; rfl
    have hmemS : ∀ a ∈ roots S h, a ∈ S := by
      intro a ha
      simp only [roots, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact S.min'_mem h
      · exact S.max'_mem h
    have : ∀ (a : roots S h) (L : (S.erase a).powerset), Finite (T L × T ((S.erase a) \ L)) := by
      intro a L
      have h1 := (Finset.card_le_card (Finset.mem_powerset.mp L.2)).trans_eq (hcard a (hmemS a a.2))
      have h2 := (Finset.card_le_card (Finset.sdiff_subset (s := S.erase a) (t := L))).trans_eq
        (hcard a (hmemS a a.2))
      have := (hfin L h1).1
      have := (hfin _ h2).1
      infer_instance
    have : Finite (Pieces S h) := by unfold Pieces; infer_instance
    have hb := build_bij S h
    refine ⟨Finite.of_surjective _ hb.2, ?_⟩
    rw [← Nat.card_eq_of_bijective _ hb, Pieces, Nat.card_sigma]
    have inner : ∀ a : roots S h,
        Nat.card (Σ L : (S.erase a).powerset, T L × T ((S.erase a) \ L)) =
          ∑ k ∈ Finset.range (m + 1), (m.choose k) * f k * f (m - k) := by
      intro a
      have hm := hcard a (hmemS a a.2)
      rw [Nat.card_sigma]
      rw [Finset.sum_coe_sort (S.erase a).powerset
        (fun L => Nat.card (T L × T ((S.erase a) \ L)))]
      rw [Finset.sum_congr rfl (g := fun L => f L.card * f (m - L.card)) (by
        intro L hL
        have hL' := Finset.mem_powerset.mp hL
        have h1 := (Finset.card_le_card hL').trans_eq hm
        have h2 := (Finset.card_le_card (Finset.sdiff_subset (s := S.erase a) (t := L))).trans_eq hm
        rw [Nat.card_prod, (hfin L h1).2, (hfin _ h2).2, Finset.card_sdiff_of_subset hL', hm])]
      rw [Finset.sum_powerset_apply_card (fun k => f k * f (m - k)), hm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl (fun a _ => inner a), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, card_roots, hS, f_succ, smul_eq_mul]
    by_cases hm0 : m = 0
    · simp [hm0]
    · rw [if_neg (by omega), if_neg hm0]

theorem tree_count (n : ℕ) : minimaxTreeCount n = f n := by
  unfold minimaxTreeCount
  have e : {t : BTree // (labels t).Perm (List.range n) ∧ IsMinimax t} ≃ T (Finset.range n) :=
    Equiv.subtypeEquivRight fun t => by
      constructor
      · rintro ⟨hp, hm⟩
        refine ⟨hp.nodup_iff.mpr List.nodup_range, ?_, hm⟩
        rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_range]
      · rintro ⟨hn, hs, hm⟩
        refine ⟨List.perm_of_nodup_nodup_toFinset_eq hn List.nodup_range ?_, hm⟩
        rw [hs, List.toFinset_range]
  rw [Nat.card_congr e, (count_T n _ (Finset.card_range n)).2]

end Count080795

theorem OMA.solution : type_of% @OMA.S_oeis_a080795_c2.main :=
  ⟨fun n => by rw [Count080795.tree_count, Count080795.minimaxCount_eq],
    Parent080795.parent_main⟩
