import OMAStatements.S_mo_510172_c2
import Mathlib

/-!
# Proof of `mo-510172-c2`

Credit: @pankajarm; question asked on MathOverflow by Anon Emouse (MathOverflow 510172); parent
statement `statements/mo-510172.lean` by @Aryan-Poonacha; parent proof `proofs/mo-510172.lean`
by @max-otc (PR #176534; no shorter-proof records on main).

Conjunct (1) reuses the order-topology local-compactness proof of @max-otc (PR #176534).

Conjunct (2) proves the Hölder–Dedekind classification:
* When `G` is nontrivial, fix `e : G` with `0 < e` and define
  `φ x = sSup { (p : ℝ) / k | p : ℤ, k : ℕ, 0 < k, p • e ≤ k • x }`.
  Archimedean bounds show the set is nonempty and bounded above; rational approximation gives
  additivity `φ (x + y) = φ x + φ y` and strict monotonicity `x < y → φ x < φ y`.
  Using `DenselyOrdered G` to produce arbitrarily small positive elements `c > 0` with `2^m • c ≤ e`,
  Dedekind completeness (`ConditionallyCompleteLinearOrder G`) gives surjectivity onto `ℝ` via
  `sSup { x : G | φ x ≤ r }`. Since both `G` and `ℝ` carry their order topologies, the resulting
  order isomorphism `G ≃o ℝ` is automatically a homeomorphism, giving `G ≃ₜ+ ℝ ≃ₜ+ (Fin 1 → ℝ)`.
* When `G` is subsingleton, `G ≃ₜ+ (Fin 0 → ℝ)` directly.
-/

namespace OMA.P510172C2

section Holder

variable {G : Type*} [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
  [IsOrderedAddMonoid G]

private lemma nsmul_lt_nsmul_of_pos {k : ℕ} (hk : 0 < k) {x y : G} (hxy : x < y) :
    k • x < k • y := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hxy
    | succ m' =>
      rw [succ_nsmul x (m' + 1), succ_nsmul y (m' + 1)]
      exact add_lt_add (ih (Nat.succ_pos m')) hxy

private lemma nsmul_le_nsmul_iff_of_pos {k : ℕ} (hk : 0 < k) {x y : G} :
    k • x ≤ k • y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    exact not_lt_of_ge h (nsmul_lt_nsmul_of_pos hk (not_le.mp hlt))
  · intro h
    exact nsmul_le_nsmul_right h k

private lemma zsmul_lt_zsmul_of_pos {e : G} (he : 0 < e) {p q : ℤ} (hpq : p < q) :
    p • e < q • e := by
  have hsub : 0 < (q - p).toNat := by omega
  have hpos : (0 : G) < (q - p).toNat • e := by
    simpa using nsmul_lt_nsmul_of_pos hsub he
  have hcast : ((q - p).toNat : ℤ) = q - p := Int.toNat_of_nonneg (by omega)
  have hzeq : (q - p).toNat • e = (q - p) • e := by
    rw [← natCast_zsmul, hcast]
  rw [hzeq, sub_zsmul, ← sub_eq_add_neg, sub_pos] at hpos
  exact hpos

private lemma zsmul_le_zsmul_iff_of_pos {e : G} (he : 0 < e) {p q : ℤ} :
    p • e ≤ q • e ↔ p ≤ q := by
  constructor
  · intro h
    by_contra hlt
    exact not_lt_of_ge h (zsmul_lt_zsmul_of_pos he (not_le.mp hlt))
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (zsmul_lt_zsmul_of_pos he hlt)

omit [IsOrderedAddMonoid G] in
private lemma exists_zsmul_gt (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x : G) : ∃ M : ℤ, x < M • e := by
  by_cases hx : 0 < x
  · obtain ⟨n, hn⟩ := harch e x he hx
    exact ⟨n, by simpa [natCast_zsmul] using hn⟩
  · refine ⟨1, lt_of_le_of_lt (not_lt.mp hx) (by simpa using he)⟩

private lemma exists_zsmul_le (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x : G) : ∃ m : ℤ, m • e ≤ x := by
  obtain ⟨M, hM⟩ := exists_zsmul_gt harch he (-x)
  refine ⟨-M, ?_⟩
  rw [neg_zsmul]
  exact le_of_lt (neg_lt.mp hM)

private lemma exists_int_bracket (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x : G) : ∃ p : ℤ, p • e ≤ x ∧ x < (p + 1) • e := by
  obtain ⟨m, hm⟩ := exists_zsmul_le harch he x
  obtain ⟨M, hM⟩ := exists_zsmul_gt harch he x
  have hmM : m < M := by
    by_contra h
    have hle : M • e ≤ m • e := (zsmul_le_zsmul_iff_of_pos he).mpr (not_lt.mp h)
    exact not_lt_of_ge (le_trans hle hm) hM
  classical
  have hex : ∃ n : ℕ, x < (m + (n : ℤ)) • e := ⟨(M - m).toNat, by
    have : m + ((M - m).toNat : ℤ) = M := by omega
    rw [this]; exact hM⟩
  set N := Nat.find hex
  have hN_spec : x < (m + (N : ℤ)) • e := Nat.find_spec hex
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero, add_zero] at hN_spec
    exact not_lt_of_ge hm hN_spec
  refine ⟨m + ((N - 1 : ℕ) : ℤ), ?_, ?_⟩
  · have hnot : ¬ x < (m + ((N - 1 : ℕ) : ℤ)) • e := Nat.find_min hex (by omega)
    exact not_lt.mp hnot
  · have hcast : m + ((N - 1 : ℕ) : ℤ) + 1 = m + (N : ℤ) := by omega
    rw [hcast]
    exact hN_spec

private def cutSet (e x : G) : Set ℝ :=
  { q : ℝ | ∃ (p : ℤ) (k : ℕ), 0 < k ∧ q = (p : ℝ) / (k : ℝ) ∧ p • e ≤ k • x }

private noncomputable def phi (e x : G) : ℝ :=
  sSup (cutSet e x)

private lemma cutSet_nonempty (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x : G) : (cutSet e x).Nonempty := by
  obtain ⟨m, hm⟩ := exists_zsmul_le harch he x
  exact ⟨(m : ℝ) / (1 : ℕ), m, 1, Nat.one_pos, rfl, by simpa using hm⟩

private lemma cutSet_bddAbove (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x : G) : BddAbove (cutSet e x) := by
  obtain ⟨M, hM⟩ := exists_zsmul_gt harch he x
  refine ⟨(M : ℝ), ?_⟩
  rintro q ⟨p, k, hk, rfl, hpk⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ hk_pos]
  have hle : p • e ≤ (M * (k : ℤ)) • e := by
    calc p • e ≤ k • x := hpk
      _ ≤ k • (M • e) := nsmul_le_nsmul_right (le_of_lt hM) k
      _ = ((k : ℤ) * M) • e := by rw [← natCast_zsmul, mul_zsmul]
      _ = (M * (k : ℤ)) • e := by rw [mul_comm]
  have hpM : p ≤ M * (k : ℤ) := (zsmul_le_zsmul_iff_of_pos he).mp hle
  exact_mod_cast hpM

private lemma div_le_phi (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) {x : G} {p : ℤ} {k : ℕ} (hk : 0 < k) (hpk : p • e ≤ k • x) :
    (p : ℝ) / (k : ℝ) ≤ phi e x :=
  le_csSup (cutSet_bddAbove harch he x) ⟨p, k, hk, rfl, hpk⟩

private lemma phi_le_div (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) {x : G} {p : ℤ} {k : ℕ} (hk : 0 < k) (hpk : k • x ≤ p • e) :
    phi e x ≤ (p : ℝ) / (k : ℝ) := by
  refine csSup_le (cutSet_nonempty harch he x) ?_
  rintro q ⟨p', k', hk', rfl, hpk'⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'
  rw [div_le_div_iff₀ hk'_pos hk_pos]
  have hle : (p' * (k : ℤ)) • e ≤ (p * (k' : ℤ)) • e := by
    calc (p' * (k : ℤ)) • e = ((k : ℤ) * p') • e := by rw [mul_comm]
      _ = k • (p' • e) := by rw [mul_zsmul, natCast_zsmul]
      _ ≤ k • (k' • x) := nsmul_le_nsmul_right hpk' k
      _ = k' • (k • x) := by rw [← mul_nsmul', ← mul_nsmul', mul_comm]
      _ ≤ k' • (p • e) := nsmul_le_nsmul_right hpk k'
      _ = ((k' : ℤ) * p) • e := by rw [← natCast_zsmul, mul_zsmul]
      _ = (p * (k' : ℤ)) • e := by rw [mul_comm]
  have hint : p' * (k : ℤ) ≤ p * (k' : ℤ) := (zsmul_le_zsmul_iff_of_pos he).mp hle
  exact_mod_cast hint

private lemma phi_add (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (x y : G) : phi e (x + y) = phi e x + phi e y := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    set m : ℕ := k + 1
    have hm : 0 < m := Nat.succ_pos k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2m : (2 : ℝ) / (m : ℝ) < ε := by
      have h1 : (1 : ℝ) / (m : ℝ) < ε / 2 := by simpa [m, Nat.cast_add, Nat.cast_one] using hk
      rw [show (2 : ℝ) / (m : ℝ) = 2 * ((1 : ℝ) / (m : ℝ)) by ring]
      linarith
    obtain ⟨p1, hp1_le, hp1_lt⟩ := exists_int_bracket harch he (m • x)
    obtain ⟨p2, hp2_le, hp2_lt⟩ := exists_int_bracket harch he (m • y)
    have h1 : (p1 : ℝ) / (m : ℝ) ≤ phi e x := div_le_phi harch he hm hp1_le
    have h2 : (p2 : ℝ) / (m : ℝ) ≤ phi e y := div_le_phi harch he hm hp2_le
    have hsum_le : m • (x + y) ≤ (p1 + p2 + 2) • e := by
      rw [smul_add]
      have hlt : m • x + m • y < (p1 + 1) • e + (p2 + 1) • e := add_lt_add hp1_lt hp2_lt
      have heq : (p1 + 1) • e + (p2 + 1) • e = (p1 + p2 + 2) • e := by
        rw [← add_zsmul]; congr 1; ring
      rw [heq] at hlt
      exact le_of_lt hlt
    have h3 : phi e (x + y) ≤ ((p1 + p2 + 2 : ℤ) : ℝ) / (m : ℝ) :=
      phi_le_div harch he hm hsum_le
    have hsplit : ((p1 + p2 + 2 : ℤ) : ℝ) / (m : ℝ) =
        (p1 : ℝ) / (m : ℝ) + (p2 : ℝ) / (m : ℝ) + (2 : ℝ) / (m : ℝ) := by
      push_cast; ring
    rw [hsplit] at h3
    linarith
  · have hpair : ∀ q1 ∈ cutSet e x, ∀ q2 ∈ cutSet e y, q1 + q2 ≤ phi e (x + y) := by
      rintro q1 ⟨p1, k1, hk1, rfl, h1⟩ q2 ⟨p2, k2, hk2, rfl, h2⟩
      have hk12 : 0 < k1 * k2 := Nat.mul_pos hk1 hk2
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
      have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast hk2
      have hle : (p1 * (k2 : ℤ) + p2 * (k1 : ℤ)) • e ≤ (k1 * k2) • (x + y) := by
        calc (p1 * (k2 : ℤ) + p2 * (k1 : ℤ)) • e
            = ((k2 : ℤ) * p1) • e + ((k1 : ℤ) * p2) • e := by rw [add_zsmul, mul_comm p1, mul_comm p2]
          _ = k2 • (p1 • e) + k1 • (p2 • e) := by rw [mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
          _ ≤ k2 • (k1 • x) + k1 • (k2 • y) := add_le_add (nsmul_le_nsmul_right h1 k2) (nsmul_le_nsmul_right h2 k1)
          _ = (k1 * k2) • (x + y) := by
              rw [smul_add, ← mul_nsmul', ← mul_nsmul', mul_comm k2 k1]
      have hbound := div_le_phi harch he hk12 hle
      have heq : (p1 : ℝ) / (k1 : ℝ) + (p2 : ℝ) / (k2 : ℝ) =
          ((p1 * (k2 : ℤ) + p2 * (k1 : ℤ) : ℤ) : ℝ) / ((k1 * k2 : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [heq]
      exact hbound
    have hstep1 : ∀ q1 ∈ cutSet e x, q1 + phi e y ≤ phi e (x + y) := by
      intro q1 hq1
      have : phi e y ≤ phi e (x + y) - q1 := by
        refine csSup_le (cutSet_nonempty harch he y) fun q2 hq2 => ?_
        linarith [hpair q1 hq1 q2 hq2]
      linarith
    have : phi e x ≤ phi e (x + y) - phi e y := by
      refine csSup_le (cutSet_nonempty harch he x) fun q1 hq1 => ?_
      linarith [hstep1 q1 hq1]
    linarith

private lemma phi_strictMono (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) : StrictMono (phi e) := by
  intro x y hxy
  have hpos : 0 < y - x := sub_pos.mpr hxy
  obtain ⟨k, hk⟩ := harch (y - x) e hpos he
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_nsmul] at hk
    exact not_lt_of_gt he hk
  have h1 : (1 : ℝ) / (k : ℝ) ≤ phi e (y - x) := by
    simpa using div_le_phi harch he hk_pos (p := 1) (by simpa using le_of_lt hk)
  have hadd : phi e y = phi e (y - x) + phi e x := by
    have := phi_add harch he (y - x) x
    rwa [sub_add_cancel] at this
  have hdiv_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  linarith

private lemma phi_zsmul_unit (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) (p : ℤ) : phi e (p • e) = (p : ℝ) := by
  apply le_antisymm
  · simpa using phi_le_div harch he Nat.one_pos (x := p • e) (p := p) (by simp)
  · simpa using div_le_phi harch he Nat.one_pos (x := p • e) (p := p) (by simp)

private lemma exists_small_pos [DenselyOrdered G] (e : G) (he : 0 < e) :
    ∀ m : ℕ, ∃ c : G, 0 < c ∧ (2 ^ m) • c ≤ e := by
  intro m
  induction m with
  | zero => exact ⟨e, he, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc0, hcm⟩ := ih
    obtain ⟨b, hb0, hbc⟩ := exists_between hc0
    set d : G := min b (c - b)
    have hd0 : 0 < d := lt_min hb0 (sub_pos.mpr hbc)
    have h2d : 2 • d ≤ c := by
      rw [two_nsmul]
      calc d + d ≤ b + (c - b) := add_le_add (min_le_left _ _) (min_le_right _ _)
        _ = c := add_sub_cancel _ _
    refine ⟨d, hd0, ?_⟩
    calc (2 ^ (m + 1)) • d = (2 ^ m) • (2 • d) := by rw [pow_succ, mul_nsmul']
      _ ≤ (2 ^ m) • c := nsmul_le_nsmul_right h2d (2 ^ m)
      _ ≤ e := hcm

private lemma phi_surjective [DenselyOrdered G]
    (harch : ∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a)
    {e : G} (he : 0 < e) : Function.Surjective (phi e) := by
  have hmono := phi_strictMono harch he
  have hphi_e : phi e e = 1 := by simpa using phi_zsmul_unit harch he 1
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ c : G, 0 < c ∧ phi e c < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨c, hc0, hcm⟩ := exists_small_pos e he (m + 1)
    have hpow_ge : (m + 1 : ℕ) ≤ 2 ^ (m + 1) := le_of_lt (Nat.lt_two_pow_self)
    have hle_e : (m + 1) • c ≤ e := le_trans (nsmul_le_nsmul_left (le_of_lt hc0) hpow_ge) hcm
    have hphi_le : phi e c ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      simpa using phi_le_div harch he (Nat.succ_pos m) (x := c) (p := 1) (by simpa using hle_e)
    have hlt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hm
    exact ⟨c, hc0, lt_of_le_of_lt hphi_le hlt⟩
  intro r
  set A : Set G := { x : G | phi e x ≤ r }
  have hAne : A.Nonempty := by
    refine ⟨⌊r⌋ • e, ?_⟩
    change phi e (⌊r⌋ • e) ≤ r
    rw [phi_zsmul_unit harch he ⌊r⌋]
    exact Int.floor_le r
  have hAbdd : BddAbove A := by
    refine ⟨(⌈r⌉ + 1) • e, ?_⟩
    intro x hx
    have hlt : phi e x < phi e ((⌈r⌉ + 1) • e) := by
      rw [phi_zsmul_unit harch he (⌈r⌉ + 1)]
      push_cast
      have hxA : phi e x ≤ r := hx
      have := Int.le_ceil r
      linarith
    exact le_of_lt (hmono.lt_iff_lt.mp hlt)
  set x0 : G := sSup A
  refine ⟨x0, ?_⟩
  rcases lt_trichotomy (phi e x0) r with hlt | heq | hgt
  · exfalso
    obtain ⟨c, hc0, hc_lt⟩ := hsmall (r - phi e x0) (sub_pos.mpr hlt)
    have hmem : x0 + c ∈ A := by
      change phi e (x0 + c) ≤ r
      rw [phi_add harch he x0 c]
      linarith
    have hle : x0 + c ≤ x0 := le_csSup hAbdd hmem
    exact not_lt_of_ge hle (lt_add_of_pos_right x0 hc0)
  · exact heq
  · exfalso
    obtain ⟨c, hc0, hc_lt⟩ := hsmall (phi e x0 - r) (sub_pos.mpr hgt)
    have hphi_sub : phi e (x0 - c) = phi e x0 - phi e c := by
      have := phi_add harch he (x0 - c) c
      rw [sub_add_cancel] at this
      linarith
    have hub : x0 - c ∈ upperBounds A := by
      intro y hy
      have hy_lt : phi e y < phi e (x0 - c) := by
        rw [hphi_sub]
        have : phi e y ≤ r := hy
        linarith
      exact le_of_lt (hmono.lt_iff_lt.mp hy_lt)
    have hle : x0 ≤ x0 - c := csSup_le hAne hub
    exact not_lt_of_ge hle (sub_lt_self x0 hc0)

end Holder

private theorem part1 :
    ∀ (G : Type*) [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
      [IsOrderedAddMonoid G] [DenselyOrdered G] [TopologicalSpace G]
      [OrderTopology G] [T2Space G] [IsTopologicalAddGroup G],
      (∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a) →
      OMA.S_mo_510172_c2.finiteCoveringDimension G →
      ∃ t : TopologicalSpace G,
        letI : TopologicalSpace G := t
        OrderTopology G ∧ IsTopologicalAddGroup G ∧ LocallyCompactSpace G := by
  intro G _ _ _ _ _ _ _ _ _ _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rcases subsingleton_or_nontrivial G with h | h
  · have : Finite G := inferInstance
    infer_instance
  · obtain ⟨a, ha⟩ := exists_ne (0 : G)
    have : NoMaxOrder G := ⟨fun x => by
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨x - a, lt_sub_iff_add_lt.2 (add_lt_of_neg_right _ h)⟩
      · exact ⟨x + a, lt_add_of_pos_right _ h⟩⟩
    have : NoMinOrder G := ⟨fun x => by
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨x + a, add_lt_of_neg_right _ h⟩
      · exact ⟨x - a, sub_lt_self _ h⟩⟩
    refine ⟨fun x n hn => ?_⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
    obtain ⟨l', hl1, hl2⟩ := exists_between hl
    obtain ⟨u', hu1, hu2⟩ := exists_between hu
    exact ⟨Set.Icc l' u', Icc_mem_nhds hl2 hu1,
      fun y hy => hs ⟨lt_of_lt_of_le hl1 hy.1, lt_of_le_of_lt hy.2 hu2⟩, isCompact_Icc⟩

private theorem part2 :
    ∀ (G : Type*) [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
      [IsOrderedAddMonoid G] [DenselyOrdered G] [TopologicalSpace G]
      [OrderTopology G] [T2Space G] [IsTopologicalAddGroup G],
      (∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a) →
      (Nontrivial G →
        ∃ e : G ≃+ ℝ, (∀ x y : G, x ≤ y ↔ e x ≤ e y) ∧ Continuous e ∧ Continuous e.symm) ∧
      (∃ n : ℕ, n ≤ 1 ∧ Nonempty (G ≃ₜ+ (Fin n → ℝ))) := by
  intro G _ _ _ _ _ _ _ _ harch
  have hnontriv : Nontrivial G →
      ∃ e : G ≃+ ℝ, (∀ x y : G, x ≤ y ↔ e x ≤ e y) ∧ Continuous e ∧ Continuous e.symm := by
    intro hnt
    obtain ⟨a, ha⟩ := exists_ne (0 : G)
    obtain ⟨u, hu⟩ : ∃ u : G, 0 < u := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact ⟨-a, neg_pos.mpr hlt⟩
      · exact ⟨a, hgt⟩
    have hmono := phi_strictMono harch hu
    have hsurj := phi_surjective harch hu
    have hbij : Function.Bijective (phi u) := ⟨hmono.injective, hsurj⟩
    let fAdd : G →+ ℝ :=
      { toFun := phi u
        map_zero' := by simpa using phi_zsmul_unit harch hu 0
        map_add' := phi_add harch hu }
    let eAdd : G ≃+ ℝ := AddEquiv.ofBijective fAdd hbij
    let eOrd : G ≃o ℝ :=
      { toEquiv := eAdd.toEquiv
        map_rel_iff' := by
          intro x y
          exact hmono.le_iff_le }
    have hhomeo : Continuous eOrd ∧ Continuous eOrd.symm :=
      ⟨eOrd.toHomeomorph.continuous, eOrd.toHomeomorph.continuous_symm⟩
    refine ⟨eAdd, fun x y => (hmono.le_iff_le).symm, hhomeo.1, hhomeo.2⟩
  refine ⟨hnontriv, ?_⟩
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨0, by omega, ⟨{
      toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun f => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }⟩⟩
  · obtain ⟨e, _, hcont, hcont_symm⟩ := hnontriv hnt
    let eR : G ≃ₜ+ ℝ :=
      { toAddEquiv := e
        continuous_toFun := hcont
        continuous_invFun := hcont_symm }
    let e1 : ℝ ≃ₜ+ (Fin 1 → ℝ) :=
      { toFun := fun r _ => r
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by rw [Fin.eq_zero i]
        map_add' := fun _ _ => rfl
        continuous_toFun := continuous_pi fun _ => continuous_id
        continuous_invFun := continuous_apply 0 }
    exact ⟨1, le_rfl, ⟨eR.trans e1⟩⟩

end OMA.P510172C2

theorem OMA.solution : type_of% @OMA.S_mo_510172_c2.main :=
  ⟨OMA.P510172C2.part1, OMA.P510172C2.part2⟩
