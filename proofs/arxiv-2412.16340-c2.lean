import OMAStatements.S_arxiv_2412_16340_c2
import Mathlib

namespace W27Per
open OMA.S_arxiv_2412_16340_c2

private lemma choose_odd (m a : ℕ) (h : a < 2 ^ m) : (((2 ^ m - 1).choose a : ℕ) : ZMod 2) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    have h2 : 2 ∣ (2 ^ m).choose (a + 1) :=
      Nat.prime_two.dvd_choose_pow (by omega) (by omega)
    have h3 : (2 ^ m).choose (a + 1) = (2 ^ m - 1).choose a + (2 ^ m - 1).choose (a + 1) := by
      have : 2 ^ m = (2 ^ m - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.choose_succ_succ _ _
    have h4 : (((2 ^ m).choose (a + 1) : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h2
    rw [h3, Nat.cast_add, h1] at h4
    generalize (((2 ^ m - 1).choose (a + 1) : ℕ) : ZMod 2) = c at h4 ⊢
    revert h4; revert c; decide

section
variable {R : Type} [CommRing R] [Algebra (ZMod 2) R] {𝒜 : ℕ → Submodule (ZMod 2) R} [GradedAlgebra 𝒜]
  {Sq : ℕ → R →ₗ[ZMod 2] R} {k : ℕ} {x : R}

private lemma mem {i j n : ℕ} (h : i + j = n) {y z : R} (hy : y ∈ 𝒜 i) (hz : z ∈ 𝒜 j) : y * z ∈ 𝒜 n :=
  h ▸ SetLike.mul_mem_graded hy hz

private lemma cancel (hx : InducesPeriodicity 𝒜 k x) {n : ℕ} {y : R} (hy : y ∈ 𝒜 n) (h : x * y = 0) : y = 0 :=
  (hx.2.2 n).injOn hy (𝒜 n).zero_mem (by simpa using h)

private lemma cancel' (hx : InducesPeriodicity 𝒜 k x) {n : ℕ} {y z : R} (hy : y ∈ 𝒜 n) (hz : z ∈ 𝒜 n)
    (h : x * y = x * z) : y = z := (hx.2.2 n).injOn hy hz h

private lemma factor (hx : InducesPeriodicity 𝒜 k x) {m n : ℕ} (hmn : n + k = m) {w : R} (hw : w ∈ 𝒜 m) :
    ∃ u ∈ 𝒜 n, w = x * u := by
  subst hmn
  obtain ⟨u, hu, h⟩ := (hx.2.2 n).surjOn hw
  exact ⟨u, hu, h.symm⟩

private lemma indec (hx : InducesPeriodicity 𝒜 k x)
    (hmin : ∀ i, 1 ≤ i → i < k → ∀ y, ¬ InducesPeriodicity 𝒜 i y) {i j : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hij : i + j = k) {y z : R} (hy : y ∈ 𝒜 i) (hz : z ∈ 𝒜 j) (h : x = y * z) : False := by
  refine hmin i hi hik y ⟨hy, ?_, fun n => ⟨fun u hu => mem (by omega) hy hu, ?_, ?_⟩⟩
  · rintro rfl; exact hx.2.1 (by simpa using h)
  · intro u hu v hv huv
    refine cancel' hx hu hv ?_
    have huv' : y * u = y * v := huv
    rw [h]; linear_combination z * huv'
  · intro w hw
    have hw' : w ∈ 𝒜 (n + i) := hw
    obtain ⟨u, hu, hu'⟩ := factor hx (n := n) (m := j + (n + i)) (by omega) (mem rfl hz hw')
    refine ⟨u, hu, ?_⟩
    refine cancel' hx (n := n + i) (mem (by omega) hy hu) hw' ?_
    change x * (y * u) = x * w
    have : z * w = y * z * u := by rw [hu', h]
    rw [h]; linear_combination (-y) * this

private lemma degk (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hx : InducesPeriodicity 𝒜 k x) {w : R} (hw : w ∈ 𝒜 k)
    (h : w ≠ 0) : w = x := by
  obtain ⟨u, hu, rfl⟩ := factor hx (n := 0) (by omega) hw
  rcases h0 u hu with rfl | rfl
  · simp at h
  · simp

private lemma deg2k (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hx : InducesPeriodicity 𝒜 k x) {w : R} (hw : w ∈ 𝒜 (k + k))
    (h : w ≠ 0) : w = x ^ 2 := by
  obtain ⟨u, hu, rfl⟩ := factor hx (n := k) rfl hw
  rw [degk h0 hx hu (by rintro rfl; simp at h), sq]

/-- If `x ^ 2 = Sq^n (x * y)` with `0 < n ≤ k`, `deg y = k - n`, then `x = Sq^n y`, unless `n = k`. -/
private lemma red (S : IsSteenrod 𝒜 Sq) (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hx : InducesPeriodicity 𝒜 k x)
    (hmin : ∀ i, 1 ≤ i → i < k → ∀ y, ¬ InducesPeriodicity 𝒜 i y) {n d : ℕ} (hnk : n < k)
    (hd : d + n = k) {y : R} (hy : y ∈ 𝒜 d) (h : x ^ 2 = Sq n (x * y)) : x = Sq n y := by
  rw [S.cartan] at h
  have hf : ∀ a, ∃ u ∈ 𝒜 a, Sq a x = x * u := fun a =>
    factor hx (by omega) (S.degree a k x hx.1)
  choose f hf1 hf2 using hf
  have hm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * Sq p.2 y ∈ 𝒜 k := by
    intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact mem (j := d + p.2) (by omega) (hf1 _) (S.degree _ _ _ hy)
  have h2 : x = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * Sq p.2 y := by
    refine cancel' hx hx.1 (Submodule.sum_mem _ hm) ?_
    rw [← sq, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hf2]; ring
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2 ▸ hx.2.1)
  have h3 := degk h0 hx (hm p hp) hp0
  have hpn := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
  · have h4 : f 0 = 1 := by
      refine cancel' hx (n := 0) (hf1 0) (SetLike.one_mem_graded 𝒜) ?_
      rw [← hf2, S.sq_zero, mul_one]
    rw [hp1, h4, one_mul, show p.2 = n by omega] at h3
    exact h3.symm
  · exact (indec hx hmin hp1 (by omega) (j := d + p.2) (by omega) (hf1 _) (S.degree _ _ _ hy) h3.symm).elim

private lemma sq_sq (S : IsSteenrod 𝒜 Sq) (i : ℕ) (y : R) : Sq (2 * i) (y * y) = (Sq i y) ^ 2 := by
  have h2 : ∀ r : R, r + r = 0 := fun r => by
    have : (2 : ZMod 2) • r = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rwa [two_smul] at this
  rw [S.cartan, ← Finset.add_sum_erase _ _ (show (i, i) ∈ Finset.HasAntidiagonal.antidiagonal (2 * i) by simp; omega), ← sq]
  rw [Finset.sum_involution (fun p _ => p.swap), add_zero]
  · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; rw [mul_comm (Sq p.2 y)]; exact h2 _
  · intro p hp _ h
    have h1 : p.2 = p.1 := congrArg Prod.fst h
    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact hp.1 (Prod.ext (by simp; omega) (by simp; omega))
  · intro p hp
    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    omega
  · intro p _; simp

private lemma noSq (S : IsSteenrod 𝒜 Sq) (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hx : InducesPeriodicity 𝒜 k x)
    (hmin : ∀ i, 1 ≤ i → i < k → ∀ y, ¬ InducesPeriodicity 𝒜 i y) :
    ∀ N i d : ℕ, k - i ≤ N → 0 < i → d + i = k → ∀ y ∈ 𝒜 d, x ≠ Sq i y := by
  intro N
  induction N with
  | zero =>
    intro i d h1 hi hd y hy h
    exact hx.2.1 (by rw [h]; exact S.unstable i d (by omega) y hy)
  | succ N ih =>
    intro i d h1 hi hd y hy h
    have hid : i ≤ d := by
      by_contra hc
      exact hx.2.1 (by rw [h]; exact S.unstable i d (by omega) y hy)
    rcases hid.eq_or_lt with hid | hid
    · subst hid
      rw [S.top _ _ hy, sq] at h
      exact indec hx hmin hi (by omega) hd hy hy h
    · obtain ⟨u, hu, hu'⟩ := factor hx (n := d - i) (m := d + d) (by omega) (mem rfl hy hy)
      have h2 : x ^ 2 = Sq (2 * i) (x * u) := by rw [← hu', sq_sq S, ← h]
      exact ih (2 * i) (d - i) (by omega) (by omega) (by omega) u hu
        (red S h0 hx hmin (by omega) (by omega) hu h2)

private lemma noSq2 (S : IsSteenrod 𝒜 Sq) (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hx : InducesPeriodicity 𝒜 k x)
    (hmin : ∀ i, 1 ≤ i → i < k → ∀ y, ¬ InducesPeriodicity 𝒜 i y) {i d : ℕ} (hi : 0 < i) (hk : i < k)
    (hd : d + i = k + k) {y : R} (hy : y ∈ 𝒜 d) : Sq i y = 0 := by
  by_contra hc
  have h := deg2k h0 hx (hd ▸ S.degree i d y hy) hc
  obtain ⟨u, hu, rfl⟩ := factor hx (n := d - k) (by omega) hy
  exact noSq S h0 hx hmin _ i (d - k) le_rfl hi (by omega) u hu
    (red S h0 hx hmin hk (by omega) hu h.symm)

private lemma pow_two (S : IsSteenrod 𝒜 Sq) (h0 : ∀ y ∈ 𝒜 0, y = 0 ∨ y = 1) (hk : 1 ≤ k)
    (hx : InducesPeriodicity 𝒜 k x)
    (hmin : ∀ i, 1 ≤ i → i < k → ∀ y, ¬ InducesPeriodicity 𝒜 i y) : ∃ a : ℕ, k = 2 ^ a := by
  by_contra hc
  push Not at hc
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h3 := hc (Nat.log 2 k)
  have hpos : 0 < 2 ^ Nat.log 2 k := by positivity
  rw [pow_succ] at h2
  have hodd := choose_odd (Nat.log 2 k) (k - 2 ^ Nat.log 2 k) (by omega)
  generalize 2 ^ Nat.log 2 k = b at *
  have had := S.adem (k - b) b (by omega) (by omega) x
  rw [noSq2 S h0 hx hmin (by omega) (by omega) (d := k + b) (by omega) (S.degree _ _ _ hx.1),
    Finset.sum_range_succ', Finset.sum_eq_zero] at had
  · simp only [mul_zero, Nat.sub_zero, S.sq_zero, zero_add] at had
    rw [hodd, one_smul, show k - b + b = k by omega, S.top _ _ hx.1, sq] at had
    exact hx.2.1 (cancel hx hx.1 had.symm)
  · intro j hj
    have := Finset.mem_range.1 hj
    rw [noSq2 S h0 hx hmin (by omega) (by omega) (d := k + (j + 1)) (by omega) (S.degree _ _ _ hx.1), smul_zero]

private lemma step1 (S : IsSteenrod 𝒜 Sq) (hx : InducesPeriodicity 𝒜 k x) (m : ℕ) (hk : k = 2 * 2 ^ m)
    (hh : Sq (2 ^ m) x = 0) : ∀ i, 2 ^ m ≤ i → i < k → Sq i x = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro h1 h2
  rcases h1.eq_or_lt with h1 | h1
  · rw [← h1, hh]
  have hodd := choose_odd m (i - 2 ^ m) (by omega)
  generalize 2 ^ m = h at *
  have had := S.adem (i - h) h (by omega) (by omega) x
  rw [hh, map_zero, Finset.sum_range_succ', Finset.sum_eq_zero] at had
  · simp only [mul_zero, Nat.sub_zero, S.sq_zero, zero_add] at had
    rw [hodd, one_smul, show i - h + h = i by omega] at had
    exact had.symm
  · intro j hj
    have := Finset.mem_range.1 hj
    obtain ⟨u, hu, hu'⟩ := factor hx (n := j + 1) (by omega) (S.degree (j + 1) k x hx.1)
    rw [hu', S.cartan, Finset.sum_eq_zero, smul_zero]
    intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rcases lt_or_ge (j + 1) p.2 with hq | hq
    · rw [S.unstable _ _ hq _ hu, mul_zero]
    · rw [ih p.1 (by omega) (by omega) (by omega), zero_mul]

private lemma step2 (S : IsSteenrod 𝒜 Sq) (hx : InducesPeriodicity 𝒜 k x) (m : ℕ) (hk : k = 2 * 2 ^ m)
    (hh : Sq (2 ^ m) x = 0) : ∀ i, 0 < i → i < k → Sq i x = 0 := by
  have s1 := step1 S hx m hk hh
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro h1 h2
  rcases le_or_gt (2 ^ m) i with h3 | h3
  · exact s1 i h3 h2
  generalize 2 ^ m = h at *
  have had := S.adem (2 * i) (k - i) (by omega) (by omega) x
  rw [s1 (k - i) (by omega) (by omega), map_zero, show 2 * i / 2 + 1 = i + 1 by omega, Finset.sum_range_succ,
    Finset.sum_eq_zero] at had
  · rw [zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_smul,
      show 2 * i + (k - i) - i = k by omega] at had
    obtain ⟨u, hu, hu'⟩ := factor hx (n := i) (by omega) (S.degree i k x hx.1)
    rw [hu', S.cartan, Finset.sum_eq_single (k, 0)] at had
    · simp only [S.sq_zero] at had
      rw [S.top _ _ hx.1, sq, mul_assoc] at had
      rw [hu']
      exact cancel hx (n := k + i) (mem rfl hx.1 hu) had.symm
    · intro p hp hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hp2 : p.2 ≠ 0 := fun h => hne (Prod.ext (by simp; omega) h)
      rcases lt_or_ge i p.2 with hq | hq
      · rw [S.unstable _ _ hq _ hu, mul_zero]
      · rw [s1 p.1 (by omega) (by omega), zero_mul]
    · intro h; simp at h
  · intro j hj
    have := Finset.mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [S.sq_zero, S.unstable _ _ (by omega) _ hx.1, smul_zero]
    · rw [ih j (by omega) hj0 (by omega), map_zero, smul_zero]

end
end W27Per

open W27Per OMA.S_arxiv_2412_16340_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340_c2.main := by
  intro R _ _ 𝒜 _ Sq S h0 k x hk hx hmin
  have hp := pow_two S h0 hk hx hmin
  have key : Sq (k / 2) x = 0 → ∀ i, 0 < i → i < k → Sq i x = 0 := by
    intro hh
    obtain ⟨a, ha⟩ := hp
    cases a with
    | zero => intro i h1 h2; rw [pow_zero] at ha; omega
    | succ m =>
      rw [pow_succ] at ha
      rw [show k / 2 = 2 ^ m by omega] at hh
      exact step2 S hx m (by omega) hh
  refine ⟨hp, key, fun hb => key ?_⟩
  obtain ⟨u, hu, hu'⟩ := factor hx (n := k / 2) (by omega) (S.degree (k / 2) k x hx.1)
  rw [hb, Submodule.mem_bot] at hu
  rw [hu', hu, mul_zero]
