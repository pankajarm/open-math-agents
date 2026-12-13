import OMAStatements.S_mo_206362
import Mathlib.Tactic

open OMA.S_mo_206362

theorem w22b_finSum {K : Type} [Field K] (N : ℕ) (F : ℕ → K) :
    finSum N F = ∑ j ∈ Finset.range N, F j := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem w22b_sum_Icc {K : Type} [Field K] (A : ℤ) (N : ℕ) (F : ℤ → K) :
    ∑ x ∈ Finset.Icc A (A + N), F x = ∑ j ∈ Finset.range (N + 1), F (A + j) := by
  symm
  apply Finset.sum_nbij' (fun j : ℕ => A + (j : ℤ)) (fun x : ℤ => (x - A).toNat)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro j _
    simp
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro j _
    rfl

theorem w22b_mul_coeff_bound {K : Type} [Field K] (f g : LaurentSeries K) (k : ℤ) :
    (laurentMul f g).coeff k =
      ∑ x ∈ Finset.Icc f.bound (k - g.bound), f.coeff x * g.coeff (k - x) := by
  show (if k < f.bound + g.bound then 0 else finSum ((k - (f.bound + g.bound)).toNat + 1)
      (fun j => f.coeff (f.bound + (j : Int)) * g.coeff (k - (f.bound + (j : Int))))) = _
  split_ifs with h
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
  · rw [w22b_finSum]
    have : k - g.bound = f.bound + ((k - (f.bound + g.bound)).toNat : ℤ) := by omega
    rw [this, w22b_sum_Icc]

theorem w22b_sum_shrink {K : Type} [Field K] (f g : LaurentSeries K) (k A B A' B' : ℤ)
    (hA' : A' ≤ A) (hB' : B' ≤ B)
    (hA : ∀ a, a < A → f.coeff a = 0) (hB : ∀ b, b < B → g.coeff b = 0) :
    ∑ x ∈ Finset.Icc A (k - B), f.coeff x * g.coeff (k - x) =
      ∑ x ∈ Finset.Icc A' (k - B'), f.coeff x * g.coeff (k - x) := by
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ hx'
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx'
    rcases hx' with h | h
    · rw [hA x h, zero_mul]
    · rw [hB (k - x) (by omega), mul_zero]

theorem w22b_mul_coeff {K : Type} [Field K] (f g : LaurentSeries K) (A B : ℤ)
    (hA : ∀ a, a < A → f.coeff a = 0) (hB : ∀ b, b < B → g.coeff b = 0) (k : ℤ) :
    (laurentMul f g).coeff k = ∑ x ∈ Finset.Icc A (k - B), f.coeff x * g.coeff (k - x) := by
  rw [w22b_mul_coeff_bound,
    w22b_sum_shrink f g k f.bound g.bound (min A f.bound) (min B g.bound) (min_le_right _ _)
      (min_le_right _ _) f.zero_lt g.zero_lt,
    w22b_sum_shrink f g k A B (min A f.bound) (min B g.bound) (min_le_left _ _)
      (min_le_left _ _) hA hB]

theorem w22b_mul_congr {K : Type} [Field K] {f f' g g' : LaurentSeries K} (hf : laurentEq f f')
    (hg : laurentEq g g') : laurentEq (laurentMul f g) (laurentMul f' g') := by
  intro k
  rw [w22b_mul_coeff_bound f g, w22b_mul_coeff f' g' f.bound g.bound
    (fun a ha => by rw [← hf a]; exact f.zero_lt a ha)
    (fun b hb => by rw [← hg b]; exact g.zero_lt b hb)]
  apply Finset.sum_congr rfl
  intro x _
  rw [hf x, hg (k - x)]

theorem w22b_mul_comm {K : Type} [Field K] (f g : LaurentSeries K) :
    laurentEq (laurentMul f g) (laurentMul g f) := by
  intro k
  rw [w22b_mul_coeff_bound f g, w22b_mul_coeff_bound g f]
  apply Finset.sum_nbij' (fun x => k - x) (fun x => k - x)
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    rw [sub_sub_cancel, mul_comm]

noncomputable def w22b_invSeq {K : Type} [Field K] (a : ℕ → K) : ℕ → K
  | 0 => (a 0)⁻¹
  | m + 1 => -(a 0)⁻¹ * ∑ j ∈ Finset.range (m + 1), a (j + 1) * w22b_invSeq a (m - j)

theorem w22b_invSeq_spec {K : Type} [Field K] (a : ℕ → K) (ha : a 0 ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a j * w22b_invSeq a (m - j) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [w22b_invSeq, ha]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, if_neg (Nat.succ_ne_zero m)]
    rw [w22b_invSeq, ← mul_assoc, mul_neg, mul_inv_cancel₀ ha]
    ring

theorem w22b_inv {K : Type} [Field K] (f : LaurentSeries K) (hf : ∃ k, f.coeff k ≠ 0) :
    ∃ g : LaurentSeries K, laurentEq (laurentMul f g) (laurentOne K) ∧
      laurentEq (laurentMul g f) (laurentOne K) := by
  classical
  obtain ⟨v, hv, hvmin⟩ : ∃ v, f.coeff v ≠ 0 ∧ ∀ z, f.coeff z ≠ 0 → v ≤ z := by
    obtain ⟨k, hk⟩ := hf
    exact Int.exists_least_of_bdd ⟨f.bound, fun z hz => by
      by_contra h
      exact hz (f.zero_lt z (by omega))⟩ ⟨k, hk⟩
  have hbelow : ∀ z, z < v → f.coeff z = 0 := fun z hz => by
    by_contra h
    have := hvmin z h
    omega
  let a : ℕ → K := fun j => f.coeff (v + j)
  have ha : a 0 ≠ 0 := by simpa [a] using hv
  let g : LaurentSeries K :=
    { coeff := fun k => if k < -v then 0 else w22b_invSeq a (k + v).toNat
      bound := -v
      zero_lt := fun k hk => if_pos hk }
  have hfg : laurentEq (laurentMul f g) (laurentOne K) := by
    intro k
    rw [w22b_mul_coeff f g v (-v) hbelow (fun b hb => if_pos hb)]
    show _ = if k = 0 then 1 else 0
    by_cases hk : k < 0
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, if_neg (by omega)]
    · have hk' : k - -v = v + (k.toNat : ℤ) := by omega
      rw [hk', w22b_sum_Icc]
      have : ∀ j ∈ Finset.range (k.toNat + 1),
          f.coeff (v + j) * g.coeff (k - (v + j)) = a j * w22b_invSeq a (k.toNat - j) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        have e : (k - (v + (j : ℤ)) + v).toNat = k.toNat - j := by omega
        show f.coeff (v + j) * (if k - (v + j) < -v then 0 else w22b_invSeq a (k - (v + j) + v).toNat)
          = a j * w22b_invSeq a (k.toNat - j)
        rw [if_neg (by omega), e]
      rw [Finset.sum_congr rfl this, w22b_invSeq_spec a ha]
      by_cases h0 : k = 0
      · subst h0
        simp
      · rw [if_neg (by omega), if_neg h0]
  exact ⟨g, hfg, fun k => (w22b_mul_comm g f k).trans (hfg k)⟩

theorem w22b_scale_coeff {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (f : LaurentSeries K) (k : ℤ) :
    (laurentScale n hn f).coeff k = if k % (n : ℤ) = 0 then f.coeff (k / n) else 0 := rfl

theorem w22b_scale_inj {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (f g : LaurentSeries K)
    (h : laurentEq (laurentScale n hn f) (laurentScale n hn g)) : laurentEq f g := by
  intro k
  have := h (n * k)
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [w22b_scale_coeff, w22b_scale_coeff, if_pos (Int.mul_emod_right _ _),
    if_pos (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ hn0] at this
  exact this

theorem w22b_scale_add {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentAdd f g))
      (laurentAdd (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  show (if k % (n:ℤ) = 0 then f.coeff (k / n) + g.coeff (k / n) else 0) =
    (if k % (n:ℤ) = 0 then f.coeff (k / n) else 0) + (if k % (n:ℤ) = 0 then g.coeff (k / n) else 0)
  split_ifs <;> simp

theorem w22b_sum_mult {K : Type} [Field K] (n : ℤ) (hn : 0 < n) (a b : ℤ) (F : ℤ → K)
    (hF : ∀ x, ¬ (n ∣ x) → F x = 0) :
    ∑ x ∈ Finset.Icc (n * a) (n * b), F x = ∑ y ∈ Finset.Icc a b, F (n * y) := by
  rw [← Finset.sum_image (f := F) (g := fun y => n * y)
    (fun y _ z _ h => mul_left_cancel₀ hn.ne' h)]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_Icc] at hx ⊢
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
    constructor <;> nlinarith
  · intro x hx hx'
    apply hF
    rintro ⟨y, rfl⟩
    apply hx'
    simp only [Finset.mem_image, Finset.mem_Icc] at hx ⊢
    exact ⟨y, ⟨le_of_mul_le_mul_left hx.1 hn, le_of_mul_le_mul_left hx.2 hn⟩, rfl⟩

theorem w22b_scale_mul {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (f g : LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentMul f g))
      (laurentMul (laurentScale n hn f) (laurentScale n hn g)) := by
  intro k
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  rw [w22b_mul_coeff_bound (laurentScale n hn f) (laurentScale n hn g), w22b_scale_coeff]
  show _ = ∑ x ∈ Finset.Icc ((n:ℤ) * f.bound) (k - (n:ℤ) * g.bound),
    (laurentScale n hn f).coeff x * (laurentScale n hn g).coeff (k - x)
  split_ifs with hk
  · obtain ⟨q, rfl⟩ : ∃ q, k = n * q :=
      ⟨k / n, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hk)).symm⟩
    rw [Int.mul_ediv_cancel_left _ hn0.ne', w22b_mul_coeff_bound,
      show (n:ℤ) * q - n * g.bound = n * (q - g.bound) by ring]
    rw [w22b_sum_mult (n:ℤ) hn0 f.bound (q - g.bound)]
    · apply Finset.sum_congr rfl
      intro y _
      rw [w22b_scale_coeff, w22b_scale_coeff, if_pos (Int.mul_emod_right _ _),
        Int.mul_ediv_cancel_left _ hn0.ne', show (n:ℤ) * q - n * y = n * (q - y) by ring,
        if_pos (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ hn0.ne']
    · intro x hx
      rw [w22b_scale_coeff, if_neg (fun h => hx (Int.dvd_of_emod_eq_zero h)), zero_mul]
  · symm
    apply Finset.sum_eq_zero
    intro x _
    rw [w22b_scale_coeff, w22b_scale_coeff]
    split_ifs with h1 h2
    · exfalso
      apply hk
      have := dvd_add (Int.dvd_of_emod_eq_zero h1) (Int.dvd_of_emod_eq_zero h2)
      rw [add_sub_cancel] at this
      exact Int.emod_eq_zero_of_dvd this
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

def w22b_IsMono {K : Type} [Field K] (f : LaurentSeries K) (c : K) (a : ℤ) : Prop :=
  ∀ k, f.coeff k = if k = a then c else 0

theorem w22b_mono_zero_eq {K : Type} [Field K] {f : LaurentSeries K} {a : ℤ}
    (h : w22b_IsMono f 0 a) (k : ℤ) : f.coeff k = 0 := by
  rw [h k]; split_ifs <;> rfl

theorem w22b_mono_scale {K : Type} [Field K] (m : ℕ) (hm : 0 < m) {f : LaurentSeries K} {c : K}
    {a : ℤ} (h : w22b_IsMono f c a) : w22b_IsMono (laurentScale m hm f) c (m * a) := by
  intro k
  rw [w22b_scale_coeff, h]
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hk : k = m * a
  · subst hk
    rw [if_pos (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ hm0, if_pos rfl, if_pos rfl]
  · rw [if_neg hk]
    split_ifs with h1 h2
    · exfalso
      apply hk
      rw [← h2]
      exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm
    · rfl
    · rfl

theorem w22b_mono_mul {K : Type} [Field K] {f g : LaurentSeries K} {c d : K} {a b : ℤ}
    (hf : w22b_IsMono f c a) (hg : w22b_IsMono g d b) :
    w22b_IsMono (laurentMul f g) (c * d) (a + b) := by
  intro k
  rw [w22b_mul_coeff f g a b (fun x hx => by rw [hf x, if_neg (by omega)])
    (fun y hy => by rw [hg y, if_neg (by omega)])]
  rw [Finset.sum_eq_single a]
  · rw [hf a, hg (k - a), if_pos rfl]
    by_cases h : k = a + b
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  · intro x _ hx
    rw [hf x, if_neg hx, zero_mul]
  · intro ha
    simp only [Finset.mem_Icc, not_and_or, not_le] at ha
    rw [hg (k - a), if_neg (by omega), mul_zero]

theorem w22b_mono_add {K : Type} [Field K] {f g : LaurentSeries K} {c d : K} {a : ℤ}
    (hf : w22b_IsMono f c a) (hg : w22b_IsMono g d a) :
    w22b_IsMono (laurentAdd f g) (c + d) a := by
  intro k
  show f.coeff k + g.coeff k = _
  rw [hf k, hg k]
  split_ifs <;> simp

theorem w22b_mono_add_zero {K : Type} [Field K] {f g : LaurentSeries K} {d : K} {a b : ℤ}
    (hf : w22b_IsMono f 0 a) (hg : w22b_IsMono g d b) : w22b_IsMono (laurentAdd f g) d b := by
  intro k
  show f.coeff k + g.coeff k = _
  rw [w22b_mono_zero_eq hf k, zero_add, hg k]

theorem w22b_mono_add_zero' {K : Type} [Field K] {f g : LaurentSeries K} {c : K} {a b : ℤ}
    (hf : w22b_IsMono f c a) (hg : w22b_IsMono g 0 b) : w22b_IsMono (laurentAdd f g) c a := by
  intro k
  show f.coeff k + g.coeff k = _
  rw [w22b_mono_zero_eq hg k, add_zero, hf k]

theorem w22b_pmul_mono {K : Type} [Field K] {p q : PuiseuxRep K} {c d : K} {a b : ℤ}
    (hp : w22b_IsMono p.series c a) (hq : w22b_IsMono q.series d b) :
    w22b_IsMono (puiseuxMul p q).series (c * d) (q.deg * a + p.deg * b) :=
  w22b_mono_mul (w22b_mono_scale _ _ hp) (w22b_mono_scale _ _ hq)

theorem w22b_padd_mono {K : Type} [Field K] {p q : PuiseuxRep K} {c d : K} {a b : ℤ}
    (hp : w22b_IsMono p.series c a) (hq : w22b_IsMono q.series d b)
    (he : (q.deg : ℤ) * a = p.deg * b) :
    w22b_IsMono (puiseuxAdd p q).series (c + d) (q.deg * a) := by
  have h2 := w22b_mono_scale p.deg p.deg_pos hq
  rw [← he] at h2
  exact w22b_mono_add (w22b_mono_scale _ _ hp) h2

theorem w22b_padd_mono_zero {K : Type} [Field K] {p q : PuiseuxRep K} {d : K} {a b : ℤ}
    (hp : w22b_IsMono p.series 0 a) (hq : w22b_IsMono q.series d b) :
    w22b_IsMono (puiseuxAdd p q).series d (p.deg * b) :=
  w22b_mono_add_zero (w22b_mono_scale _ _ hp) (w22b_mono_scale _ _ hq)

theorem w22b_padd_mono_zero' {K : Type} [Field K] {p q : PuiseuxRep K} {c : K} {a b : ℤ}
    (hp : w22b_IsMono p.series c a) (hq : w22b_IsMono q.series 0 b) :
    w22b_IsMono (puiseuxAdd p q).series c (q.deg * a) :=
  w22b_mono_add_zero' (w22b_mono_scale _ _ hp) (w22b_mono_scale _ _ hq)

theorem w22b_mono_congr {K : Type} [Field K] {f : LaurentSeries K} {c c' : K} {a a' : ℤ}
    (h : w22b_IsMono f c a) (hc : c = c') (ha : a = a') : w22b_IsMono f c' a' := by
  subst hc; subst ha; exact h

theorem w22b_pow_root {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (puiseuxPow (puiseuxRoot K n hn) k).deg = n ^ k ∧
    w22b_IsMono (puiseuxPow (puiseuxRoot K n hn) k).series 1 ((k * n ^ (k - 1) : ℕ) : ℤ) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    show (if j = 0 then (1:K) else 0) = _
    simp
  | succ k ih =>
    obtain ⟨hdeg, hser⟩ := ih
    have hroot : w22b_IsMono (puiseuxRoot K n hn).series 1 1 := fun j => rfl
    have h2 := w22b_pmul_mono hser hroot
    refine ⟨?_, ?_⟩
    · show (puiseuxPow (puiseuxRoot K n hn) k).deg * n = _
      rw [hdeg, pow_succ]
    · show w22b_IsMono (puiseuxMul (puiseuxPow (puiseuxRoot K n hn) k) (puiseuxRoot K n hn)).series
        1 _
      refine w22b_mono_congr h2 (mul_one 1) ?_
      rw [hdeg]
      show (n : ℤ) * ((k * n ^ (k - 1) : ℕ) : ℤ) + ((n ^ k : ℕ) : ℤ) * 1 =
        (((k + 1) * n ^ (k + 1 - 1) : ℕ) : ℤ)
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring

theorem w22b_part1e {K : Type} [Field K] (n : ℕ) (hn : 0 < n) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) := by
  obtain ⟨hdeg, hser⟩ := w22b_pow_root (K := K) n hn n
  have hX : w22b_IsMono (puiseuxX K).series 1 1 := fun j => rfl
  have h1 := w22b_mono_scale (puiseuxX K).deg (puiseuxX K).deg_pos hser
  have h2 := w22b_mono_scale _ (puiseuxPow (puiseuxRoot K n hn) n).deg_pos hX
  intro j
  rw [h1 j, h2 j, hdeg]
  have : ((puiseuxX K).deg : ℤ) * ((n * n ^ (n - 1) : ℕ) : ℤ) = ((n ^ n : ℕ) : ℤ) * 1 := by
    show ((1 : ℕ) : ℤ) * _ = _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]

theorem w22b_poly_coeff {K : Type} [Field K] (cs : List K) (k : ℤ) :
    (polyToLaurent cs).coeff k = if k < 0 then 0 else (cs[k.toNat]?).getD 0 := by
  show (if k < 0 then 0 else match cs[k.toNat]? with | some c => c | none => 0) = _
  split_ifs
  · rfl
  · cases cs[k.toNat]? <;> rfl

theorem w22b_poly_nil {K : Type} [Field K] : w22b_IsMono (polyToLaurent ([] : List K)) 0 0 := by
  intro k
  rw [w22b_poly_coeff]
  simp

theorem w22b_poly_one {K : Type} [Field K] : w22b_IsMono (polyToLaurent [(1 : K)]) 1 0 := by
  intro k
  rw [w22b_poly_coeff]
  rcases lt_or_ge k 0 with hk | hk
  · rw [if_pos hk, if_neg (by omega)]
  · rw [if_neg (by omega)]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    cases m with
    | zero => simp
    | succ m =>
      rw [if_neg (by omega)]
      simp

theorem w22b_poly_negX {K : Type} [Field K] :
    w22b_IsMono (polyToLaurent [(0 : K), -1]) (-1) 1 := by
  intro k
  rw [w22b_poly_coeff]
  rcases lt_or_ge k 0 with hk | hk
  · rw [if_pos hk, if_neg (by omega)]
  · rw [if_neg (by omega)]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [if_neg (by omega)]
      simp

theorem w22b_eval_cons {K : Type} [Field K] (c : List K) (rest : List (List K))
    (p : PuiseuxRep K) : evalPolyOverKX (c :: rest) p =
      puiseuxAdd ⟨1, Nat.zero_lt_one, polyToLaurent c⟩ (puiseuxMul p (evalPolyOverKX rest p)) := rfl

theorem w22b_eval_E {K : Type} [Field K] (n : ℕ) (hn : 0 < n) (j : ℕ) :
    (evalPolyOverKX (List.replicate j [] ++ [[(1:K)]]) (puiseuxRoot K n hn)).deg = n ^ (j + 1) ∧
    w22b_IsMono (evalPolyOverKX (List.replicate j [] ++ [[(1:K)]]) (puiseuxRoot K n hn)).series
      1 ((j * n ^ j : ℕ) : ℤ) := by
  have hroot : w22b_IsMono (puiseuxRoot K n hn).series 1 1 := fun j => rfl
  induction j with
  | zero =>
    have hz : w22b_IsMono (puiseuxZero K).series 0 0 := fun k => by
      show (0:K) = _
      simp
    have hm1 := w22b_pmul_mono hroot hz
    rw [mul_zero] at hm1
    refine ⟨?_, ?_⟩
    · show 1 * (n * 1) = n ^ (0 + 1)
      ring
    · show w22b_IsMono (puiseuxAdd ⟨1, Nat.zero_lt_one, polyToLaurent [(1:K)]⟩
        (puiseuxMul (puiseuxRoot K n hn) (puiseuxZero K))).series 1 _
      refine w22b_mono_congr (w22b_padd_mono_zero' w22b_poly_one hm1) rfl ?_
      simp
  | succ j ih =>
    obtain ⟨hdeg, hser⟩ := ih
    have hm := w22b_pmul_mono hroot hser
    refine ⟨?_, ?_⟩
    · rw [List.replicate_succ, List.cons_append, w22b_eval_cons]
      show 1 * (n * (evalPolyOverKX (List.replicate j [] ++ [[(1:K)]]) (puiseuxRoot K n hn)).deg)
        = _
      rw [hdeg]
      ring
    · rw [List.replicate_succ, List.cons_append, w22b_eval_cons]
      refine w22b_mono_congr (w22b_padd_mono_zero w22b_poly_nil hm) (mul_one 1) ?_
      rw [hdeg]
      show ((1 : ℕ) : ℤ) * (((n ^ (j + 1) : ℕ) : ℤ) * 1 + (n : ℤ) * ((j * n ^ j : ℕ) : ℤ)) =
        (((j + 1) * n ^ (j + 1) : ℕ) : ℤ)
      push_cast
      ring

theorem w22b_part1f {K : Type} [Field K] (n : ℕ) (hn : 0 < n) :
    IsAlgOverRat K (puiseuxRoot K n hn) := by
  refine ⟨[(0:K), -1] :: (List.replicate (n - 1) [] ++ [[(1:K)]]), ⟨[(0:K), -1], by simp, -1,
    by simp, by simp⟩, ?_⟩
  obtain ⟨hdeg, hser⟩ := w22b_eval_E (K := K) n hn (n - 1)
  have hroot : w22b_IsMono (puiseuxRoot K n hn).series 1 1 := fun j => rfl
  have hm := w22b_pmul_mono hroot hser
  have hexp : ((puiseuxMul (puiseuxRoot K n hn)
      (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1:K)]]) (puiseuxRoot K n hn))).deg : ℤ) * 1
      = (((⟨1, Nat.zero_lt_one, polyToLaurent [(0:K), -1]⟩ : PuiseuxRep K).deg : ℕ) : ℤ) *
        ((evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1:K)]]) (puiseuxRoot K n hn)).deg * 1 +
          (puiseuxRoot K n hn).deg * (((n - 1) * n ^ (n - 1) : ℕ) : ℤ)) := by
    show ((n * (evalPolyOverKX (List.replicate (n - 1) [] ++ [[(1:K)]])
      (puiseuxRoot K n hn)).deg : ℕ) : ℤ) * 1 = ((1 : ℕ) : ℤ) * _
    rw [hdeg]
    show ((n * n ^ (n - 1 + 1) : ℕ) : ℤ) * 1 = ((1 : ℕ) : ℤ) * ((((n ^ (n - 1 + 1)) : ℕ) : ℤ) * 1 +
      (n : ℤ) * (((n - 1) * n ^ (n - 1) : ℕ) : ℤ))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hfin : ∀ k, (evalPolyOverKX ([(0:K), -1] :: (List.replicate (n - 1) [] ++ [[(1:K)]]))
      (puiseuxRoot K n hn)).series.coeff k = 0 := by
    rw [w22b_eval_cons]
    exact w22b_mono_zero_eq (w22b_mono_congr (w22b_padd_mono w22b_poly_negX hm hexp)
      (by ring) rfl)
  intro k
  rw [w22b_scale_coeff, w22b_scale_coeff]
  split_ifs
  · rw [hfin]
    rfl
  · rw [hfin]
  · rfl
  · rfl

theorem w22b_part1g {K : Type} [Field K] (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ f : LaurentSeries K,
      PuiseuxRel K (puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn)) ⟨1, Nat.zero_lt_one, f⟩ := by
  rintro ⟨f, hf⟩
  have := hf 1
  rw [w22b_scale_coeff, w22b_scale_coeff] at this
  have hA : (1:ℤ) % (((⟨1, Nat.zero_lt_one, f⟩ : PuiseuxRep K)).deg : ℤ) = 0 := by
    show (1:ℤ) % ((1:ℕ):ℤ) = 0
    norm_num
  have hB : ¬ ((1:ℤ) % ((puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn)).deg : ℤ) = 0) := by
    show ¬ ((1:ℤ) % (n:ℤ) = 0)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp only [hA, hB, if_true, if_false] at this
  change (if (1:ℤ) / ((1:ℕ):ℤ) = 1 then (1:K) else 0) = 0 at this
  rw [if_pos (by norm_num)] at this
  exact one_ne_zero this

theorem w22b_part1 (K : Type) [Field K] [DecidableEq K] :
      (∀ f : LaurentSeries K, (∃ k : Int, f.coeff k ≠ 0) →
        ∃ g : LaurentSeries K,
          laurentEq (laurentMul f g) (laurentOne K) ∧
          laurentEq (laurentMul g f) (laurentOne K)) ∧
      (∀ (n : Nat) (hn : 0 < n),
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn f) (laurentScale n hn g) → laurentEq f g) ∧
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn (laurentAdd f g))
            (laurentAdd (laurentScale n hn f) (laurentScale n hn g))) ∧
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn (laurentMul f g))
            (laurentMul (laurentScale n hn f) (laurentScale n hn g)))) ∧
      (∀ (n : Nat) (hn : 0 < n),
        PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) ∧
        IsAlgOverRat K (puiseuxRoot K n hn)) ∧
      (∀ (n : Nat) (hn : 2 ≤ n),
        ¬ ∃ f : LaurentSeries K,
          PuiseuxRel K (puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn))
            ⟨1, Nat.zero_lt_one, f⟩) :=
  ⟨fun f hf => w22b_inv f hf,
   fun n hn => ⟨w22b_scale_inj n hn, w22b_scale_add n hn, w22b_scale_mul n hn⟩,
   fun n hn => ⟨w22b_part1e n hn, w22b_part1f n hn⟩,
   fun n hn => w22b_part1g n hn⟩

theorem w22b_prim_ne_zero {K : Type} [Field K] {n : ℕ} {ζ : K}
    (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) : ζ ≠ 0 := by
  intro hz
  have := h.2.1
  rw [hz, zero_pow (by have := h.1; omega)] at this
  exact zero_ne_one this

theorem w22b_prim_zpow {K : Type} [Field K] {n : ℕ} {ζ : K}
    (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) (k : ℤ) : ζ ^ k = 1 ↔ (n : ℤ) ∣ k := by
  have hz := w22b_prim_ne_zero h
  have hn : (0:ℤ) < n := by exact_mod_cast h.1
  have hzn : ζ ^ (n : ℤ) = 1 := by rw [zpow_natCast]; exact h.2.1
  constructor
  · intro hk
    have hdecomp : k = k % n + n * (k / n) := (Int.emod_add_mul_ediv k n).symm
    have hr : ζ ^ (k % (n:ℤ)) = 1 := by
      rw [hdecomp, zpow_add₀ hz, zpow_mul, hzn, one_zpow, mul_one] at hk
      exact hk
    have hr0 : 0 ≤ k % (n:ℤ) := Int.emod_nonneg _ hn.ne'
    have hrn : k % (n:ℤ) < n := Int.emod_lt_of_pos _ hn
    have h3 : ζ ^ (k % (n:ℤ)).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
      exact hr
    by_contra hnd
    have hne : k % (n:ℤ) ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
    exact h.2.2 _ (by omega) (by omega) h3
  · rintro ⟨q, rfl⟩
    rw [zpow_mul, hzn, one_zpow]

theorem w22b_prim_pow_inj {K : Type} [Field K] {n : ℕ} {ζ : K}
    (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : ζ ^ a = ζ ^ b) : a = b := by
  have hz := w22b_prim_ne_zero h
  have key : ∀ a b : ℕ, a < b → b < n → ζ ^ a = ζ ^ b → False := by
    intro a b hlt hb hab
    have e : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
      rw [← pow_add, mul_one, Nat.add_sub_cancel' hlt.le, ← hab]
    exact h.2.2 (b - a) (by omega) (by omega) (mul_left_cancel₀ (pow_ne_zero a hz) e)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm

theorem w22b_part2 (K : Type) [Field K] (n : Nat) (hn : 0 < n) (ζ : K)
    (hζ : OMA.S_mo_206362.IsPrimitiveRoot n ζ) :
      (∀ f g : LaurentSeries K,
        laurentEq (kummerAut ζ (laurentAdd f g)) (laurentAdd (kummerAut ζ f) (kummerAut ζ g)) ∧
        laurentEq (kummerAut ζ (laurentMul f g)) (laurentMul (kummerAut ζ f) (kummerAut ζ g))) ∧
      (∀ f : LaurentSeries K,
        laurentEq (kummerAut ζ (kummerAut ζ⁻¹ f)) f ∧
        laurentEq (kummerAut ζ⁻¹ (kummerAut ζ f)) f) ∧
      (∀ a b : Fin n,
        laurentEq (kummerAut (ζ ^ a.val) (laurentT 1)) (kummerAut (ζ ^ b.val) (laurentT 1)) ↔
          a = b) ∧
      (∀ f : LaurentSeries K,
        laurentEq (kummerAut ζ f) f ↔
          ∃ g : LaurentSeries K, laurentEq f (laurentScale n hn g)) := by
  have hz := w22b_prim_ne_zero hζ
  refine ⟨fun f g => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩, fun a b => ?_, fun f => ?_⟩
  · intro k
    show ζ ^ k * (f.coeff k + g.coeff k) = ζ ^ k * f.coeff k + ζ ^ k * g.coeff k
    ring
  · intro k
    show ζ ^ k * (laurentMul f g).coeff k = (laurentMul (kummerAut ζ f) (kummerAut ζ g)).coeff k
    rw [w22b_mul_coeff_bound f g, w22b_mul_coeff_bound (kummerAut ζ f) (kummerAut ζ g),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    show ζ ^ k * (f.coeff x * g.coeff (k - x)) = ζ ^ x * f.coeff x * (ζ ^ (k - x) * g.coeff (k - x))
    have : ζ ^ k = ζ ^ x * ζ ^ (k - x) := by
      rw [← zpow_add₀ hz]
      congr 1
      ring
    rw [this]
    ring
  · intro k
    show ζ ^ k * (ζ⁻¹ ^ k * f.coeff k) = f.coeff k
    rw [← mul_assoc, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero k hz), one_mul]
  · intro k
    show ζ⁻¹ ^ k * (ζ ^ k * f.coeff k) = f.coeff k
    rw [← mul_assoc, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero k hz), one_mul]
  · constructor
    · intro h
      have h1 := h 1
      change (ζ ^ a.val) ^ (1:ℤ) * (if (1:ℤ) = 1 then (1:K) else 0) =
        (ζ ^ b.val) ^ (1:ℤ) * (if (1:ℤ) = 1 then (1:K) else 0) at h1
      simp only [zpow_one, if_pos, mul_one] at h1
      exact Fin.ext (w22b_prim_pow_inj hζ a.2 b.2 h1)
    · rintro rfl
      intro k
      rfl
  · constructor
    · intro h
      have hdiv : ∀ k, f.coeff k ≠ 0 → (n:ℤ) ∣ k := by
        intro k hk
        have h1 := h k
        change ζ ^ k * f.coeff k = f.coeff k at h1
        rw [← w22b_prim_zpow hζ]
        have h2 : (ζ ^ k - 1) * f.coeff k = 0 := by rw [sub_mul, h1, one_mul, sub_self]
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact sub_eq_zero.1 h3
        · exact absurd h3 hk
      refine ⟨{ coeff := fun j => f.coeff (n * j), bound := min f.bound 0, zero_lt := ?_ }, ?_⟩
      · intro j hj
        apply f.zero_lt
        have h1 : j < 0 := lt_of_lt_of_le hj (min_le_right _ _)
        have h2 : j < f.bound := lt_of_lt_of_le hj (min_le_left _ _)
        have hn1 : (1:ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
      · intro k
        rw [w22b_scale_coeff]
        split_ifs with hk
        · show f.coeff k = f.coeff (n * (k / n))
          rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hk)]
        · by_contra hne
          exact hk (Int.emod_eq_zero_of_dvd (hdiv k hne))
    · rintro ⟨g, hg⟩ k
      change ζ ^ k * f.coeff k = f.coeff k
      rw [hg k, w22b_scale_coeff]
      split_ifs with hk
      · rw [(w22b_prim_zpow hζ k).2 (Int.dvd_of_emod_eq_zero hk), one_mul]
      · rw [mul_zero]

def w22b_mk {I : Type} (w : List (I ⊕ I)) : FreeGrp I := Quot.mk (FreeStep I) w

theorem w22b_mk_inl {I : Type} (x : I) (t : List (I ⊕ I)) :
    w22b_mk (Sum.inl x :: t) = freeGen x * w22b_mk t := rfl

theorem w22b_mk_inr {I : Type} (x : I) (t : List (I ⊕ I)) :
    w22b_mk (Sum.inr x :: t) = (freeGen x)⁻¹ * w22b_mk t := rfl

theorem w22b_mk_nil {I : Type} : (w22b_mk [] : FreeGrp I) = 1 := rfl

theorem w22b_ind {I : Type} {P : FreeGrp I → Prop} (h1 : P 1)
    (hmul : ∀ x a, P a → P (freeGen x * a)) (hinv : ∀ x a, P a → P ((freeGen x)⁻¹ * a)) :
    ∀ a, P a := by
  intro a
  refine Quot.inductionOn a (fun w => ?_)
  show P (w22b_mk w)
  induction w with
  | nil => rw [w22b_mk_nil]; exact h1
  | cons c t ih =>
    cases c with
    | inl x =>
      rw [w22b_mk_inl]
      exact hmul x _ ih
    | inr x =>
      rw [w22b_mk_inr]
      exact hinv x _ ih

theorem w22b_lift_gen {I G : Type} [Group G] (f : I → G) (x : I) :
    freeLift f (freeGen x) = f x := by
  show f x * 1 = f x
  exact mul_one _

theorem w22b_lift_unique {I G : Type} [Group G] (f : I → G) (φ : FreeGrp I →* G)
    (h : ∀ x, φ (freeGen x) = f x) : φ = freeLift f := by
  ext a
  refine w22b_ind (P := fun a => φ a = freeLift f a) ?_ ?_ ?_ a
  · rw [map_one, map_one]
  · intro x a ih
    rw [map_mul, map_mul, h, w22b_lift_gen, ih]
  · intro x a ih
    rw [map_mul, map_mul, map_inv, map_inv, h, w22b_lift_gen, ih]

theorem w22b_part3 :
    ((∀ (I G : Type) [Group G] (f : I → G),
        (∀ x : I, freeLift f (freeGen x) = f x) ∧
        (∀ φ : FreeGrp I →* G, (∀ x : I, φ (freeGen x) = f x) → φ = freeLift f)) ∧
     (∀ (I : Type) (m : Nat) [Group (FinCarrier m)] (f : I → FinCarrier m) (x : I),
        profiniteEval m (freeLift f) (toProfinite (FreeGrp I) (freeGen x)) = f x)) :=
  ⟨fun I G _ f => ⟨w22b_lift_gen f, fun φ h => w22b_lift_unique f φ h⟩,
   fun I m _ f x => w22b_lift_gen f x⟩

theorem w22b_forget_gen {I J : Type} (p : I → Option J) (x : I) :
    freeForget p (freeGen x) = (match p x with | some j => freeGen j | none => 1) :=
  w22b_lift_gen _ x

theorem w22b_part4 :
    ((∀ (I J : Type) (p : I → Option J) (ι : J → I),
        (∀ j : J, p (ι j) = some j) →
        ∀ y : FreeGrp J, ∃ x : FreeGrp I, freeForget p x = y) ∧
     (∀ (I J L : Type) (p : I → Option J) (q : J → Option L),
        freeForget (fun x => (p x).bind q) = (freeForget q).comp (freeForget p))) := by
  refine ⟨fun I J p ι hp => ?_, fun I J L p q => ?_⟩
  · have hg : ∀ j, freeForget p (freeGen (ι j)) = freeGen j := by
      intro j
      rw [w22b_forget_gen, hp j]
    refine w22b_ind ?_ ?_ ?_
    · exact ⟨1, map_one _⟩
    · rintro j a ⟨x, rfl⟩
      exact ⟨freeGen (ι j) * x, by rw [map_mul, hg]⟩
    · rintro j a ⟨x, rfl⟩
      exact ⟨(freeGen (ι j))⁻¹ * x, by rw [map_mul, map_inv, hg]⟩
  · symm
    apply w22b_lift_unique
    intro x
    show freeForget q (freeForget p (freeGen x)) =
      (match (p x).bind q with | some l => freeGen l | none => 1)
    rw [w22b_forget_gen]
    cases p x with
    | none => exact map_one (freeForget q)
    | some j => exact w22b_forget_gen q j

theorem w22b_part5 (I : Type) (m : Nat) [Group (FinCarrier m)]
    (p : I → Option (FinCarrier m)) (ι : FinCarrier m → I) (hp : ∀ j, p (ι j) = some j) :
    (∃ φ : FreeGrp I →* FinCarrier m, ∀ y : FinCarrier m, ∃ x : FreeGrp I, φ x = y) ∧
    (∃ Φ : ProfiniteCompletion (FreeGrp I) →* FinCarrier m,
      ∀ y : FinCarrier m, ∃ x : ProfiniteCompletion (FreeGrp I), Φ x = y) := by
  let f : I → FinCarrier m := fun x => match p x with | some j => j | none => 1
  have hf : ∀ y, freeLift f (freeGen (ι y)) = y := by
    intro y
    rw [w22b_lift_gen]
    show (match p (ι y) with | some j => j | none => 1) = y
    rw [hp y]
  exact ⟨⟨freeLift f, fun y => ⟨_, hf y⟩⟩,
    ⟨profiniteEval m (freeLift f), fun y => ⟨toProfinite _ (freeGen (ι y)), hf y⟩⟩⟩

theorem w22b_noncomm_perm :
    ¬ ((Equiv.swap (0 : Fin 3) 1) * (Equiv.swap (1 : Fin 3) 2) =
      (Equiv.swap (1 : Fin 3) 2) * (Equiv.swap (0 : Fin 3) 1)) := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert this
  decide

theorem w22b_part6a (I : Type) [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ∃ a b : FreeGrp I, a * b ≠ b * a := by
  let f : I → Equiv.Perm (Fin 3) := fun z => if z = x then Equiv.swap 0 1 else Equiv.swap 1 2
  refine ⟨freeGen x, freeGen y, fun h => ?_⟩
  have := congrArg (freeLift f) h
  rw [map_mul, map_mul, w22b_lift_gen, w22b_lift_gen] at this
  simp only [f, if_pos rfl, if_neg hxy.symm] at this
  exact w22b_noncomm_perm this

theorem w22b_part6b (I : Type) [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ∃ a b : ProfiniteCompletion (FreeGrp I), a * b ≠ b * a := by
  let e0 : FinCarrier 6 ≃ Fin 6 := ⟨FinCarrier.val, FinCarrier.mk, fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  let e : FinCarrier 6 ≃ Equiv.Perm (Fin 3) := e0.trans (Fintype.equivFinOfCardEq hc).symm
  letI : Group (FinCarrier 6) := e.group
  let f : I → Equiv.Perm (Fin 3) := fun z => if z = x then Equiv.swap 0 1 else Equiv.swap 1 2
  let φ : FreeGrp I →* FinCarrier 6 := freeLift (fun z => e.symm (f z))
  have hφ : ∀ z, φ (freeGen z) = e.symm (f z) := fun z => w22b_lift_gen _ z
  have hm : ∀ u v : Equiv.Perm (Fin 3), e.symm u * e.symm v = e.symm (u * v) := by
    intro u v
    show e.symm (e (e.symm u) * e (e.symm v)) = e.symm (u * v)
    rw [e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨toProfinite _ (freeGen x), toProfinite _ (freeGen y), fun h => ?_⟩
  have h1 := congrArg (fun z : ProfiniteCompletion (FreeGrp I) => z.proj 6 φ) h
  change φ (freeGen x) * φ (freeGen y) = φ (freeGen y) * φ (freeGen x) at h1
  rw [hφ, hφ, hm, hm] at h1
  have h2 := e.symm.injective h1
  simp only [f, if_pos rfl, if_neg hxy.symm] at h2
  exact w22b_noncomm_perm h2

theorem w22b_unit_zpow (a : FreeGrp Unit) : ∃ k : ℤ, a = (freeGen ()) ^ k := by
  refine w22b_ind (P := fun a => ∃ k : ℤ, a = (freeGen ()) ^ k) ⟨0, (zpow_zero _).symm⟩ ?_ ?_ a
  · rintro ⟨⟩ a ⟨k, rfl⟩
    exact ⟨1 + k, by rw [zpow_add, zpow_one]⟩
  · rintro ⟨⟩ a ⟨k, rfl⟩
    exact ⟨-1 + k, by rw [zpow_add, zpow_neg, zpow_one]⟩

theorem w22b_unit_comm (a b : FreeGrp Unit) : a * b = b * a := by
  obtain ⟨k, rfl⟩ := w22b_unit_zpow a
  obtain ⟨l, rfl⟩ := w22b_unit_zpow b
  rw [← zpow_add, ← zpow_add, add_comm]

theorem w22b_pc_ext {G : Type} [Group G] (x y : ProfiniteCompletion G)
    (h : ∀ (m : ℕ) [Group (FinCarrier m)] (φ : G →* FinCarrier m), x.proj m φ = y.proj m φ) :
    x = y := by
  cases x with
  | mk xp xc =>
    cases y with
    | mk yp yc =>
      congr
      funext m inst φ
      exact h m φ

theorem w22b_proj_mem_range {G : Type} [Group G] (x : ProfiniteCompletion G) (m : ℕ)
    [Group (FinCarrier m)] (φ : G →* FinCarrier m) : ∃ g : G, x.proj m φ = φ g := by
  classical
  haveI : Finite (FinCarrier m) :=
    Finite.of_equiv (Fin m) ⟨FinCarrier.mk, FinCarrier.val, fun _ => rfl, fun _ => rfl⟩
  let H := φ.range
  let k := Nat.card H
  let e1 : H ≃ Fin k := Finite.equivFin H
  let e : FinCarrier k ≃ H :=
    (⟨FinCarrier.val, FinCarrier.mk, fun _ => rfl, fun _ => rfl⟩ : FinCarrier k ≃ Fin k).trans
      e1.symm
  letI G' : Group (FinCarrier k) := e.group
  let φ' : G →* FinCarrier k :=
    { toFun := fun a => e.symm ⟨φ a, MonoidHom.mem_range.2 ⟨a, rfl⟩⟩
      map_one' := by
        show e.symm ⟨φ 1, _⟩ = e.symm 1
        congr 1
        exact Subtype.ext φ.map_one
      map_mul' := by
        intro a b
        show e.symm ⟨φ (a * b), _⟩ = e.symm (e (e.symm ⟨φ a, _⟩) * e (e.symm ⟨φ b, _⟩))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        congr 1
        exact Subtype.ext (φ.map_mul a b) }
  let ι : FinCarrier k →* FinCarrier m :=
    { toFun := fun c => ((e c : H) : FinCarrier m)
      map_one' := by
        show ((e (e.symm 1) : H) : FinCarrier m) = 1
        rw [e.apply_symm_apply]
        rfl
      map_mul' := by
        intro c d
        show ((e (e.symm (e c * e d)) : H) : FinCarrier m) = _
        rw [e.apply_symm_apply]
        rfl }
  have hcomp : ι.comp φ' = φ := by
    ext a
    show ((e (e.symm ⟨φ a, _⟩) : H) : FinCarrier m) = φ a
    rw [e.apply_symm_apply]
  have hc := x.compat φ' ι
  rw [hcomp] at hc
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (e (x.proj k φ')).2
  exact ⟨g, by rw [hc]; exact hg.symm⟩

theorem w22b_pc_unit_comm (a b : ProfiniteCompletion (FreeGrp Unit)) : a * b = b * a := by
  apply w22b_pc_ext
  intro m inst φ
  show a.proj m φ * b.proj m φ = b.proj m φ * a.proj m φ
  obtain ⟨g, hg⟩ := w22b_proj_mem_range a m φ
  obtain ⟨h, hh⟩ := w22b_proj_mem_range b m φ
  rw [hg, hh, ← map_mul, ← map_mul, w22b_unit_comm]

theorem w22b_part6c (I : Type) [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ¬ GrpIso (ProfiniteCompletion (FreeGrp I)) (ProfiniteCompletion (FreeGrp Unit)) := by
  rintro ⟨φ, hinj, -⟩
  obtain ⟨a, b, hab⟩ := w22b_part6b I x y hxy
  apply hab
  apply hinj
  rw [map_mul, map_mul, w22b_pc_unit_comm]

theorem w22b_hom_card (m : ℕ) :
    Nat.card (FreeGrp (Fin m) →* Multiplicative (ZMod 2)) = 2 ^ m := by
  have e : (FreeGrp (Fin m) →* Multiplicative (ZMod 2)) ≃ (Fin m → Multiplicative (ZMod 2)) :=
    { toFun := fun φ i => φ (freeGen i)
      invFun := fun f => freeLift f
      left_inv := fun φ => (w22b_lift_unique _ φ (fun _ => rfl)).symm
      right_inv := fun f => funext fun i => w22b_lift_gen f i }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

theorem w22b_part6f (m n : ℕ) (hmn : m ≠ n) : ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨α, hinj, hsurj⟩
  let αe : FreeGrp (Fin m) ≃* FreeGrp (Fin n) :=
    MulEquiv.ofBijective α ⟨fun a b h => hinj a b h, fun y => hsurj y⟩
  have e : (FreeGrp (Fin n) →* Multiplicative (ZMod 2)) ≃
      (FreeGrp (Fin m) →* Multiplicative (ZMod 2)) :=
    { toFun := fun ψ => ψ.comp αe.toMonoidHom
      invFun := fun χ => χ.comp αe.symm.toMonoidHom
      left_inv := fun ψ => by ext y; simp
      right_inv := fun χ => by ext x; simp }
  have := Nat.card_congr e
  rw [w22b_hom_card, w22b_hom_card] at this
  exact hmn (Nat.pow_right_injective (le_refl 2) this).symm

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  refine ⟨fun K _ _ => w22b_part1 K, fun K _ n hn ζ hζ => w22b_part2 K n hn ζ hζ, w22b_part3,
    w22b_part4, fun I m _ p ι hp => w22b_part5 I m p ι hp, ⟨fun I _ x y hxy =>
      ⟨w22b_part6a I x y hxy, w22b_part6b I x y hxy, w22b_part6c I x y hxy⟩,
      ⟨w22b_unit_comm, w22b_pc_unit_comm⟩, w22b_part6f⟩⟩
