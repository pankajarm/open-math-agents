import OMAStatements.S_oeis_a071288_c2
import Mathlib

namespace KD3A071288

open OMA.S_oeis_a071288_c2

/- Part (i): the parent proof on upstream main (proofs/oeis-a071288.lean, by senamakel),
   copied with the namespace renamed. -/

theorem expandStream_period {n : Nat} (hn : 0 < n) (old : Nat → Symbol)
    (hold : ∀ i, old (i + n * (n + 1)) = old i) (i : Nat) :
    expandStream n old (i + (n + 1) * (n + 2)) = expandStream n old i := by
  have hmod : (i + (n + 1) * (n + 2)) % (n + 2) = i % (n + 2) := Nat.add_mul_mod_self_right i (n + 1) (n + 2)
  have hdiv : (i + (n + 1) * (n + 2)) / (n + 2) = i / (n + 2) + (n + 1) := Nat.add_mul_div_right i (n + 1) (z := n + 2) (by omega)
  have hjmod (q : Nat) : (((q + n + 2) * n) % 2) = (((q + 1) * n) % 2) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    rw [show (q + n + 2) * n = (q + 1) * n + 2 * k by linear_combination hk]
    exact Nat.add_mul_mod_self_left ((q + 1) * n) 2 k
  have holdCopied (q r : Nat) :
      old ((q + n + 1) * n + r) = old (q * n + r) := by
    rw [show (q + n + 1) * n + r = (q * n + r) + n * (n + 1) by ring]; exact hold _
  have holdLast (q : Nat) :
      old ((q + n + 2) * n - 1) = old ((q + 1) * n - 1) := by
    have hj : (q + n + 2) * n = (q + 1) * n + n * (n + 1) := by ring
    have hpos : 0 < (q + 1) * n := by positivity
    rw [hj]
    have hidx : (q + 1) * n + n * (n + 1) - 1 = ((q + 1) * n - 1) + n * (n + 1) := by omega
    rw [hidx]
    exact hold _
  have hq' : i / (n + 2) + (n + 1) + 1 = i / (n + 2) + n + 2 := by omega
  by_cases hfirst : i % (n + 2) + 1 < n
  · simp [expandStream, hdiv, hmod, hfirst]
    exact holdCopied (i / (n + 2)) (i % (n + 2))
  · by_cases hsecond : i % (n + 2) + 1 = n
    · have hpar := hjmod (i / (n + 2))
      have hlast := holdLast (i / (n + 2))
      simp [expandStream, hdiv, hmod, hsecond, hq', hpar, hlast]
    · by_cases hthird : i % (n + 2) = n
      · have hpar := hjmod (i / (n + 2))
        simp [expandStream, hdiv, hmod, hthird, hq', hpar]
      · simp [expandStream, hdiv, hmod, hfirst, hsecond, hthird, hq']
        exact holdLast (i / (n + 2))

theorem peirce_period : ∀ n i, OMA.S_oeis_a071288_c2.peirce n (i + n * (n + 1)) = OMA.S_oeis_a071288_c2.peirce n i
  | 0, i => by simp [OMA.S_oeis_a071288_c2.peirce]
  | 1, i => by
      simp [OMA.S_oeis_a071288_c2.peirce]

  | n + 2, i => by
      have hOld : ∀ j, OMA.S_oeis_a071288_c2.peirce (n + 1) (j + (n + 1) * (n + 2)) = OMA.S_oeis_a071288_c2.peirce (n + 1) j :=
        peirce_period (n + 1)
      simpa [OMA.S_oeis_a071288_c2.peirce] using
        (expandStream_period (n := n + 1) (by omega) (OMA.S_oeis_a071288_c2.peirce (n + 1)) hOld i)

theorem denominator_period (n : Nat) (i : Nat) :
    denominatorAt n (i + n * (n + 1) / 2) = denominatorAt n i := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold denominatorAt
  rw [show 2 * (i + n * (n + 1) / 2) = 2 * i + n * (n + 1) by omega]
  rw [peirce_period]


theorem prove_main : ∀ i : ℕ, denominatorAt 6 i = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[i % 21]! := by
  intro i
  have hsmall : ∀ j : Fin 21,
      denominatorAt 6 j = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[j.val]! := by decide
  rw [← (show Function.Periodic (denominatorAt 6) 21 from denominator_period 6).map_mod_nat i]
  exact hsmall ⟨i % 21, Nat.mod_lt _ (by decide)⟩

def BeforeN (g f : ℕ × ℕ) : Prop :=
  g.1 * f.2 < f.1 * g.2 ∨ (g.1 * f.2 = f.1 * g.2 ∧ tieBefore (mult g) (mult f))

instance (g f : ℕ × ℕ) : Decidable (BeforeN g f) := by
  unfold BeforeN tieBefore mult; infer_instance

theorem before_iff {g f : ℕ × ℕ} (hg : IsFrac g) (hf : IsFrac f) : Before g f ↔ BeforeN g f := by
  have hg0 : (0 : ℚ) < g.2 := by exact_mod_cast hg.1
  have hf0 : (0 : ℚ) < f.2 := by exact_mod_cast hf.1
  unfold Before BeforeN value
  rw [div_lt_div_iff₀ hg0 hf0, div_eq_div_iff hg0.ne' hf0.ne']
  norm_cast

def shift (f : ℕ × ℕ) : ℕ × ℕ := (f.1 + f.2, f.2)

theorem before_shift {g f : ℕ × ℕ} (hg : IsFrac g) (hf : IsFrac f) :
    Before (shift g) (shift f) ↔ Before g f := by
  rw [before_iff hg hf, before_iff (g := shift g) (f := shift f) hg hf]
  unfold BeforeN shift mult
  simp only [Nat.gcd_add_self_left]
  have e1 : (g.1 + g.2) * f.2 = g.1 * f.2 + g.2 * f.2 := by ring
  have e2 : (f.1 + f.2) * g.2 = f.1 * g.2 + g.2 * f.2 := by ring
  rw [e1, e2]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩

def baseSet : Set (ℕ × ℕ) := {g | IsFrac g ∧ g.1 < g.2}

def baseF : Finset (ℕ × ℕ) := ((Finset.range 6) ×ˢ (Finset.Icc 1 6)).filter fun g => g.1 < g.2

theorem baseSet_eq : baseSet = ↑baseF := by
  ext g
  simp only [baseSet, baseF, IsFrac, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc]
  omega

theorem baseF_card : baseF.card = 21 := by decide

def S (f : ℕ × ℕ) : Set (ℕ × ℕ) := {g | IsFrac g ∧ Before g f}

theorem S_finite {f : ℕ × ℕ} (hf : IsFrac f) : (S f).Finite := by
  apply (((Finset.range (6 * f.1 + 1)) ×ˢ (Finset.Icc 1 6)) : Finset (ℕ × ℕ)).finite_toSet.subset
  rintro g ⟨hg, hb⟩
  rw [before_iff hg hf] at hb
  have h1 : g.1 * f.2 ≤ f.1 * g.2 := by unfold BeforeN at hb; omega
  have hg1 := hg.1; have hg2 := hg.2; have hf1 := hf.1
  have h2 : g.1 ≤ 6 * f.1 := by nlinarith
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc]
  omega

theorem shift_isFrac {f : ℕ × ℕ} (hf : IsFrac f) : IsFrac (shift f) := hf

theorem S_shift {f : ℕ × ℕ} (hf : IsFrac f) : S (shift f) = baseSet ∪ shift '' S f := by
  ext g
  constructor
  · rintro ⟨hg, hb⟩
    by_cases hlt : g.1 < g.2
    · exact Or.inl ⟨hg, hlt⟩
    · right
      refine ⟨(g.1 - g.2, g.2), ⟨hg, ?_⟩, ?_⟩
      · have he : shift (g.1 - g.2, g.2) = g := by
          unfold shift; ext <;> simp; omega
        have hb' : Before (shift (g.1 - g.2, g.2)) (shift f) := by rw [he]; exact hb
        exact (before_shift (g := (g.1 - g.2, g.2)) hg hf).1 hb'
      · unfold shift; ext <;> simp; omega
  · rintro (⟨hg, hlt⟩ | ⟨g', ⟨hg', hb⟩, rfl⟩)
    · refine ⟨hg, ?_⟩
      rw [before_iff hg (shift_isFrac hf)]
      left
      unfold shift
      have := hf.1; have := hg.1
      simp only
      nlinarith
    · exact ⟨shift_isFrac hg', (before_shift hg' hf).2 hb⟩

theorem shift_inj : Function.Injective shift := by
  intro f g h
  unfold shift at h
  simp only [Prod.mk.injEq] at h
  ext <;> omega

theorem pos_eq (f : ℕ × ℕ) : pos f = (S f).ncard := rfl

theorem pos_shift {f : ℕ × ℕ} (hf : IsFrac f) : pos (shift f) = 21 + pos f := by
  have hd : Disjoint baseSet (shift '' S f) := by
    rw [Set.disjoint_left]
    rintro g ⟨-, hlt⟩ ⟨g', -, rfl⟩
    unfold shift at hlt; simp at hlt
  have h1 : baseSet.Finite := by rw [baseSet_eq]; exact baseF.finite_toSet
  have h2 : (shift '' S f).Finite := (S_finite hf).image _
  rw [pos_eq, pos_eq, S_shift hf, Set.ncard_union_eq hd h1 h2,
    Set.ncard_image_of_injective _ shift_inj, baseSet_eq, Set.ncard_coe_finset, baseF_card]

def shiftK (k : ℕ) (f : ℕ × ℕ) : ℕ × ℕ := (f.1 + k * f.2, f.2)

theorem pos_shiftK {b : ℕ × ℕ} (hb : IsFrac b) (k : ℕ) : pos (shiftK k b) = 21 * k + pos b := by
  induction k with
  | zero => simp [shiftK]
  | succ k ih =>
    have : shiftK (k + 1) b = shift (shiftK k b) := by
      unfold shiftK shift; ext <;> simp; ring
    rw [this, pos_shift (f := shiftK k b) hb, ih]; ring

def posB (b : ℕ × ℕ) : ℕ := (baseF.filter fun g => BeforeN g b).card

theorem pos_base {b : ℕ × ℕ} (hb : b ∈ baseF) : pos b = posB b := by
  have hbF : IsFrac b ∧ b.1 < b.2 := by
    have := baseSet_eq ▸ (Finset.mem_coe.2 hb : b ∈ (↑baseF : Set (ℕ × ℕ))); exact this
  rw [pos_eq, posB, ← Set.ncard_coe_finset]
  congr 1
  ext g
  simp only [S, Set.mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨hg, hbe⟩
    have hgB := (before_iff hg hbF.1).1 hbe
    refine ⟨?_, hgB⟩
    have h1 : g.1 * b.2 ≤ b.1 * g.2 := by unfold BeforeN at hgB; omega
    have : g.1 < g.2 := by
      have := hg.1; have := hbF.2; have := hbF.1.1
      nlinarith
    have : g ∈ (↑baseF : Set (ℕ × ℕ)) := baseSet_eq ▸ ⟨hg, this⟩
    exact this
  · rintro ⟨hg, hgB⟩
    have hgS : g ∈ baseSet := baseSet_eq ▸ (Finset.mem_coe.2 hg)
    exact ⟨hgS.1, (before_iff hgS.1 hbF.1).2 hgB⟩

def tbl : List (ℕ × ℕ) := [(0,2),(0,4),(0,6),(0,5),(0,3),(0,1),(1,6),(1,5),(1,4),(2,6),(1,3),
  (2,5),(2,4),(3,6),(1,2),(3,5),(4,6),(2,3),(3,4),(4,5),(5,6)]

theorem check1 : ∀ b ∈ baseF, posB b < 21 ∧ tbl[posB b]! = b := by decide

theorem check2 : ∀ j : Fin 21, tbl[(j : ℕ)]! ∈ baseF ∧ posB tbl[(j : ℕ)]! = j ∧
    (tbl[(j : ℕ)]!).2 = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[(j : ℕ)]! := by
  decide

theorem isFrac_of_mem {b : ℕ × ℕ} (hb : b ∈ baseF) : IsFrac b := by
  have : b ∈ baseSet := baseSet_eq ▸ (Finset.mem_coe.2 hb)
  exact this.1

theorem decomp {f : ℕ × ℕ} (hf : IsFrac f) :
    (f.1 % f.2, f.2) ∈ baseF ∧ f = shiftK (f.1 / f.2) (f.1 % f.2, f.2) := by
  have h1 := hf.1
  refine ⟨?_, ?_⟩
  · have : (f.1 % f.2, f.2) ∈ baseSet := ⟨hf, Nat.mod_lt _ (by omega)⟩
    rw [baseSet_eq] at this; exact this
  · unfold shiftK; ext
    · simp only; rw [mul_comm]; exact (Nat.mod_add_div f.1 f.2).symm
    · rfl

def L21 : List ℕ := [2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6]

noncomputable def f0 (n : ℕ) : ℕ × ℕ := shiftK (n / 21) tbl[n % 21]!

theorem f0_spec (n : ℕ) : IsFrac (f0 n) ∧ pos (f0 n) = n ∧ (f0 n).2 = L21[n % 21]! := by
  obtain ⟨hbF, hpos, hden⟩ := check2 ⟨n % 21, Nat.mod_lt _ (by norm_num)⟩
  have hb := isFrac_of_mem hbF
  refine ⟨hb, ?_, hden⟩
  rw [f0, pos_shiftK hb, pos_base hbF, hpos]
  simp only
  omega

theorem f0_unique (n : ℕ) (g : ℕ × ℕ) (hg : IsFrac g) (hpg : pos g = n) : g = f0 n := by
  obtain ⟨hbF, hge⟩ := decomp hg
  set b := (g.1 % g.2, g.2)
  set k := g.1 / g.2
  obtain ⟨hlt, htb⟩ := check1 b hbF
  have hp : pos g = 21 * k + posB b := by
    rw [hge, pos_shiftK (isFrac_of_mem hbF), pos_base hbF]
  have hk : k = n / 21 := by omega
  have hr : posB b = n % 21 := by omega
  rw [hge, f0, hk, ← hr, htb]

theorem a_eq (n : ℕ) : a n = L21[n % 21]! := by
  have hex : ∃ f : ℕ × ℕ, IsFrac f ∧ pos f = n := ⟨f0 n, (f0_spec n).1, (f0_spec n).2.1⟩
  have spec := Classical.epsilon_spec hex
  have := f0_unique n _ spec.1 spec.2
  rw [a, this, (f0_spec n).2.2]

open PowerSeries in
theorem coeff_num (c : ℕ) [c.AtLeastTwo] (k n : ℕ) :
    coeff n ((OfNat.ofNat c : ℚ⟦X⟧) * X ^ k) = if n = k then (OfNat.ofNat c : ℚ) else 0 := by
  rw [show (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c : ℚ) from (map_ofNat C c).symm,
    coeff_C_mul_X_pow]

open PowerSeries in
theorem coeff_num1 (c : ℕ) [c.AtLeastTwo] (n : ℕ) :
    coeff n ((OfNat.ofNat c : ℚ⟦X⟧) * X) = if n = 1 then (OfNat.ofNat c : ℚ) else 0 := by
  rw [← pow_one X, coeff_num]

open PowerSeries in
theorem coeff_num0 (c : ℕ) [c.AtLeastTwo] (n : ℕ) :
    coeff n (OfNat.ofNat c : ℚ⟦X⟧) = if n = 0 then (OfNat.ofNat c : ℚ) else 0 := by
  rw [show (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c : ℚ) from (map_ofNat C c).symm, coeff_C]

end KD3A071288

open OMA.S_oeis_a071288_c2 KD3A071288 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a071288_c2.main := by
  have h1 : ∀ i : ℕ, denominatorAt 6 i = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[i % 21]! :=
    prove_main
  refine ⟨h1, fun n => ⟨f0 n, ⟨(f0_spec n).1, (f0_spec n).2.1⟩,
    fun g hg => f0_unique n g hg.1 hg.2⟩, ?_, ?_, fun n => by rw [a_eq, h1]; rfl⟩
  · intro n hn
    rw [a_eq, a_eq, show (n - 21) % 21 = n % 21 by omega]
  · ext n
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
    simp only [map_add]
    repeat rw [coeff_num]
    rw [coeff_num1, coeff_num0, coeff_X_pow]
    by_cases hn : 21 ≤ n
    · rw [if_pos hn, coeff_mk, a_eq, a_eq, show (n - 21) % 21 = n % 21 by omega, sub_self]
      simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega, show n ≠ 20 by omega]
    · rw [if_neg hn, sub_zero, a_eq]
      push Not at hn
      interval_cases n <;> norm_num [L21]
