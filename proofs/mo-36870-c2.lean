import OMAStatements.S_mo_36870_c2
import Mathlib

namespace FFSymbol
open OMA.S_mo_36870_c2 Polynomial

section general
variable {F A : Type} [Field F] [AddCommGroup A]

open Classical in
/-- The symbol extended by zero to all of `F`. -/
noncomputable def S (s : Fˣ → Fˣ → A) (x y : F) : A :=
  if h : x ≠ 0 ∧ y ≠ 0 then s (Units.mk0 x h.1) (Units.mk0 y h.2) else 0

variable {s : Fˣ → Fˣ → A} (hs : IsSteinberg s)
  (tf : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0)

lemma S_eq (s : Fˣ → Fˣ → A) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S s x y = s (Units.mk0 x hx) (Units.mk0 y hy) := dif_pos ⟨hx, hy⟩

include hs

lemma S_mul_left {x x' y : F} (hx : x ≠ 0) (hx' : x' ≠ 0) (hy : y ≠ 0) :
    S s (x * x') y = S s x y + S s x' y := by
  rw [S_eq s (mul_ne_zero hx hx') hy, S_eq s hx hy, S_eq s hx' hy, ← hs.mul_left]
  congr 1; ext; simp

lemma S_mul_right {x y y' : F} (hx : x ≠ 0) (hy : y ≠ 0) (hy' : y' ≠ 0) :
    S s x (y * y') = S s x y + S s x y' := by
  rw [S_eq s hx (mul_ne_zero hy hy'), S_eq s hx hy, S_eq s hx hy', ← hs.mul_right]
  congr 1; ext; simp

lemma S_stein {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y = 1) : S s x y = 0 := by
  rw [S_eq s hx hy]; exact hs.steinberg _ _ (by simpa using h)

lemma S_one_left {y : F} (hy : y ≠ 0) : S s 1 y = 0 := by
  have := S_mul_left hs one_ne_zero one_ne_zero hy
  rw [mul_one] at this
  simpa using this

lemma S_one_right {y : F} (hy : y ≠ 0) : S s y 1 = 0 := by
  have := S_mul_right hs hy one_ne_zero one_ne_zero
  rw [mul_one] at this
  simpa using this

lemma S_inv_left {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : S s x⁻¹ y = - S s x y := by
  have := S_mul_left hs hx (inv_ne_zero hx) hy
  rw [mul_inv_cancel₀ hx, S_one_left hs hy] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma S_inv_right {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : S s x y⁻¹ = - S s x y := by
  have := S_mul_right hs hx hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, S_one_right hs hx] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma S_neg_self {x : F} (hx : x ≠ 0) : S s x (-x) = 0 := by
  by_cases h1 : x = 1
  · subst h1; exact S_one_left hs (by simp)
  have a1 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hxi : x⁻¹ ≠ 1 := fun h => h1 (by simpa using h)
  have a2 : 1 - x⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm hxi)
  have e : -x = (1 - x) * (1 - x⁻¹)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ a2]; field_simp; ring
  rw [e, S_mul_right hs hx a1 (inv_ne_zero a2), S_stein hs hx a1 (by ring), S_inv_right hs hx a2]
  have := S_inv_left hs (inv_ne_zero hx) a2
  rw [inv_inv, S_stein hs (inv_ne_zero hx) a2 (by ring)] at this
  rw [this]; simp

include tf

lemma S_tors_left {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) (hn : n ≠ 0) (h : x ^ n = 1) :
    S s x y = 0 := by
  have : ∀ m : ℕ, S s (x ^ m) y = m • S s x y := by
    intro m
    induction m with
    | zero => simpa using S_one_left hs hy
    | succ m ih => rw [pow_succ, S_mul_left hs (pow_ne_zero _ hx) hx hy, ih, succ_nsmul]
  apply tf n _ hn
  rw [← this, h, S_one_left hs hy]

lemma S_self {x : F} (hx : x ≠ 0) : S s x x = 0 := by
  have h2 : S s (-1 : F) x = 0 := S_tors_left hs tf (by simp) hx 2 (by simp) (by simp)
  have h := S_neg_self hs (neg_ne_zero.2 hx)
  rw [neg_neg, neg_eq_neg_one_mul, S_mul_left hs (by simp) hx hx, h2, zero_add] at h
  exact h

lemma S_swap {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : S s x y = - S s y x := by
  have h := S_self hs tf (mul_ne_zero hx hy)
  rw [S_mul_left hs hx hy (mul_ne_zero hx hy), S_mul_right hs hx hx hy, S_mul_right hs hy hx hy,
    S_self hs tf hx, S_self hs tf hy, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The three term relation. -/
lemma S_three {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b = c) :
    S s a b = S s a c + S s c b := by
  have hci := inv_ne_zero hc
  have := S_stein hs (mul_ne_zero ha hci) (mul_ne_zero hb hci) (by
    rw [← add_mul, h, mul_inv_cancel₀ hc])
  rw [S_mul_left hs ha hci (mul_ne_zero hb hci), S_mul_right hs ha hb hci,
    S_inv_left hs hc (mul_ne_zero hb hci), S_mul_right hs hc hb hci, S_inv_right hs ha hc,
    S_inv_right hs hc hc, S_self hs tf hc] at this
  have e : S s a b - (S s a c + S s c b) = 0 := by rw [← this]; abel
  exact sub_eq_zero.1 e

end general

section ff
variable {k A : Type} [Field k] [Finite k] [AddCommGroup A] {s : (RatFunc k)ˣ → (RatFunc k)ˣ → A}
  (hs : IsSteinberg s) (tf : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0)

/-- The symbol on polynomials. -/
noncomputable def T (s : (RatFunc k)ˣ → (RatFunc k)ˣ → A) (f g : k[X]) : A :=
  S s (algebraMap k[X] (RatFunc k) f) (algebraMap k[X] (RatFunc k) g)

omit [Finite k] in
lemma nz {f : k[X]} (hf : f ≠ 0) : algebraMap k[X] (RatFunc k) f ≠ 0 := RatFunc.algebraMap_ne_zero hf

include hs

omit [Finite k] in
lemma T_mul_left {f f' g : k[X]} (hf : f ≠ 0) (hf' : f' ≠ 0) (hg : g ≠ 0) :
    T s (f * f') g = T s f g + T s f' g := by
  unfold T; rw [map_mul, S_mul_left hs (nz hf) (nz hf') (nz hg)]

omit [Finite k] in
lemma T_mul_right {f g g' : k[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hg' : g' ≠ 0) :
    T s f (g * g') = T s f g + T s f g' := by
  unfold T; rw [map_mul, S_mul_right hs (nz hf) (nz hg) (nz hg')]

include tf

omit [Finite k] in
lemma T_swap {f g : k[X]} (hf : f ≠ 0) (hg : g ≠ 0) : T s f g = - T s g f :=
  S_swap hs tf (nz hf) (nz hg)

omit [Finite k] in
lemma T_three {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b = c) :
    T s a b = T s a c + T s c b :=
  S_three hs tf (nz ha) (nz hb) (nz hc) (by rw [← map_add, h])

lemma T_const {c : k} (hc : c ≠ 0) {g : k[X]} (hg : g ≠ 0) : T s (C c) g = 0 := by
  have := Fintype.ofFinite k
  refine S_tors_left hs tf (nz (C_ne_zero.2 hc)) (nz hg) (Fintype.card k - 1) ?_ ?_
  · have := Fintype.one_lt_card (α := k); omega
  · rw [← map_pow, ← C_pow, FiniteField.pow_card_sub_one_eq_one c hc]; simp

/-- An irreducible polynomial against one of smaller degree. -/
lemma T_irred {n : ℕ} (hn : 0 < n)
    (ih : ∀ f g : k[X], f ≠ 0 → g ≠ 0 → f.natDegree < n → g.natDegree < n → T s f g = 0)
    {f g : k[X]} (hf : Irreducible f) (hfn : f.natDegree = n) (hg : g ≠ 0) (hgn : g.natDegree < n) :
    T s g f = 0 := by
  have hf0 := hf.ne_zero
  have small : ∀ h : k[X], h ≠ 0 → h.natDegree < n → ¬ f ∣ h := fun h h0 hd hdiv =>
    absurd (natDegree_le_of_dvd hdiv h0) (by omega)
  have step : ∀ m : ℕ, ∃ h : k[X], h ≠ 0 ∧ h.natDegree < n ∧ f ∣ g ^ m - h ∧ T s h f = m • T s g f := by
    intro m
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simpa using hn, by simp, by
        simpa [T] using S_one_left hs (nz hf0)⟩
    | succ m ihm =>
      obtain ⟨h, h0, hd, hdiv, hT⟩ := ihm
      have hc0 : h * g ≠ 0 := mul_ne_zero h0 hg
      have hcf : ¬ f ∣ h * g := fun hh => (hf.prime.dvd_or_dvd hh).elim (small h h0 hd) (small g hg hgn)
      have hdm := EuclideanDomain.div_add_mod (h * g) f
      have hr0 : (h * g) % f ≠ 0 := fun hh => hcf (EuclideanDomain.mod_eq_zero.1 hh)
      have hrd : ((h * g) % f).natDegree < n := by
        rw [← hfn]; exact natDegree_mod_lt _ (by omega)
      have hTc : T s (h * g) f = (m + 1) • T s g f := by
        rw [T_mul_left hs h0 hg hf0, hT, succ_nsmul]
      refine ⟨(h * g) % f, hr0, hrd, ?_, ?_⟩
      · have e : g ^ (m + 1) - (h * g) % f = (g ^ m - h) * g + f * ((h * g) / f) := by
          linear_combination -hdm
        rw [e]; exact dvd_add (Dvd.dvd.mul_right hdiv _) (dvd_mul_right _ _)
      · by_cases hq : (h * g) / f = 0
        · rw [hq, mul_zero, zero_add] at hdm
          rw [hdm, hTc]
        · set q := (h * g) / f with hqd
          set r := (h * g) % f with hrdef
          have hqn : q.natDegree < n := by
            have h1 : (f * q).natDegree ≤ max (h * g).natDegree r.natDegree := by
              have : f * q = h * g - r := by linear_combination hdm
              rw [this]; exact natDegree_sub_le _ _
            rw [natDegree_mul hf0 hq, natDegree_mul h0 hg] at h1
            rcases le_max_iff.1 h1 with h2 | h2 <;> omega
          have h3 := T_three hs tf hr0 (mul_ne_zero hf0 hq) hc0 (by linear_combination hdm)
          rw [T_mul_right hs hr0 hf0 hq, T_mul_right hs hr0 h0 hg, T_mul_right hs hc0 hf0 hq,
            T_mul_left hs h0 hg hq, ih r q hr0 hq hrd hqn, ih r h hr0 h0 hrd hd,
            ih r g hr0 hg hrd hgn, ih h q h0 hq hd hqn, ih g q hg hq hgn hqn] at h3
          rw [← hTc]; simpa using h3
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite k
  have := Fintype.ofFinite (AdjoinRoot f)
  have hgA : AdjoinRoot.mk f g ≠ 0 := fun h => small g hg hgn (AdjoinRoot.mk_eq_zero.1 h)
  have hpow := FiniteField.pow_card_sub_one_eq_one _ hgA
  have hN : Fintype.card (AdjoinRoot f) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := AdjoinRoot f); omega
  obtain ⟨h, h0, hd, hdiv, hT⟩ := step (Fintype.card (AdjoinRoot f) - 1)
  have h1 : f ∣ g ^ (Fintype.card (AdjoinRoot f) - 1) - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, hpow, map_one, sub_self]
  have h2 : f ∣ h - 1 := by
    have := dvd_sub h1 hdiv
    convert this using 1; ring
  have h3 : h = 1 := by
    by_contra hne
    refine small (h - 1) (sub_ne_zero.2 hne) ?_ h2
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    simp [hd, hn]
  apply tf _ _ hN
  rw [← hT, h3]
  simpa [T] using S_one_left hs (nz hf0)

lemma T_zero : ∀ (n : ℕ) (f g : k[X]), f ≠ 0 → g ≠ 0 → f.natDegree < n → g.natDegree < n → T s f g = 0 := by
  intro n
  induction n with
  | zero => intro f g _ _ h; omega
  | succ n ih =>
    have const : ∀ f g : k[X], f ≠ 0 → g ≠ 0 → f.natDegree = 0 → T s f g = 0 := by
      intro f g hf hg h
      rw [eq_C_of_natDegree_eq_zero h] at hf ⊢
      exact T_const hs tf (C_ne_zero.1 hf) hg
    have one : ∀ f g : k[X], f ≠ 0 → g ≠ 0 → f.natDegree = n → g.natDegree < n → T s g f = 0 := by
      intro f g hf hg hfn hgn
      by_cases hirr : Irreducible f
      · exact T_irred hs tf (by omega) ih hirr hfn hg hgn
      · have hnu : ¬ IsUnit f := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨a, b, hab, ha, hb⟩ := hirr hnu
        have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hf hab
        have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hf hab
        have hda : 0 < a.natDegree := by
          by_contra h
          exact ha (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree ha0]; simp; omega))
        have hdb : 0 < b.natDegree := by
          by_contra h
          exact hb (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hb0]; simp; omega))
        have hd := natDegree_mul ha0 hb0
        rw [← hab] at hd
        rw [hab, T_mul_right hs hg ha0 hb0, ih g a hg ha0 hgn (by omega), ih g b hg hb0 hgn (by omega),
          add_zero]
    intro f g hf hg hfn hgn
    rcases Nat.lt_or_ge f.natDegree n with h1 | h1 <;> rcases Nat.lt_or_ge g.natDegree n with h2 | h2
    · exact ih f g hf hg h1 h2
    · exact one g f hg hf (by omega) h1
    · rw [T_swap hs tf hf hg, one f g hf hg (by omega) h2, neg_zero]
    · have hfn' : f.natDegree = n := by omega
      have hgn' : g.natDegree = n := by omega
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact const f g hf hg (by omega)
      set c : k := g.leadingCoeff / f.leadingCoeff with hc
      have hfl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
      have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg) hfl
      have hC0 : (C c : k[X]) ≠ 0 := C_ne_zero.2 hc0
      have hconst : ∀ h : k[X], h ≠ 0 → T s h (C c) = 0 := fun h h0 => by
        rw [T_swap hs tf h0 hC0, T_const hs tf hc0 h0, neg_zero]
      have hdeg : (C c * f).degree = g.degree := by
        rw [degree_C_mul hc0, degree_eq_natDegree hf, degree_eq_natDegree hg, hfn', hgn']
      have hself : T s f f = 0 := S_self hs tf (nz hf)
      by_cases hr : g - C c * f = 0
      · rw [sub_eq_zero.1 hr, T_mul_right hs hf hC0 hf, hconst f hf, hself, add_zero]
      · have hrd : (g - C c * f).natDegree < n := by
          have := degree_sub_lt_left hdeg.symm hg (by
            rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hfl])
          have h3 := natDegree_lt_natDegree hr this
          omega
        have h3 := T_three hs tf hr (mul_ne_zero hC0 hf) hg (by ring)
        rw [T_mul_right hs hr hC0 hf, T_mul_right hs hg hC0 hf, hconst _ hr, hconst _ hg,
          one f _ hf hr hfn' hrd, one g _ hg hr hgn' hrd] at h3
        rw [T_swap hs tf hf hg]
        simpa using h3.symm

theorem symbol_zero (u v : (RatFunc k)ˣ) : s u v = 0 := by
  have hT : ∀ f g : k[X], f ≠ 0 → g ≠ 0 → T s f g = 0 := fun f g hf hg =>
    T_zero hs tf (max f.natDegree g.natDegree + 1) f g hf hg (by simp) (by simp)
  have hu := (RatFunc.num_div_denom (u : RatFunc k)).symm
  have hv := (RatFunc.num_div_denom (v : RatFunc k)).symm
  have e : s u v = S s (u : RatFunc k) v := by rw [S_eq s u.ne_zero v.ne_zero]; simp
  have un := RatFunc.num_ne_zero u.ne_zero
  have ud := RatFunc.denom_ne_zero (u : RatFunc k)
  have vn := RatFunc.num_ne_zero v.ne_zero
  have vd := RatFunc.denom_ne_zero (v : RatFunc k)
  rw [e, hu, hv, div_eq_mul_inv, div_eq_mul_inv]
  have a1 := nz un
  have a2 := nz ud
  have a3 := nz vn
  have a4 := nz vd
  have b := mul_ne_zero a3 (inv_ne_zero a4)
  rw [S_mul_left hs a1 (inv_ne_zero a2) b, S_inv_left hs a2 b, S_mul_right hs a1 a3 (inv_ne_zero a4),
    S_mul_right hs a2 a3 (inv_ne_zero a4), S_inv_right hs a1 a4, S_inv_right hs a2 a4]
  have t := fun f g hf hg => hT f g hf hg
  unfold T at t
  rw [t _ _ un vn, t _ _ un vd, t _ _ ud vn, t _ _ ud vd]
  simp

end ff

section rat

/-- Logarithm of the absolute value of the leading coefficient at infinity. -/
noncomputable def L (x : RatFunc ℚ) : ℝ :=
  Real.log |((x.num.leadingCoeff : ℚ) : ℝ)| - Real.log |((x.denom.leadingCoeff : ℚ) : ℝ)|

lemma lc_ne {f : ℚ[X]} (hf : f ≠ 0) : |((f.leadingCoeff : ℚ) : ℝ)| ≠ 0 := by simpa using hf

lemma log_lc_mul {f g : ℚ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    Real.log |(((f * g).leadingCoeff : ℚ) : ℝ)| =
      Real.log |((f.leadingCoeff : ℚ) : ℝ)| + Real.log |((g.leadingCoeff : ℚ) : ℝ)| := by
  rw [leadingCoeff_mul, Rat.cast_mul, abs_mul, Real.log_mul (lc_ne hf) (lc_ne hg)]

lemma cross (f g : ℚ[X]) (hg : g ≠ 0) :
    (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g).num * g =
      f * (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g).denom :=
  (RatFunc.num_mul_eq_mul_denom_iff hg).2 rfl

lemma L_frac {f g : ℚ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    L (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g) =
      Real.log |((f.leadingCoeff : ℚ) : ℝ)| - Real.log |((g.leadingCoeff : ℚ) : ℝ)| := by
  have hx : algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
    div_ne_zero (nz hf) (nz hg)
  have h := congrArg (fun p : ℚ[X] => Real.log |((p.leadingCoeff : ℚ) : ℝ)|) (cross f g hg)
  beta_reduce at h
  rw [log_lc_mul (RatFunc.num_ne_zero hx) hg, log_lc_mul hf (RatFunc.denom_ne_zero _)] at h
  unfold L; linarith

lemma deg_frac {f g : ℚ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g).intDegree =
      (f.natDegree : ℤ) - g.natDegree := by
  rw [RatFunc.intDegree_div (nz hf) (nz hg), RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]

lemma L_mul {x y : RatFunc ℚ} (hx : x ≠ 0) (hy : y ≠ 0) : L (x * y) = L x + L y := by
  have e : x * y = algebraMap ℚ[X] (RatFunc ℚ) (x.num * y.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (x.denom * y.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [map_mul, map_mul, div_mul_div_comm]
  have a := RatFunc.num_ne_zero hx
  have b := RatFunc.num_ne_zero hy
  have c := x.denom_ne_zero
  have d := y.denom_ne_zero
  rw [e, L_frac (mul_ne_zero a b) (mul_ne_zero c d), log_lc_mul a b, log_lc_mul c d]
  unfold L; ring

/-- The tame symbol at infinity followed by the logarithm of the absolute value. -/
noncomputable def tame (u v : (RatFunc ℚ)ˣ) : ℝ :=
  ((v : RatFunc ℚ).intDegree : ℝ) * L u - ((u : RatFunc ℚ).intDegree : ℝ) * L v

lemma tame_stein : IsSteinberg tame where
  mul_left u u' v := by
    unfold tame
    rw [Units.val_mul, L_mul u.ne_zero u'.ne_zero, RatFunc.intDegree_mul u.ne_zero u'.ne_zero]
    push_cast; ring
  mul_right u v v' := by
    unfold tame
    rw [Units.val_mul, L_mul v.ne_zero v'.ne_zero, RatFunc.intDegree_mul v.ne_zero v'.ne_zero]
    push_cast; ring
  steinberg u v h := by
    have hf := RatFunc.num_ne_zero u.ne_zero
    have hh := (u : RatFunc ℚ).denom_ne_zero
    have hu := (RatFunc.num_div_denom (u : RatFunc ℚ)).symm
    have hv : (v : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) ((u : RatFunc ℚ).denom - (u : RatFunc ℚ).num) /
        algebraMap ℚ[X] (RatFunc ℚ) (u : RatFunc ℚ).denom := by
      rw [map_sub, sub_div, div_self (nz hh), ← hu, ← h]; ring
    unfold tame
    generalize (u : RatFunc ℚ).num = f at *
    generalize (u : RatFunc ℚ).denom = d at *
    have hg : d - f ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_div] at hv; exact v.ne_zero hv
    rw [hu, hv, L_frac hf hh, L_frac hg hh, deg_frac hf hh, deg_frac hg hh]
    rcases lt_trichotomy f.natDegree d.natDegree with h1 | h1 | h1
    · rw [natDegree_sub_eq_left_of_natDegree_lt h1,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree h1)]; simp
    · rcases lt_or_eq_of_le (show (d - f).natDegree ≤ d.natDegree from
        (natDegree_sub_le _ _).trans (by simp [h1])) with h2 | h2
      · have : f.leadingCoeff = d.leadingCoeff := by
          conv_lhs => rw [show f = d - (d - f) by ring]
          exact leadingCoeff_sub_of_degree_lt (degree_lt_degree h2)
        rw [this, h1]; simp
      · rw [h1, h2]; simp
    · rw [natDegree_sub_eq_right_of_natDegree_lt h1,
        leadingCoeff_sub_of_degree_lt' (degree_lt_degree h1)]
      simp

lemma tame_ne : ∃ u v, tame u v ≠ 0 := by
  have h2 : (C 2 : ℚ[X]) ≠ 0 := by simp
  refine ⟨Units.mk0 (algebraMap ℚ[X] (RatFunc ℚ) (C 2) / algebraMap ℚ[X] (RatFunc ℚ) 1)
      (div_ne_zero (nz h2) (nz one_ne_zero)),
    Units.mk0 (algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1)
      (div_ne_zero (nz X_ne_zero) (nz one_ne_zero)), ?_⟩
  unfold tame
  rw [Units.val_mk0, Units.val_mk0, L_frac h2 one_ne_zero, L_frac X_ne_zero one_ne_zero,
    deg_frac h2 one_ne_zero, deg_frac X_ne_zero one_ne_zero]
  simp
  norm_num

end rat
end FFSymbol

theorem OMA.solution : type_of% @OMA.S_mo_36870_c2.main :=
  ⟨fun _ _ _ _ _ tf _ hs u v => FFSymbol.symbol_zero hs tf u v,
    FFSymbol.tame, FFSymbol.tame_stein, FFSymbol.tame_ne⟩
