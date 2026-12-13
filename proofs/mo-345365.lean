import OMAStatements.S_mo_345365
import Mathlib
-- Credit: @pankajarm

namespace OMA.X345

variable {K : Type} [Field K]

def zeroL : K × K := (0, 0)
def oneL : K × K := (1, 0)
def iL : K × K := (0, 1)
def addL (u v : K × K) : K × K := (u.1 + v.1, u.2 + v.2)
def negL (u : K × K) : K × K := (-u.1, -u.2)
def mulL (u v : K × K) : K × K := (u.1 * v.1 + -(u.2 * v.2), u.1 * v.2 + u.2 * v.1)
def sumL (n : ℕ) (f : ℕ → K × K) : K × K := Nat.rec zeroL (fun k acc => addL acc (f k)) n
def zeroPS : ℕ → K × K := fun _ => zeroL
def onePS : ℕ → K × K := fun n => if n = 0 then oneL else zeroL
def tPS : ℕ → K × K := fun n => if n = 1 then oneL else zeroL
def addPS (f g : ℕ → K × K) : ℕ → K × K := fun n => addL (f n) (g n)
def mulPS (f g : ℕ → K × K) : ℕ → K × K := fun n => sumL (n + 1) (fun k => mulL (f k) (g (n - k)))
def isPoly (f : ℕ → K × K) : Prop := ∃ N : ℕ, ∀ n, N ≤ n → f n = zeroL
def inA (f : ℕ → K × K) : Prop := isPoly f ∧ (f 0).2 = 0
def inM (f : ℕ → K × K) : Prop := isPoly f ∧ f 0 = zeroL
def inAhat (f : ℕ → K × K) : Prop := (f 0).2 = 0
def inMhat (f : ℕ → K × K) : Prop := f 0 = zeroL
def zeroP : (ℕ → K × K) × (ℕ → K × K) := (zeroPS, zeroPS)
def oneP : (ℕ → K × K) × (ℕ → K × K) := (onePS, onePS)
def addP (p q : (ℕ → K × K) × (ℕ → K × K)) : (ℕ → K × K) × (ℕ → K × K) :=
  (addPS p.1 q.1, addPS p.2 q.2)
def mulP (p q : (ℕ → K × K) × (ℕ → K × K)) : (ℕ → K × K) × (ℕ → K × K) :=
  (mulPS p.1 q.1, mulPS p.2 q.2)
def inAsh (p : (ℕ → K × K) × (ℕ → K × K)) : Prop := p.1 0 = p.2 0
def inMsh (p : (ℕ → K × K) × (ℕ → K × K)) : Prop := p.1 0 = zeroL ∧ p.2 0 = zeroL
def inM1 (p : (ℕ → K × K) × (ℕ → K × K)) : Prop := p.1 0 = zeroL
def inM2 (p : (ℕ → K × K) × (ℕ → K × K)) : Prop := p.2 0 = zeroL

abbrev QA (K : Type) [Field K] := QuadraticAlgebra K (-1) 0

def toL (u : K × K) : QA K := ⟨u.1, u.2⟩
def fromL (z : QA K) : K × K := (z.re, z.im)

theorem toL_fromL (z : QA K) : toL (fromL z) = z := rfl
theorem fromL_toL (u : K × K) : fromL (toL u) = u := rfl
theorem toL_inj {u v : K × K} (h : toL u = toL v) : u = v := by
  rw [← fromL_toL u, ← fromL_toL v, h]

@[simp] theorem toL_zero : toL (zeroL : K × K) = 0 := rfl
@[simp] theorem toL_one : toL (oneL : K × K) = 1 := rfl
@[simp] theorem toL_add (u v : K × K) : toL (addL u v) = toL u + toL v := rfl
@[simp] theorem toL_neg (u : K × K) : toL (negL u) = -toL u := rfl
@[simp] theorem toL_mul (u v : K × K) : toL (mulL u v) = toL u * toL v := by
  ext <;> simp [toL, mulL]

theorem toL_eq_zero {u : K × K} : toL u = 0 ↔ u = zeroL :=
  ⟨fun h => toL_inj (h.trans toL_zero.symm), fun h => by rw [h]; rfl⟩

theorem toL_sum (n : ℕ) (f : ℕ → K × K) : toL (sumL n f) = ∑ k ∈ Finset.range n, toL (f k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show toL (addL (sumL n f) (f n)) = _
    rw [toL_add]

noncomputable def Phi (f : ℕ → K × K) : PowerSeries (QA K) := PowerSeries.mk (fun n => toL (f n))
noncomputable def Psi (F : PowerSeries (QA K)) : ℕ → K × K := fun n => fromL (PowerSeries.coeff n F)

@[simp] theorem coeff_Phi (f : ℕ → K × K) (n : ℕ) : PowerSeries.coeff n (Phi f) = toL (f n) := by
  simp [Phi]

@[simp] theorem Phi_Psi (F : PowerSeries (QA K)) : Phi (Psi F) = F := by
  refine PowerSeries.ext fun n => ?_; simp [Psi, toL_fromL]

theorem Phi_inj {f g : ℕ → K × K} (h : Phi f = Phi g) : f = g := by
  funext n
  apply toL_inj
  rw [← coeff_Phi, ← coeff_Phi, h]

theorem Phi_eq_iff {f g : ℕ → K × K} : f = g ↔ Phi f = Phi g := ⟨fun h => h ▸ rfl, Phi_inj⟩

@[simp] theorem Phi_add (f g : ℕ → K × K) : Phi (addPS f g) = Phi f + Phi g := by
  refine PowerSeries.ext fun n => ?_; simp [addPS]

@[simp] theorem Phi_mul (f g : ℕ → K × K) : Phi (mulPS f g) = Phi f * Phi g := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [mulPS, toL_sum]

@[simp] theorem Phi_zero : Phi (zeroPS : ℕ → K × K) = 0 := by
  refine PowerSeries.ext fun n => ?_; simp [zeroPS]

@[simp] theorem Phi_one : Phi (onePS : ℕ → K × K) = 1 := by
  refine PowerSeries.ext fun n => ?_; simp only [coeff_Phi, onePS, PowerSeries.coeff_one]; split_ifs <;> simp

@[simp] theorem Phi_t : Phi (tPS : ℕ → K × K) = PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_; simp only [coeff_Phi, tPS, PowerSeries.coeff_X]; split_ifs <;> simp

def negPS (f : ℕ → K × K) : ℕ → K × K := fun n => negL (f n)
def constPS (u : K × K) : ℕ → K × K := fun n => if n = 0 then u else zeroL
def conjPS (f : ℕ → K × K) : ℕ → K × K := fun n => ((f n).1, -(f n).2)

@[simp] theorem Phi_neg (f : ℕ → K × K) : Phi (negPS f) = -Phi f := by
  refine PowerSeries.ext fun n => ?_; simp [negPS]

@[simp] theorem Phi_const (u : K × K) : Phi (constPS u) = PowerSeries.C (toL u) := by
  refine PowerSeries.ext fun n => ?_; simp only [coeff_Phi, constPS, PowerSeries.coeff_C]; split_ifs <;> simp

theorem mulPS_zero_val (f g : ℕ → K × K) : mulPS f g 0 = mulL (f 0) (g 0) := by
  show addL zeroL (mulL (f 0) (g (0 - 0))) = _
  simp [addL, zeroL]

theorem isPoly_iff (f : ℕ → K × K) :
    isPoly f ↔ ∃ N : ℕ, ∀ n, N ≤ n → PowerSeries.coeff n (Phi f) = 0 := by
  simp only [isPoly, coeff_Phi, toL_eq_zero]

theorem isPoly_mul {f g : ℕ → K × K} (hf : isPoly f) (hg : isPoly g) : isPoly (mulPS f g) := by
  rw [isPoly_iff] at *
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨N + M, fun n hn => ?_⟩
  rw [Phi_mul, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h : N ≤ p.1
  · rw [hN _ h, zero_mul]
  · rw [hM _ (by omega), mul_zero]

theorem isPoly_add {f g : ℕ → K × K} (hf : isPoly f) (hg : isPoly g) : isPoly (addPS f g) := by
  rw [isPoly_iff] at *
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨N + M, fun n hn => ?_⟩
  rw [Phi_add, map_add, hN _ (by omega), hM _ (by omega), add_zero]

theorem isPoly_neg {f : ℕ → K × K} (hf : isPoly f) : isPoly (negPS f) := by
  rw [isPoly_iff] at *
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun n hn => by rw [Phi_neg, map_neg, hN _ hn, neg_zero]⟩

theorem isPoly_const (u : K × K) : isPoly (constPS u) :=
  ⟨1, fun n hn => by simp [constPS]; omega⟩

theorem isPoly_conj {f : ℕ → K × K} (hf : isPoly f) : isPoly (conjPS f) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun n hn => by simp [conjPS, hN n hn, zeroL]⟩

theorem one_ne_zeroL : (oneL : K × K) ≠ zeroL := by
  intro h; have := congrArg Prod.fst h; simp [oneL, zeroL] at this


theorem cc_Phi (f : ℕ → K × K) : PowerSeries.constantCoeff (Phi f) = toL (f 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Phi]

noncomputable def invPS [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (f : ℕ → K × K) : ℕ → K × K :=
  Psi (Phi f)⁻¹

theorem toL_ne_zero {u : K × K} (h : u ≠ zeroL) : toL u ≠ 0 := fun h' => h (toL_eq_zero.mp h')

theorem mul_invPS [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (f : ℕ → K × K) (h : f 0 ≠ zeroL) :
    mulPS f (invPS f) = onePS := by
  apply Phi_inj
  rw [Phi_mul, invPS, Phi_Psi, Phi_one, PowerSeries.mul_inv_cancel]
  rw [cc_Phi]; exact toL_ne_zero h

theorem invPS_mul [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (f : ℕ → K × K) (h : f 0 ≠ zeroL) :
    mulPS (invPS f) f = onePS := by
  apply Phi_inj
  rw [Phi_mul, invPS, Phi_Psi, Phi_one, PowerSeries.inv_mul_cancel]
  rw [cc_Phi]; exact toL_ne_zero h

theorem invPS_zero [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (f : ℕ → K × K) :
    invPS f 0 = fromL (toL (f 0))⁻¹ := by
  simp only [invPS, Psi]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, cc_Phi]

theorem inv_real [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (u : K × K) (h2 : u.2 = 0) (h1 : u.1 ≠ 0) :
    (fromL (toL u)⁻¹).2 = 0 := by
  have : (toL u)⁻¹ = (⟨u.1⁻¹, 0⟩ : QA K) := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [toL, h2, h1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [this]; rfl

theorem invPS_real [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (f : ℕ → K × K) (h2 : (f 0).2 = 0)
    (h : f 0 ≠ zeroL) : (invPS f 0).2 = 0 := by
  rw [invPS_zero]
  apply inv_real _ h2
  intro h1; apply h; ext
  · exact h1
  · exact h2

theorem integ (f : ℕ → K × K) :
    addPS (mulPS f f) (addPS (mulPS (negPS (addPS f (conjPS f))) f) (mulPS f (conjPS f))) =
      zeroPS := by
  apply Phi_inj
  simp only [Phi_add, Phi_mul, Phi_neg, Phi_zero]
  ring

theorem integ_a1 (f : ℕ → K × K) : (negPS (addPS f (conjPS f)) 0).2 = 0 := by
  simp [negPS, addPS, conjPS, negL, addL]

theorem integ_a0 (f : ℕ → K × K) : (mulPS f (conjPS f) 0).2 = 0 := by
  rw [mulPS_zero_val]; simp [mulL, conjPS]; ring

theorem isPoly_one : isPoly (onePS : ℕ → K × K) := ⟨1, fun n hn => by simp [onePS]; omega⟩
theorem isPoly_t : isPoly (tPS : ℕ → K × K) := ⟨2, fun n hn => by simp [tPS]; omega⟩

theorem tPS_mul_zero (f : ℕ → K × K) : mulPS tPS f 0 = zeroL := by
  rw [mulPS_zero_val]; simp [tPS, mulL, zeroL]

theorem t_nzd [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] {f : ℕ → K × K} (h : mulPS tPS f = zeroPS) : f = zeroPS := by
  rw [Phi_eq_iff, Phi_mul, Phi_t, Phi_zero] at h
  apply Phi_inj
  rw [Phi_zero]
  exact (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero

theorem part1 [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] :
      ((∀ f g, isPoly f → isPoly g → mulPS f g = zeroPS → f = zeroPS ∨ g = (zeroPS : ℕ → K × K)) ∧
       (∀ f : ℕ → K × K, isPoly f → ∃ a1 a0, inA a1 ∧ inA a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inA (tPS : ℕ → K × K) ∧ tPS ≠ (zeroPS : ℕ → K × K) ∧
          ∀ f : ℕ → K × K, isPoly f → inA (mulPS tPS f)) ∧
       (∀ f : ℕ → K × K, inA f → ¬ inM f → ∃ g h, inA g ∧ inM h ∧ addPS (mulPS f g) h = onePS) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g, isPoly f → isPoly g → P f → P g → P (addPS f g)) →
          (∀ f g, isPoly f → isPoly g → P g → P (mulPS f g)) →
          (∀ f, inA f → (P f ↔ inM f)) →
          ∀ f, isPoly f → (P f ↔ inM f))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g _ _ h
    rw [Phi_eq_iff, Phi_mul, Phi_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · left; apply Phi_inj; rw [h, Phi_zero]
    · right; apply Phi_inj; rw [h, Phi_zero]
  · intro f hf
    refine ⟨_, _, ⟨isPoly_neg (isPoly_add hf (isPoly_conj hf)), integ_a1 f⟩,
      ⟨isPoly_mul hf (isPoly_conj hf), integ_a0 f⟩, integ f⟩
  · refine ⟨⟨isPoly_t, by simp [tPS, zeroL]⟩, ?_, ?_⟩
    · intro h; have := congrFun h 1; simp [tPS, zeroPS] at this; exact one_ne_zeroL this
    · intro f hf
      exact ⟨isPoly_mul isPoly_t hf, by rw [tPS_mul_zero]; rfl⟩
  · rintro f ⟨hfp, hf2⟩ hnM
    have h0 : f 0 ≠ zeroL := fun h => hnM ⟨hfp, h⟩
    have ha : (f 0).1 ≠ 0 := by
      intro ha; apply h0; ext
      · exact ha
      · exact hf2
    refine ⟨constPS ((f 0).1⁻¹, 0), addPS onePS (negPS (mulPS f (constPS ((f 0).1⁻¹, 0)))),
      ⟨isPoly_const _, by simp [constPS]⟩,
      ⟨isPoly_add isPoly_one (isPoly_neg (isPoly_mul hfp (isPoly_const _))), ?_⟩, ?_⟩
    · simp only [addPS, negPS, mulPS_zero_val, constPS, onePS, if_true]
      simp [mulL, oneL, negL, addL, zeroL, hf2, ha]
    · apply Phi_inj
      simp only [Phi_add, Phi_mul, Phi_neg, Phi_one]
      ring
  · intro P hadd hmul hA f hf
    constructor
    · intro hP
      by_contra hnM
      have h0 : f 0 ≠ zeroL := fun h => hnM ⟨hf, h⟩
      set c := f 0 with hc
      have hgp : isPoly (addPS f (negPS (constPS c))) := isPoly_add hf (isPoly_neg (isPoly_const c))
      have hg0 : addPS f (negPS (constPS c)) 0 = zeroL := by
        simp [addPS, negPS, constPS, addL, negL, zeroL, ← hc]
      have hPg : P (addPS f (negPS (constPS c))) :=
        (hA _ ⟨hgp, by rw [hg0]; rfl⟩).mpr ⟨hgp, hg0⟩
      have hg' := hmul (constPS (negL oneL)) _ (isPoly_const _) hgp hPg
      have hs := hadd f _ hf (isPoly_mul (isPoly_const _) hgp) hP hg'
      have hu := hmul (constPS (fromL (toL c)⁻¹)) _ (isPoly_const _)
        (isPoly_add hf (isPoly_mul (isPoly_const _) hgp)) hs
      have heq : mulPS (constPS (fromL (toL c)⁻¹))
          (addPS f (mulPS (constPS (negL oneL)) (addPS f (negPS (constPS c))))) = onePS := by
        apply Phi_inj
        simp only [Phi_add, Phi_mul, Phi_neg, Phi_one, Phi_const, toL_fromL, toL_neg, toL_one,
          map_neg, map_one]
        have hx : toL c ≠ 0 := toL_ne_zero h0
        have : PowerSeries.C (toL c)⁻¹ * PowerSeries.C (toL c) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hx, map_one]
        linear_combination this
      rw [heq] at hu
      have := ((hA onePS ⟨isPoly_one, by simp [onePS, oneL]⟩).mp hu).2
      simp [onePS] at this
      exact one_ne_zeroL this
    · intro hM
      exact (hA f ⟨hf, by rw [hM.2]; rfl⟩).mpr hM

theorem part2 [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] :
      ((∀ f : ℕ → K × K, inAhat f → ¬ inMhat f → ∃ g, inAhat g ∧ mulPS f g = onePS) ∧
       (∀ f : ℕ → K × K, ∃ a1 a0, inAhat a1 ∧ inAhat a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inAhat (tPS : ℕ → K × K) ∧ (∀ f : ℕ → K × K, mulPS tPS f = zeroPS → f = zeroPS) ∧
          ∀ f : ℕ → K × K, inAhat (mulPS tPS f)) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g, P f → P g → P (addPS f g)) →
          (∀ f g, P g → P (mulPS f g)) →
          (∀ f, inAhat f → (P f ↔ inMhat f)) →
          ∀ f, P f ↔ inMhat f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf hn
    exact ⟨invPS f, invPS_real f hf hn, mul_invPS f hn⟩
  · intro f
    exact ⟨_, _, integ_a1 f, integ_a0 f, integ f⟩
  · refine ⟨by simp [inAhat, tPS, zeroL], fun f h => t_nzd h, fun f => ?_⟩
    show (mulPS tPS f 0).2 = 0
    rw [tPS_mul_zero]; rfl
  · intro P hadd hmul hA f
    constructor
    · intro hP
      by_contra hn
      have h1 := hmul (invPS f) f hP
      rw [invPS_mul f hn] at h1
      have := (hA onePS (by simp [inAhat, onePS, oneL])).mp h1
      exact one_ne_zeroL this
    · intro hM
      exact (hA f (by unfold inMhat at hM; unfold inAhat; rw [hM]; rfl)).mpr hM


abbrev PP (K : Type) [Field K] := (ℕ → K × K) × (ℕ → K × K)

theorem part3 [Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r)] (h2 : (1 : K) + 1 ≠ 0) :
      -- Part 3: Strict Henselization completion A_sh_hat inside L[[t]] x L[[t]] breaks bijection
      -- (a) Separable splitting L[T]/(T^2 + 1) ~= L x L via (a, b) |-> (a + b*i, a - b*i)
      ((∃ invSplit : (K × K) × (K × K) → (K × K) × (K × K),
          let split : (K × K) × (K × K) → (K × K) × (K × K) := fun z =>
            (addL z.1 (mulL z.2 iL), addL z.1 (negL (mulL z.2 iL)))
          (∀ z, invSplit (split z) = z) ∧
          (∀ w, split (invSplit w) = w) ∧
          (∀ z1 z2,
            let mulLT : (K × K) × (K × K) → (K × K) × (K × K) → (K × K) × (K × K) :=
              fun u v => (addL (mulL u.1 v.1) (negL (mulL u.2 v.2)),
                          addL (mulL u.1 v.2) (mulL u.2 v.1))
            split (mulLT z1 z2) =
              (mulL (split z1).1 (split z2).1, mulL (split z1).2 (split z2).2))) ∧
       -- (b) A_sh_hat is local, L[[t]] x L[[t]] is integral over A_sh_hat and in Frac(A_sh_hat)
       (∀ p : PP K, inAsh p → ¬ inMsh p → ∃ q : PP K, inAsh q ∧ mulP p q = oneP) ∧
       (∀ p : PP K, ∃ a1 a0 : PP K, inAsh a1 ∧ inAsh a0 ∧
          addP (mulP p p) (addP (mulP a1 p) a0) = zeroP) ∧
       (inAsh ((tPS, tPS) : PP K) ∧ (∀ p : PP K, mulP ((tPS, tPS) : PP K) p = zeroP → p = zeroP) ∧
          ∀ p : PP K, inAsh (mulP ((tPS, tPS) : PP K) p)) ∧
       -- (c) M_1 and M_2 are two distinct maximal ideals lying over m_sh
       (∀ p : PP K, inAsh p → (inM1 p ↔ inMsh p)) ∧
       (∀ p : PP K, ¬ inM1 p → ∃ q r : PP K, inM1 r ∧ addP (mulP p q) r = oneP) ∧
       (∀ p : PP K, inAsh p → (inM2 p ↔ inMsh p)) ∧
       (∀ p : PP K, ¬ inM2 p → ∃ q r : PP K, inM2 r ∧ addP (mulP p q) r = oneP) ∧
       (∃ p : PP K, inM1 p ∧ ¬ inM2 p) ∧
       -- (d) Every prime ideal of L[[t]] x L[[t]] lying over m_sh is M_1 or M_2
       (∀ P : ((Nat → K × K) × (Nat → K × K)) → Prop,
          (∀ p q : PP K, P p → P q → P (addP p q)) →
          (∀ p q : PP K, P q → P (mulP p q)) →
          (∀ p q : PP K, P (mulP p q) → P p ∨ P q) →
          (∀ p : PP K, inAsh p → (P p ↔ inMsh p)) →
          (∀ p : PP K, P p ↔ inM1 p) ∨ (∀ p : PP K, P p ↔ inM2 p)) ∧
       -- (e) No surjection (hence no bijection) from the 1-point fiber eta^{-1}(m)
       --     onto the 2-point strict-Henselian fiber {M_1, M_2}
       (¬ ∃ φ : ((Nat → K × K) → Prop) → (((Nat → K × K) × (Nat → K × K)) → Prop),
          (∀ Q : ((Nat → K × K) × (Nat → K × K)) → Prop,
            ((∀ p : PP K, Q p ↔ inM1 p) ∨ (∀ p : PP K, Q p ↔ inM2 p)) →
            ∃ P : (Nat → K × K) → Prop,
              (∀ f : ℕ → K × K, isPoly f → (P f ↔ inM f)) ∧
              (∀ f : ℕ → K × K, P f → isPoly f) ∧
              (∀ p : PP K, φ P p ↔ Q p)))) := by
  have h2' : (2 : K) ≠ 0 := by rw [← one_add_one_eq_two]; exact h2
  have hinv0 : ∀ f : ℕ → K × K, f 0 ≠ zeroL → mulPS f (invPS f) = onePS := mul_invPS
  have addz : ∀ f : ℕ → K × K, addPS f zeroPS = f := fun f => Phi_inj (by simp)
  have zadd : ∀ f : ℕ → K × K, addPS zeroPS f = f := fun f => Phi_inj (by simp)
  have mulz : ∀ f : ℕ → K × K, mulPS f zeroPS = zeroPS := fun f => Phi_inj (by simp)
  have zmul : ∀ f : ℕ → K × K, mulPS zeroPS f = zeroPS := fun f => Phi_inj (by simp)
  have mulo : ∀ f : ℕ → K × K, mulPS f onePS = f := fun f => Phi_inj (by simp)
  have one0 : (onePS : ℕ → K × K) 0 = oneL := rfl
  have zero0 : (zeroPS : ℕ → K × K) 0 = zeroL := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun w => (((w.1.1 + w.2.1) / 2, (w.1.2 + w.2.2) / 2),
      ((w.1.2 - w.2.2) / 2, (w.2.1 - w.1.1) / 2)), ?_⟩
    intro split
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
      simp only [split, addL, mulL, negL, iL, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
      simp only [split, addL, mulL, negL, iL, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩
      intro mulLT
      simp only [split, mulLT, addL, mulL, negL, iL, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · rintro ⟨f, g⟩ hA hM
    simp only [inAsh, inMsh] at hA hM
    have hf : f 0 ≠ zeroL := fun h => hM ⟨h, hA ▸ h⟩
    have hg : g 0 ≠ zeroL := fun h => hM ⟨hA.symm ▸ h, h⟩
    refine ⟨(invPS f, invPS g), ?_, ?_⟩
    · show invPS f 0 = invPS g 0
      rw [invPS_zero, invPS_zero, hA]
    · show (mulPS f (invPS f), mulPS g (invPS g)) = (onePS, onePS)
      rw [mul_invPS f hf, mul_invPS g hg]
  · rintro ⟨f, g⟩
    refine ⟨(negPS (addPS f g), negPS (addPS f g)), (mulPS f g, mulPS f g), rfl, rfl, ?_⟩
    show (addPS (mulPS f f) (addPS (mulPS (negPS (addPS f g)) f) (mulPS f g)),
      addPS (mulPS g g) (addPS (mulPS (negPS (addPS f g)) g) (mulPS f g))) = (zeroPS, zeroPS)
    simp only [Prod.mk.injEq]
    constructor <;> apply Phi_inj <;> simp only [Phi_add, Phi_mul, Phi_neg, Phi_zero] <;> ring
  · refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨f, g⟩ h
      simp only [mulP, zeroP, Prod.mk.injEq] at h ⊢
      exact ⟨t_nzd h.1, t_nzd h.2⟩
    · rintro ⟨f, g⟩
      show mulPS tPS f 0 = mulPS tPS g 0
      rw [tPS_mul_zero, tPS_mul_zero]
  · rintro ⟨f, g⟩ h
    simp only [inAsh, inM1, inMsh] at h ⊢
    exact ⟨fun h1 => ⟨h1, h ▸ h1⟩, fun h1 => h1.1⟩
  · rintro ⟨f, g⟩ h
    simp only [inM1] at h
    refine ⟨(invPS f, zeroPS), (zeroPS, onePS), rfl, ?_⟩
    show (addPS (mulPS f (invPS f)) zeroPS, addPS (mulPS g zeroPS) onePS) = (onePS, onePS)
    rw [mul_invPS f h, addz, mulz, zadd]
  · rintro ⟨f, g⟩ h
    simp only [inAsh, inM2, inMsh] at h ⊢
    exact ⟨fun h1 => ⟨h.symm ▸ h1, h1⟩, fun h1 => h1.2⟩
  · rintro ⟨f, g⟩ h
    simp only [inM2] at h
    refine ⟨(zeroPS, invPS g), (onePS, zeroPS), rfl, ?_⟩
    show (addPS (mulPS f zeroPS) onePS, addPS (mulPS g (invPS g)) zeroPS) = (onePS, onePS)
    rw [mul_invPS g h, addz, mulz, zadd]
  · refine ⟨(zeroPS, onePS), rfl, ?_⟩
    show ¬ (onePS : ℕ → K × K) 0 = zeroL
    exact one_ne_zeroL
  · intro P hadd hmul hprime hA
    have hP0 : P zeroP := (hA zeroP rfl).mpr ⟨rfl, rfl⟩
    have hoP : ¬ P oneP := fun h => one_ne_zeroL ((hA oneP rfl).mp h).1
    have he : mulP ((onePS, zeroPS) : PP K) (zeroPS, onePS) = zeroP := by
      show (mulPS onePS zeroPS, mulPS zeroPS onePS) = (zeroPS, zeroPS)
      rw [mulz, zmul]
    rcases hprime _ _ (he ▸ hP0) with h1 | h2
    · right
      intro p
      obtain ⟨f, g⟩ := p
      constructor
      · intro hp
        by_contra hn
        have hm := hmul (zeroPS, invPS g) _ hp
        have : mulP ((zeroPS, invPS g) : PP K) (f, g) = (zeroPS, onePS) := by
          show (mulPS zeroPS f, mulPS (invPS g) g) = (zeroPS, onePS)
          rw [zmul, invPS_mul g hn]
        rw [this] at hm
        have := hadd _ _ h1 hm
        have e : addP ((onePS, zeroPS) : PP K) (zeroPS, onePS) = oneP := by
          show (addPS onePS zeroPS, addPS zeroPS onePS) = (onePS, onePS)
          rw [addz, zadd]
        rw [e] at this
        exact hoP this
      · intro hg
        simp only [inM2] at hg
        have ha : P (zeroPS, g) := (hA (zeroPS, g) hg.symm).mpr ⟨rfl, hg⟩
        have hb : P (f, zeroPS) := by
          have := hmul (f, zeroPS) _ h1
          have e : mulP ((f, zeroPS) : PP K) (onePS, zeroPS) = (f, zeroPS) := by
            show (mulPS f onePS, mulPS zeroPS zeroPS) = (f, zeroPS)
            rw [mulo, zmul]
          rwa [e] at this
        have := hadd _ _ hb ha
        have e : addP ((f, zeroPS) : PP K) (zeroPS, g) = (f, g) := by
          show (addPS f zeroPS, addPS zeroPS g) = (f, g)
          rw [addz, zadd]
        rwa [e] at this
    · left
      intro p
      obtain ⟨f, g⟩ := p
      constructor
      · intro hp
        by_contra hn
        have hm := hmul (invPS f, zeroPS) _ hp
        have : mulP ((invPS f, zeroPS) : PP K) (f, g) = (onePS, zeroPS) := by
          show (mulPS (invPS f) f, mulPS zeroPS g) = (onePS, zeroPS)
          rw [zmul, invPS_mul f hn]
        rw [this] at hm
        have := hadd _ _ hm h2
        have e : addP ((onePS, zeroPS) : PP K) (zeroPS, onePS) = oneP := by
          show (addPS onePS zeroPS, addPS zeroPS onePS) = (onePS, onePS)
          rw [addz, zadd]
        rw [e] at this
        exact hoP this
      · intro hf
        simp only [inM1] at hf
        have ha : P (f, zeroPS) := (hA (f, zeroPS) hf).mpr ⟨hf, rfl⟩
        have hb : P (zeroPS, g) := by
          have := hmul (zeroPS, g) _ h2
          have e : mulP ((zeroPS, g) : PP K) (zeroPS, onePS) = (zeroPS, g) := by
            show (mulPS zeroPS zeroPS, mulPS g onePS) = (zeroPS, g)
            rw [mulo, zmul]
          rwa [e] at this
        have := hadd _ _ ha hb
        have e : addP ((f, zeroPS) : PP K) (zeroPS, g) = (f, g) := by
          show (addPS f zeroPS, addPS zeroPS g) = (f, g)
          rw [addz, zadd]
        rwa [e] at this
  · rintro ⟨φ, hφ⟩
    obtain ⟨P1, hP1a, hP1b, hP1c⟩ := hφ inM1 (Or.inl fun _ => Iff.rfl)
    obtain ⟨P2, hP2a, hP2b, hP2c⟩ := hφ inM2 (Or.inr fun _ => Iff.rfl)
    have hP : P1 = P2 := by
      funext f
      apply propext
      constructor
      · intro h; exact (hP2a f (hP1b f h)).mpr ((hP1a f (hP1b f h)).mp h)
      · intro h; exact (hP1a f (hP2b f h)).mpr ((hP2a f (hP2b f h)).mp h)
    have h1 := (hP1c (zeroPS, onePS)).mpr rfl
    rw [hP] at h1
    exact one_ne_zeroL ((hP2c _).mp h1)

theorem gen (h2 : (1 : K) + 1 ≠ 0) (hc : ∀ c : K, c * c + 1 ≠ 0) :
      -- Part 1: Normalization A~ = L[t] of A = K + t*L[t] has unique prime (t) over m
      ((∀ f g : ℕ → K × K, isPoly f → isPoly g → mulPS f g = zeroPS → f = zeroPS ∨ g = zeroPS) ∧
       (∀ f : ℕ → K × K, isPoly f → ∃ a1 a0, inA a1 ∧ inA a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inA (tPS : ℕ → K × K) ∧ (tPS : ℕ → K × K) ≠ zeroPS ∧ ∀ f : ℕ → K × K, isPoly f → inA (mulPS tPS f)) ∧
       (∀ f : ℕ → K × K, inA f → ¬ inM f → ∃ g h, inA g ∧ inM h ∧ addPS (mulPS f g) h = onePS) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g : ℕ → K × K, isPoly f → isPoly g → P f → P g → P (addPS f g)) →
          (∀ f g : ℕ → K × K, isPoly f → isPoly g → P g → P (mulPS f g)) →
          (∀ f : ℕ → K × K, inA f → (P f ↔ inM f)) →
          ∀ f : ℕ → K × K, isPoly f → (P f ↔ inM f))) ∧
      -- Part 2: Completion A_hat = K + t*L[[t]] inside A_hat~ = L[[t]] preserves bijection
      ((∀ f : ℕ → K × K, inAhat f → ¬ inMhat f → ∃ g, inAhat g ∧ mulPS f g = onePS) ∧
       (∀ f : ℕ → K × K, ∃ a1 a0, inAhat a1 ∧ inAhat a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inAhat (tPS : ℕ → K × K) ∧ (∀ f : ℕ → K × K, mulPS tPS f = zeroPS → f = zeroPS) ∧
          ∀ f : ℕ → K × K, inAhat (mulPS tPS f)) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g : ℕ → K × K, P f → P g → P (addPS f g)) →
          (∀ f g : ℕ → K × K, P g → P (mulPS f g)) →
          (∀ f : ℕ → K × K, inAhat f → (P f ↔ inMhat f)) →
          ∀ f : ℕ → K × K, P f ↔ inMhat f)) ∧
      -- Part 3: Strict Henselization completion A_sh_hat inside L[[t]] x L[[t]] breaks bijection
      -- (a) Separable splitting L[T]/(T^2 + 1) ~= L x L via (a, b) |-> (a + b*i, a - b*i)
      ((∃ invSplit : (K × K) × (K × K) → (K × K) × (K × K),
          let split : (K × K) × (K × K) → (K × K) × (K × K) := fun z =>
            (addL z.1 (mulL z.2 iL), addL z.1 (negL (mulL z.2 iL)))
          (∀ z, invSplit (split z) = z) ∧
          (∀ w, split (invSplit w) = w) ∧
          (∀ z1 z2,
            let mulLT : (K × K) × (K × K) → (K × K) × (K × K) → (K × K) × (K × K) :=
              fun u v => (addL (mulL u.1 v.1) (negL (mulL u.2 v.2)),
                          addL (mulL u.1 v.2) (mulL u.2 v.1))
            split (mulLT z1 z2) =
              (mulL (split z1).1 (split z2).1, mulL (split z1).2 (split z2).2))) ∧
       -- (b) A_sh_hat is local, L[[t]] x L[[t]] is integral over A_sh_hat and in Frac(A_sh_hat)
       (∀ p : PP K, inAsh p → ¬ inMsh p → ∃ q : PP K, inAsh q ∧ mulP p q = oneP) ∧
       (∀ p : PP K, ∃ a1 a0 : PP K, inAsh a1 ∧ inAsh a0 ∧
          addP (mulP p p) (addP (mulP a1 p) a0) = zeroP) ∧
       (inAsh ((tPS, tPS) : PP K) ∧ (∀ p : PP K, mulP ((tPS, tPS) : PP K) p = zeroP → p = zeroP) ∧
          ∀ p : PP K, inAsh (mulP ((tPS, tPS) : PP K) p)) ∧
       -- (c) M_1 and M_2 are two distinct maximal ideals lying over m_sh
       (∀ p : PP K, inAsh p → (inM1 p ↔ inMsh p)) ∧
       (∀ p : PP K, ¬ inM1 p → ∃ q r : PP K, inM1 r ∧ addP (mulP p q) r = oneP) ∧
       (∀ p : PP K, inAsh p → (inM2 p ↔ inMsh p)) ∧
       (∀ p : PP K, ¬ inM2 p → ∃ q r : PP K, inM2 r ∧ addP (mulP p q) r = oneP) ∧
       (∃ p : PP K, inM1 p ∧ ¬ inM2 p) ∧
       -- (d) Every prime ideal of L[[t]] x L[[t]] lying over m_sh is M_1 or M_2
       (∀ P : ((Nat → K × K) × (Nat → K × K)) → Prop,
          (∀ p q : PP K, P p → P q → P (addP p q)) →
          (∀ p q : PP K, P q → P (mulP p q)) →
          (∀ p q : PP K, P (mulP p q) → P p ∨ P q) →
          (∀ p : PP K, inAsh p → (P p ↔ inMsh p)) →
          (∀ p : PP K, P p ↔ inM1 p) ∨ (∀ p : PP K, P p ↔ inM2 p)) ∧
       -- (e) No surjection (hence no bijection) from the 1-point fiber eta^{-1}(m)
       --     onto the 2-point strict-Henselian fiber {M_1, M_2}
       (¬ ∃ φ : ((Nat → K × K) → Prop) → (((Nat → K × K) × (Nat → K × K)) → Prop),
          (∀ Q : ((Nat → K × K) × (Nat → K × K)) → Prop,
            ((∀ p : PP K, Q p ↔ inM1 p) ∨ (∀ p : PP K, Q p ↔ inM2 p)) →
            ∃ P : (Nat → K × K) → Prop,
              (∀ f : ℕ → K × K, isPoly f → (P f ↔ inM f)) ∧
              (∀ f : ℕ → K × K, P f → isPoly f) ∧
              (∀ p : PP K, φ P p ↔ Q p)))) := by
  have : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => hc r (by rw [sq] at h; rw [h]; ring)⟩
  exact ⟨part1, part2, part3 h2⟩

end OMA.X345

theorem x345_zero_mul (K : Type) (zero one : K) (add mul : K → K → K) (neg : K → K)
    (h1 : ∀ x y z, add (add x y) z = add x (add y z))
    (h3 : ∀ x, add zero x = x)
    (h4 : ∀ x, add (neg x) x = zero)
    (h6 : ∀ x y, mul x y = mul y x)
    (h8 : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) (x : K) :
    mul x zero = zero := by
  have e : mul x zero = add (mul x zero) (mul x zero) := by
    rw [← h8, h3]
  have : add (neg (mul x zero)) (mul x zero) =
      add (neg (mul x zero)) (add (mul x zero) (mul x zero)) := by rw [← e]
  rw [← h1, h4, h3] at this
  exact this.symm

noncomputable def x345Ring (K : Type) (zero one : K) (add mul : K → K → K) (neg : K → K)
    (h1 : ∀ x y z, add (add x y) z = add x (add y z))
    (h2 : ∀ x y, add x y = add y x)
    (h3 : ∀ x, add zero x = x)
    (h4 : ∀ x, add (neg x) x = zero)
    (h5 : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (h6 : ∀ x y, mul x y = mul y x)
    (h7 : ∀ x, mul one x = x)
    (h8 : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) : CommRing K where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  add_assoc := h1
  zero_add := h3
  add_zero := fun x => by show add x zero = x; rw [h2]; exact h3 x
  add_comm := h2
  neg_add_cancel := h4
  mul_assoc := h5
  one_mul := h7
  mul_one := fun x => by show mul x one = x; rw [h6]; exact h7 x
  mul_comm := h6
  left_distrib := h8
  right_distrib := fun x y z => by
    show mul (add x y) z = add (mul x z) (mul y z)
    rw [h6, h8, h6 z x, h6 z y]
  zero_mul := fun x => by
    show mul zero x = zero
    rw [h6]; exact x345_zero_mul K zero one add mul neg h1 h3 h4 h6 h8 x
  mul_zero := fun x => x345_zero_mul K zero one add mul neg h1 h3 h4 h6 h8 x
  nsmul := @nsmulRec K ⟨zero⟩ ⟨add⟩
  zsmul := @zsmulRec K ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec K ⟨zero⟩ ⟨add⟩)

theorem OMA.solution : type_of% @OMA.S_mo_345365.main := by
  refine ⟨?_, ?_⟩
  · intro K zero one add mul neg inv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    letI R : CommRing K := x345Ring K zero one add mul neg h1 h2 h3 h4 h5 h6 h7 h8
    have hne : one ≠ zero := by
      intro h; apply h10; rw [h, h3]
    have hF : IsField K :=
      { exists_pair_ne := ⟨one, zero, hne⟩
        mul_comm := h6
        mul_inv_cancel := fun {a} ha => ⟨inv a, by
          show mul a (inv a) = one
          rw [h6]; exact h9 a ha⟩ }
    letI F : Field K := hF.toField
    exact OMA.X345.gen (K := K) h10 h11
  · refine ⟨ZMod 3, 0, 1, (· + ·), (· * ·), Neg.neg, fun x => x, add_assoc, add_comm, zero_add,
      neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add, ?_, ?_, ?_⟩ <;> decide
