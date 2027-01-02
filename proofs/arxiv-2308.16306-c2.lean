import OMAStatements.S_arxiv_2308_16306_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2308_16306_c2

namespace Oscillator

variable {k : Type} [Field k] (q : k)

def N (x : ℤ) := (q ^ x - q ^ (-x)) / (q - q⁻¹)

lemma n0 : N q 0 = 0 := by simp [N]

lemma n1 (h : q - q⁻¹ ≠ 0) : N q 1 = 1 := by simp [N, div_self h]

lemma nstep (h : q ≠ 0) (x : ℤ) :
    N q (x+1) + N q (x-1) = (q + q⁻¹) * N q x := by
  unfold N
  rw [show -(x+1) = -x - 1 by omega, show -(x-1) = -x + 1 by omega]
  simp only [zpow_add₀ h, zpow_sub₀ h, zpow_one, div_eq_mul_inv]
  ring

lemma nstep' (h : q ≠ 0) (x : ℤ) :
    N q (x+1+1) + N q x = (q + q⁻¹) * N q (x+1) := by
  simpa using nstep q h (x+1)

lemma ndiff (h : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (x y : ℤ) :
    N q x * N q (y+1) - N q y * N q (x+1) = N q (x-y) := by
  unfold N
  rw [show -(x-y) = y-x by omega]
  simp only [neg_add, zpow_add₀ h, zpow_sub₀ h, zpow_neg, zpow_one]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hd hd) hd]
  field_simp
  ring

def op (u : Wt → k) (f : Wt → Wt) : Act k where
  toFun v w := u w * v (f w)
  map_add' := by intro v w; funext a; simp [mul_add]
  map_smul' := by intro c v; funext a; simp [mul_left_comm]

lemma oa (u : Wt → k) (f : Wt → Wt) (v : Wt → k) (w : Wt) :
    op u f v w = u w * v (f w) := rfl

def tor (m n : ℤ) : Act k :=
  op (fun ⟨x,y,z⟩ => q ^ (m*(x-y)+n*(y-z))) id

def ep : Act k := op (fun w => N q w.1) (fun ⟨x,y,z⟩ => (x-1,y+1,z))
def em : Act k := op (fun w => N q w.2.1) (fun ⟨x,y,z⟩ => (x,y-1,z+1))
def fp : Act k := op (fun w => N q w.2.1) (fun ⟨x,y,z⟩ => (x+1,y-1,z))
def fm : Act k := op (fun w => N q w.2.2) (fun ⟨x,y,z⟩ => (x,y+1,z-1))

lemma ext (u v : Act k) (h : ∀ f x y z, u f (x,y,z) = v f (x,y,z)) : u = v :=
  LinearMap.ext fun f => funext fun ⟨x,y,z⟩ => h f x y z

lemma move (h : q ≠ 0) {a b c : ℤ} (u v : k) (e : a = b + c) :
    q ^ a * (u*v) = q ^ b * (u*(q ^ c * v)) := by
  rw [e, zpow_add₀ h]
  ring

lemma comm (h : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (x y : ℤ) (a : k) :
    N q x * (N q (y+1)*a) - N q y * (N q (x+1)*a) =
      (q - q⁻¹)⁻¹ * (q ^ (x-y)*a - q ^ (-(x-y))*a) := by
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, ndiff q h hd]
  unfold N
  ring

def model (h : q ≠ 0) (hd : q - q⁻¹ ≠ 0) : DJ q where
  T := tor q
  ep := ep q
  em := em q
  fp := fp q
  fm := fm q
  unit := by
    apply ext; intro f x y z
    simp [tor, oa]
  prod := by
    intro a b c d; apply ext; intro f x y z
    simp only [Module.End.mul_apply, tor, oa, id_eq]
    rw [← mul_assoc, ← zpow_add₀ h]
    congr 2
    ring
  tep := by
    intro a b
    apply ext; intro f x y z
    simp [tor, ep, oa]
    apply move q h; ring
  tem := by
    intro a b
    apply ext; intro f x y z
    simp [tor, em, oa]
    apply move q h; ring
  tfp := by
    intro a b
    apply ext; intro f x y z
    simp [tor, fp, oa]
    apply move q h; ring
  tfm := by
    intro a b
    apply ext; intro f x y z
    simp [tor, fm, oa]
    apply move q h; ring
  diagp := by
    apply ext; intro f x y z
    simp [tor, ep, fp, oa]
    simpa using comm q h hd x y (f (x,y,z))
  diagm := by
    apply ext; intro f x y z
    simp [tor, em, fm, oa]
    simpa using comm q h hd y z (f (x,y,z))
  offp := by
    apply ext; intro f x y z
    simp [ep, fm, oa]
    <;> ring
  offm := by
    apply ext; intro f x y z
    simp [em, fp, oa]
    <;> ring
  sep := by
    unfold Serre
    apply ext; intro f x y z
    simp [ep, em, oa]
    rw [eq_sub_of_add_eq (nstep' q h y)]
    ring
  sem := by
    unfold Serre
    apply ext; intro f x y z
    simp [ep, em, oa]
    rw [eq_sub_of_add_eq (nstep q h y)]
    ring
  sfp := by
    unfold Serre
    apply ext; intro f x y z
    simp [fp, fm, oa]
    rw [eq_sub_of_add_eq (nstep q h y)]
    ring
  sfm := by
    unfold Serre
    apply ext; intro f x y z
    simp [fp, fm, oa]
    rw [eq_sub_of_add_eq (nstep' q h y)]
    ring

variable {q} (h : q ≠ 0) (hd : q - q⁻¹ ≠ 0)

def Vanish (f : Wt → k) : Prop := ∀ x z : ℤ, f (x,0,z) = 0

lemma revP (v : Wt → k) : Vanish ((em q * ep q : Act k) v) := by
  intro x z
  simp [em, oa, n0]

lemma revF (v : Wt → k) : Vanish ((fp q * fm q : Act k) v) := by
  intro x z
  simp [fp, oa, n0]

lemma keep {u : Act k} (hu : Inside (model q h hd) u) :
    ∀ v, Vanish v → Vanish (u v) := by
  induction hu with
  | tor m n =>
    intro v hv x z
    simp [model, tor, oa, hv x z]
  | pos =>
    intro v hv x z
    simp [model, em, ep, oa, hv (x-1) (z+1)]
  | neg =>
    intro v hv x z
    simp [model, fm, fp, oa, hv (x+1) (z-1)]
  | posRev => exact fun v _ => revP v
  | negRev => exact fun v _ => revF v
  | add _ _ hi hj =>
    intro v hv x z
    simp [hi v hv x z, hj v hv x z]
  | scale c _ hi =>
    intro v hv x z
    simp [hi v hv x z]
  | mul _ _ hi hj =>
    intro v hv
    exact hi _ (hj v hv)

lemma kills {u : Act k} (hu : InJ (model q h hd) u) :
    ∀ v, Vanish (u v) := by
  induction hu with
  | pos => exact revP
  | neg => exact revF
  | add _ _ hi hj =>
    intro v x z
    simp [hi v x z, hj v x z]
  | scale c _ hi =>
    intro v x z
    simp [hi v x z]
  | left hx _ hi => exact fun v => keep h hd hx _ (hi v)
  | right _ _ hi => exact fun v => hi _

lemma posA (s : k) (v : Wt → k) (x z : ℤ) :
    pos (model q h hd) s v (x,0,z) = N q x * v (x-1,0,z+1) := by
  simp [pos, model, ep, em, oa, n0, n1 q hd]

lemma negA (t : k) (v : Wt → k) (x z : ℤ) :
    neg (model q h hd) t v (x,0,z) = N q z * v (x+1,0,z-1) := by
  simp [neg, model, fp, fm, oa, n0, n1 q hd]

def fall (q : k) (x : ℤ) : ℕ → k
  | 0 => 1
  | a+1 => N q x * fall q (x-1) a

lemma fallZero {x : ℤ} {a : ℕ} (hx : 0 ≤ x) (ha : x < a) :
    fall q x a = 0 := by
  induction a generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases e : x = 0
    · simp [e, fall, n0]
    · rw [fall, ih (by omega) (by omega), mul_zero]

include hd in
lemma fallNZ (hi : Function.Injective fun i : ℤ => q ^ i) {x : ℤ} {a : ℕ}
    (ha : (a : ℤ) ≤ x) : fall q x a ≠ 0 := by
  induction a generalizing x with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [fall]
    refine mul_ne_zero (div_ne_zero (sub_ne_zero.mpr fun e => ?_) hd) (ih (by omega))
    have := hi e
    omega

lemma posPow (s : k) (v : Wt → k) (x z : ℤ) (a : ℕ) :
    ((pos (model q h hd) s)^a : Act k) v (x,0,z) =
      fall q x a * v (x-a,0,z+a) := by
  induction a generalizing x z with
  | zero => simp [fall]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, posA, ih, fall, mul_assoc,
      show x-1-n = x-(↑(n+1 : ℕ) : ℤ) by omega, show z+1+n = z+(↑(n+1 : ℕ) : ℤ) by omega]

lemma negPow (t : k) (v : Wt → k) (x z : ℤ) (b : ℕ) :
    ((neg (model q h hd) t)^b : Act k) v (x,0,z) =
      fall q z b * v (x+b,0,z-b) := by
  induction b generalizing x z with
  | zero => simp [fall]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, negA, ih, fall, mul_assoc,
      show x+1+n = x+(↑(n+1 : ℕ) : ℤ) by omega, show z-1-n = z-(↑(n+1 : ℕ) : ℤ) by omega]

lemma torA (v : Wt → k) (x z m : ℤ) :
    (model q h hd).T m m v (x,0,z) = q ^ (m * (x-z)) * v (x,0,z) := by
  change q ^ (m*(x-0)+m*(0-z)) * v (x,0,z) = _
  rw [show m*(x-0)+m*(0-z) = m*(x-z) by ring]

lemma torPow (v : Wt → k) (x z : ℤ) (n : ℕ) :
    ((model q h hd).T 1 1 ^ n : Act k) v (x,0,z) = (q ^ (x-z)) ^ n * v (x,0,z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, torA, one_mul, ih, pow_succ', mul_assoc]

lemma polyA (p : Polynomial k) (v : Wt → k) (x z : ℤ) :
    p.eval₂ (algebraMap k (Act k)) ((model q h hd).T 1 1) v (x,0,z) =
      p.eval (q ^ (x-z)) * v (x,0,z) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs => simp [Polynomial.eval₂_add, hr, hs, add_mul]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, torPow, mul_assoc]

lemma word (s t : k) (m : ℤ) (p : Polynomial k) (a b : ℕ) (v : Wt → k) (x z : ℤ) :
    image (model q h hd) s t m p a b v (x,0,z) =
      q ^ (m * (x-z)) * (p.eval (q ^ (x-z)) *
        (fall q x a * (fall q (z+a) b * v (x-a+b,0,z+a-b)))) := by
  unfold image
  simp only [Module.End.mul_apply, torA, polyA, posPow, negPow]

end Oscillator

open Oscillator

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306_c2.main := by
  intro k inst q h hi
  have hd : q - q⁻¹ ≠ 0 := by
    refine sub_ne_zero.mpr fun e => ?_
    have : (1 : ℤ) = -1 := hi (by simpa using e)
    omega
  refine ⟨model q h hd, ?_⟩
  rintro s t m S p hJ ⟨a,b⟩ hu
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    apply Polynomial.eq_of_infinite_eval_eq
    let r : ℕ → k := fun n => q ^ ((a : ℤ) - ((b : ℤ) + n))
    have hr : Function.Injective r := by
      intro i j e
      have := hi e
      omega
    apply (Set.infinite_range_of_injective hr).mono
    rintro _ ⟨n, rfl⟩
    let z : ℤ := (b : ℤ) + n
    let v : Wt → k := fun w => if w.1 = (b : ℤ) then 1 else 0
    have L := kills h hd hJ v a z
    have rest : ∀ u ∈ S, u ≠ (a,b) →
        image (model q h hd) s t m (p u) u.1 u.2 v (a,0,z) = 0 := by
      rintro ⟨c,d⟩ hcd hne
      dsimp only
      rw [word]
      rcases lt_trichotomy c a with hc|hc|hc
      · simp [ih c hc d hcd]
      · subst c
        have ne : d ≠ b := fun e => hne (by rw [e])
        simp [v, ne]
      · have e : fall q a c = 0 := fallZero (by omega) (by omega)
        simp [e]
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem (a,b) hu rest] at L
    dsimp only at L
    rw [word] at L
    have ha : fall q a a ≠ 0 := fallNZ hd hi le_rfl
    have hb : fall q (z+a) b ≠ 0 := fallNZ hd hi (by unfold z; omega)
    have ht : q ^ (m * ((a : ℤ)-z)) ≠ 0 := zpow_ne_zero _ h
    change (p (a,b)).eval (q ^ ((a : ℤ)-z)) = Polynomial.eval _ 0
    simpa [v, ht, ha, hb] using L
