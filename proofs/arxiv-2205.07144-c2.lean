import OMAStatements.S_arxiv_2205_07144_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2205_07144_c2

namespace PrivateWindows

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A quadratic majorant integrated against a law of mean μ and variance at most v. -/
private def Bound (P : Law F) (μ v : F) : Prop :=
  ∀ (f : F → F) (a b c k : F), 0 ≤ a →
    (∀ x, k * f x ≤ a*x^2+b*x+c) → k * P f ≤ a*(v+μ^2)+b*μ+c

variable {P Q : Law F} {μ ν v w τ p q ρ : F}

private theorem zeroLaw : Bound (fun f : F → F => f 0) 0 0 := by
  intro f a b c k _ h
  simpa using h 0

private theorem addLaw (s : F) (hp : Bound P μ v) (hq : Bound Q ν w) :
    Bound (combine s P Q) (μ+s*ν) (v+s^2*w) := by
  intro f a b c k ha h
  have h1 (x : F) : k * Q (fun y => f (x+s*y)) ≤
      a*x^2 + (2*a*s*ν+b)*x + (a*s^2*(w+ν^2)+b*s*ν+c) := by
    have h2 := hq (fun y => f (x+s*y)) (a*s^2) (2*a*x*s+b*s)
      (a*x^2+b*x+c) k (mul_nonneg ha (sq_nonneg _)) (by
        intro y
        exact (h (x+s*y)).trans_eq (by ring))
    exact h2.trans_eq (by ring)
  exact (hp _ _ _ _ k ha h1).trans_eq (by ring)

private theorem mulLaw (hp : Bound P μ v) (hq : Bound Q ν w) (hw : 0 ≤ w) :
    Bound (product P Q) (μ*ν) (v*w+v*ν^2+w*μ^2) := by
  intro f a b c k ha h
  have h1 (x : F) : k * Q (fun y => f (x*y)) ≤
      (a*(w+ν^2))*x^2 + (b*ν)*x + c := by
    have h2 := hq (fun y => f (x*y)) (a*x^2) (b*x) c k
      (mul_nonneg ha (sq_nonneg _)) (by
        intro y
        exact (h (x*y)).trans_eq (by ring))
    exact h2.trans_eq (by ring)
  exact (hp _ _ _ _ k (mul_nonneg ha (add_nonneg hw (sq_nonneg _))) h1).trans_eq (by ring)

private def mean (τ p : F) : F := (1-τ)/2 + τ*p

private theorem bitLaw (ht : 0 < τ) (hu : τ < 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Bound (bit τ p) (mean τ p) (1/4) := by
  intro f a b c k ha h
  let q := mean τ p
  have hq : 0 ≤ q := by unfold q mean; nlinarith
  have hq' : q ≤ 1 := by unfold q mean; nlinarith
  have eq : p * channel τ true true + (1-p) * channel τ false true = q := by
    simp [channel,q,mean]; ring
  unfold bit
  rw [eq]
  change k*(q*f 1+(1-q)*f 0) ≤ a*(1/4+q^2)+b*q+c
  linarith only [mul_le_mul_of_nonneg_left (h 1) hq,
    mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hq'),
    mul_nonneg ha (sq_nonneg (q-1/2))]

private theorem countLaw (m : ℕ) (ht : 0 < τ) (hu : τ < 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Bound (counts τ p m) ((m:F)*mean τ p) ((m:F)/4) := by
  induction m with
  | zero => simpa [counts] using (zeroLaw (F:=F))
  | succ m ih =>
    rw [counts, Nat.cast_succ]
    convert addLaw 1 ih (bitLaw ht hu hp hp') using 1 <;> ring


private theorem pairLaw (m : ℕ) (ht : 0 < τ) (hu : τ < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Bound (contrastPair τ m p q) (((m:F)*τ*(q-p))^2)
      ((m:F)^2/4 + (m:F)*((m:F)*τ*(q-p))^2) := by
  have hc : Bound (combine (-1) (counts τ q m) (counts τ p m))
      ((m:F)*τ*(q-p)) ((m:F)/2) := by
    convert addLaw (-1) (countLaw m ht hu hq hq') (countLaw m ht hu hp hp') using 1 <;>
      (try unfold mean) <;> ring
  have hm : 0 ≤ (m:F) := Nat.cast_nonneg _
  unfold contrastPair
  convert mulLaw hc hc (by linarith) using 1 <;> ring

private def pol (F : Type) [Field F] (e : Bool) : F := if e then 1 else -1

private theorem scoreLaw (m : ℕ) (e : Bool) (ht : 0 < τ) (hu : τ < 1)
    (hr : ρ ≤ 1) {u : Cell F} (ok : valid ρ u) :
    Bound (score τ m e u) (pol F e * jump τ m u)
      ((m:F)^2/2+(m:F)*jump τ m u) := by
  obtain ⟨hp,hp',hq,hq'⟩ := ok
  have L := pairLaw m ht hu hp (hp'.trans hr) hp (hp'.trans hr)
  have M := pairLaw m ht hu hp (hp'.trans hr) hq (hq'.trans hr)
  have R := pairLaw m ht hu hq (hq'.trans hr) hq (hq'.trans hr)
  cases e
  · simp only [score,pol,Bool.false_eq_true,↓reduceIte,jump]
    convert addLaw (-1) L M using 1 <;> ring
  · simp only [score,pol,↓reduceIte,jump]
    convert addLaw (-1) M R using 1 <;> ring

private theorem sumBound {A : Type} (r : List A) (f g : A → F) (k l b : F)
    (h : ∀ u ∈ r, k * f u ≤ l * g u + b) :
    k * total f r ≤ l * total g r + (r.length:F)*b := by
  induction r with
  | nil => simp [total]
  | cons u r ih =>
    have h1 := h u (by simp)
    have h2 := ih (fun t ht => h t (by simp [ht]))
    rw [total,total,List.length_cons,Nat.cast_succ]
    linarith only [h1,h2]

private theorem avgBound (r : Row F) (f g : Cell F → F) (k l b : F)
    (hn : 0 < r.length) (h : ∀ u ∈ r, k * f u ≤ l * g u + b) :
    k * uniform r f ≤ l * uniform r g + b := by
  have hm : 0 < (r.length:F) := Nat.cast_pos.mpr hn
  unfold uniform
  rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ hm.ne', div_le_div_iff_of_pos_right hm]
  linarith only [sumBound r f g k l b h]

private def cap (τ ρ : F) (m : ℕ) : F := (m:F) + ((m:F)*τ*ρ)^2

private theorem rowLaw (m : ℕ) (e : Bool) (ht : 0 < τ) (hu : τ < 1)
    (hr : ρ ≤ 1) (r : Row F) (hn : 0 < r.length) (ok : ∀ u ∈ r, valid ρ u) :
    Bound (fun f => uniform r (fun u => score τ m e u f))
      (pol F e * uniform r (jump τ m))
      ((m:F)^2/2 + cap τ ρ m * uniform r (jump τ m)) := by
  intro f a b c k ha h
  have hh (u : Cell F) (mem : u ∈ r) :
      k * score τ m e u f ≤ (a * cap τ ρ m + b * pol F e) * jump τ m u +
        (a*(m:F)^2/2+c) := by
    have bnd := scoreLaw m e ht hu hr (ok u mem) f a b c k ha h
    have sq : (pol F e * jump τ m u)^2 = (jump τ m u)^2 := by
      cases e <;> simp [pol]
    rw [sq] at bnd
    have high : jump τ m u ≤ ((m:F)*τ*ρ)^2 := by
      obtain ⟨hp,hp',hq,hq'⟩ := ok u mem
      have hl : (u.2-u.1)^2 ≤ ρ^2 := by
        nlinarith only [mul_nonneg (by linarith : 0 ≤ ρ-(u.2-u.1))
          (by linarith : 0 ≤ ρ+(u.2-u.1))]
      rw [jump,mul_pow,mul_pow ((m:F)*τ)]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    have h0 : 0 ≤ jump τ m u := sq_nonneg _
    have aux := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right high h0) ha
    unfold cap
    linarith only [bnd,aux]
  have havg := avgBound r (fun u => score τ m e u f) (jump τ m) k
    (a * cap τ ρ m + b * pol F e) (a*(m:F)^2/2+c) hn hh
  linarith only [havg, mul_nonneg ha (sq_nonneg (pol F e * uniform r (jump τ m)))]

private theorem networkLaw (m d : ℕ) (e : Bool) (ht : 0 < τ) (hu : τ < 1)
    (hr : ρ ≤ 1) (hd : 0 < d) (rs : List (Row F))
    (ok : ∀ r ∈ rs, r.length = d ∧ ∀ u ∈ r, valid ρ u) :
    Bound (network τ m e rs) (pol F e * signal τ m rs)
      ((rs.length:F)*(m:F)^2/2 + cap τ ρ m * signal τ m rs) := by
  induction rs with
  | nil => simpa [network,signal,total] using (zeroLaw (F:=F))
  | cons r rs ih =>
    obtain ⟨hrd, hv⟩ := ok r (by simp)
    have h := rowLaw m e ht hu hr r (by omega) hv
    have ht' := ih (fun r mem => ok r (by simp [mem]))
    rw [network]
    convert addLaw 1 h ht' using 1 <;> simp [signal,total] <;> ring

private theorem wrongSide (S : F) (hS : 0 < S) (e : Bool)
    (h : Bound P (pol F e * S) v) :
    P (fun x => if decide (0 < x) = e then 0 else 1) * S^2 ≤ v := by
  let f := fun x : F => if decide (0 < x) = e then (0:F) else 1
  let z := pol F e * S
  have h1 (x : F) : S^2 * f x ≤ 1*x^2 + (-2*z)*x + z^2 := by
    unfold f
    split
    · nlinarith only [sq_nonneg (x-z)]
    · rename_i bad
      cases e <;> simp [z,pol] at bad ⊢ <;> nlinarith [sq_nonneg x]
  have h2 := h f 1 (-2*z) (z^2) (S^2) zero_le_one h1
  change P f * S^2 ≤ v
  unfold z at h2
  linarith only [h2]

end PrivateWindows

open PrivateWindows

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144_c2.main := by
  intro K _ _ _ τ ht hu
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [channel] <;>
      constructor <;> try constructor
    all_goals nlinarith
  · intro m d ρ rows early _ hd _ hr ok S hS
    exact wrongSide S hS early (networkLaw m d early ht hu hr hd rows ok)
