import OMAReductions.R_oeis_a220947_R1

/-!
Partial proof of A220947.R1.H1. The generic algebra below reduces irreducibility to
computable quotient identities. The degree-two example discharges them explicitly.
Source of the Rabin argument:
https://github.com/lefttosolve2/open-math-agents/blob/74276357cf733bd6ac1c303cd513b2d0f8e1a118/reductions/oeis-a224418.R2.lean#L21
-/
namespace FiboCert
open Polynomial

-- Adapted from the proof of the Rabin criterion in the upstream A224418.R2 reduction.
theorem irreducible_of_frobenius_tests {q n : ℕ} (hq : q.Prime) {f : (ZMod q)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = n) (hpos : 0 < n)
    (hfull : f ∣ X ^ (q ^ n) - X)
    (htest : ∀ r : ℕ, r.Prime → r ∣ n →
      IsCoprime f (X ^ (q ^ (n / r)) - X)) : Irreducible f := by
  subst n
  let : Fact q.Prime := ⟨hq⟩
  rcases irreducible_or_factor (not_isUnit_of_natDegree_pos f hpos) with
    hirr | ⟨a, b, ha, hb, hab⟩
  · exact hirr
  · exfalso
    have ha0 : a ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hb0 : b ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hba : b ∣ f := ⟨a, by rw [hab, mul_comm]⟩
    have hbpos := natDegree_pos_of_not_isUnit_of_dvd_monic hf hb hba
    obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
    have hgf : g ∣ f := hga.trans ⟨b, hab⟩
    have hlt : g.natDegree < f.natDegree := by
      have hle := natDegree_le_of_dvd hga ha0
      rw [hab, natDegree_mul ha0 hb0]
      omega
    have hd := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by simpa [Nat.card_zmod] using hgf.trans hfull)
    obtain ⟨m, hm⟩ := hd
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp at hm
      omega
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrd : r ∣ f.natDegree := by
      rw [hm, mul_comm]
      exact hrm.mul_right _
    have hgdiv : g.natDegree ∣ f.natDegree / r := by
      apply (Nat.dvd_div_iff_mul_dvd hrd).2
      rw [hm, mul_comm r]
      exact Nat.mul_dvd_mul_left _ hrm
    have hsmall := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hgdiv
    exact hg.not_isUnit ((htest r hr hrd).isUnit_of_dvd' hgf
      (by simpa [Nat.card_zmod] using hsmall))

theorem irreducible_of_quotient_tests {p n : ℕ} (hp : p.Prime) {f : (ZMod p)[X]}
    (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n)
    (hfinal : (AdjoinRoot.root f) ^ (p ^ n) = AdjoinRoot.root f)
    (hproper : ∀ q : ℕ, q.Prime → q ∣ n → ∃ v : AdjoinRoot f,
      v * ((AdjoinRoot.root f) ^ (p ^ (n / q)) - AdjoinRoot.root f) = 1) :
    Irreducible f := by
  refine irreducible_of_frobenius_tests hp hf hd hn ?_ ?_
  · apply (AdjoinRoot.mk_eq_zero).mp
    simpa only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] using hfinal
  · intro q hq hqn
    obtain ⟨v, hv⟩ := hproper q hq hqn
    obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective v
    let g : (ZMod p)[X] := X ^ (p ^ (n / q)) - X
    have heq : AdjoinRoot.mk f (w * g) = AdjoinRoot.mk f 1 := by
      simpa only [g, map_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] using hv
    obtain ⟨a, ha⟩ := AdjoinRoot.mk_eq_mk.mp heq
    refine ⟨-a, w, ?_⟩
    change -a * f + w * g = 1
    linear_combination ha

end FiboCert

open Polynomial
open OMA.S_oeis_a220947

private theorem fibPolynomial_succ (p n : ℕ) :
    f p (n + 1) = f p n * X + C (Nat.fib (n + 2) : ZMod p) := by
  unfold f
  rw [Finset.sum_range_succ, Finset.sum_mul]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h : n + 1 - k = (n - k) + 1 := by
    have := Finset.mem_range.mp hk
    omega
  rw [h, pow_succ, mul_assoc]

private theorem fibPolynomial_monic_degree (p : ℕ) [Nontrivial (ZMod p)] (n : ℕ) :
    (f p n).Monic ∧ (f p n).natDegree = n := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [fibPolynomial_succ]
    have hprod : (f p n * X).Monic := ih.1.mul monic_X
    have hdeg : (f p n * X).natDegree = n + 1 := by
      rw [natDegree_mul_X ih.1.ne_zero, ih.2]
    refine ⟨hprod.add_of_left (degree_C_le.trans_lt ?_), by rw [natDegree_add_C, hdeg]⟩
    rw [degree_eq_natDegree hprod.ne_zero, hdeg]
    exact_mod_cast Nat.succ_pos n

private theorem fibPolynomial_trinomial (p n : ℕ) :
    (X ^ 2 - X - 1) * f p n =
      X ^ (n + 2) - C (Nat.fib (n + 2) : ZMod p) * X - C (Nat.fib (n + 1) : ZMod p) := by
  induction n with
  | zero => simp [f, Nat.fib_add_two]
  | succ n ih =>
    rw [fibPolynomial_succ, mul_add, ← mul_assoc, ih]
    have hr : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two
    rw [hr, Nat.cast_add, map_add, show n + 1 + 2 = (n + 2) + 1 by omega,
      pow_succ X (n + 2)]
    ring

private theorem explicit_degree_two : Irreducible (f 3 2) := by
  let x := AdjoinRoot.root (f 3 2)
  have hpoly : f 3 2 = X ^ 2 + X + 2 := by
    norm_num [f, Finset.sum_range_succ, Nat.fib_add_two]
  have hx : x ^ 2 + x + 2 = 0 := by
    have e := congrArg (AdjoinRoot.mk (f 3 2)) hpoly
    simpa only [x, AdjoinRoot.mk_self, map_add, map_pow, AdjoinRoot.mk_X, map_ofNat] using e.symm
  have hchar : (3 : AdjoinRoot (f 3 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (AdjoinRoot.of (f 3 2)) (show (3 : ZMod 3) = 0 by decide)
  have hcube : x ^ 3 = 2 - x := by linear_combination (x - 1) * hx
  obtain ⟨hf, hd⟩ := fibPolynomial_monic_degree 3 2
  apply FiboCert.irreducible_of_quotient_tests (by decide) hf hd (by decide)
  · change x ^ 9 = x
    calc x ^ 9 = (x ^ 3) ^ 3 := by ring
         _ = (2 - x) ^ 3 := by rw [hcube]
         _ = x := by linear_combination -hcube + 2 * (x - 1)^2 * hchar
  · intro q hq hqd
    have heq := (Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hqd
    subst q
    refine ⟨1 - x, ?_⟩
    change (1 - x) * (x^3 - x) = 1
    rw [hcube]
    linear_combination 2 * hx - (2*x + 1) * hchar

namespace FiboResidue

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Low-order coefficient first. Trailing zero coefficients are permitted. -/
def value (φ : R →+* S) (x : S) : List R → S
  | [] => 0
  | c :: cs => φ c + x * value φ x cs

theorem value_map {T : Type*} [CommSemiring T] (φ : R →+* S) (ψ : S →+* T)
    (x : T) (v : List R) : value ψ x (v.map φ) = value (ψ.comp φ) x v := by
  induction v with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, value, RingHom.comp_apply, ih]

theorem value_append (φ : R →+* S) (x : S) (u v : List R) :
    value φ x (u ++ v) = value φ x u + x ^ u.length * value φ x v := by
  induction u with
  | nil => simp [value]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, value, ih, pow_succ]
    ring

def add : List R → List R → List R
  | [], v => v
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => (c + d) :: add cs ds

theorem value_add (φ : R →+* S) (x : S) (u v : List R) :
    value φ x (add u v) = value φ x u + value φ x v := by
  induction u generalizing v with
  | nil => simp [add, value]
  | cons c cs ih =>
    cases v with
    | nil => simp [add, value]
    | cons d ds =>
      simp only [add, value, map_add, ih]
      ring

theorem length_add (u v : List R) : (add u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [add]
  | cons c cs ih => cases v <;> simp [add, ih, Nat.succ_max_succ]

/-- Compute (a X + b) times a list of coefficients, plus a constant carry. -/
def linear (a b : R) : List R → R → List R
  | [], k => [k]
  | c :: cs, k => (b * c + k) :: linear a b cs (a * c)

theorem value_linear (φ : R →+* S) (x : S) (a b : R) (u : List R) (k : R) :
    value φ x (linear a b u k) = (φ a * x + φ b) * value φ x u + φ k := by
  induction u generalizing k with
  | nil => simp [linear, value]
  | cons c cs ih =>
    simp only [linear, value, map_add, map_mul, ih]
    ring

theorem length_linear (a b : R) (u : List R) (k : R) :
    (linear a b u k).length = u.length + 1 := by
  induction u generalizing k <;> simp [linear, *]

/-- Fold all coefficients above degree d-1 down in one pass using X^d = a X + b. -/
def reduce (d : ℕ) (a b : R) (u : List R) : List R :=
  if u.length ≤ d then u
  else add (u.take d) (linear a b (u.drop d) 0)

theorem value_reduce (φ : R →+* S) (x : S) (d : ℕ) (a b : R) (u : List R)
    (h : x ^ d = φ a * x + φ b) :
    value φ x (reduce d a b u) = value φ x u := by
  unfold reduce
  split_ifs with hs
  · rfl
  · have hs' : d ≤ u.length := by omega
    have hv := value_append φ x (u.take d) (u.drop d)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hs', h] at hv
    simpa only [value_add, value_linear, map_zero, add_zero] using hv.symm

/-- A product of two lists of length at most d has length at most 2*d-1.
One sparse fold thus returns a list of length at most d. -/
theorem length_reduce (d : ℕ) (a b : R) (u : List R) (hu : u.length + 1 ≤ 2 * d) :
    (reduce d a b u).length ≤ d := by
  unfold reduce
  split_ifs with hs
  · exact hs
  · rw [length_add, length_linear, List.length_take, List.length_drop]
    omega

theorem value_scale (φ : R →+* S) (x : S) (c : R) (v : List R) :
    value φ x (v.map (c * ·)) = φ c * value φ x v := by
  induction v with
  | nil => simp [value]
  | cons d ds ih =>
    simp only [List.map_cons, value, map_mul, ih]
    ring

def product : List R → List R → List R
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, d :: ds => add ((d :: ds).map (c * ·)) (0 :: product cs (d :: ds))

theorem value_product (φ : R →+* S) (x : S) (u v : List R) :
    value φ x (product u v) = value φ x u * value φ x v := by
  induction u with
  | nil => simp [product, value]
  | cons c cs ih =>
    cases v with
    | nil => simp [product, value]
    | cons d ds =>
      rw [product, value_add, value_scale]
      simp only [value, map_zero, zero_add, ih]
      ring

theorem length_product (u v : List R) :
    (product u v).length ≤ u.length + v.length - 1 := by
  induction u with
  | nil => simp [product]
  | cons c cs ih =>
    cases v with
    | nil => simp [product]
    | cons d ds =>
      simp only [product, length_add, List.length_map, List.length_cons]
      simp only [List.length_cons] at ih
      omega

/-- Multiplication mod X^d - a X - b, for operands of length at most d. -/
def mulMod (d : ℕ) (a b : R) (u v : List R) : List R :=
  reduce d a b (product u v)

theorem value_mulMod (φ : R →+* S) (x : S) (d : ℕ) (a b : R) (u v : List R)
    (h : x ^ d = φ a * x + φ b) :
    value φ x (mulMod d a b u v) = value φ x u * value φ x v := by
  rw [mulMod, value_reduce φ x _ _ _ _ h, value_product]

theorem length_mulMod {d : ℕ} (hd : 0 < d) (a b : R) (u v : List R)
    (hu : u.length ≤ d) (hv : v.length ≤ d) :
    (mulMod d a b u v).length ≤ d := by
  apply length_reduce
  have := length_product u v
  omega

open OMA.S_oeis_a220947

/-- Coefficients of f_n in ascending order, including its leading coefficient. -/
def coefficients (p : ℕ) : ℕ → List (ZMod p)
  | 0 => [1]
  | n + 1 => (Nat.fib (n + 2) : ZMod p) :: coefficients p n

theorem value_coefficients (p n k : ℕ) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (coefficients p k) =
      AdjoinRoot.mk (f p n) (f p k) := by
  induction k with
  | zero =>
    have hf : f p 0 = 1 := by simp [f]
    simp only [coefficients, value, map_one, mul_zero, add_zero, hf]
  | succ k ih =>
    rw [coefficients, value, ih, fibPolynomial_succ, map_add, map_mul, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C]
    ring

theorem value_coefficients_self (p n : ℕ) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (coefficients p n) = 0 := by
  rw [value_coefficients, AdjoinRoot.mk_self]

theorem root_power (p n : ℕ) :
    (AdjoinRoot.root (f p n)) ^ (n + 2) =
      AdjoinRoot.of (f p n) (Nat.fib (n + 2) : ZMod p) * AdjoinRoot.root (f p n) +
      AdjoinRoot.of (f p n) (Nat.fib (n + 1) : ZMod p) := by
  have h := congrArg (AdjoinRoot.mk (f p n)) (fibPolynomial_trinomial p n)
  simp only [map_mul, AdjoinRoot.mk_self, mul_zero, map_sub, map_pow, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C] at h
  linear_combination -h

theorem fib_reduce (p n : ℕ) (u : List (ZMod p)) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n))
      (reduce (n + 2) (Nat.fib (n + 2) : ZMod p) (Nat.fib (n + 1) : ZMod p) u) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u :=
  value_reduce _ _ _ _ _ _ (root_power p n)

end FiboResidue

namespace FiboResidue

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- An exponent in binary, least significant digit first. -/
def bitsValue : List Bool → ℕ
  | [] => 0
  | false :: tail => 2 * bitsValue tail
  | true :: tail => 2 * bitsValue tail + 1

def powerBits (mult : List R → List R → List R) (u : List R) : List Bool → List R
  | [] => [1]
  | flag :: tail =>
    let h := powerBits mult u tail
    let sq := mult h h
    if flag then mult sq u else sq

theorem value_powerBits (φ : R →+* S) (x : S) (mult : List R → List R → List R)
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (u : List R) (bits : List Bool) :
    value φ x (powerBits mult u bits) = value φ x u ^ bitsValue bits := by
  induction bits with
  | nil => simp [powerBits, bitsValue, value]
  | cons flag tail ih =>
    cases flag <;> simp only [powerBits, bitsValue, Bool.false_eq_true, ↓reduceIte, hm, ih,
      pow_succ, two_mul, pow_add]

/-- Repeated p-th powering, where the bits represent p. -/
def frobeniusChain (mult : List R → List R → List R) (bits : List Bool) :
    ℕ → List R
  | 0 => [0, 1]
  | n + 1 => powerBits mult (frobeniusChain mult bits n) bits

theorem value_frobeniusChain (φ : R →+* S) (x : S) (mult : List R → List R → List R)
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (bits : List Bool) (n : ℕ) :
    value φ x (frobeniusChain mult bits n) = x ^ (bitsValue bits ^ n) := by
  induction n with
  | zero => simp [frobeniusChain, value]
  | succ n ih =>
    rw [frobeniusChain, value_powerBits φ x mult hm, ih, ← pow_mul, ← pow_succ]

variable [DecidableEq R]

/-- Remove trailing zero coefficients for a comparison at unequal list lengths. -/
def trim : List R → List R
  | [] => []
  | c :: cs =>
    let tail := trim cs
    if c = 0 ∧ tail = [] then [] else c :: tail

theorem value_trim (φ : R →+* S) (x : S) (u : List R) :
    value φ x (trim u) = value φ x u := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    rw [trim]
    split_ifs with h
    · obtain ⟨rfl, hh⟩ := h
      rw [hh] at ih
      simp [value] at ih ⊢
      simp [← ih]
    · simp only [value, ih]

end FiboResidue

namespace FiboResidue

open OMA.S_oeis_a220947

/-- Equality in the original quotient can be certified by a linear multiple
of the Fibonacci polynomial after reduction modulo its associated trinomial. -/
def compareMod (p n : ℕ) (u v : List (ZMod p)) (a b : ZMod p) : Bool :=
  decide (trim u = trim (add v (linear a b (coefficients p n) 0)))

theorem compareMod_sound (p n : ℕ) (u v : List (ZMod p)) (a b : ZMod p)
    (h : compareMod p n u v a b = true) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v := by
  have eq := of_decide_eq_true h
  have hv := congrArg (value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n))) eq
  simpa only [value_trim, value_add, value_linear, value_coefficients_self, mul_zero,
    map_zero, add_zero] using hv

end FiboResidue

namespace FiboResidue
open OMA.S_oeis_a220947

structure InverseWitness where
  q : ℕ
  coeff : List ℕ
  slope : ℕ
  offset : ℕ

def inverseOK (p n : ℕ) (bits : List Bool)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p)) (r : InverseWitness) : Bool :=
  let frob := frobeniusChain mult bits (n / r.q)
  compareMod p n (mult (r.coeff.map Nat.cast) (add frob [0, -1])) [1] r.slope r.offset

/-- A complete Rabin certificate consists of a final Frobenius equality and
one modular inverse of the proper Frobenius difference for each prime factor of the degree. -/
theorem irreducible_of_checks (n p : ℕ) (hp : p.Prime) (hn : 0 < n)
    (bits : List Bool) (hb : bitsValue bits = p)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (hm : ∀ u v, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (mult u v) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u *
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v)
    (a b : ℕ) (rows : List InverseWitness)
    (hfinal : compareMod p n (frobeniusChain mult bits n) [0, 1] a b = true)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hrows : rows.all (inverseOK p n bits mult) = true) :
    Irreducible (f p n) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hmonic, hdegree⟩ := fibPolynomial_monic_degree p n
  apply FiboCert.irreducible_of_quotient_tests hp hmonic hdegree hn
  · have heq := compareMod_sound _ _ _ _ _ _ hfinal
    rwa [value_frobeniusChain _ _ mult hm, hb, show
        value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) [0,1] =
          AdjoinRoot.root (f p n) by simp [value]] at heq
  · intro q hq hqn
    have hle := Nat.le_of_dvd hn hqn
    have hmem := hcoverage ⟨q, by omega⟩ hq hqn
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    change r.q = q at hreq
    subst q
    have h := List.all_eq_true.mp hrows r hr
    unfold inverseOK at h
    have heq := compareMod_sound _ _ _ _ _ _ h
    refine ⟨value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (r.coeff.map Nat.cast), ?_⟩
    rw [hm, value_add, value_frobeniusChain _ _ mult hm, hb] at heq
    simpa [value, sub_eq_add_neg] using heq

end FiboResidue


namespace FiboCert
open Polynomial

theorem digitCons {R : Type*} [Semiring R] (x : R) (v : ℕ) (vs : List ℕ) :
    Nat.ofDigits x (v :: vs) = v + x * Nat.ofDigits x vs := rfl

/-- Unpack exactly `k` little-endian digits. The omitted high digits are zero for products
of polynomials of total degree below `k`. -/
def unpack (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => (z % b) :: unpack b k (z / b)

theorem eval_divX_rec {R : Type*} [CommSemiring R] (x : R) (d : ℕ[X]) :
    d.eval₂ (Nat.castRingHom R) x =
      ↑(d.coeff 0) + x * (d.divX.eval₂ (Nat.castRingHom R) x) := by
  have h := congrArg (Polynomial.eval₂ (Nat.castRingHom R) x) (X_mul_divX_add d)
  simpa [add_comm, mul_comm] using h.symm

theorem nat_eval_divX_rec (x : ℕ) (d : ℕ[X]) :
    d.eval x = d.coeff 0 + x * d.divX.eval x := by
  have h := congrArg (Polynomial.eval x) (X_mul_divX_add d)
  simpa [add_comm, mul_comm] using h.symm

theorem eval_unpack {R : Type*} [CommSemiring R] (x : R) (b : ℕ) (k : ℕ) (d : ℕ[X])
    (hsum : d.eval 1 < b) (hcoeff : ∀ i, k ≤ i → d.coeff i = 0) :
    Nat.ofDigits x (unpack b k (d.eval b)) = d.eval₂ (Nat.castRingHom R) x := by
  induction k generalizing d with
  | zero =>
    have hd : d = 0 := by ext i; simpa using hcoeff i (Nat.zero_le i)
    simp [hd, unpack, Nat.ofDigits]
  | succ k ih =>
    have h := nat_eval_divX_rec 1 d
    rw [one_mul] at h
    have hc : d.coeff 0 < b := by omega
    have hd : d.divX.eval 1 < b := by omega
    have hp : 0 < b := by omega
    have hm : d.eval b % b = d.coeff 0 := by
      rw [nat_eval_divX_rec _ d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hq : d.eval b / b = d.divX.eval b := by
      rw [nat_eval_divX_rec _ d, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc, zero_add]
    have ht : ∀ i, k ≤ i → d.divX.coeff i = 0 := by
      intro i hi
      exact coeff_divX.trans (hcoeff _ (by omega))
    rw [unpack, digitCons, hm, hq, ih _ hd ht]
    exact (eval_divX_rec x d).symm

theorem eval_ofDigits_poly {R : Type*} [CommSemiring R] (x : R) (a : List ℕ) :
    (Nat.ofDigits (X : ℕ[X]) a).eval₂ (Nat.castRingHom R) x = Nat.ofDigits x a := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons v vs ih =>
    simp only [digitCons, eval₂_add, eval₂_mul, eval₂_X, eval₂_natCast, ih]

theorem nat_eval_ofDigits_poly (x : ℕ) (a : List ℕ) :
    (Nat.ofDigits (X : ℕ[X]) a).eval x = Nat.ofDigits x a := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons v vs ih =>
    simp only [digitCons, eval_add, eval_mul, eval_X, eval_natCast, ih]

theorem coeff_ofDigits_zero (a : List ℕ) (i : ℕ) (hi : a.length ≤ i) :
    (Nat.ofDigits (X : ℕ[X]) a).coeff i = 0 := by
  induction a generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [digitCons, coeff_add, coeff_X_mul, coeff_natCast_ite]
      simp [ih i (by simpa using hi)]

/-- The product's coefficient-sum bound prevents carries at every digit. -/
theorem packed_product {R : Type*} [CommSemiring R] (x : R) (b : ℕ) (a c : List ℕ)
    (hsum : a.sum * c.sum < b) :
    Nat.ofDigits x (unpack b (a.length + c.length - 1) (Nat.ofDigits b a * Nat.ofDigits b c)) =
      Nat.ofDigits x a * Nat.ofDigits x c := by
  let d : ℕ[X] := Nat.ofDigits X a * Nat.ofDigits X c
  have hB : d.eval b = Nat.ofDigits b a * Nat.ofDigits b c := by
    simp only [d, eval_mul, nat_eval_ofDigits_poly]
  have hsmall : d.eval 1 < b := by
    simpa only [d, eval_mul, nat_eval_ofDigits_poly, Nat.ofDigits_one] using hsum
  have hcoeff : ∀ i, a.length + c.length - 1 ≤ i → d.coeff i = 0 := by
    intro i hi
    change (Nat.ofDigits (X : ℕ[X]) a * Nat.ofDigits X c).coeff i = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨j,k⟩ hj
    have he : j + k = i := by simpa using hj
    by_cases ha : a.length ≤ j
    · rw [coeff_ofDigits_zero a j ha, zero_mul]
    · rw [coeff_ofDigits_zero c k (by omega), mul_zero]
  rw [← hB, eval_unpack x b _ d hsmall hcoeff]
  simp only [d, eval₂_mul, eval_ofDigits_poly]

def bitPack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + (bitPack w vs <<< w)

theorem bitPack_eq (w : ℕ) (vs : List ℕ) : bitPack w vs = Nat.ofDigits (2 ^ w) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [bitPack, Nat.ofDigits_cons, Nat.shiftLeft_eq, ih, Nat.mul_comm]

def bitUnpack (w mask : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => (z &&& mask) :: bitUnpack w mask k (z >>> w)

theorem bitUnpack_eq (w k z : ℕ) :
    bitUnpack w (2 ^ w - 1) k z = unpack (2 ^ w) k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [bitUnpack, unpack, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ih]

def packedProduct (a c : List ℕ) : List ℕ :=
  let w := (a.sum * c.sum).log2 + 1
  bitUnpack w (2 ^ w - 1) (a.length + c.length - 1) (bitPack w a * bitPack w c)

theorem packedProduct_spec {R : Type*} [CommSemiring R] (x : R) (a c : List ℕ) :
    Nat.ofDigits x (packedProduct a c) = Nat.ofDigits x a * Nat.ofDigits x c := by
  simp only [packedProduct, bitUnpack_eq, bitPack_eq]
  exact packed_product x _ a c Nat.lt_log2_self

theorem length_unpack (b k z : ℕ) : (unpack b k z).length = k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [unpack, ih]

theorem length_packedProduct (a c : List ℕ) :
    (packedProduct a c).length = a.length + c.length - 1 := by
  rw [packedProduct, bitUnpack_eq, length_unpack]

def packedModProduct (p : ℕ) (a c : List (ZMod p)) : List (ZMod p) :=
  (packedProduct (a.map ZMod.val) (c.map ZMod.val)).map Nat.cast

example : packedProduct [2,5,3] [7,2] = [14,39,31,6] := by decide

end FiboCert
namespace FiboResidue

variable {S : Type*} [CommSemiring S]

theorem value_nat_cast (p : ℕ) (φ : ZMod p →+* S) (x : S) (a : List ℕ) :
    value φ x (a.map Nat.cast) = Nat.ofDigits x a := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, value, FiboCert.digitCons, map_natCast, ih]

theorem ofDigits_val (p : ℕ) [NeZero p] (φ : ZMod p →+* S) (x : S) (a : List (ZMod p)) :
    Nat.ofDigits x (a.map ZMod.val) = value φ x a := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, value, FiboCert.digitCons, ih]
    rw [← map_natCast φ h.val, ZMod.natCast_zmod_val]

theorem value_packedModProduct (p : ℕ) [NeZero p] (φ : ZMod p →+* S) (x : S)
    (a c : List (ZMod p)) :
    value φ x (FiboCert.packedModProduct p a c) = value φ x a * value φ x c := by
  rw [FiboCert.packedModProduct, value_nat_cast, FiboCert.packedProduct_spec,
    ofDigits_val p φ x, ofDigits_val p φ x]

def packedMulMod (p d : ℕ) (a b : ZMod p) (u v : List (ZMod p)) : List (ZMod p) :=
  reduce d a b (FiboCert.packedModProduct p u v)

theorem value_packedMulMod (p : ℕ) [NeZero p] (φ : ZMod p →+* S) (x : S) (d : ℕ)
    (a b : ZMod p) (u v : List (ZMod p)) (h : x ^ d = φ a * x + φ b) :
    value φ x (packedMulMod p d a b u v) = value φ x u * value φ x v := by
  rw [packedMulMod, value_reduce φ x _ _ _ _ h, value_packedModProduct]

theorem length_packedMulMod {p d : ℕ} (hd : 0 < d) (a b : ZMod p) (u v : List (ZMod p))
    (hu : u.length ≤ d) (hv : v.length ≤ d) :
    (packedMulMod p d a b u v).length ≤ d := by
  apply length_reduce
  simp only [FiboCert.packedModProduct, List.length_map, FiboCert.length_packedProduct]
  omega

end FiboResidue

namespace FiboResidue

variable {S : Type*} [CommSemiring S]

theorem nat_value_ofDigits (x : S) (u : List ℕ) :
    value (Nat.castRingHom S) x u = Nat.ofDigits x u := by
  induction u with
  | nil => rfl
  | cons c cs ih => simp only [value, FiboCert.digitCons, Nat.coe_castRingHom, ih]

theorem nat_value_mod (p : ℕ) (φ : ZMod p →+* S) (x : S) (u : List ℕ) :
    value (Nat.castRingHom S) x (u.map (· % p)) = value (Nat.castRingHom S) x u := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, value, Nat.coe_castRingHom, ih]
    have h := congrArg φ (ZMod.natCast_mod c p)
    rw [map_natCast, map_natCast] at h
    rw [h]

/-- Compute in natural-number coefficient vectors; reduce every digit once per product. -/
def packedNatMulMod (p d a b : ℕ) (u v : List ℕ) : List ℕ :=
  (reduce d a b (FiboCert.packedProduct u v)).map (· % p)

theorem value_packedNatMulMod (p : ℕ) (φ : ZMod p →+* S) (x : S)
    (d a b : ℕ) (u v : List ℕ) (h : x ^ d = (a : S) * x + b) :
    value (Nat.castRingHom S) x (packedNatMulMod p d a b u v) =
      value (Nat.castRingHom S) x u * value (Nat.castRingHom S) x v := by
  rw [packedNatMulMod, nat_value_mod p φ, value_reduce (Nat.castRingHom S) x _ _ _ _ h,
    nat_value_ofDigits, FiboCert.packedProduct_spec, nat_value_ofDigits, nat_value_ofDigits]

end FiboResidue

namespace FiboResidue

open OMA.S_oeis_a220947

def fibPackedNatMul (p n : ℕ) : List ℕ → List ℕ → List ℕ :=
  packedNatMulMod p (n + 2) (Nat.fib (n + 2)) (Nat.fib (n + 1))

theorem value_fibPackedNatMul (p n : ℕ) (u v : List ℕ) :
    value (Nat.castRingHom (AdjoinRoot (f p n))) (AdjoinRoot.root (f p n))
      (fibPackedNatMul p n u v) =
      value (Nat.castRingHom (AdjoinRoot (f p n))) (AdjoinRoot.root (f p n)) u *
      value (Nat.castRingHom (AdjoinRoot (f p n))) (AdjoinRoot.root (f p n)) v := by
  apply value_packedNatMulMod p (AdjoinRoot.of (f p n))
  simpa only [map_natCast] using root_power p n

end FiboResidue

namespace FiboResidue

open OMA.S_oeis_a220947

def fibPackedMul (p n : ℕ) (u v : List (ZMod p)) : List (ZMod p) :=
  (fibPackedNatMul p n (u.map ZMod.val) (v.map ZMod.val)).map Nat.cast

theorem value_fibPackedMul (p n : ℕ) [NeZero p] (u v : List (ZMod p)) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (fibPackedMul p n u v) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u *
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v := by
  rw [fibPackedMul, value_nat_cast, ← nat_value_ofDigits, value_fibPackedNatMul,
    nat_value_ofDigits, nat_value_ofDigits, ofDigits_val p (AdjoinRoot.of (f p n)),
    ofDigits_val p (AdjoinRoot.of (f p n))]

end FiboResidue
namespace FiboResidue

/-- Visit each iterate once, starting at the given index and value. -/
def scanIterates {A : Type*} (step : A → A) (check : ℕ → A → Bool)
    (start : ℕ) (x : A) : ℕ → Bool
  | 0 => check start x
  | len + 1 => check start x && scanIterates step check (start + 1) (step x) len

theorem scanIterates_sound {A : Type*} (step : A → A) (check : ℕ → A → Bool)
    (values : ℕ → A) (hs : ∀ k, values (k + 1) = step (values k))
    (start len : ℕ) (h : scanIterates step check start (values start) len = true)
    (k : ℕ) (hl : start ≤ k) (hh : k ≤ start + len) : check k (values k) = true := by
  induction len generalizing start with
  | zero =>
    have hk : k = start := by omega
    subst k
    exact h
  | succ len ih =>
    simp only [scanIterates, Bool.and_eq_true] at h
    obtain ⟨here, later⟩ := h
    by_cases hk : k = start
    · subst k
      exact here
    · apply ih (start + 1) ?_ (by omega) (by omega)
      rwa [hs]

end FiboResidue

namespace FiboResidue

open OMA.S_oeis_a220947

def scanRabinChecks (p n : ℕ) (bits : List Bool)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (a b : ℕ) (rows : List InverseWitness) : Bool :=
  scanIterates (fun u => powerBits mult u bits)
    (fun k u => (if k = n then compareMod p n u [0, 1] a b else true) &&
      rows.all (fun r => if n / r.q = k then
        compareMod p n (mult (r.coeff.map Nat.cast) (add u [0, -1])) [1] r.slope r.offset
        else true)) 0 [0, 1] n

theorem irreducible_of_scan (n p : ℕ) (hp : p.Prime) (hn : 0 < n)
    (bits : List Bool) (hb : bitsValue bits = p)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (hm : ∀ u v, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (mult u v) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u *
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v)
    (a b : ℕ) (rows : List InverseWitness)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hc : scanRabinChecks p n bits mult a b rows = true) : Irreducible (f p n) := by
  let check := fun (k : ℕ) (u : List (ZMod p)) =>
    (if k = n then compareMod p n u [0, 1] a b else true) &&
    rows.all (fun r => if n / r.q = k then
      compareMod p n (mult (r.coeff.map Nat.cast) (add u [0, -1])) [1] r.slope r.offset
      else true)
  have each (k : ℕ) (hk : k ≤ n) : check k (frobeniusChain mult bits k) = true :=
    scanIterates_sound _ check (frobeniusChain mult bits) (fun _ => rfl)
      0 n hc k (Nat.zero_le k) (by omega)
  refine irreducible_of_checks n p hp hn bits hb mult hm a b rows ?_ hcoverage ?_
  · have hfull := each n (Nat.le_refl n)
    simp only [check, Bool.and_eq_true] at hfull
    exact hfull.1
  · apply List.all_eq_true.mpr
    intro r hr
    have hall := each (n / r.q) (Nat.div_le_self _ _)
    simp only [check, Bool.and_eq_true] at hall
    have hrow := List.all_eq_true.mp hall.2 r hr
    simpa [inverseOK] using hrow

end FiboResidue

namespace FiboResidue

/-- Validate a segment ending at a given coefficient vector. -/
def checkedSegment {A : Type*} [DecidableEq A] (step : A → A)
    (check : ℕ → A → Bool) (start : ℕ) (x : A) (last : A) : ℕ → Bool
  | 0 => check start x && decide (x = last)
  | len + 1 => check start x && checkedSegment step check (start + 1) (step x) last len

theorem prepend_checkedSegment {A : Type*} [DecidableEq A] (step : A → A)
    (check : ℕ → A → Bool) (start : ℕ) (x last : A) (len tail : ℕ)
    (h : checkedSegment step check start x last len = true)
    (ht : scanIterates step check (start + len) last tail = true) :
    scanIterates step check start x (len + tail) = true := by
  induction len generalizing start x with
  | zero =>
    simp only [checkedSegment, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, rfl⟩ := h
    simpa only [Nat.add_zero, Nat.zero_add] using ht
  | succ len ih =>
    simp only [checkedSegment, Bool.and_eq_true] at h
    rw [Nat.succ_add, scanIterates, Bool.and_eq_true]
    apply And.intro h.1 (ih _ _ h.2 ?_)
    have he : start + 1 + len = start + (len + 1) := by omega
    rwa [he]

def checkedSegments {A : Type*} [DecidableEq A] (step : A → A)
    (check : ℕ → A → Bool) (start : ℕ) (x : A) : List (ℕ × A) → Bool
  | [] => check start x
  | (len, last) :: rest =>
    checkedSegment step check start x last len && checkedSegments step check (start + len) last rest

theorem checkedSegments_sound {A : Type*} [DecidableEq A] (step : A → A)
    (check : ℕ → A → Bool) (start : ℕ) (x : A) (chunks : List (ℕ × A))
    (h : checkedSegments step check start x chunks = true) :
    scanIterates step check start x (chunks.map Prod.fst).sum = true := by
  induction chunks generalizing start x with
  | nil => exact h
  | cons chunk rest ih =>
    obtain ⟨len,last⟩ := chunk
    simp only [checkedSegments, Bool.and_eq_true] at h
    exact prepend_checkedSegment step check start x last len _ h.1 (ih _ _ h.2)

end FiboResidue
namespace FiboResidue
def checkFrobAt (p n : ℕ)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (a b : ℕ) (rows : List InverseWitness) (k : ℕ) (u : List (ZMod p)) : Bool :=
  (if k = n then compareMod p n u [0, 1] a b else true) &&
    rows.all (fun r => if n / r.q = k then
      compareMod p n (mult (r.coeff.map Nat.cast) (add u [0, -1])) [1] r.slope r.offset
      else true)

theorem scan_of_checkpoints (p n : ℕ) (bits : List Bool)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (a b : ℕ) (rows : List InverseWitness) (chunks : List (ℕ × List (ZMod p)))
    (hlen : (chunks.map Prod.fst).sum = n)
    (h : checkedSegments (fun z => powerBits mult z bits) (checkFrobAt p n mult a b rows)
      0 [0,1] chunks = true) : scanRabinChecks p n bits mult a b rows = true := by
  have hs := checkedSegments_sound _ _ _ _ chunks h
  rwa [hlen] at hs
end FiboResidue


namespace FiboMatrix

open Polynomial

def dot (a c : List ℕ) : ℕ :=
  match a, c with
  | h :: t, j :: u => h*j + dot t u
  | _, _ => 0

noncomputable def dotPoly (a : List ℕ) (cs : List (List ℕ)) : ℕ[X] :=
  match a, cs with
  | h :: t, j :: u => (h : ℕ[X]) * Nat.ofDigits X j + dotPoly t u
  | _, _ => 0

def naturalDotValue {S : Type*} [CommSemiring S] (x : S) (a : List ℕ)
    (cs : List (List ℕ)) : S :=
  match a, cs with
  | h :: t, j :: u => (h : S) * Nat.ofDigits x j + naturalDotValue x t u
  | _, _ => 0

theorem eval_dotPoly (x : ℕ) (a : List ℕ) (cs : List (List ℕ)) :
    (dotPoly a cs).eval x = dot a (cs.map (Nat.ofDigits x)) := by
  induction a generalizing cs with
  | nil => cases cs <;> simp [dotPoly, dot]
  | cons h t ih =>
    cases cs with
    | nil => simp [dotPoly, dot]
    | cons j u =>
      simp only [dotPoly, eval_add, eval_mul, eval_natCast, FiboCert.nat_eval_ofDigits_poly,
        ih, List.map_cons, dot, Nat.cast_id]

theorem eval₂_dotPoly {S : Type*} [CommSemiring S] (x : S) (a : List ℕ) (cs : List (List ℕ)) :
    (dotPoly a cs).eval₂ (Nat.castRingHom S) x = naturalDotValue x a cs := by
  induction a generalizing cs with
  | nil => cases cs <;> simp [dotPoly, naturalDotValue]
  | cons h t ih =>
    cases cs with
    | nil => simp [dotPoly, naturalDotValue]
    | cons j u =>
      simp only [dotPoly, eval₂_add, eval₂_mul, eval₂_natCast, FiboCert.eval_ofDigits_poly,
        ih, naturalDotValue]

theorem dotPoly_coeff_zero (a : List ℕ) (cs : List (List ℕ)) (i : ℕ)
    (hcols : ∀ v ∈ cs, v.length ≤ i) : (dotPoly a cs).coeff i = 0 := by
  induction a generalizing cs with
  | nil => cases cs <;> simp [dotPoly]
  | cons h t ih =>
    cases cs with
    | nil => simp [dotPoly]
    | cons j u =>
      have hj := hcols j (List.mem_cons_self)
      have hu : ∀ v ∈ u, v.length ≤ i := fun v hv => hcols v (List.mem_cons_of_mem _ hv)
      simp [dotPoly, coeff_natCast_mul, FiboCert.coeff_ofDigits_zero j i hj, ih u hu]

/-- Evaluating packed columns at a large radix gives one integer scalar product.
The scalar product of the column sums bounds every coefficient and rules out carries. -/
theorem naturalPacked_dot {S : Type*} [CommSemiring S] (x : S) (w d : ℕ)
    (a : List ℕ) (cs : List (List ℕ)) (hcols : ∀ v ∈ cs, v.length ≤ d)
    (hbound : dot a (cs.map List.sum) < 2^w) :
    Nat.ofDigits x (FiboCert.bitUnpack w (2^w-1) d (dot a (cs.map (FiboCert.bitPack w)))) =
      naturalDotValue x a cs := by
  let f := dotPoly a cs
  have hb : f.eval (2^w) = dot a (cs.map (FiboCert.bitPack w)) := by
    rw [show FiboCert.bitPack w = Nat.ofDigits (2 ^ w) from funext (FiboCert.bitPack_eq w)]
    exact eval_dotPoly _ _ _
  have h1 : f.eval 1 < 2^w := by
    change (dotPoly a cs).eval 1 < 2^w
    rw [eval_dotPoly, show Nat.ofDigits (1 : ℕ) = List.sum from funext Nat.ofDigits_one]
    exact hbound
  have hc (i : ℕ) (hi : d ≤ i) : f.coeff i = 0 :=
    dotPoly_coeff_zero a cs i (fun v hv => (hcols v hv).trans hi)
  rw [FiboCert.bitUnpack_eq, ← hb, FiboCert.eval_unpack x _ d f h1 hc, eval₂_dotPoly]

def maxLength : List (List ℕ) → ℕ
  | [] => 0
  | c :: cs => max c.length (maxLength cs)

theorem length_le_maxLength {cs : List (List ℕ)} {c : List ℕ} (h : c ∈ cs) :
    c.length ≤ maxLength cs := by
  induction cs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

structure PackedColumns where
  width : ℕ
  height : ℕ
  count : ℕ
  words : List ℕ
  sums : List ℕ

def packColumns (p w : ℕ) (cs : List (List (ZMod p))) : PackedColumns :=
  let cols := cs.map (List.map ZMod.val)
  ⟨w, maxLength cols, cs.length, cols.map (FiboCert.bitPack w), cols.map List.sum⟩

def applyColumns (p : ℕ) (data : PackedColumns) (fallback : List (ZMod p) → List (ZMod p))
    (u : List (ZMod p)) : List (ZMod p) :=
  let a := u.map ZMod.val
  if u.length ≤ data.count ∧ dot a data.sums < 2^data.width then
    (FiboCert.bitUnpack data.width (2^data.width-1) data.height (dot a data.words)).map Nat.cast
  else fallback u

end FiboMatrix

namespace FiboResidue

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def dotEval (φ : R →+* S) (x : S) : List R → List (List R) → S
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, v :: vs => φ c * value φ x v + dotEval φ x cs vs

def columnsFrom (mult : List R → List R → List R) (xp : List R) :
    List R → ℕ → List (List R)
  | _, 0 => []
  | v, d + 1 => v :: columnsFrom mult xp (mult v xp) d

def powerColumns (mult : List R → List R → List R) (xp : List R) (d : ℕ) : List (List R) :=
  columnsFrom mult xp [1] d

omit [CommSemiring R] in
theorem length_columnsFrom (mult : List R → List R → List R) (xp v : List R) (d : ℕ) :
    (columnsFrom mult xp v d).length = d := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => simp only [columnsFrom, List.length_cons, ih]

theorem value_column (φ : R →+* S) (x : S) (mult : List R → List R → List R)
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (xp v : List R) (d i : ℕ) (hi : i < d) :
    value φ x ((columnsFrom mult xp v d)[i]?.getD []) =
      value φ x v * value φ x xp ^ i := by
  induction d generalizing v i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp [columnsFrom]
    | succ i =>
      have h := ih (mult v xp) i (by omega)
      simpa only [columnsFrom, List.getElem?_cons_succ, hm, pow_succ',
        mul_assoc] using h

theorem dotEval_columnsFrom (φ : R →+* S) (x : S) (mult : List R → List R → List R)
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (xp v u : List R) (d : ℕ) (hu : u.length ≤ d) :
    dotEval φ x u (columnsFrom mult xp v d) = value φ x v * value φ (value φ x xp) u := by
  induction d generalizing v u with
  | zero =>
    have he : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, dotEval, value]
  | succ d ih =>
    cases u with
    | nil => simp [dotEval, value]
    | cons c cs =>
      have hc : cs.length ≤ d := by simpa only [List.length_cons, Nat.add_le_add_iff_right] using hu
      simp only [columnsFrom, dotEval, value, ih (mult v xp) cs hc, hm]
      ring

theorem dotEval_powerColumns (φ : R →+* S) (x : S) (mult : List R → List R → List R)
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (xp u : List R) (d : ℕ) (hu : u.length ≤ d) :
    dotEval φ x u (powerColumns mult xp d) = value φ (value φ x xp) u := by
  simpa [powerColumns, value] using dotEval_columnsFrom φ x mult hm xp [1] u d hu

theorem value_pow_prime (p : ℕ) [hp : Fact p.Prime] (φ : ZMod p →+* S)
    (x : S) (u : List (ZMod p)) : value φ x u ^ p = value φ (x ^ p) u := by
  nontriviality S
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg φ (ZMod.natCast_self p))
  induction u with
  | nil => simp [value, zero_pow hp.out.ne_zero]
  | cons c cs ih =>
    simp only [value, add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, ih]

end FiboResidue

namespace FiboMatrix

open FiboResidue
variable {S : Type*} [CommSemiring S]

theorem naturalDotValue_val (p : ℕ) [NeZero p] (φ : ZMod p →+* S) (x : S)
    (u : List (ZMod p)) (cols : List (List (ZMod p))) :
    naturalDotValue x (u.map ZMod.val) (cols.map (List.map ZMod.val)) =
      dotEval φ x u cols := by
  induction u generalizing cols with
  | nil => cases cols <;> simp [naturalDotValue,dotEval]
  | cons c cs ih =>
    cases cols with
    | nil => simp [naturalDotValue,dotEval]
    | cons v vs =>
      simp only [List.map_cons, naturalDotValue, dotEval, ih, ofDigits_val p φ x]
      rw [← map_natCast φ c.val, ZMod.natCast_zmod_val]

theorem value_applyColumns (p w : ℕ) [NeZero p] (φ : ZMod p →+* S) (x : S)
    (cols : List (List (ZMod p))) (fallback : List (ZMod p) → List (ZMod p))
    (goal : List (ZMod p) → S)
    (hf : ∀ u, value φ x (fallback u) = goal u)
    (hc : ∀ u, u.length ≤ cols.length → dotEval φ x u cols = goal u)
    (u : List (ZMod p)) :
    value φ x (applyColumns p (packColumns p w cols) fallback u) = goal u := by
  unfold applyColumns
  dsimp only
  split_ifs with h
  · rcases h with ⟨hlen,hbound⟩
    rw [value_nat_cast]
    change Nat.ofDigits x (FiboCert.bitUnpack w (2^w-1) (maxLength (cols.map (List.map ZMod.val)))
      (dot _ ((cols.map (List.map ZMod.val)).map (FiboCert.bitPack w)))) = _
    rw [naturalPacked_dot x w _ _ _ (fun v hv => length_le_maxLength hv) hbound,
      naturalDotValue_val p φ, hc u hlen]
  · exact hf u

def matrixStep (p d w : ℕ) (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (bits : List Bool) : List (ZMod p) → List (ZMod p) :=
  let xp := powerBits mult [0,1] bits
  let cs := powerColumns mult xp d
  applyColumns p (packColumns p w cs) (fun u => powerBits mult u bits)

theorem value_matrixStep (p d w : ℕ) [hp : Fact p.Prime] (φ : ZMod p →+* S)
    (x : S) (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (hm : ∀ u v, value φ x (mult u v) = value φ x u * value φ x v)
    (bits : List Bool) (hb : bitsValue bits = p) (u : List (ZMod p)) :
    value φ x (matrixStep p d w mult bits u) = value φ x u ^ p := by
  apply value_applyColumns
  · intro v
    rw [value_powerBits φ x mult hm, hb]
  · intro v hl
    have hl' : v.length ≤ d := by simpa only [powerColumns, length_columnsFrom] using hl
    rw [dotEval_powerColumns φ x mult hm _ v d hl', value_powerBits φ x mult hm, hb,
      show value φ x [0,1] = x by simp [value], value_pow_prime]

end FiboMatrix

namespace FiboMatrix
open FiboResidue OMA.S_oeis_a220947 Polynomial

-- Iterate the linear Frobenius map, keeping its action in the root algebra.
def iterVector {p : ℕ} (step : List (ZMod p) → List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => [0,1]
  | k+1 => step (iterVector step k)

theorem iter_value (n p : ℕ) (step : List (ZMod p) → List (ZMod p))
    (hs : ∀ u, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (step u) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u ^ p) (k : ℕ) :
    value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (iterVector step k) =
      AdjoinRoot.root (f p n) ^ (p ^ k) := by
  induction k with
  | zero => simp [iterVector,value]
  | succ k ih => rw [iterVector, hs, ih, ← pow_mul, ← pow_succ]

theorem irreducible_of_linear_scan (n p : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hmonic : (f p n).Monic) (hdegree : (f p n).natDegree = n)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (hm : ∀ u v, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (mult u v) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u *
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v)
    (step : List (ZMod p) → List (ZMod p))
    (hs : ∀ u, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (step u) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u ^ p)
    (a b : ℕ) (rows : List InverseWitness)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hscan : scanIterates step (checkFrobAt p n mult a b rows) 0 [0,1] n = true) :
    Irreducible (f p n) := by
  have each (k : ℕ) (hk : k ≤ n) :=
    scanIterates_sound step (checkFrobAt p n mult a b rows) (iterVector step)
      (fun _ => rfl) 0 n hscan k (Nat.zero_le k) (by omega)
  apply FiboCert.irreducible_of_quotient_tests hp hmonic hdegree hn
  · have hfin := each n (Nat.le_refl n)
    simp only [checkFrobAt, Bool.and_eq_true] at hfin
    have heq := compareMod_sound _ _ _ _ _ _ hfin.1
    simpa only [iter_value n p step hs, show value (AdjoinRoot.of (f p n))
        (AdjoinRoot.root (f p n)) [0,1] = AdjoinRoot.root (f p n) by simp [value]] using heq
  · intro q hq hqn
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (hcoverage ⟨q, by have := Nat.le_of_dvd hn hqn; omega⟩ hq hqn)
    change r.q = q at he
    subst q
    have hh := each (n / r.q) (Nat.div_le_self _ _)
    simp only [checkFrobAt, Bool.and_eq_true] at hh
    have hr' := List.all_eq_true.mp hh.2 r hr
    simp only [ite_true, eq_self] at hr'
    have eq := compareMod_sound _ _ _ _ _ _ hr'
    refine ⟨value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (r.coeff.map Nat.cast), ?_⟩
    rw [hm, value_add, iter_value n p step hs] at eq
    simpa [value, sub_eq_add_neg] using eq

end FiboMatrix

namespace FiboMatrix
open FiboResidue OMA.S_oeis_a220947

def natColumns (w : ℕ) (cs : List (List ℕ)) : PackedColumns :=
  ⟨w, maxLength cs, cs.length, cs.map (FiboCert.bitPack w), cs.map List.sum⟩

def applyNat (p : ℕ) (data : PackedColumns) (fallback : List ℕ → List ℕ)
    (u : List ℕ) : List ℕ :=
  if u.length ≤ data.count ∧ dot u data.sums < 2^data.width then
    (FiboCert.bitUnpack data.width (2^data.width-1) data.height (dot u data.words)).map (· % p)
  else fallback u

theorem naturalDotValue_eq {S : Type*} [CommSemiring S] (x : S)
    (u : List ℕ) (cs : List (List ℕ)) :
    naturalDotValue x u cs = dotEval (Nat.castRingHom S) x u cs := by
  induction u generalizing cs with
  | nil => cases cs <;> rfl
  | cons a as ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [naturalDotValue,dotEval, Nat.coe_castRingHom, nat_value_ofDigits, ih]

def natStep (p d w : ℕ) (mult : List ℕ → List ℕ → List ℕ)
    (bits : List Bool) : List ℕ → List ℕ :=
  let xp := powerBits mult [0,1] bits
  let cs := powerColumns mult xp d
  applyNat p (natColumns w cs) (fun u => powerBits mult u bits)

theorem value_natStep {S : Type*} [CommSemiring S] (p d w : ℕ)
    [Fact p.Prime] (φ : ZMod p →+* S) (x : S)
    (mult : List ℕ → List ℕ → List ℕ)
    (hm : ∀ u v, value (Nat.castRingHom S) x (mult u v) =
      value (Nat.castRingHom S) x u * value (Nat.castRingHom S) x v)
    (bits : List Bool) (hb : bitsValue bits = p) (u : List ℕ) :
    value (Nat.castRingHom S) x (natStep p d w mult bits u) =
      value (Nat.castRingHom S) x u ^ p := by
  let xp := powerBits mult [0,1] bits
  let cs := powerColumns mult xp d
  change value (Nat.castRingHom S) x (applyNat p (natColumns w cs) (fun v => powerBits mult v bits) u) = _
  unfold applyNat
  split_ifs with h
  · rcases h with ⟨hl,hbnd⟩
    rw [nat_value_mod p φ, nat_value_ofDigits]
    change Nat.ofDigits x (FiboCert.bitUnpack w (2^w-1) (maxLength cs)
      (dot u (cs.map (FiboCert.bitPack w)))) = _
    rw [naturalPacked_dot x w _ _ _ (fun v hv => length_le_maxLength hv) hbnd,
      naturalDotValue_eq]
    have hl' : u.length ≤ d := by
      change u.length ≤ (powerColumns mult xp d).length at hl
      simpa only [powerColumns, length_columnsFrom] using hl
    rw [show cs = powerColumns mult xp d from rfl,
      dotEval_powerColumns (Nat.castRingHom S) x mult hm xp u d hl']
    have he : value (Nat.castRingHom S) x xp = x ^ p := by
      rw [show xp = powerBits mult [0,1] bits from rfl, value_powerBits _ _ mult hm, hb]
      simp [value]
    rw [he]
    have hc := value_pow_prime p φ x (u.map Nat.cast)
    simpa only [value_nat_cast, nat_value_ofDigits] using hc.symm
  · rw [value_powerBits _ _ mult hm, hb]

end FiboMatrix
namespace FiboMatrix
open FiboResidue OMA.S_oeis_a220947

def iterState {A : Type*} (step : A → A) (first : A) : ℕ → A
  | 0 => first
  | k + 1 => step (iterState step first k)

theorem irreducible_of_states (n p : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hmonic : (f p n).Monic) (hdegree : (f p n).natDegree = n)
    (mult : List (ZMod p) → List (ZMod p) → List (ZMod p))
    (hm : ∀ u v, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (mult u v) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) u *
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) v)
    {A : Type*} (step : A → A) (first : A) (vec : A → List (ZMod p))
    (hfirst : value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (vec first) =
      AdjoinRoot.root (f p n))
    (hs : ∀ u, value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (vec (step u)) =
      value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (vec u) ^ p)
    (a b : ℕ) (rows : List InverseWitness)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hscan : scanIterates step (fun j u => checkFrobAt p n mult a b rows j (vec u)) 0 first n = true) :
    Irreducible (f p n) := by
  have hv (k : ℕ) : value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (vec (iterState step first k)) =
      AdjoinRoot.root (f p n) ^ (p ^ k) := by
    induction k with
    | zero => simpa [iterState] using hfirst
    | succ k ih => rw [iterState, hs, ih, ← pow_mul, ← pow_succ]
  have each (k : ℕ) (hk : k ≤ n) := scanIterates_sound step
    (fun j u => checkFrobAt p n mult a b rows j (vec u)) (iterState step first)
    (fun _ => rfl) 0 n hscan k (Nat.zero_le k) (by omega)
  apply FiboCert.irreducible_of_quotient_tests hp hmonic hdegree hn
  · have hfin := each n (Nat.le_refl n)
    simp only [checkFrobAt, Bool.and_eq_true] at hfin
    have heq := compareMod_sound _ _ _ _ _ _ hfin.1
    simpa only [hv, show value (AdjoinRoot.of (f p n))
        (AdjoinRoot.root (f p n)) [0,1] = AdjoinRoot.root (f p n) by simp [value]] using heq
  · intro q hq hqn
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (hcoverage ⟨q, by have := Nat.le_of_dvd hn hqn; omega⟩ hq hqn)
    change r.q = q at he
    subst q
    have hh := each (n / r.q) (Nat.div_le_self _ _)
    simp only [checkFrobAt, Bool.and_eq_true] at hh
    have hr' := List.all_eq_true.mp hh.2 r hr
    simp only [ite_true, eq_self] at hr'
    have eq := compareMod_sound _ _ _ _ _ _ hr'
    refine ⟨value (AdjoinRoot.of (f p n)) (AdjoinRoot.root (f p n)) (r.coeff.map Nat.cast), ?_⟩
    rw [hm, value_add, hv] at eq
    simpa [value, sub_eq_add_neg] using eq

theorem irreducible_of_natMatrixScan (n p w : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hmonic : (f p n).Monic) (hdegree : (f p n).natDegree = n)
    (bits : List Bool) (hb : bitsValue bits = p)
    (a b : ℕ) (rows : List InverseWitness)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hscan : scanIterates (natStep p (n+2) w (fibPackedNatMul p n) bits)
      (fun j u => checkFrobAt p n (fibPackedMul p n) a b rows j (u.map Nat.cast)) 0 [0,1] n = true) :
    Irreducible (f p n) := by
  let : Fact p.Prime := ⟨hp⟩
  apply irreducible_of_states n p hp hn hmonic hdegree _ (value_fibPackedMul p n)
    (natStep p (n+2) w (fibPackedNatMul p n) bits) [0,1] (fun u => u.map Nat.cast)
    ?_ ?_ a b rows hcoverage hscan
  · simp [value]
  · intro u
    simp only [value_nat_cast, ← nat_value_ofDigits]
    exact value_natStep p (n+2) w (AdjoinRoot.of (f p n)) _ _ (value_fibPackedNatMul p n) bits hb u

end FiboMatrix
namespace FiboMatrix
open FiboResidue OMA.S_oeis_a220947
private def rows1 : List InverseWitness := []
private def rows2 : List InverseWitness := [⟨2,[1, 2],1,0⟩]
private def rows3 : List InverseWitness := [⟨3,[0, 1],0,1⟩]
private def rows4 : List InverseWitness := [⟨2,[4, 1, 3, 7],10,2⟩]
private def rows5 : List InverseWitness := [⟨5,[2, 0, 2, 0, 2],0,0⟩]
private def rows6 : List InverseWitness := [⟨3,[0, 1, 1],0,1⟩, ⟨2,[1],0,0⟩]
private def rows7 : List InverseWitness := [⟨7,[0, 2, 1, 2, 2, 2, 3],2,1⟩]
private def rows8 : List InverseWitness := [⟨2,[1, 2, 2, 2, 1, 2, 2, 1],2,1⟩]
private def rows9 : List InverseWitness := [⟨3,[1, 1, 0, 0, 1, 1],0,1⟩]
private def rows10 : List InverseWitness := [⟨5,[9, 10, 7, 2, 3, 0, 0, 4, 0, 4],10,9⟩, ⟨2,[5, 10, 6, 7, 7, 6, 3, 7, 5, 8],10,9⟩]
private def rows11 : List InverseWitness := [⟨11,[1, 4, 3, 3, 3, 0, 4, 3, 4, 4, 1],3,0⟩]
private def rows12 : List InverseWitness := [⟨3,[7, 9, 15, 32, 15, 14, 0, 17, 33, 28, 24, 40],8,19⟩, ⟨2,[7, 19, 39, 27, 20, 25, 25, 39, 12, 28, 38, 29],8,19⟩]
private def rows13 : List InverseWitness := [⟨13,[52, 80, 144, 60, 126, 133, 27, 127, 154, 16, 11, 106, 40],13,19⟩]
private def rows14 : List InverseWitness := [⟨7,[29, 11, 3, 17, 12, 17, 8, 17, 21, 12, 21, 12, 25, 18],14,26⟩, ⟨2,[0, 17, 9, 17, 9, 5, 12, 29, 12, 12, 5, 10, 11, 28],14,26⟩]
private def rows15 : List InverseWitness := [⟨5,[0, 2, 21, 44, 71, 23, 17, 63, 29, 43, 56, 68, 13, 6, 60],18,24⟩, ⟨3,[62, 28, 57, 54, 21, 50, 25, 62, 23, 59, 19, 44, 43, 65, 9],13,7⟩]
private def rows16 : List InverseWitness := [⟨2,[24, 76, 2, 19, 8, 41, 55, 83, 47, 7, 52, 60, 15, 88, 69, 61],71,63⟩]
private def rows17 : List InverseWitness := [⟨17,[4, 1, 3, 2, 1, 1, 0, 0, 0, 0, 0, 4, 1, 3, 3, 4, 4],3,4⟩]
private def rows18 : List InverseWitness := [⟨3,[0, 3, 5, 1, 4, 4, 0, 3, 6, 2, 2, 2, 2, 0, 4, 0, 2, 4],4,3⟩, ⟨2,[4, 6, 1, 4, 1, 3, 1, 0, 5, 6, 3, 4, 3, 4, 4, 6, 3, 6],0,5⟩]
private def rows19 : List InverseWitness := [⟨19,[70, 28, 56, 18, 49, 25, 44, 46, 8, 17, 0, 3, 20, 12, 54, 0, 25, 32, 48],51,5⟩]
private def rows20 : List InverseWitness := [⟨5,[2, 10, 5, 4, 7, 1, 5, 2, 5, 9, 0, 1, 10, 1, 8, 3, 1, 8, 4, 6],2,10⟩, ⟨2,[0, 8, 0, 3, 7, 8, 10, 2, 2, 10, 5, 2, 3, 5, 5, 7, 3, 5, 9],2,10⟩]
private def rows21 : List InverseWitness := [⟨7,[1, 17, 12, 16, 22, 0, 12, 24, 16, 11, 1, 26, 15, 17, 20, 11, 18, 28, 13, 23, 5],7,25⟩, ⟨3,[15, 4, 2, 0, 10, 4, 0, 14, 10, 3, 20, 10, 3, 27, 22, 18, 24, 8, 26, 21, 25],7,25⟩]
private def rows22 : List InverseWitness := [⟨11,[3, 1, 0, 2, 0, 1, 2, 0, 4, 0, 2, 4, 0, 3, 0, 4, 3, 0, 1, 0, 3, 1],3,2⟩, ⟨2,[3, 1, 0, 4, 4, 3, 4, 2, 0, 0, 3, 0, 1, 2, 2, 3, 2, 4, 1, 1, 3, 1],3,2⟩]
private def rows23 : List InverseWitness := [⟨23,[92, 153, 150, 166, 10, 64, 119, 166, 65, 152, 28, 140, 45, 33, 71, 40, 53, 112, 184, 33, 48, 156, 37],18,77⟩]
private def rows24 : List InverseWitness := [⟨3,[21, 37, 18, 24, 33, 22, 11, 1, 40, 22, 3, 16, 9, 24, 23, 5, 9, 34, 2, 1, 17, 3, 0, 13],32,29⟩, ⟨2,[3, 23, 30, 4, 36, 6, 28, 26, 1, 27, 12, 38, 25, 29, 31, 5, 1, 6, 1, 12, 28, 29, 36, 10],32,29⟩]
private def rows25 : List InverseWitness := [⟨5,[76, 73, 12, 38, 16, 2, 12, 16, 26, 51, 41, 20, 35, 32, 81, 38, 10, 6, 81, 77, 82, 33, 36, 14, 11],41,43⟩]
private def rows26 : List InverseWitness := [⟨13,[20, 47, 50, 52, 22, 4, 31, 15, 36, 59, 18, 59, 6, 37, 2, 36, 9, 41, 24, 5, 36, 31, 41, 16, 49, 49],25,11⟩, ⟨2,[12, 8, 56, 17, 46, 34, 6, 4, 2, 18, 53, 55, 14, 41, 42, 16, 42, 24, 14, 37, 58, 8, 50, 54, 0, 22],25,11⟩]
private def rows27 : List InverseWitness := [⟨3,[1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1],1,1⟩]
private def rows28 : List InverseWitness := [⟨7,[26, 21, 39, 14, 35, 3, 37, 3, 35, 6, 24, 1, 27, 36, 3, 41, 18, 28, 23, 35, 18, 6, 16, 41, 22, 30, 36, 31],31,12⟩, ⟨2,[23, 19, 14, 22, 29, 4, 35, 19, 12, 4, 12, 21, 14, 37, 19, 20, 16, 30, 3, 29, 9, 4, 10, 8, 8, 3, 35, 25],31,12⟩]
private def rows29 : List InverseWitness := [⟨29,[2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],0,0⟩]
private def rows30 : List InverseWitness := [⟨5,[10, 30, 1, 16, 19, 12, 26, 13, 5, 12, 12, 16, 30, 30, 21, 1, 18, 8, 14, 15, 13, 9, 11, 29, 20, 2, 1, 11, 25, 23],30,29⟩, ⟨3,[26, 30, 18, 14, 24, 3, 28, 12, 17, 0, 13, 27, 4, 14, 17, 23, 26, 22, 11, 29, 2, 25, 30, 2, 12, 13, 22, 22, 23, 7],30,29⟩, ⟨2,[15, 30, 16, 27, 7, 15, 15, 3, 1, 16, 22, 2, 18, 25, 12, 4, 5, 24, 15, 0, 27, 14, 15, 7, 2, 19, 25, 28, 5, 18],30,29⟩]
private def rows31 : List InverseWitness := [⟨31,[0, 5, 2, 7, 2, 12, 11, 3, 12, 11, 8, 11, 11, 5, 0, 9, 11, 5, 1, 6, 12, 1, 5, 4, 2, 7, 2, 9, 0, 3, 5],6,3⟩]
private def rows32 : List InverseWitness := [⟨2,[104, 98, 5, 47, 26, 145, 97, 162, 139, 183, 33, 122, 173, 145, 183, 168, 35, 176, 147, 162, 126, 131, 154, 136, 85, 114, 105, 141, 174, 91, 63, 111],152,145⟩]
private def rows33 : List InverseWitness := [⟨11,[1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1],1,0⟩, ⟨3,[0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1],1,0⟩]
private def rows34 : List InverseWitness := [⟨17,[4, 37, 56, 12, 50, 27, 1, 9, 59, 25, 36, 22, 14, 31, 15, 7, 28, 44, 49, 29, 49, 43, 30, 12, 2, 34, 32, 11, 47, 60, 36, 51, 56, 18],44,19⟩, ⟨2,[40, 43, 13, 36, 50, 33, 25, 57, 48, 29, 52, 55, 23, 19, 40, 41, 17, 50, 51, 20, 17, 32, 13, 17, 51, 43, 10, 15, 39, 35, 40, 31, 42, 51],44,19⟩]
private def rows35 : List InverseWitness := [⟨7,[22, 70, 97, 19, 49, 20, 51, 56, 24, 53, 68, 77, 5, 70, 2, 46, 68, 45, 16, 46, 1, 55, 87, 89, 37, 74, 91, 32, 102, 65, 48, 81, 77, 74, 90],37,34⟩, ⟨5,[61, 95, 6, 44, 94, 56, 33, 58, 91, 28, 58, 94, 43, 10, 36, 83, 96, 13, 51, 11, 59, 69, 3, 0, 35, 37, 80, 51, 59, 16, 22, 2, 25, 50, 15],74,84⟩]
private def rows36 : List InverseWitness := [⟨3,[1, 31, 4, 38, 30, 43, 55, 59, 71, 57, 54, 71, 64, 42, 1, 25, 26, 69, 6, 28, 37, 12, 12, 43, 26, 0, 86, 10, 77, 60, 19, 66, 22, 33, 81, 49],93,21⟩, ⟨2,[54, 93, 90, 73, 55, 19, 5, 44, 57, 58, 14, 82, 32, 59, 40, 79, 58, 2, 9, 92, 18, 37, 15, 79, 20, 40, 0, 84, 35, 84, 94, 95, 19, 0, 74, 25],93,21⟩]
private def rows37 : List InverseWitness := [⟨37,[41, 32, 79, 67, 94, 90, 39, 58, 34, 93, 61, 102, 62, 23, 88, 20, 7, 20, 53, 76, 86, 60, 29, 68, 78, 32, 89, 23, 76, 83, 89, 98, 22, 15, 20, 81, 1],82,44⟩]
private def rows38 : List InverseWitness := [⟨19,[39, 12, 9, 33, 35, 27, 12, 45, 41, 25, 12, 44, 35, 46, 42, 39, 29, 24, 32, 16, 28, 35, 29, 20, 22, 8, 40, 31, 17, 14, 32, 13, 5, 16, 41, 10, 8, 10],5,13⟩, ⟨2,[28, 25, 24, 43, 24, 35, 35, 37, 32, 34, 3, 30, 22, 28, 42, 4, 1, 38, 31, 35, 24, 36, 20, 40, 7, 42, 19, 36, 41, 23, 41, 30, 4, 43, 16, 12, 28, 10],43,42⟩]
private def rows39 : List InverseWitness := [⟨13,[203, 216, 148, 147, 288, 42, 51, 343, 11, 342, 194, 241, 253, 324, 359, 130, 2, 61, 319, 34, 352, 239, 172, 367, 138, 315, 201, 273, 298, 43, 137, 200, 176, 247, 315, 58, 164, 298, 78],314,313⟩, ⟨3,[267, 270, 178, 140, 10, 204, 351, 97, 351, 18, 61, 191, 378, 21, 14, 58, 141, 238, 222, 213, 6, 276, 53, 244, 171, 37, 159, 157, 350, 379, 359, 48, 175, 176, 45, 180, 285, 13, 202],227,243⟩]
private def rows40 : List InverseWitness := [⟨5,[14, 219, 72, 80, 298, 168, 83, 199, 282, 121, 159, 68, 36, 76, 159, 328, 77, 164, 174, 32, 150, 298, 174, 180, 148, 27, 189, 149, 259, 310, 130, 176, 248, 214, 176, 54, 232, 65, 348, 234],82,232⟩, ⟨2,[53, 121, 350, 95, 233, 169, 329, 329, 63, 180, 51, 83, 350, 200, 257, 287, 87, 98, 228, 228, 315, 92, 358, 205, 8, 299, 273, 139, 221, 100, 210, 58, 240, 96, 322, 62, 65, 211, 103, 44],82,232⟩]
private def rows41 : List InverseWitness := [⟨41,[8, 85, 82, 28, 12, 83, 85, 85, 69, 36, 84, 10, 65, 10, 70, 81, 43, 36, 61, 6, 78, 27, 66, 45, 39, 70, 12, 81, 42, 40, 21, 88, 61, 59, 11, 71, 13, 6, 43, 55, 23],64,46⟩]
private def rows42 : List InverseWitness := [⟨7,[1, 6, 1, 1, 2, 10, 11, 7, 11, 3, 1, 4, 11, 14, 13, 1, 13, 11, 2, 1, 0, 11, 11, 3, 3, 5, 8, 4, 9, 11, 7, 14, 3, 2, 3, 1, 10, 7, 6, 4, 9, 10],9,9⟩, ⟨3,[1, 0, 6, 2, 4, 11, 5, 12, 15, 2, 16, 4, 10, 2, 14, 6, 16, 11, 14, 16, 12, 14, 7, 2, 0, 12, 13, 11, 6, 13, 4, 2, 4, 11, 3, 14, 6, 7, 14, 13, 15, 5],9,9⟩, ⟨2,[4, 11, 0, 4, 7, 13, 10, 12, 16, 14, 16, 15, 3, 9, 16, 7, 13, 5, 16, 13, 14, 0, 1, 0, 13, 5, 12, 7, 2, 0, 10, 11, 2, 2, 8, 15, 15, 6, 10, 13, 6, 14],14,11⟩]
private def rows43 : List InverseWitness := [⟨43,[63, 74, 98, 39, 154, 1, 150, 22, 84, 34, 104, 190, 18, 73, 163, 49, 39, 104, 62, 184, 48, 168, 95, 138, 113, 143, 40, 99, 20, 117, 82, 64, 38, 110, 122, 108, 22, 22, 74, 98, 133, 75, 93],18,30⟩]
private def rows44 : List InverseWitness := [⟨11,[54, 394, 955, 1094, 625, 1316, 308, 1365, 829, 1090, 824, 818, 706, 745, 1190, 721, 50, 921, 1512, 486, 1390, 322, 1417, 1099, 507, 42, 880, 1147, 1405, 1387, 668, 242, 325, 18, 403, 102, 1519, 750, 1080, 607, 993, 1362, 602, 924],228,1058⟩, ⟨2,[1522, 1205, 1129, 835, 808, 888, 1141, 288, 981, 1248, 6, 51, 820, 225, 1111, 504, 1569, 737, 1170, 172, 94, 413, 735, 58, 1369, 1466, 1259, 531, 1077, 351, 408, 367, 1328, 1392, 349, 1250, 1162, 1186, 1136, 1430, 843, 936, 1403, 112],228,1058⟩]
private def rows45 : List InverseWitness := [⟨5,[84, 162, 6, 84, 146, 169, 53, 30, 156, 177, 92, 40, 4, 47, 114, 46, 113, 173, 103, 185, 10, 126, 35, 183, 16, 29, 1, 96, 130, 45, 122, 23, 16, 27, 40, 163, 164, 173, 58, 92, 71, 99, 31, 94, 160],170,75⟩, ⟨3,[55, 127, 72, 173, 77, 41, 91, 21, 79, 0, 58, 82, 12, 157, 169, 39, 91, 89, 160, 136, 82, 49, 180, 47, 108, 184, 117, 155, 23, 15, 128, 12, 40, 75, 47, 134, 81, 68, 145, 58, 64, 51, 182, 66, 93],2,28⟩]
private def rows46 : List InverseWitness := [⟨23,[28, 145, 117, 118, 59, 148, 23, 94, 109, 124, 143, 24, 78, 161, 59, 105, 122, 33, 51, 133, 43, 103, 97, 38, 147, 81, 101, 51, 137, 19, 41, 94, 151, 142, 18, 49, 66, 5, 2, 11, 71, 77, 95, 159, 0, 38],83,104⟩, ⟨2,[157, 86, 143, 4, 34, 119, 15, 124, 99, 112, 105, 124, 48, 38, 18, 0, 25, 55, 32, 157, 77, 94, 3, 28, 16, 8, 130, 159, 117, 105, 12, 74, 6, 57, 114, 24, 36, 83, 21, 20, 23, 62, 141, 131, 150, 8],76,68⟩]
private def rows47 : List InverseWitness := [⟨47,[0, 2, 1, 2, 2, 2, 3, 0, 1, 1, 3, 4, 2, 4, 1, 4, 0, 1, 2, 0, 0, 2, 1, 2, 2, 2, 3, 0, 1, 1, 3, 4, 2, 4, 1, 4, 0, 1, 2, 0, 0, 2, 1, 2, 2, 2, 3],2,1⟩]
private def rows48 : List InverseWitness := [⟨3,[173, 90, 104, 159, 32, 24, 203, 117, 99, 134, 185, 193, 62, 63, 303, 167, 195, 170, 84, 299, 283, 297, 58, 142, 239, 144, 249, 229, 2, 325, 165, 183, 228, 162, 259, 102, 168, 14, 160, 26, 164, 101, 200, 191, 64, 76, 28, 102],233,270⟩, ⟨2,[217, 237, 26, 272, 78, 144, 334, 274, 116, 4, 0, 104, 33, 74, 233, 24, 260, 252, 321, 75, 173, 276, 59, 34, 273, 322, 158, 211, 180, 198, 111, 6, 35, 226, 97, 206, 321, 112, 2, 102, 133, 237, 107, 291, 127, 193, 205, 93],233,270⟩]
private def rows49 : List InverseWitness := [⟨7,[17, 266, 49, 139, 287, 191, 257, 3, 115, 155, 177, 136, 252, 20, 74, 29, 196, 211, 328, 2, 281, 306, 341, 119, 233, 319, 147, 131, 172, 274, 259, 97, 320, 234, 172, 189, 35, 83, 189, 0, 287, 29, 239, 27, 167, 240, 171, 270, 91],51,219⟩]
private def rows50 : List InverseWitness := [⟨5,[16, 2, 21, 2, 4, 14, 8, 4, 1, 21, 13, 19, 10, 18, 12, 16, 1, 22, 5, 15, 13, 13, 11, 9, 12, 19, 11, 2, 10, 3, 18, 2, 7, 19, 14, 16, 9, 7, 11, 5, 12, 5, 18, 20, 15, 14, 8, 1, 1, 19],19,1⟩, ⟨2,[0, 14, 22, 6, 19, 2, 12, 6, 4, 1, 14, 20, 14, 2, 3, 12, 10, 9, 14, 17, 4, 2, 14, 6, 3, 5, 1, 9, 8, 10, 12, 2, 18, 7, 13, 2, 5, 11, 17, 18, 6, 2, 3, 6, 15, 5, 14, 4, 5, 14],11,3⟩]
private def rows51 : List InverseWitness := [⟨17,[53, 113, 3, 105, 10, 39, 7, 29, 125, 52, 101, 9, 124, 83, 20, 134, 130, 88, 65, 106, 5, 76, 124, 115, 140, 111, 77, 9, 20, 34, 96, 133, 16, 3, 108, 48, 5, 100, 25, 99, 33, 128, 65, 82, 79, 96, 28, 49, 123, 82],32,109⟩, ⟨3,[22, 34, 95, 27, 101, 127, 23, 97, 40, 59, 28, 134, 10, 116, 98, 58, 144, 92, 116, 15, 129, 22, 57, 143, 34, 75, 8, 0, 21, 120, 69, 9, 108, 136, 86, 73, 22, 22, 80, 82, 14, 132, 70, 11, 126, 134, 92, 134, 126, 99, 47],32,109⟩]
private def rows52 : List InverseWitness := [⟨13,[151, 26, 2, 101, 156, 25, 23, 61, 56, 148, 143, 9, 121, 24, 150, 87, 168, 81, 68, 103, 187, 189, 146, 188, 165, 37, 51, 38, 27, 179, 181, 135, 142, 88, 94, 92, 99, 33, 31, 24, 123, 76, 83, 160, 28, 175, 164, 25, 144, 190, 131, 110],57,41⟩, ⟨2,[128, 47, 26, 33, 148, 170, 95, 37, 122, 179, 189, 151, 36, 149, 142, 10, 59, 169, 145, 139, 71, 15, 92, 174, 56, 55, 67, 88, 188, 116, 0, 100, 58, 173, 11, 33, 144, 165, 23, 178, 37, 183, 133, 157, 98, 120, 2, 11, 161, 15, 26, 159],57,41⟩]
private def rows53 : List InverseWitness := [⟨53,[186, 176, 141, 82, 114, 18, 63, 91, 101, 78, 110, 66, 104, 183, 179, 15, 156, 81, 136, 106, 54, 143, 13, 9, 3, 114, 31, 189, 128, 51, 65, 35, 178, 101, 145, 141, 1, 193, 160, 91, 130, 165, 141, 34, 85, 70, 184, 170, 34, 0, 60, 54, 98],44,156⟩]
private def rows54 : List InverseWitness := [⟨3,[92, 133, 60, 83, 133, 30, 107, 173, 110, 128, 190, 198, 92, 120, 110, 18, 44, 134, 104, 141, 165, 147, 202, 55, 89, 164, 156, 85, 7, 35, 140, 13, 171, 139, 78, 164, 11, 99, 29, 44, 209, 25, 70, 10, 30, 210, 131, 174, 58, 172, 199, 123, 183, 164],177,70⟩, ⟨2,[51, 91, 56, 91, 137, 214, 14, 226, 166, 20, 70, 193, 22, 117, 51, 195, 66, 41, 139, 4, 38, 34, 180, 93, 185, 159, 199, 158, 0, 55, 191, 60, 45, 102, 177, 186, 183, 69, 229, 165, 42, 19, 65, 95, 73, 198, 222, 196, 5, 12, 78, 110, 181, 218],69,225⟩]
private def rows55 : List InverseWitness := [⟨11,[18, 100, 97, 63, 170, 28, 53, 54, 33, 41, 9, 101, 87, 106, 140, 55, 141, 136, 172, 25, 158, 29, 21, 111, 32, 10, 4, 18, 55, 20, 126, 137, 146, 58, 31, 52, 126, 16, 108, 126, 102, 26, 118, 64, 136, 72, 76, 128, 82, 10, 116, 18, 127, 31, 149],134,163⟩, ⟨5,[52, 67, 171, 159, 159, 138, 76, 69, 69, 105, 165, 30, 42, 60, 24, 110, 43, 171, 140, 33, 74, 139, 4, 4, 28, 10, 130, 30, 25, 0, 3, 72, 158, 137, 85, 164, 148, 45, 142, 14, 132, 45, 2, 56, 74, 7, 168, 125, 84, 103, 19, 83, 82, 171, 110],147,21⟩]
private def rows56 : List InverseWitness := [⟨7,[181, 11, 64, 509, 510, 81, 155, 571, 86, 355, 493, 522, 396, 65, 406, 528, 66, 235, 443, 321, 349, 315, 122, 387, 105, 403, 437, 259, 286, 449, 462, 221, 141, 11, 433, 333, 253, 598, 484, 125, 134, 58, 502, 225, 157, 182, 283, 482, 501, 91, 615, 569, 441, 292, 520, 158],540,472⟩, ⟨2,[505, 349, 160, 223, 424, 288, 516, 550, 486, 466, 324, 348, 381, 402, 430, 142, 549, 12, 440, 246, 163, 386, 140, 362, 167, 64, 154, 579, 336, 465, 465, 431, 118, 334, 317, 555, 345, 606, 290, 80, 33, 255, 227, 11, 250, 377, 283, 397, 141, 276, 65, 605, 118, 186, 150, 345],540,472⟩]
private def rows57 : List InverseWitness := [⟨19,[159, 165, 546, 201, 94, 141, 215, 218, 195, 478, 48, 360, 471, 389, 278, 47, 519, 268, 145, 326, 64, 101, 169, 331, 109, 206, 578, 300, 345, 218, 11, 219, 484, 541, 501, 452, 106, 523, 94, 289, 111, 383, 399, 266, 306, 522, 307, 98, 145, 532, 347, 35, 47, 334, 196, 128, 88],279,533⟩, ⟨3,[356, 591, 488, 240, 189, 367, 589, 382, 214, 270, 526, 510, 23, 583, 171, 105, 143, 447, 217, 336, 314, 367, 368, 528, 482, 365, 272, 483, 147, 512, 66, 86, 78, 197, 285, 75, 390, 391, 511, 534, 344, 277, 276, 331, 153, 138, 516, 305, 524, 488, 164, 367, 397, 135, 482, 389, 567],461,277⟩]
private def rows58 : List InverseWitness := [⟨29,[57, 58, 55, 2, 51, 11, 37, 37, 52, 55, 38, 46, 4, 0, 58, 23, 8, 5, 45, 26, 54, 3, 55, 34, 57, 27, 16, 16, 40, 0, 56, 11, 53, 17, 44, 24, 36, 23, 53, 24, 15, 18, 33, 17, 20, 25, 30, 47, 25, 32, 25, 44, 35, 51, 55, 26, 11, 4],58,57⟩, ⟨2,[29, 58, 30, 55, 7, 43, 1, 0, 21, 35, 9, 0, 58, 44, 20, 2, 46, 24, 41, 32, 38, 14, 33, 51, 39, 25, 58, 54, 20, 46, 37, 17, 16, 13, 46, 54, 7, 1, 8, 4, 54, 29, 55, 23, 13, 19, 25, 31, 47, 27, 30, 30, 36, 50, 25, 42, 5, 32],58,57⟩]
private def rows59 : List InverseWitness := [⟨59,[86, 54, 110, 17, 33, 41, 66, 12, 53, 90, 70, 104, 47, 87, 70, 29, 78, 58, 68, 81, 3, 2, 88, 99, 30, 7, 51, 13, 18, 17, 89, 29, 74, 35, 68, 111, 46, 53, 88, 97, 9, 79, 26, 76, 25, 49, 17, 86, 105, 39, 61, 6, 43, 15, 78, 66, 39, 66, 6],96,64⟩]
private def rows60 : List InverseWitness := [⟨5,[142, 112, 103, 35, 144, 145, 134, 3, 14, 61, 126, 137, 109, 126, 83, 63, 123, 2, 34, 63, 84, 121, 93, 12, 112, 14, 40, 8, 140, 6, 67, 65, 69, 78, 43, 55, 53, 26, 141, 75, 25, 142, 117, 39, 113, 88, 140, 92, 117, 67, 29, 36, 136, 70, 73, 0, 113, 70, 42, 24],115,74⟩, ⟨3,[128, 99, 146, 31, 94, 132, 61, 76, 97, 10, 47, 123, 81, 123, 31, 45, 143, 61, 97, 94, 40, 120, 19, 111, 104, 53, 27, 102, 52, 81, 45, 115, 104, 95, 110, 14, 34, 116, 107, 39, 111, 20, 31, 91, 139, 95, 65, 101, 134, 115, 148, 47, 15, 147, 16, 103, 134, 84, 19, 107],115,74⟩, ⟨2,[102, 56, 118, 117, 119, 6, 133, 121, 57, 51, 3, 113, 147, 106, 130, 31, 76, 64, 123, 134, 59, 69, 79, 109, 126, 142, 21, 39, 85, 87, 125, 4, 108, 14, 116, 58, 136, 22, 9, 140, 111, 15, 143, 61, 15, 123, 146, 92, 71, 5, 84, 70, 94, 24, 51, 28, 80, 50, 17, 76],115,74⟩]
private def rows61 : List InverseWitness := [⟨61,[118, 131, 27, 106, 7, 28, 24, 65, 101, 18, 179, 67, 170, 173, 79, 182, 168, 164, 91, 95, 111, 129, 66, 53, 127, 108, 99, 151, 36, 139, 0, 86, 118, 118, 118, 69, 11, 107, 31, 135, 20, 129, 9, 162, 86, 85, 80, 158, 178, 76, 107, 128, 90, 138, 142, 173, 161, 155, 11, 133, 152],74,29⟩]
private def rows62 : List InverseWitness := [⟨31,[9, 20, 13, 19, 7, 13, 16, 6, 24, 25, 28, 6, 9, 9, 22, 12, 16, 5, 21, 7, 1, 1, 19, 7, 1, 12, 25, 1, 28, 22, 5, 6, 14, 3, 10, 4, 4, 10, 11, 14, 20, 16, 8, 8, 3, 18, 20, 20, 27, 26, 4, 6, 26, 18, 20, 3, 12, 9, 17, 19, 4, 4],16,0⟩, ⟨2,[5, 20, 15, 4, 6, 5, 28, 6, 12, 24, 2, 21, 20, 9, 24, 17, 12, 20, 19, 12, 7, 19, 11, 21, 2, 24, 20, 13, 2, 26, 7, 2, 16, 15, 6, 17, 19, 23, 17, 26, 11, 3, 7, 2, 24, 2, 14, 25, 11, 11, 8, 21, 7, 6, 12, 11, 11, 12, 26, 12, 21, 26],16,0⟩]
private def rows63 : List InverseWitness := [⟨7,[59, 55, 117, 12, 6, 117, 63, 119, 83, 52, 89, 79, 83, 20, 70, 69, 52, 85, 43, 111, 127, 21, 15, 97, 55, 38, 34, 122, 74, 123, 92, 41, 94, 92, 101, 108, 100, 22, 18, 123, 10, 21, 119, 32, 113, 82, 126, 116, 4, 29, 19, 109, 98, 97, 12, 96, 33, 81, 83, 121, 85, 5, 56],5,69⟩, ⟨3,[83, 54, 42, 32, 2, 74, 49, 68, 16, 4, 109, 23, 19, 37, 91, 10, 117, 109, 92, 63, 120, 58, 78, 44, 79, 113, 70, 120, 0, 115, 83, 62, 22, 30, 68, 33, 78, 45, 76, 124, 117, 75, 7, 91, 18, 107, 91, 92, 77, 22, 35, 105, 74, 119, 32, 65, 99, 32, 68, 97, 21, 25, 22],5,69⟩]
private def rows64 : List InverseWitness := [⟨2,[127, 239, 132, 34, 407, 93, 160, 83, 192, 333, 528, 426, 458, 287, 290, 43, 150, 146, 9, 5, 12, 246, 309, 501, 184, 298, 290, 148, 37, 492, 54, 42, 538, 6, 146, 551, 25, 347, 332, 155, 271, 428, 375, 57, 320, 236, 142, 194, 58, 425, 443, 6, 535, 439, 233, 553, 207, 421, 470, 124, 425, 367, 458, 466],85,422⟩]
private def rows65 : List InverseWitness := [⟨13,[584, 402, 170, 189, 138, 555, 316, 595, 738, 390, 763, 520, 700, 507, 158, 203, 607, 354, 769, 503, 530, 855, 159, 805, 44, 333, 702, 694, 155, 503, 21, 447, 535, 840, 549, 831, 11, 548, 428, 468, 258, 71, 765, 370, 454, 44, 513, 750, 621, 48, 474, 342, 93, 71, 359, 48, 463, 236, 789, 55, 673, 346, 420, 242, 653],49,689⟩, ⟨5,[244, 34, 16, 701, 436, 499, 519, 122, 71, 169, 759, 504, 560, 325, 468, 449, 769, 359, 826, 264, 507, 95, 544, 87, 327, 165, 180, 58, 476, 808, 17, 455, 66, 721, 536, 603, 667, 771, 25, 286, 441, 808, 716, 83, 280, 390, 346, 24, 216, 601, 453, 414, 236, 801, 652, 379, 602, 673, 485, 125, 627, 175, 737, 342, 269],825,51⟩]
private def rows66 : List InverseWitness := [⟨11,[57, 56, 24, 28, 25, 4, 6, 3, 55, 18, 1, 53, 43, 57, 11, 17, 49, 33, 31, 16, 8, 58, 29, 30, 31, 30, 22, 46, 55, 4, 18, 44, 48, 14, 55, 57, 13, 59, 22, 22, 10, 24, 34, 34, 22, 25, 30, 14, 43, 0, 13, 24, 40, 57, 40, 37, 40, 46, 47, 36, 9, 14, 11, 60, 11, 3],21,50⟩, ⟨3,[8, 3, 53, 60, 47, 19, 60, 55, 11, 24, 60, 59, 38, 59, 31, 2, 53, 34, 58, 55, 56, 8, 11, 20, 37, 34, 1, 58, 20, 20, 27, 1, 42, 17, 51, 2, 0, 6, 44, 11, 18, 56, 14, 25, 49, 46, 36, 9, 53, 3, 32, 1, 1, 47, 59, 14, 43, 37, 29, 26, 13, 20, 2, 47, 14, 35],21,50⟩, ⟨2,[6, 45, 36, 30, 8, 6, 57, 56, 56, 4, 18, 41, 5, 58, 41, 39, 30, 52, 13, 20, 19, 19, 14, 27, 0, 37, 40, 55, 17, 46, 31, 48, 27, 35, 49, 55, 50, 24, 32, 6, 18, 24, 45, 21, 58, 38, 51, 44, 46, 48, 5, 27, 10, 15, 39, 24, 56, 24, 45, 13, 20, 9, 31, 18, 31, 19],21,50⟩]
private def rows67 : List InverseWitness := [⟨67,[19, 25, 28, 7, 45, 19, 64, 45, 38, 7, 50, 9, 8, 15, 17, 59, 63, 23, 47, 67, 38, 62, 1, 69, 20, 40, 6, 70, 68, 48, 35, 44, 46, 45, 9, 4, 45, 29, 57, 1, 68, 21, 42, 1, 14, 36, 44, 46, 10, 7, 44, 35, 49, 18, 39, 3, 20, 23, 12, 36, 37, 34, 29, 14, 32, 45, 12],33,13⟩]
private def rows68 : List InverseWitness := [⟨17,[104, 176, 20, 178, 102, 231, 75, 181, 154, 231, 27, 192, 126, 131, 171, 20, 65, 149, 251, 137, 41, 196, 194, 191, 10, 94, 57, 102, 86, 236, 40, 60, 96, 208, 97, 20, 104, 212, 50, 112, 215, 26, 101, 241, 199, 91, 174, 77, 25, 141, 32, 162, 15, 54, 9, 171, 61, 257, 61, 55, 133, 82, 85, 246, 21, 39, 32, 45],217,31⟩, ⟨2,[197, 93, 162, 150, 108, 252, 31, 12, 130, 128, 166, 97, 252, 145, 0, 37, 206, 204, 158, 21, 188, 152, 156, 60, 3, 103, 263, 154, 124, 205, 153, 79, 21, 244, 162, 191, 206, 63, 132, 81, 48, 16, 164, 166, 89, 15, 48, 57, 145, 105, 28, 196, 158, 113, 129, 201, 253, 112, 64, 9, 239, 268, 153, 50, 163, 155, 113, 24],217,31⟩]
private def rows69 : List InverseWitness := [⟨23,[79, 585, 148, 363, 170, 632, 79, 152, 380, 433, 9, 454, 387, 27, 8, 440, 382, 151, 279, 44, 530, 142, 50, 611, 370, 168, 385, 581, 352, 606, 295, 62, 403, 201, 532, 134, 571, 537, 417, 514, 527, 603, 454, 105, 131, 381, 589, 619, 296, 280, 656, 455, 552, 576, 312, 174, 472, 201, 563, 118, 521, 147, 552, 489, 354, 565, 127, 602, 88],264,64⟩, ⟨3,[317, 589, 479, 404, 174, 81, 131, 453, 501, 38, 596, 29, 330, 594, 478, 262, 146, 399, 395, 159, 230, 85, 118, 413, 117, 527, 340, 581, 508, 0, 335, 123, 523, 537, 457, 61, 147, 495, 472, 88, 381, 252, 649, 3, 380, 263, 354, 6, 30, 424, 292, 488, 38, 193, 180, 131, 539, 385, 156, 3, 631, 567, 363, 102, 59, 282, 51, 384, 67],264,64⟩]
private def rows70 : List InverseWitness := [⟨7,[10, 70, 32, 25, 41, 8, 43, 50, 60, 8, 30, 18, 21, 28, 42, 39, 70, 26, 54, 19, 69, 34, 56, 41, 44, 31, 8, 62, 44, 30, 29, 69, 49, 70, 18, 63, 54, 63, 36, 36, 36, 44, 55, 41, 25, 57, 9, 48, 2, 5, 8, 16, 55, 59, 32, 18, 59, 47, 40, 67, 12, 5, 25, 54, 57, 56, 28, 60, 34, 63],70,69⟩, ⟨5,[11, 70, 35, 21, 51, 61, 7, 57, 35, 11, 49, 68, 42, 0, 58, 42, 3, 10, 9, 27, 43, 20, 48, 54, 8, 43, 53, 41, 49, 6, 66, 2, 25, 7, 20, 15, 50, 19, 22, 60, 32, 21, 17, 62, 45, 56, 40, 4, 28, 43, 52, 62, 57, 9, 40, 52, 39, 45, 13, 45, 45, 7, 37, 49, 50, 16, 8, 51, 30, 62],70,69⟩, ⟨2,[35, 70, 36, 67, 7, 55, 66, 12, 3, 12, 8, 61, 49, 38, 16, 43, 28, 52, 65, 6, 58, 39, 69, 11, 67, 47, 68, 34, 27, 69, 31, 27, 17, 57, 68, 70, 25, 28, 41, 68, 7, 37, 28, 69, 28, 32, 3, 13, 13, 32, 43, 30, 34, 16, 19, 16, 56, 68, 4, 14, 56, 55, 41, 0, 24, 50, 25, 48, 5, 38],70,69⟩]
private def rows71 : List InverseWitness := [⟨71,[28, 15, 41, 12, 1, 21, 12, 39, 36, 14, 43, 49, 31, 7, 2, 20, 6, 48, 7, 35, 32, 3, 20, 26, 26, 32, 33, 12, 1, 21, 17, 13, 14, 38, 2, 6, 11, 47, 16, 23, 37, 7, 4, 51, 32, 38, 4, 12, 48, 10, 42, 22, 8, 4, 32, 10, 47, 26, 0, 3, 7, 7, 21, 11, 47, 6, 19, 2, 41, 48, 42],35,36⟩]
private def rows72 : List InverseWitness := [⟨3,[214, 164, 84, 168, 110, 13, 181, 188, 45, 26, 154, 225, 45, 138, 143, 170, 58, 65, 6, 150, 37, 124, 170, 210, 39, 169, 193, 223, 74, 34, 188, 223, 77, 39, 123, 197, 156, 155, 121, 149, 83, 25, 117, 51, 95, 60, 0, 30, 184, 129, 168, 177, 181, 77, 200, 11, 232, 181, 132, 201, 124, 155, 24, 197, 194, 42, 78, 61, 198, 0, 208, 193],129,171⟩, ⟨2,[181, 226, 159, 16, 35, 190, 190, 2, 110, 112, 208, 220, 153, 81, 202, 130, 74, 183, 86, 194, 214, 149, 51, 79, 15, 40, 115, 147, 126, 135, 135, 150, 21, 202, 60, 220, 7, 232, 131, 192, 62, 139, 150, 127, 138, 142, 2, 189, 86, 42, 199, 151, 101, 93, 67, 114, 133, 55, 123, 159, 167, 33, 47, 81, 31, 86, 54, 11, 17, 20, 17, 17],129,171⟩]
private def rows73 : List InverseWitness := [⟨73,[32, 340, 154, 169, 407, 298, 58, 182, 32, 397, 55, 302, 215, 448, 360, 249, 380, 319, 118, 306, 114, 116, 442, 372, 340, 316, 208, 94, 243, 430, 223, 189, 169, 420, 184, 342, 187, 191, 2, 8, 89, 279, 22, 341, 121, 267, 133, 119, 424, 164, 396, 451, 144, 309, 331, 288, 105, 206, 37, 411, 325, 74, 375, 346, 187, 299, 79, 255, 273, 175, 58, 273, 156],162,338⟩]
private def rows74 : List InverseWitness := [⟨37,[72, 689, 409, 505, 494, 922, 863, 579, 734, 696, 76, 551, 465, 258, 1050, 564, 658, 202, 150, 896, 408, 1032, 256, 92, 378, 352, 596, 639, 161, 1125, 147, 1211, 1082, 451, 18, 203, 771, 715, 514, 1003, 983, 0, 369, 1112, 855, 424, 663, 267, 965, 983, 304, 141, 889, 1092, 109, 140, 174, 517, 538, 133, 1204, 792, 855, 845, 824, 1161, 1051, 284, 1130, 314, 450, 148, 203, 618],786,716⟩, ⟨2,[1212, 350, 898, 156, 962, 1145, 443, 1008, 673, 787, 348, 972, 763, 588, 518, 263, 713, 670, 1146, 1005, 456, 444, 651, 887, 412, 613, 1169, 834, 673, 535, 1165, 432, 739, 346, 711, 521, 159, 707, 867, 265, 311, 426, 273, 184, 989, 968, 122, 972, 909, 919, 745, 849, 334, 881, 1164, 503, 889, 358, 719, 701, 825, 258, 21, 403, 656, 311, 680, 1007, 232, 1136, 947, 1047, 920, 124],925,54⟩]
private def rows75 : List InverseWitness := [⟨5,[234, 855, 935, 427, 862, 1063, 1064, 1103, 768, 413, 436, 528, 858, 969, 1120, 168, 917, 1006, 536, 668, 196, 730, 472, 461, 1092, 502, 287, 861, 1119, 297, 770, 72, 803, 538, 385, 765, 289, 251, 1058, 939, 1100, 316, 1024, 859, 103, 341, 617, 1120, 402, 398, 116, 452, 347, 828, 731, 496, 833, 614, 705, 790, 1020, 1068, 291, 478, 86, 1051, 272, 635, 1101, 188, 683, 997, 183, 540, 576],1047,487⟩, ⟨3,[593, 703, 416, 195, 310, 320, 870, 603, 658, 407, 736, 318, 91, 642, 339, 70, 741, 870, 37, 888, 160, 601, 642, 824, 1017, 869, 654, 230, 348, 210, 368, 529, 37, 784, 1046, 955, 729, 1004, 209, 408, 861, 250, 1068, 927, 342, 490, 1118, 1006, 224, 805, 610, 714, 233, 319, 412, 1117, 378, 565, 262, 582, 577, 651, 498, 47, 1052, 326, 1112, 889, 891, 975, 387, 55, 914, 410, 359],1047,487⟩]
private def rows76 : List InverseWitness := [⟨19,[153, 140, 118, 109, 165, 170, 95, 149, 127, 161, 0, 133, 137, 42, 178, 159, 118, 25, 154, 3, 44, 90, 67, 179, 117, 137, 156, 118, 119, 158, 10, 106, 29, 38, 131, 13, 173, 109, 17, 155, 76, 67, 162, 34, 142, 171, 122, 43, 177, 4, 78, 95, 72, 71, 65, 115, 41, 17, 39, 150, 54, 63, 130, 56, 71, 63, 142, 141, 118, 127, 92, 169, 92, 58, 161, 166],78,118⟩, ⟨2,[13, 100, 51, 177, 140, 138, 44, 112, 137, 54, 152, 85, 163, 104, 89, 172, 37, 92, 176, 53, 73, 71, 114, 126, 117, 94, 113, 40, 141, 124, 103, 145, 2, 114, 167, 170, 158, 158, 28, 110, 32, 149, 7, 96, 131, 166, 105, 107, 62, 105, 143, 47, 144, 20, 138, 76, 10, 131, 130, 8, 167, 15, 130, 116, 152, 29, 116, 8, 78, 28, 59, 87, 64, 71, 167, 174],78,118⟩]
private def rows77 : List InverseWitness := [⟨11,[0, 0, 2, 2, 1, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 0, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 0, 0, 0, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 2, 0, 1, 1, 1, 2],0,0⟩, ⟨7,[0, 2, 2, 1, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 1, 2, 2, 0, 2, 0, 0, 0, 2, 1, 0, 0, 2, 2, 1, 0, 1, 0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 0, 1, 2, 2, 2, 1, 1],2,0⟩]
private def rows78 : List InverseWitness := [⟨13,[28, 78, 7, 40, 55, 24, 1, 13, 47, 55, 41, 54, 75, 10, 43, 20, 27, 42, 19, 38, 0, 34, 68, 18, 21, 78, 70, 41, 44, 15, 26, 10, 71, 63, 18, 1, 71, 69, 75, 60, 22, 18, 31, 19, 7, 49, 74, 54, 57, 39, 13, 73, 46, 47, 6, 54, 25, 48, 31, 61, 59, 36, 78, 16, 59, 18, 56, 8, 17, 68, 78, 17, 5, 16, 8, 72, 49, 53],78,77⟩, ⟨3,[64, 78, 36, 54, 20, 8, 76, 0, 72, 0, 75, 73, 15, 35, 16, 39, 72, 50, 34, 8, 46, 13, 2, 14, 33, 18, 23, 24, 57, 17, 48, 11, 3, 5, 46, 66, 0, 74, 17, 53, 59, 53, 42, 34, 21, 23, 1, 29, 47, 72, 39, 59, 18, 29, 39, 7, 65, 5, 30, 68, 76, 50, 3, 49, 8, 68, 46, 22, 51, 23, 3, 18, 41, 77, 78, 64, 63, 17],78,77⟩, ⟨2,[39, 78, 40, 75, 7, 63, 70, 20, 70, 36, 47, 62, 4, 33, 15, 28, 21, 62, 17, 42, 36, 21, 61, 8, 51, 7, 71, 38, 37, 20, 2, 52, 59, 76, 9, 45, 12, 42, 9, 3, 75, 66, 19, 17, 42, 63, 10, 31, 32, 3, 78, 38, 55, 2, 49, 55, 46, 59, 68, 39, 62, 71, 9, 59, 50, 64, 31, 43, 23, 74, 9, 59, 16, 50, 25, 52, 5, 42],78,77⟩]
private def rows79 : List InverseWitness := [⟨79,[16, 94, 180, 138, 104, 65, 89, 221, 56, 229, 99, 228, 111, 131, 27, 108, 159, 91, 205, 27, 123, 89, 9, 119, 101, 14, 239, 215, 115, 96, 156, 205, 213, 150, 139, 224, 0, 88, 232, 116, 28, 130, 184, 28, 57, 115, 225, 96, 167, 202, 22, 166, 194, 32, 165, 238, 104, 214, 90, 116, 140, 119, 136, 97, 68, 224, 179, 169, 122, 66, 56, 94, 185, 167, 45, 149, 93, 23, 98],224,31⟩]
private def rows80 : List InverseWitness := [⟨5,[1227, 1178, 17, 1023, 198, 632, 215, 274, 250, 877, 42, 306, 1065, 544, 493, 1042, 1012, 844, 552, 638, 322, 985, 1010, 1003, 1208, 1260, 656, 994, 430, 420, 257, 363, 254, 1177, 335, 901, 330, 50, 481, 877, 91, 358, 553, 321, 595, 1113, 1058, 1258, 1091, 250, 95, 867, 69, 617, 1049, 277, 1012, 42, 202, 1155, 1110, 592, 616, 721, 1199, 1178, 1105, 1133, 671, 41, 1096, 707, 57, 798, 542, 998, 1219, 496, 265, 371],340,820⟩, ⟨2,[942, 1149, 1056, 154, 743, 1180, 96, 1068, 497, 917, 65, 231, 964, 535, 1198, 969, 408, 1092, 310, 262, 173, 117, 642, 111, 857, 1159, 1184, 700, 853, 443, 1034, 483, 797, 715, 851, 603, 397, 515, 827, 1095, 653, 773, 114, 1109, 1156, 869, 248, 944, 1248, 563, 242, 295, 324, 1301, 239, 142, 1093, 207, 806, 800, 274, 1114, 267, 926, 621, 634, 383, 380, 792, 291, 764, 156, 547, 655, 1159, 380, 750, 228, 945, 316],340,820⟩]
private def rows81 : List InverseWitness := [⟨3,[97, 144, 71, 138, 59, 71, 47, 90, 154, 152, 80, 90, 103, 98, 71, 75, 17, 108, 142, 49, 43, 154, 148, 121, 109, 10, 94, 84, 73, 110, 84, 100, 72, 134, 123, 100, 44, 71, 151, 133, 46, 144, 21, 33, 74, 122, 59, 77, 96, 140, 20, 83, 97, 113, 109, 76, 43, 22, 123, 43, 129, 51, 107, 116, 52, 102, 39, 124, 9, 48, 18, 106, 4, 25, 152, 146, 5, 9, 41, 61, 28],29,25⟩]
private def rows82 : List InverseWitness := [⟨41,[10, 16, 5, 6, 15, 8, 9, 7, 13, 6, 4, 13, 5, 15, 4, 16, 3, 14, 15, 7, 2, 4, 16, 4, 1, 15, 15, 2, 13, 7, 8, 10, 7, 4, 8, 8, 14, 11, 16, 14, 7, 4, 16, 8, 16, 14, 13, 2, 12, 10, 12, 14, 10, 6, 16, 13, 0, 16, 2, 13, 7, 0, 10, 14, 8, 15, 16, 12, 1, 15, 8, 13, 8, 4, 1, 0, 6, 3, 8, 12, 10, 12],16,13⟩, ⟨2,[13, 5, 4, 3, 8, 12, 2, 12, 8, 7, 12, 15, 3, 14, 12, 3, 5, 13, 0, 6, 11, 15, 14, 7, 7, 8, 1, 12, 12, 13, 0, 10, 2, 2, 4, 0, 9, 3, 10, 4, 15, 2, 6, 14, 9, 11, 10, 0, 2, 12, 15, 1, 4, 6, 12, 15, 7, 1, 16, 7, 9, 1, 6, 2, 6, 9, 13, 6, 4, 16, 4, 7, 12, 7, 8, 14, 14, 6, 6, 10, 14, 12],10,14⟩]
private def rows83 : List InverseWitness := [⟨83,[793, 1294, 1351, 1049, 694, 77, 530, 894, 583, 600, 323, 1550, 1029, 223, 1521, 82, 473, 63, 1297, 800, 1237, 883, 1417, 6, 362, 1467, 749, 1120, 861, 635, 592, 1552, 1309, 859, 55, 1494, 286, 1485, 1189, 1057, 239, 151, 343, 861, 375, 442, 1062, 736, 651, 387, 337, 1029, 907, 215, 212, 903, 727, 59, 1084, 1089, 1463, 1128, 884, 146, 421, 287, 1536, 1291, 1437, 1527, 1295, 91, 858, 1030, 698, 210, 707, 1284, 498, 1481, 99, 987, 1379],168,1285⟩]
private def rows84 : List InverseWitness := [⟨7,[299, 493, 153, 204, 460, 424, 303, 470, 427, 415, 448, 461, 30, 433, 115, 443, 346, 155, 406, 262, 149, 303, 211, 199, 408, 550, 443, 457, 206, 118, 479, 344, 275, 144, 14, 208, 179, 168, 553, 124, 322, 268, 96, 89, 494, 86, 472, 515, 45, 376, 47, 288, 501, 391, 484, 561, 103, 343, 391, 283, 415, 455, 266, 90, 199, 245, 365, 93, 12, 502, 485, 519, 255, 52, 156, 459, 206, 30, 303, 493, 536, 546, 525, 382],566,418⟩, ⟨3,[490, 435, 172, 191, 501, 525, 223, 244, 135, 158, 74, 181, 470, 138, 236, 353, 430, 478, 382, 397, 327, 314, 464, 566, 551, 112, 152, 287, 428, 45, 448, 562, 104, 551, 388, 300, 203, 41, 130, 63, 242, 234, 496, 144, 29, 65, 343, 515, 409, 32, 289, 183, 412, 169, 266, 489, 539, 401, 166, 504, 115, 359, 346, 523, 408, 54, 494, 449, 384, 160, 269, 144, 304, 245, 10, 358, 15, 472, 260, 416, 310, 219, 5, 229],566,418⟩, ⟨2,[245, 500, 144, 454, 75, 251, 199, 378, 169, 203, 39, 179, 189, 374, 308, 78, 28, 85, 489, 271, 152, 36, 428, 417, 258, 554, 103, 120, 416, 229, 532, 55, 28, 503, 154, 321, 512, 538, 8, 186, 133, 453, 59, 279, 460, 469, 344, 187, 123, 520, 343, 371, 353, 117, 364, 108, 167, 184, 282, 418, 358, 289, 469, 88, 393, 299, 344, 249, 363, 464, 404, 215, 264, 113, 318, 539, 277, 317, 471, 367, 417, 16, 483, 495],566,418⟩]
private def rows85 : List InverseWitness := [⟨17,[7, 83, 99, 183, 186, 154, 134, 77, 226, 7, 190, 224, 208, 153, 142, 92, 35, 88, 24, 184, 21, 30, 185, 156, 30, 25, 22, 226, 152, 40, 177, 0, 211, 137, 200, 100, 58, 38, 185, 73, 199, 188, 193, 38, 22, 1, 231, 29, 125, 240, 161, 45, 59, 209, 100, 86, 205, 15, 24, 5, 6, 14, 0, 4, 83, 133, 231, 219, 172, 159, 142, 10, 50, 239, 53, 113, 132, 217, 32, 18, 216, 20, 42, 141, 123],0,149⟩, ⟨5,[49, 86, 70, 10, 170, 67, 192, 19, 213, 202, 104, 21, 80, 39, 192, 171, 158, 6, 28, 12, 110, 29, 170, 3, 197, 239, 130, 157, 85, 133, 103, 234, 130, 187, 68, 68, 78, 65, 23, 239, 40, 188, 141, 134, 202, 62, 81, 154, 13, 95, 61, 232, 154, 39, 73, 50, 1, 35, 225, 154, 129, 43, 237, 8, 132, 232, 215, 175, 191, 169, 34, 185, 131, 207, 47, 146, 139, 235, 143, 58, 32, 154, 194, 207, 146],0,149⟩]
private def rows86 : List InverseWitness := [⟨43,[8, 13, 10, 8, 15, 0, 16, 15, 6, 0, 14, 9, 11, 1, 16, 4, 16, 15, 1, 2, 7, 6, 1, 14, 13, 14, 13, 1, 1, 0, 4, 3, 11, 7, 3, 9, 12, 0, 4, 6, 8, 11, 10, 7, 9, 10, 3, 13, 3, 11, 8, 0, 8, 10, 6, 7, 2, 0, 1, 3, 3, 8, 9, 10, 5, 4, 3, 7, 6, 5, 15, 9, 13, 10, 2, 10, 14, 5, 5, 15, 6, 7, 0, 13, 13, 5],9,9⟩, ⟨2,[9, 9, 8, 15, 15, 4, 9, 3, 16, 5, 12, 8, 15, 16, 2, 7, 2, 8, 6, 11, 2, 15, 3, 16, 5, 8, 15, 0, 13, 15, 2, 2, 11, 6, 13, 6, 11, 2, 1, 1, 1, 10, 14, 13, 9, 10, 9, 8, 9, 8, 9, 9, 5, 15, 8, 14, 4, 9, 10, 11, 4, 2, 3, 2, 16, 2, 16, 13, 7, 5, 7, 3, 10, 10, 6, 9, 4, 13, 16, 1, 12, 16, 11, 6, 0, 10],10,5⟩]
private def rows87 : List InverseWitness := [⟨29,[10, 10, 0, 9, 1, 8, 7, 9, 6, 1, 4, 0, 5, 3, 7, 2, 1, 5, 2, 2, 9, 8, 8, 1, 1, 6, 4, 7, 3, 3, 8, 6, 2, 9, 10, 10, 7, 2, 0, 9, 2, 9, 0, 4, 6, 0, 8, 5, 9, 7, 7, 4, 0, 3, 8, 0, 6, 8, 4, 9, 3, 0, 3, 5, 8, 6, 9, 4, 5, 5, 4, 10, 5, 8, 2, 5, 10, 3, 5, 0, 8, 10, 2, 2, 0, 5],1,2⟩, ⟨3,[0, 8, 2, 7, 1, 1, 3, 0, 5, 5, 7, 4, 0, 9, 7, 0, 7, 7, 7, 5, 9, 1, 6, 9, 0, 0, 7, 8, 4, 8, 7, 10, 10, 0, 2, 10, 2, 1, 3, 7, 0, 8, 6, 5, 10, 3, 1, 10, 10, 1, 4, 10, 10, 3, 2, 1, 1, 4, 9, 7, 6, 3, 4, 5, 1, 8, 4, 6, 7, 3, 7, 9, 6, 2, 4, 3, 7, 0, 5, 10, 2, 8, 3, 4, 4, 10, 5],1,2⟩]
private def rows88 : List InverseWitness := [⟨11,[58, 133, 138, 158, 138, 58, 78, 149, 144, 136, 108, 42, 101, 125, 174, 3, 74, 40, 109, 114, 29, 138, 144, 36, 11, 177, 77, 87, 2, 15, 38, 95, 144, 6, 163, 72, 61, 71, 122, 138, 57, 65, 63, 173, 0, 159, 25, 45, 162, 155, 139, 54, 51, 37, 41, 161, 20, 93, 83, 120, 50, 175, 166, 5, 62, 129, 19, 14, 62, 69, 64, 40, 148, 96, 47, 57, 3, 128, 108, 1, 71, 8, 98, 115, 60, 156, 1, 118],61,1⟩, ⟨2,[15, 73, 50, 63, 172, 73, 61, 82, 143, 47, 101, 150, 81, 76, 154, 171, 172, 96, 3, 97, 58, 3, 124, 106, 40, 74, 44, 44, 134, 105, 92, 124, 90, 124, 32, 137, 169, 172, 137, 58, 153, 104, 39, 93, 78, 162, 57, 144, 157, 128, 111, 9, 35, 176, 44, 101, 25, 144, 152, 35, 36, 100, 141, 155, 65, 172, 150, 163, 58, 16, 173, 99, 5, 27, 120, 160, 176, 148, 149, 161, 78, 123, 154, 28, 53, 111, 47, 107],61,1⟩]
private def rows89 : List InverseWitness := [⟨89,[56, 88, 128, 266, 57, 233, 185, 5, 85, 76, 235, 69, 67, 170, 98, 138, 126, 220, 231, 225, 131, 32, 77, 183, 245, 95, 20, 20, 22, 251, 72, 35, 6, 30, 161, 274, 225, 116, 160, 212, 127, 60, 269, 172, 119, 57, 65, 0, 74, 270, 104, 219, 184, 202, 141, 271, 123, 141, 193, 174, 20, 186, 67, 1, 227, 5, 54, 61, 107, 13, 222, 121, 120, 218, 267, 20, 202, 177, 94, 200, 243, 144, 82, 215, 25, 273, 210, 248, 154],130,108⟩]
private def rows90 : List InverseWitness := [⟨5,[1324, 2118, 1161, 1777, 2189, 1169, 1496, 231, 1620, 2141, 2211, 133, 1477, 899, 1910, 2120, 1716, 58, 1162, 1222, 2325, 1849, 2292, 424, 1091, 2241, 1110, 1167, 990, 1640, 590, 389, 383, 1739, 1343, 417, 1598, 2023, 1368, 1078, 22, 1617, 1867, 1668, 2281, 203, 2245, 1638, 179, 276, 898, 176, 1557, 2195, 384, 177, 593, 1118, 1337, 2073, 452, 1712, 2129, 1390, 1139, 1830, 71, 410, 1264, 41, 970, 785, 1957, 259, 1675, 113, 364, 625, 947, 1485, 1058, 430, 212, 525, 1498, 732, 98, 20, 1756, 1741],1411,275⟩, ⟨3,[1785, 1232, 1440, 1640, 2248, 1942, 1945, 908, 936, 1605, 1259, 1212, 197, 918, 452, 1315, 764, 95, 1616, 18, 1336, 1137, 1989, 761, 1602, 1610, 1632, 320, 1895, 1563, 1772, 2153, 1952, 1939, 1610, 373, 354, 344, 1696, 2206, 832, 1207, 1198, 47, 506, 613, 1698, 902, 1496, 582, 1297, 1562, 1910, 1157, 2155, 1378, 414, 16, 834, 1059, 2093, 1644, 1806, 130, 1266, 327, 1200, 2178, 21, 1584, 1562, 580, 107, 2070, 1935, 130, 1900, 589, 1196, 1922, 1932, 776, 18, 1919, 1732, 266, 130, 499, 637, 1236],1411,275⟩, ⟨2,[131, 964, 1485, 251, 1611, 1485, 209, 1674, 334, 847, 1962, 58, 1175, 189, 1206, 1769, 1580, 1931, 1703, 1107, 1285, 2337, 1222, 2207, 2070, 895, 1333, 290, 1831, 1788, 872, 567, 711, 569, 2284, 418, 1914, 1911, 2320, 549, 1496, 1470, 1831, 287, 3, 1295, 1273, 373, 1480, 572, 24, 1422, 907, 1511, 785, 1006, 450, 1397, 1938, 455, 1251, 1280, 1679, 265, 2334, 365, 657, 2096, 1977, 171, 1880, 2192, 1196, 1989, 743, 104, 1417, 1135, 439, 1361, 1367, 1844, 2026, 145, 2333, 1188, 2333, 758, 1948, 186],1411,275⟩]
private def rows91 : List InverseWitness := [⟨13,[1, 0, 4, 4, 4, 4, 2, 3, 3, 1, 4, 4, 0, 4, 2, 1, 3, 4, 3, 4, 4, 4, 3, 3, 4, 2, 3, 4, 0, 0, 4, 1, 2, 4, 0, 4, 4, 4, 3, 2, 3, 3, 0, 4, 1, 2, 1, 3, 3, 3, 2, 1, 0, 4, 1, 2, 4, 3, 0, 1, 2, 1, 0, 1, 3, 1, 1, 1, 0, 4, 4, 0, 1, 2, 2, 3, 4, 1, 4, 2, 4, 0, 3, 3, 1, 4, 1, 4, 4, 3],2,3⟩, ⟨7,[4, 2, 1, 3, 2, 0, 4, 1, 4, 2, 0, 4, 2, 1, 4, 0, 3, 4, 4, 4, 1, 3, 0, 1, 1, 3, 0, 0, 0, 3, 1, 0, 2, 0, 4, 3, 2, 2, 4, 2, 2, 3, 2, 2, 3, 1, 4, 0, 1, 2, 1, 4, 3, 3, 4, 4, 1, 4, 2, 1, 0, 0, 2, 1, 0, 4, 0, 4, 1, 0, 2, 3, 3, 1, 3, 3, 4, 3, 3, 2, 1, 2, 2, 1, 2, 3, 2, 3, 0, 4],4,2⟩]
private def rows92 : List InverseWitness := [⟨23,[741, 338, 547, 547, 521, 404, 539, 722, 291, 687, 238, 240, 30, 82, 286, 614, 799, 585, 156, 133, 434, 793, 619, 601, 666, 473, 467, 648, 442, 407, 471, 545, 643, 535, 417, 489, 548, 45, 611, 781, 222, 648, 183, 670, 226, 498, 176, 178, 421, 543, 99, 290, 527, 490, 473, 162, 261, 536, 665, 367, 541, 8, 703, 122, 110, 807, 785, 248, 644, 548, 806, 617, 127, 792, 284, 174, 386, 799, 0, 607, 535, 785, 152, 778, 316, 337, 636, 117, 697, 205, 359, 803],444,103⟩, ⟨2,[117, 247, 55, 270, 154, 599, 677, 769, 743, 278, 148, 211, 600, 23, 172, 720, 651, 364, 573, 692, 621, 52, 488, 361, 282, 544, 96, 194, 95, 158, 702, 245, 640, 11, 90, 535, 235, 357, 773, 159, 434, 36, 622, 653, 527, 566, 267, 740, 381, 154, 295, 403, 640, 246, 600, 779, 224, 695, 744, 572, 15, 307, 327, 458, 176, 519, 13, 237, 697, 785, 46, 135, 216, 386, 119, 765, 257, 684, 90, 294, 258, 248, 640, 147, 780, 206, 64, 458, 284, 496, 668, 638],444,103⟩]
private def rows93 : List InverseWitness := [⟨31,[601, 660, 271, 58, 205, 400, 503, 494, 320, 255, 322, 397, 233, 522, 207, 398, 369, 495, 607, 122, 631, 625, 641, 454, 640, 644, 492, 224, 97, 410, 315, 75, 189, 493, 12, 551, 303, 105, 453, 229, 616, 301, 524, 654, 543, 310, 166, 125, 640, 540, 287, 281, 35, 486, 215, 438, 235, 185, 42, 707, 551, 491, 46, 8, 563, 460, 458, 519, 669, 525, 332, 64, 423, 373, 601, 571, 61, 118, 135, 126, 134, 521, 75, 584, 271, 625, 93, 275, 160, 358, 343, 471, 580],151,689⟩, ⟨3,[337, 314, 660, 481, 419, 21, 271, 492, 125, 472, 113, 469, 91, 216, 340, 396, 101, 195, 605, 542, 203, 67, 605, 503, 618, 289, 481, 231, 286, 473, 604, 200, 629, 441, 346, 126, 74, 359, 509, 244, 697, 653, 620, 420, 39, 403, 255, 639, 448, 623, 460, 104, 666, 484, 243, 235, 631, 282, 325, 332, 389, 132, 694, 264, 664, 302, 346, 226, 259, 221, 339, 111, 623, 244, 241, 21, 414, 304, 704, 377, 215, 556, 514, 46, 94, 526, 685, 7, 49, 533, 352, 614, 122],151,689⟩]
private def rows94 : List InverseWitness := [⟨47,[365, 568, 98, 386, 563, 251, 216, 341, 289, 10, 266, 436, 332, 486, 232, 218, 73, 33, 596, 512, 234, 450, 345, 423, 328, 513, 490, 505, 448, 133, 354, 29, 497, 514, 264, 81, 266, 102, 223, 457, 218, 406, 90, 399, 116, 434, 359, 502, 465, 576, 22, 425, 350, 593, 322, 77, 133, 579, 564, 428, 386, 48, 254, 6, 359, 5, 14, 482, 225, 43, 480, 562, 480, 213, 101, 433, 552, 132, 334, 354, 54, 393, 407, 507, 152, 563, 9, 50, 505, 434, 241, 140, 493, 58],164,542⟩, ⟨2,[494, 22, 45, 466, 439, 552, 309, 151, 376, 301, 173, 338, 216, 354, 240, 330, 242, 292, 478, 390, 598, 405, 236, 331, 417, 334, 147, 545, 495, 196, 382, 52, 201, 359, 460, 441, 205, 132, 502, 449, 237, 462, 569, 578, 349, 452, 49, 557, 306, 192, 308, 457, 517, 472, 25, 512, 491, 602, 530, 250, 169, 354, 595, 263, 313, 575, 381, 230, 261, 458, 238, 211, 588, 59, 533, 107, 147, 585, 333, 203, 30, 454, 389, 494, 600, 557, 385, 237, 368, 516, 5, 290, 75, 388],374,174⟩]
private def rows95 : List InverseWitness := [⟨19,[169, 578, 41, 158, 528, 864, 519, 1088, 738, 298, 1075, 285, 979, 801, 486, 822, 430, 1041, 252, 57, 1049, 1002, 507, 425, 1076, 737, 470, 727, 539, 1035, 1061, 433, 98, 66, 153, 200, 433, 353, 554, 199, 576, 858, 661, 941, 95, 187, 649, 1070, 528, 123, 806, 397, 682, 662, 902, 156, 411, 1004, 671, 566, 31, 392, 301, 366, 52, 983, 844, 222, 376, 622, 888, 571, 554, 780, 1033, 324, 952, 725, 38, 1110, 651, 128, 919, 801, 1075, 121, 116, 155, 157, 1121, 1002, 148, 52, 736, 426],906,163⟩, ⟨5,[910, 948, 337, 641, 635, 1016, 908, 696, 668, 482, 336, 278, 572, 1082, 626, 833, 288, 1039, 507, 701, 335, 577, 441, 44, 1059, 729, 88, 612, 828, 371, 1077, 420, 798, 147, 525, 465, 242, 749, 222, 1001, 752, 573, 329, 255, 861, 207, 39, 219, 853, 804, 394, 154, 645, 178, 66, 355, 561, 1042, 616, 1041, 1064, 277, 444, 673, 175, 1063, 1043, 240, 1121, 761, 879, 747, 99, 423, 855, 620, 713, 517, 874, 112, 281, 330, 7, 250, 1061, 364, 591, 882, 403, 716, 692, 241, 1107, 975, 155],350,443⟩]
private def rows96 : List InverseWitness := [⟨3,[1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1],0,1⟩, ⟨2,[0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1],0,1⟩]
private def rows97 : List InverseWitness := [⟨97,[28, 95, 87, 93, 76, 99, 73, 53, 69, 13, 9, 76, 58, 33, 47, 1, 81, 105, 47, 32, 16, 58, 4, 8, 28, 91, 108, 79, 58, 63, 8, 43, 26, 72, 60, 49, 0, 83, 10, 23, 108, 76, 62, 87, 18, 79, 93, 60, 59, 39, 75, 82, 50, 40, 50, 35, 91, 49, 35, 25, 77, 62, 96, 0, 71, 4, 37, 107, 68, 107, 2, 71, 52, 43, 48, 53, 104, 62, 13, 106, 10, 24, 55, 57, 96, 80, 14, 53, 91, 50, 91, 38, 66, 81, 42, 53, 91],67,19⟩]
private def rows98 : List InverseWitness := [⟨7,[194, 56, 200, 87, 217, 130, 227, 237, 105, 165, 210, 90, 112, 159, 11, 119, 216, 146, 92, 149, 102, 120, 20, 136, 137, 186, 98, 97, 101, 81, 137, 133, 42, 145, 200, 20, 91, 182, 2, 116, 110, 187, 229, 131, 89, 99, 38, 228, 46, 29, 161, 71, 114, 68, 176, 40, 153, 205, 3, 149, 109, 40, 58, 94, 37, 139, 75, 106, 22, 55, 197, 88, 130, 35, 180, 137, 36, 108, 168, 37, 128, 102, 207, 217, 235, 88, 56, 166, 47, 75, 97, 209, 76, 66, 76, 174, 21, 114],172,75⟩, ⟨2,[111, 153, 220, 168, 31, 62, 75, 94, 194, 16, 96, 136, 177, 178, 68, 14, 22, 79, 130, 136, 71, 112, 175, 77, 193, 141, 231, 70, 188, 54, 190, 91, 166, 12, 152, 75, 193, 40, 165, 62, 237, 61, 150, 167, 216, 141, 63, 210, 51, 87, 76, 75, 36, 122, 234, 73, 62, 136, 54, 98, 52, 34, 53, 10, 78, 141, 50, 169, 174, 91, 195, 190, 198, 195, 201, 221, 200, 192, 5, 3, 27, 122, 123, 178, 228, 222, 189, 11, 109, 135, 200, 121, 214, 18, 142, 99, 229, 140],172,75⟩]
private def rows99 : List InverseWitness := [⟨11,[313, 167, 365, 240, 16, 144, 141, 286, 83, 125, 256, 195, 347, 200, 88, 120, 148, 49, 7, 370, 146, 12, 234, 40, 382, 138, 102, 282, 66, 317, 347, 1, 45, 155, 387, 263, 116, 208, 142, 197, 49, 41, 322, 219, 111, 24, 176, 183, 370, 63, 146, 256, 39, 107, 326, 186, 113, 402, 190, 87, 92, 191, 404, 265, 404, 258, 305, 185, 286, 132, 179, 362, 172, 254, 169, 372, 152, 92, 114, 354, 183, 99, 226, 283, 405, 245, 193, 368, 82, 225, 67, 163, 248, 399, 2, 349, 142, 185, 409],22,74⟩, ⟨3,[161, 266, 349, 417, 17, 150, 210, 361, 319, 64, 194, 392, 411, 200, 46, 227, 284, 19, 39, 381, 83, 301, 136, 344, 382, 297, 190, 275, 358, 126, 250, 26, 241, 130, 304, 63, 158, 195, 179, 151, 87, 408, 31, 57, 290, 360, 107, 250, 104, 402, 148, 161, 22, 348, 230, 238, 10, 72, 292, 287, 396, 330, 146, 111, 218, 171, 219, 25, 22, 26, 379, 30, 268, 167, 287, 322, 276, 76, 220, 338, 182, 97, 239, 353, 336, 70, 305, 388, 64, 319, 31, 294, 397, 335, 342, 46, 412, 78, 90],22,74⟩]
private def rows100 : List InverseWitness := [⟨5,[473, 123, 367, 394, 446, 415, 446, 335, 403, 176, 137, 216, 303, 176, 473, 384, 387, 221, 74, 184, 117, 371, 168, 63, 244, 141, 330, 188, 4, 179, 103, 118, 414, 106, 439, 54, 140, 61, 468, 362, 292, 399, 412, 19, 449, 432, 444, 423, 13, 130, 44, 317, 362, 188, 95, 121, 190, 253, 51, 193, 412, 76, 390, 361, 22, 117, 87, 245, 95, 257, 127, 423, 250, 366, 362, 269, 452, 137, 179, 254, 298, 183, 224, 306, 216, 307, 328, 200, 461, 319, 343, 394, 273, 339, 53, 143, 439, 271, 429, 431],292,471⟩, ⟨2,[207, 178, 445, 395, 127, 108, 175, 453, 251, 238, 275, 390, 79, 35, 361, 30, 455, 28, 314, 132, 174, 131, 214, 109, 182, 75, 380, 18, 330, 152, 247, 326, 20, 194, 330, 167, 459, 384, 128, 349, 453, 420, 272, 109, 428, 402, 265, 231, 352, 474, 410, 445, 425, 412, 219, 472, 424, 216, 250, 340, 117, 74, 386, 93, 106, 203, 433, 206, 396, 191, 44, 113, 345, 347, 198, 415, 270, 346, 74, 247, 132, 235, 405, 140, 366, 26, 171, 477, 136, 435, 410, 98, 243, 92, 435, 265, 431, 47, 262, 19],292,471⟩]

theorem certifiedNatCase (n p w : ℕ) (hp : p.Prime) (hn : 0 < n)
    (bits : List Bool) (hb : bitsValue bits = p) (a b : ℕ) (rows : List InverseWitness)
    (hcoverage : ∀ q : Fin (n+1), q.val.Prime → q.val ∣ n → q.val ∈ rows.map InverseWitness.q)
    (hscan : scanIterates (natStep p (n+2) w (fibPackedNatMul p n) bits)
      (fun j u => checkFrobAt p n (fibPackedMul p n) a b rows j (u.map Nat.cast)) 0 [0,1] n = true) :
    Irreducible (f p n) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm,hd⟩ := fibPolynomial_monic_degree p n
  exact irreducible_of_natMatrixScan n p w hp hn hm hd bits hb a b rows hcoverage hscan

set_option maxRecDepth 40000 in
set_option maxHeartbeats 800000000 in
theorem finite_cases : OMA.R_oeis_a220947_R1.H1 := by
  intro n hn hb
  interval_cases n
  · exact ⟨2,by decide,by decide,certifiedNatCase 1 2 4 (by decide) (by decide)
      [false, true] (by decide) 1 0 rows1 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3,by decide,by decide,certifiedNatCase 2 3 7 (by decide) (by decide)
      [true, true] (by decide) 0 0 rows2 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 3 2 5 (by decide) (by decide)
      [false, true] (by decide) 1 0 rows3 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11,by decide,by decide,certifiedNatCase 4 11 12 (by decide) (by decide)
      [true, true, false, true] (by decide) 0 0 rows4 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3,by decide,by decide,certifiedNatCase 5 3 8 (by decide) (by decide)
      [true, true] (by decide) 2 0 rows5 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 6 2 7 (by decide) (by decide)
      [false, true] (by decide) 0 0 rows6 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 7 5 11 (by decide) (by decide)
      [true, false, true] (by decide) 2 4 rows7 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3,by decide,by decide,certifiedNatCase 8 3 9 (by decide) (by decide)
      [true, true] (by decide) 0 0 rows8 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 9 2 7 (by decide) (by decide)
      [false, true] (by decide) 1 0 rows9 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11,by decide,by decide,certifiedNatCase 10 11 14 (by decide) (by decide)
      [true, true, false, true] (by decide) 0 0 rows10 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 11 5 12 (by decide) (by decide)
      [true, false, true] (by decide) 4 3 rows11 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨41,by decide,by decide,certifiedNatCase 12 41 19 (by decide) (by decide)
      [true, false, false, true, false, true] (by decide) 0 0 rows12 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨181,by decide,by decide,certifiedNatCase 13 181 23 (by decide) (by decide)
      [true, false, true, false, true, true, false, true] (by decide) 0 0 rows13 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨31,by decide,by decide,certifiedNatCase 14 31 18 (by decide) (by decide)
      [true, true, true, true, true] (by decide) 0 0 rows14 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨73,by decide,by decide,certifiedNatCase 15 73 21 (by decide) (by decide)
      [true, false, false, true, false, false, true] (by decide) 39 27 rows15 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨89,by decide,by decide,certifiedNatCase 16 89 22 (by decide) (by decide)
      [true, false, false, true, true, false, true] (by decide) 0 0 rows16 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 17 5 13 (by decide) (by decide)
      [true, false, true] (by decide) 3 1 rows17 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7,by decide,by decide,certifiedNatCase 18 7 14 (by decide) (by decide)
      [true, true, true] (by decide) 0 0 rows18 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨71,by decide,by decide,certifiedNatCase 19 71 22 (by decide) (by decide)
      [true, true, true, false, false, false, true] (by decide) 0 0 rows19 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11,by decide,by decide,certifiedNatCase 20 11 16 (by decide) (by decide)
      [true, true, false, true] (by decide) 0 0 rows20 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨29,by decide,by decide,certifiedNatCase 21 29 19 (by decide) (by decide)
      [true, false, true, true, true] (by decide) 0 0 rows21 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 22 5 14 (by decide) (by decide)
      [true, false, true] (by decide) 1 2 rows22 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨193,by decide,by decide,certifiedNatCase 23 193 25 (by decide) (by decide)
      [true, false, false, false, false, false, true, true] (by decide) 75 78 rows23 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨41,by decide,by decide,certifiedNatCase 24 41 21 (by decide) (by decide)
      [true, false, false, true, false, true] (by decide) 0 0 rows24 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨89,by decide,by decide,certifiedNatCase 25 89 23 (by decide) (by decide)
      [true, false, false, true, true, false, true] (by decide) 0 0 rows25 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨61,by decide,by decide,certifiedNatCase 26 61 22 (by decide) (by decide)
      [true, false, true, true, true, true] (by decide) 0 0 rows26 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 27 2 10 (by decide) (by decide)
      [false, true] (by decide) 1 0 rows27 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨43,by decide,by decide,certifiedNatCase 28 43 21 (by decide) (by decide)
      [true, true, false, true, false, true] (by decide) 0 0 rows28 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3,by decide,by decide,certifiedNatCase 29 3 12 (by decide) (by decide)
      [true, true] (by decide) 2 0 rows29 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨31,by decide,by decide,certifiedNatCase 30 31 20 (by decide) (by decide)
      [true, true, true, true, true] (by decide) 0 0 rows30 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨13,by decide,by decide,certifiedNatCase 31 13 18 (by decide) (by decide)
      [true, false, true, true] (by decide) 6 10 rows31 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨191,by decide,by decide,certifiedNatCase 32 191 26 (by decide) (by decide)
      [true, true, true, true, true, true, false, true] (by decide) 0 0 rows32 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 33 2 11 (by decide) (by decide)
      [false, true] (by decide) 1 0 rows33 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨61,by decide,by decide,certifiedNatCase 34 61 23 (by decide) (by decide)
      [true, false, true, true, true, true] (by decide) 0 0 rows34 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨103,by decide,by decide,certifiedNatCase 35 103 24 (by decide) (by decide)
      [true, true, true, false, false, true, true] (by decide) 4 26 rows35 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨97,by decide,by decide,certifiedNatCase 36 97 24 (by decide) (by decide)
      [true, false, false, false, false, true, true] (by decide) 0 0 rows36 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨103,by decide,by decide,certifiedNatCase 37 103 24 (by decide) (by decide)
      [true, true, true, false, false, true, true] (by decide) 83 81 rows37 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47,by decide,by decide,certifiedNatCase 38 47 22 (by decide) (by decide)
      [true, true, true, true, false, true] (by decide) 0 0 rows38 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨383,by decide,by decide,certifiedNatCase 39 383 28 (by decide) (by decide)
      [true, true, true, true, true, true, true, false, true] (by decide) 156 232 rows39 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨367,by decide,by decide,certifiedNatCase 40 367 28 (by decide) (by decide)
      [true, true, true, true, false, true, true, false, true] (by decide) 0 0 rows40 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨89,by decide,by decide,certifiedNatCase 41 89 24 (by decide) (by decide)
      [true, false, false, true, true, false, true] (by decide) 0 0 rows41 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨17,by decide,by decide,certifiedNatCase 42 17 19 (by decide) (by decide)
      [true, false, false, false, true] (by decide) 0 0 rows42 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨191,by decide,by decide,certifiedNatCase 43 191 27 (by decide) (by decide)
      [true, true, true, true, true, true, false, true] (by decide) 0 0 rows43 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1627,by decide,by decide,certifiedNatCase 44 1627 33 (by decide) (by decide)
      [true, true, false, true, true, false, true, false, false, true, true] (by decide) 0 0 rows44 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨193,by decide,by decide,certifiedNatCase 45 193 27 (by decide) (by decide)
      [true, false, false, false, false, false, true, true] (by decide) 63 22 rows45 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨163,by decide,by decide,certifiedNatCase 46 163 26 (by decide) (by decide)
      [true, true, false, false, false, true, false, true] (by decide) 0 0 rows46 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 47 5 16 (by decide) (by decide)
      [true, false, true] (by decide) 2 4 rows47 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨337,by decide,by decide,certifiedNatCase 48 337 29 (by decide) (by decide)
      [true, false, false, false, true, false, true, false, true] (by decide) 0 0 rows48 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨349,by decide,by decide,certifiedNatCase 49 349 29 (by decide) (by decide)
      [true, false, true, true, true, false, true, false, true] (by decide) 0 0 rows49 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨23,by decide,by decide,certifiedNatCase 50 23 21 (by decide) (by decide)
      [true, true, true, false, true] (by decide) 0 0 rows50 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨149,by decide,by decide,certifiedNatCase 51 149 26 (by decide) (by decide)
      [true, false, true, false, true, false, false, true] (by decide) 0 0 rows51 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨193,by decide,by decide,certifiedNatCase 52 193 27 (by decide) (by decide)
      [true, false, false, false, false, false, true, true] (by decide) 0 0 rows52 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨199,by decide,by decide,certifiedNatCase 53 199 27 (by decide) (by decide)
      [true, true, true, false, false, false, true, true] (by decide) 0 0 rows53 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨233,by decide,by decide,certifiedNatCase 54 233 28 (by decide) (by decide)
      [true, false, false, true, false, true, true, true] (by decide) 0 0 rows54 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨173,by decide,by decide,certifiedNatCase 55 173 27 (by decide) (by decide)
      [true, false, true, true, false, true, false, true] (by decide) 158 5 rows55 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨617,by decide,by decide,certifiedNatCase 56 617 31 (by decide) (by decide)
      [true, false, false, true, false, true, true, false, false, true] (by decide) 0 0 rows56 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨593,by decide,by decide,certifiedNatCase 57 593 31 (by decide) (by decide)
      [true, false, false, false, true, false, true, false, false, true] (by decide) 312 3 rows57 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨59,by decide,by decide,certifiedNatCase 58 59 24 (by decide) (by decide)
      [true, true, false, true, true, true] (by decide) 0 0 rows58 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨113,by decide,by decide,certifiedNatCase 59 113 26 (by decide) (by decide)
      [true, false, false, false, true, true, true] (by decide) 61 23 rows59 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨151,by decide,by decide,certifiedNatCase 60 151 27 (by decide) (by decide)
      [true, true, true, false, true, false, false, true] (by decide) 0 0 rows60 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨197,by decide,by decide,certifiedNatCase 61 197 28 (by decide) (by decide)
      [true, false, true, false, false, false, true, true] (by decide) 124 110 rows61 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨29,by decide,by decide,certifiedNatCase 62 29 22 (by decide) (by decide)
      [true, false, true, true, true] (by decide) 0 0 rows62 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨131,by decide,by decide,certifiedNatCase 63 131 27 (by decide) (by decide)
      [true, true, false, false, false, false, false, true] (by decide) 0 0 rows63 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨569,by decide,by decide,certifiedNatCase 64 569 31 (by decide) (by decide)
      [true, false, false, true, true, true, false, false, false, true] (by decide) 0 0 rows64 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨863,by decide,by decide,certifiedNatCase 65 863 32 (by decide) (by decide)
      [true, true, true, true, true, false, true, false, true, true] (by decide) 492 355 rows65 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨61,by decide,by decide,certifiedNatCase 66 61 24 (by decide) (by decide)
      [true, false, true, true, true, true] (by decide) 0 0 rows66 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨71,by decide,by decide,certifiedNatCase 67 71 25 (by decide) (by decide)
      [true, true, true, false, false, false, true] (by decide) 0 0 rows67 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨269,by decide,by decide,certifiedNatCase 68 269 29 (by decide) (by decide)
      [true, false, true, true, false, false, false, false, true] (by decide) 0 0 rows68 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨659,by decide,by decide,certifiedNatCase 69 659 32 (by decide) (by decide)
      [true, true, false, false, true, false, false, true, false, true] (by decide) 0 0 rows69 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨71,by decide,by decide,certifiedNatCase 70 71 25 (by decide) (by decide)
      [true, true, true, false, false, false, true] (by decide) 0 0 rows70 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨53,by decide,by decide,certifiedNatCase 71 53 24 (by decide) (by decide)
      [true, false, true, false, true, true] (by decide) 50 27 rows71 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨241,by decide,by decide,certifiedNatCase 72 241 29 (by decide) (by decide)
      [true, false, false, false, true, true, true, true] (by decide) 0 0 rows72 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨463,by decide,by decide,certifiedNatCase 73 463 31 (by decide) (by decide)
      [true, true, true, true, false, false, true, true, true] (by decide) 65 356 rows73 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1213,by decide,by decide,certifiedNatCase 74 1213 33 (by decide) (by decide)
      [true, false, true, true, true, true, false, true, false, false, true] (by decide) 0 0 rows74 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1129,by decide,by decide,certifiedNatCase 75 1129 33 (by decide) (by decide)
      [true, false, false, true, false, true, true, false, false, false, true] (by decide) 0 0 rows75 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨181,by decide,by decide,certifiedNatCase 76 181 28 (by decide) (by decide)
      [true, false, true, false, true, true, false, true] (by decide) 0 0 rows76 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3,by decide,by decide,certifiedNatCase 77 3 15 (by decide) (by decide)
      [true, true] (by decide) 2 0 rows77 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨79,by decide,by decide,certifiedNatCase 78 79 26 (by decide) (by decide)
      [true, true, true, true, false, false, true] (by decide) 0 0 rows78 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨241,by decide,by decide,certifiedNatCase 79 241 29 (by decide) (by decide)
      [true, false, false, false, true, true, true, true] (by decide) 0 0 rows79 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1303,by decide,by decide,certifiedNatCase 80 1303 34 (by decide) (by decide)
      [true, true, true, false, true, false, false, false, true, false, true] (by decide) 0 0 rows80 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨157,by decide,by decide,certifiedNatCase 81 157 28 (by decide) (by decide)
      [true, false, true, true, true, false, false, true] (by decide) 133 28 rows81 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨17,by decide,by decide,certifiedNatCase 82 17 21 (by decide) (by decide)
      [true, false, false, false, true] (by decide) 0 0 rows82 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1559,by decide,by decide,certifiedNatCase 83 1559 35 (by decide) (by decide)
      [true, true, true, false, true, false, false, false, false, true, true] (by decide) 0 0 rows83 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨569,by decide,by decide,certifiedNatCase 84 569 32 (by decide) (by decide)
      [true, false, false, true, true, true, false, false, false, true] (by decide) 0 0 rows84 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨241,by decide,by decide,certifiedNatCase 85 241 29 (by decide) (by decide)
      [true, false, false, false, true, true, true, true] (by decide) 0 0 rows85 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨17,by decide,by decide,certifiedNatCase 86 17 21 (by decide) (by decide)
      [true, false, false, false, true] (by decide) 0 0 rows86 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨11,by decide,by decide,certifiedNatCase 87 11 20 (by decide) (by decide)
      [true, true, false, true] (by decide) 0 0 rows87 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨179,by decide,by decide,certifiedNatCase 88 179 28 (by decide) (by decide)
      [true, true, false, false, true, true, false, true] (by decide) 0 0 rows88 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨277,by decide,by decide,certifiedNatCase 89 277 30 (by decide) (by decide)
      [true, false, true, false, true, false, false, false, true] (by decide) 7 92 rows89 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2339,by decide,by decide,certifiedNatCase 90 2339 36 (by decide) (by decide)
      [true, true, false, false, false, true, false, false, true, false, false, true] (by decide) 0 0 rows90 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5,by decide,by decide,certifiedNatCase 91 5 18 (by decide) (by decide)
      [true, false, true] (by decide) 4 3 rows91 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨809,by decide,by decide,certifiedNatCase 92 809 33 (by decide) (by decide)
      [true, false, false, true, false, true, false, false, true, true] (by decide) 0 0 rows92 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨719,by decide,by decide,certifiedNatCase 93 719 33 (by decide) (by decide)
      [true, true, true, true, false, false, true, true, false, true] (by decide) 0 0 rows93 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨607,by decide,by decide,certifiedNatCase 94 607 32 (by decide) (by decide)
      [true, true, true, true, true, false, true, false, false, true] (by decide) 0 0 rows94 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨1123,by decide,by decide,certifiedNatCase 95 1123 34 (by decide) (by decide)
      [true, true, false, false, false, true, true, false, false, false, true] (by decide) 364 1031 rows95 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2,by decide,by decide,certifiedNatCase 96 2 14 (by decide) (by decide)
      [false, true] (by decide) 0 0 rows96 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨109,by decide,by decide,certifiedNatCase 97 109 27 (by decide) (by decide)
      [true, false, true, true, false, true, true] (by decide) 0 0 rows97 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨239,by decide,by decide,certifiedNatCase 98 239 30 (by decide) (by decide)
      [true, true, true, true, false, true, true, true] (by decide) 0 0 rows98 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨419,by decide,by decide,certifiedNatCase 99 419 31 (by decide) (by decide)
      [true, true, false, false, false, true, false, true, true] (by decide) 0 0 rows99 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨479,by decide,by decide,certifiedNatCase 100 479 32 (by decide) (by decide)
      [true, true, true, true, true, false, true, true, true] (by decide) 0 0 rows100 (by decide +kernel) (by decide +kernel)⟩
end FiboMatrix

theorem OMA.solution : OMA.R_oeis_a220947_R1.H1 := FiboMatrix.finite_cases
