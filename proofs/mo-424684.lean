import OMAStatements.S_mo_424684
import Mathlib

-- Credit: @pankajarm
-- Proof: solvability and unsolvability are both r.e. (certificate search). Unsolvable iff a
-- Nullstellensatz certificate over K exists; solvable iff the system has a solution modulo a
-- monic nonconstant f in K[T] (primitive element of a solution in the algebraic closure).

namespace X277
open Computable

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

def stepF (h : σ × β → σ) (st : σ × List β) : σ × List β :=
  st.2.head?.elim st (fun b => (h (st.1, b), st.2.tail))

lemma iter_stepF (h : σ × β → σ) : ∀ (l : List β) (s : σ),
    (stepF h)^[l.length] (s, l) = (l.foldl (fun s b => h (s, b)) s, []) := by
  intro l; induction l with
  | nil => intro s; rfl
  | cons b l ih => intro s; rw [List.length_cons, Function.iterate_succ_apply]; exact ih _

lemma natrec_iter (F : σ → σ) (s : σ) : ∀ k : ℕ,
    (Nat.rec (motive := fun _ => σ) s (fun _ IH => F IH) k) = F^[k] s := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]

theorem cfoldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable fun p : α × (σ × List β) => stepF (h p.1) p.2 := by
    have := Computable.option_casesOn (Primrec.list_head?.to_comp.comp (snd.comp snd))
        (snd : Computable fun p : α × (σ × List β) => p.2)
        ((Computable.pair (hh.comp (fst.comp fst) (Computable.pair (fst.comp (snd.comp fst)) snd))
          (Primrec.list_tail.to_comp.comp (snd.comp (snd.comp fst)))).to₂)
    refine this.of_eq fun p => ?_
    simp only [stepF]
    cases p.2.2.head? <;> rfl
  have := Computable.nat_rec (f := fun a => (f a).length) (g := fun a => (g a, f a))
    (h := fun a (p : ℕ × (σ × List β)) => stepF (h a) p.2) (list_length.comp hf) (hg.pair hf)
    (hstep.comp (Computable.pair fst (snd.comp snd))).to₂
  refine (fst.comp this).of_eq fun a => ?_
  simp only
  rw [natrec_iter, iter_stepF]

theorem cmap {f : α → List β} {g : α → β → γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have := cfoldl (f := f) (g := fun _ => ([] : List γ)) (h := fun a p => p.1 ++ [g a p.2]) hf
    (Computable.const _) (list_concat.comp (fst.comp snd) (hg.comp fst (snd.comp snd))).to₂
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (acc : List γ),
      l.foldl (fun s b => s ++ [g a b]) acc = acc ++ l.map (g a) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih]
  simpa using key (f a) []

theorem cflatMap {f : α → List β} {g : α → β → List γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).flatMap (g a) := by
  have := Primrec.list_flatten.to_comp.comp (cmap hf hg)
  refine this.of_eq fun a => ?_
  simp [List.flatMap]

theorem cfoldl₀ {f : α → List β} {g : α → σ} {h : σ → β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl h (g a) :=
  cfoldl (h := fun _ p => h p.1 p.2) hf hg (hh.comp (fst.comp snd) (snd.comp snd)).to₂

theorem call {f : α → List β} {q : α → β → Bool} (hf : Computable f) (hq : Computable₂ q) :
    Computable fun a => (f a).all (q a) := by
  have := cfoldl (f := f) (g := fun _ => true) (h := fun a p => p.1 && q a p.2) hf
    (Computable.const _) (Primrec.and.to_comp.comp (fst.comp snd) (hq.comp fst (snd.comp snd))).to₂
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (b : Bool),
      l.foldl (fun s x => s && q a x) b = (b && l.all (q a)) := by
    intro l; induction l with
    | nil => intro b; simp
    | cons x l ih => intro b; simp [ih, Bool.and_assoc]
  simpa using key (f a) true

theorem re_of_exists {p : α → Prop} {c : α → β → Bool} (hc : Computable₂ c)
    (H : ∀ a, p a ↔ ∃ b, c a b = true) : REPred p := by
  have h1 : Computable₂ fun a (k : ℕ) => ((Encodable.decode (α := β) k).elim false (c a)) := by
    have := Computable.option_casesOn (Computable.decode.comp snd)
      (Computable.const false : Computable fun _ : α × ℕ => false) (hc.comp (fst.comp fst) snd).to₂
    refine this.of_eq fun p => ?_
    show _ = (Encodable.decode (α := β) p.2).elim false (c p.1)
    cases Encodable.decode (α := β) p.2 <;> rfl
  have h2 := Partrec.rfind (p := fun a k => Part.some ((Encodable.decode (α := β) k).elim false (c a)))
    h1.partrec₂
  refine (Partrec.dom_re h2).of_eq fun a => ?_
  show (Nat.rfind _).Dom ↔ _
  rw [H]
  constructor
  · rintro ⟨k, hk, -⟩
    simp only [Part.mem_some_iff] at hk
    cases hd : Encodable.decode (α := β) k with
    | none => rw [hd] at hk; simp at hk
    | some b => rw [hd] at hk; exact ⟨b, hk.symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, ?_, fun {_} _ => trivial⟩
    simp [Encodable.encodek, hb]


open MvPolynomial

variable {R : Type*} [CommRing R]

def mnorm (n : ℕ) (μ : List ℕ) : List ℕ := (List.range n).map (fun i => μ.getD i 0)
def madd (n : ℕ) (μ ν : List ℕ) : List ℕ := (List.range n).map (fun i => μ.getD i 0 + ν.getD i 0)
def unitM (n i : ℕ) : List ℕ := (List.range n).map (fun k => if k = i then 1 else 0)
noncomputable def mon (n : ℕ) (μ : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => μ.getD i 0)

lemma getD_range_map (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma mon_apply (n : ℕ) (μ : List ℕ) (i : Fin n) : mon n μ i = μ.getD i 0 := rfl

lemma mon_madd (n : ℕ) (μ ν : List ℕ) : mon n (madd n μ ν) = mon n μ + mon n ν := by
  ext i; simp [mon_apply, madd, getD_range_map _ _ _ i.2]

lemma mon_unitM (n : ℕ) (i : Fin n) : mon n (unitM n i) = Finsupp.single i 1 := by
  ext k; simp [mon_apply, unitM, getD_range_map _ _ _ k.2, Finsupp.single_apply, Fin.ext_iff, eq_comm]

lemma mon_eq_iff (n : ℕ) (μ ν : List ℕ) : mon n μ = mon n ν ↔ mnorm n μ = mnorm n ν := by
  constructor
  · intro h
    apply List.ext_getElem (by simp [mnorm])
    intro i h1 h2
    have hi : i < n := by simpa [mnorm] using h1
    have := congrArg (fun f => f ⟨i, hi⟩) h
    simpa [mnorm, mon_apply] using this
  · intro h
    ext i
    have := congrArg (fun l => l.getD i 0) h
    simpa [mnorm, getD_range_map _ _ _ i.2, mon_apply] using this

lemma mon_ofFn (n : ℕ) (s : Fin n →₀ ℕ) : mon n (List.ofFn fun i => s i) = s := by
  ext i; simp [mon_apply, List.getD_eq_getElem?_getD]

noncomputable def toMv (n : ℕ) (p : List (List ℕ × R)) : MvPolynomial (Fin n) R :=
  (p.map fun t => monomial (mon n t.1) t.2).sum

@[simp] lemma toMv_nil (n : ℕ) : toMv n ([] : List (List ℕ × R)) = 0 := rfl
@[simp] lemma toMv_cons (n : ℕ) (t : List ℕ × R) (p : List (List ℕ × R)) :
    toMv n (t :: p) = monomial (mon n t.1) t.2 + toMv n p := by simp [toMv]
@[simp] lemma toMv_append (n : ℕ) (p q : List (List ℕ × R)) :
    toMv n (p ++ q) = toMv n p + toMv n q := by simp [toMv]

lemma toMv_flatMap {ι : Type*} (n : ℕ) (l : List ι) (f : ι → List (List ℕ × R)) :
    toMv n (l.flatMap f) = (l.map fun x => toMv n (f x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma sum_range_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

def pneg (p : List (List ℕ × R)) : List (List ℕ × R) := p.map fun t => (t.1, -t.2)
def pscale (c : R) (p : List (List ℕ × R)) : List (List ℕ × R) := p.map fun t => (t.1, c * t.2)
def pmul (n : ℕ) (p q : List (List ℕ × R)) : List (List ℕ × R) :=
  p.flatMap fun s => q.map fun t => (madd n s.1 t.1, s.2 * t.2)

@[simp] lemma toMv_pneg (n : ℕ) (p : List (List ℕ × R)) : toMv n (pneg p) = -toMv n p := by
  induction p with
  | nil => simp [pneg]
  | cons t p ih => simp_all [pneg, add_comm]

@[simp] lemma toMv_pscale (n : ℕ) (c : R) (p : List (List ℕ × R)) :
    toMv n (pscale c p) = C c * toMv n p := by
  induction p with
  | nil => simp [pscale]
  | cons t p ih => simp_all [pscale, mul_add, C_mul_monomial]

@[simp] lemma toMv_pmul (n : ℕ) (p q : List (List ℕ × R)) :
    toMv n (pmul n p q) = toMv n p * toMv n q := by
  induction p with
  | nil => simp [pmul]
  | cons s p ih =>
    have hq : toMv n (q.map fun t => (madd n s.1 t.1, s.2 * t.2)) =
        monomial (mon n s.1) s.2 * toMv n q := by
      clear ih
      induction q with
      | nil => simp
      | cons t q ihq => simp [ihq, mul_add, mon_madd, monomial_mul]
    have : pmul n (s :: p) q = (q.map fun t => (madd n s.1 t.1, s.2 * t.2)) ++ pmul n p q := by
      simp [pmul]
    rw [this, toMv_append, hq, ih, toMv_cons, add_mul]

def pcoeff (n : ℕ) (p : List (List ℕ × R)) (ν : List ℕ) : R :=
  p.foldl (fun s t => s + if mnorm n t.1 = mnorm n ν then t.2 else 0) 0

lemma foldl_add_eq {ι : Type*} (g : ι → R) : ∀ (l : List ι) (s : R),
    l.foldl (fun s t => s + g t) s = s + (l.map g).sum := by
  intro l; induction l with
  | nil => intro s; simp
  | cons x l ih => intro s; simp [ih, add_assoc]

lemma coeff_toMv (n : ℕ) (p : List (List ℕ × R)) (m : Fin n →₀ ℕ) :
    (toMv n p).coeff m = (p.map fun t => if mon n t.1 = m then t.2 else 0).sum := by
  induction p with
  | nil => simp
  | cons t p ih => simp [ih, coeff_monomial]

lemma pcoeff_eq (n : ℕ) (p : List (List ℕ × R)) (ν : List ℕ) :
    pcoeff n p ν = (toMv n p).coeff (mon n ν) := by
  rw [pcoeff, foldl_add_eq, zero_add, coeff_toMv]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [mon_eq_iff]

def isZ [Encodable R] (n : ℕ) (p : List (List ℕ × R)) : Bool :=
  p.all fun t => decide (Encodable.encode (pcoeff n p t.1) = Encodable.encode (0 : R))

lemma isZ_iff [Encodable R] (n : ℕ) (p : List (List ℕ × R)) : isZ n p = true ↔ toMv n p = 0 := by
  simp only [isZ, List.all_eq_true, decide_eq_true_eq, Encodable.encode_inj, pcoeff_eq]
  constructor
  · intro h
    ext m
    rw [coeff_toMv, coeff_zero]
    by_cases hm : ∃ t ∈ p, mon n t.1 = m
    · obtain ⟨t, ht, rfl⟩ := hm
      rw [← coeff_toMv]; exact h t ht
    · push Not at hm
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp [hm t ht]
  · intro h t _
    simp [h]

noncomputable def ofMv (n : ℕ) (g : MvPolynomial (Fin n) R) : List (List ℕ × R) :=
  g.support.toList.map fun s => (List.ofFn fun i => s i, g.coeff s)

lemma toMv_ofMv (n : ℕ) (g : MvPolynomial (Fin n) R) : toMv n (ofMv n g) = g := by
  rw [toMv, ofMv, List.map_map]
  conv_rhs => rw [← support_sum_monomial_coeff g]
  rw [← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [mon_ofFn]

def eqPoly (n : ℕ) (e : List (List R) × R) : List (List ℕ × R) :=
  ((List.range n).flatMap fun i => (List.range n).map fun j =>
    (madd n (unitM n i) (unitM n j), if i ≤ j then (e.1.getD i []).getD j 0 else 0)) ++ [([], -e.2)]

noncomputable def Fpoly (n : ℕ) (e : List (List R) × R) : MvPolynomial (Fin n) R :=
  (∑ i : Fin n, ∑ j : Fin n,
    C (if (i : ℕ) ≤ j then (e.1.getD i []).getD j 0 else 0) * (X i * X j)) - C e.2

lemma toMv_eqPoly (n : ℕ) (e : List (List R) × R) : toMv n (eqPoly n e) = Fpoly n e := by
  rw [eqPoly, toMv_append, toMv_flatMap, Fpoly, sum_range_list, ← Fin.sum_univ_eq_sum_range]
  simp only [toMv_cons, toMv_nil, add_zero, sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [toMv, List.map_map, sum_range_list, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp, mon_madd, mon_unitM]
    rw [X, X, monomial_mul, C_mul_monomial, mul_one, mul_one]
  · rw [show mon n [] = 0 from by ext i; simp [mon_apply], ← C_apply, map_neg]


section Comp
variable {K : Type*} [CommRing K] [Primcodable K]

theorem c_getD0 {l : α → List ℕ} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a => (l a).getD (i a) 0 :=
  (Primrec.list_getD 0).to_comp.comp hl hi

theorem c_madd {f : α → ℕ} {μ ν : α → List ℕ} (hf : Computable f) (hμ : Computable μ)
    (hν : Computable ν) : Computable fun a => madd (f a) (μ a) (ν a) :=
  cmap (Primrec.list_range.to_comp.comp hf)
    (Primrec.nat_add.to_comp.comp (c_getD0 (hμ.comp fst) snd) (c_getD0 (hν.comp fst) snd)).to₂

theorem c_mnorm {f : α → ℕ} {μ : α → List ℕ} (hf : Computable f) (hμ : Computable μ) :
    Computable fun a => mnorm (f a) (μ a) :=
  cmap (Primrec.list_range.to_comp.comp hf) (c_getD0 (hμ.comp fst) snd).to₂

theorem c_unitM {f : α → ℕ} {i : α → ℕ} (hf : Computable f) (hi : Computable i) :
    Computable fun a => unitM (f a) (i a) := by
  refine cmap (Primrec.list_range.to_comp.comp hf)
    (Computable.cond (Primrec.eq.decide.to_comp.comp snd (hi.comp fst)) (Computable.const 1)
      (Computable.const 0)).to₂ |>.of_eq fun a => ?_
  simp only [unitM]
  apply List.map_congr_left
  intro k _
  by_cases h : k = i a <;> simp [h]

variable (hadd : Computable₂ ((· + ·) : K → K → K)) (hmul : Computable₂ ((· * ·) : K → K → K))
  (hneg : Computable (Neg.neg : K → K))
include hadd hmul hneg

theorem c_pneg {p : α → List (List ℕ × K)} (hp : Computable p) :
    Computable fun a => pneg (p a) :=
  cmap hp (Computable.pair (fst.comp snd) (hneg.comp (snd.comp snd))).to₂

theorem c_pscale {c : α → K} {p : α → List (List ℕ × K)} (hc : Computable c) (hp : Computable p) :
    Computable fun a => pscale (c a) (p a) :=
  cmap hp (Computable.pair (fst.comp snd) (hmul.comp (hc.comp fst) (snd.comp snd))).to₂

theorem c_pmul {f : α → ℕ} {p q : α → List (List ℕ × K)} (hf : Computable f) (hp : Computable p)
    (hq : Computable q) : Computable fun a => pmul (f a) (p a) (q a) :=
  cflatMap hp (cmap (hq.comp fst) (Computable.pair
    (c_madd (hf.comp (fst.comp fst)) (fst.comp (snd.comp fst)) (fst.comp snd))
    (hmul.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂).to₂

theorem c_pcoeff {f : α → ℕ} {p : α → List (List ℕ × K)} {ν : α → List ℕ} (hf : Computable f)
    (hp : Computable p) (hν : Computable ν) : Computable fun a => pcoeff (f a) (p a) (ν a) := by
  refine (cfoldl (h := fun a (st : K × (List ℕ × K)) => st.1 +
      cond (decide (mnorm (f a) st.2.1 = mnorm (f a) (ν a))) st.2.2 0) hp (Computable.const 0)
    (hadd.comp (fst.comp snd) (Computable.cond
      (Primrec.eq.decide.to_comp.comp (c_mnorm (hf.comp fst) (fst.comp (snd.comp snd)))
        (c_mnorm (hf.comp fst) (hν.comp fst)))
      (snd.comp (snd.comp snd)) (Computable.const 0))).to₂).of_eq fun a => ?_
  simp only [pcoeff]
  congr 1
  funext s t
  by_cases h : mnorm (f a) t.1 = mnorm (f a) (ν a) <;> simp [h]

theorem c_isZ {f : α → ℕ} {p : α → List (List ℕ × K)} (hf : Computable f) (hp : Computable p) :
    Computable fun a => isZ (f a) (p a) :=
  call hp (Primrec.eq.decide.to_comp.comp
    (Computable.encode.comp (c_pcoeff hadd hmul hneg (hf.comp fst) (hp.comp fst) (fst.comp snd)))
    (Computable.const _)).to₂

end Comp

section Cert
variable {R : Type*} [CommRing R]

def fl (d : ℕ) (low : List R) : List (List ℕ × R) :=
  ([d + 1], 1) :: (List.range (d + 1)).map fun i => ([i], low.getD i 0)

def subst (n : ℕ) (ps : List (List (List ℕ × R))) (e : List (List R) × R) : List (List ℕ × R) :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    pscale (if i ≤ j then (e.1.getD i []).getD j 0 else 0) (pmul 1 (ps.getD i []) (ps.getD j [])))
    ++ [([], -e.2)]

def uCheck [Encodable R] (a : ℕ × List (List (List R) × R)) (c : List (List (List ℕ × R))) :
    Bool :=
  isZ a.1 (((List.range a.2.length).flatMap fun k =>
    pmul a.1 (c.getD k []) (eqPoly a.1 (a.2.getD k ([], 0)))) ++ [([], -1)])

def sCheck [Encodable R] (a : ℕ × List (List (List R) × R))
    (c : (ℕ × List R) × List (List (List ℕ × R)) × List (List (List ℕ × R))) : Bool :=
  (List.range a.2.length).all fun k =>
    isZ 1 (subst a.1 c.2.1 (a.2.getD k ([], 0)) ++ pneg (pmul 1 (c.2.2.getD k []) (fl c.1.1 c.1.2)))

lemma mon_nil (n : ℕ) : mon n [] = 0 := by ext i; simp [mon_apply]

lemma toMv_const (n : ℕ) (c : R) : toMv n [([], c)] = C c := by
  rw [toMv_cons, toMv_nil, add_zero, mon_nil, ← C_apply]

lemma mon_single (k : ℕ) : mon 1 [k] = Finsupp.single 0 k := by
  refine Finsupp.ext fun i => ?_
  fin_cases i; simp [mon_apply]

lemma toMv_fl (d : ℕ) (low : List R) : toMv 1 (fl d low) =
    X 0 ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), C (low.getD i 0) * X 0 ^ i := by
  rw [fl, toMv_cons, toMv, List.map_map, sum_range_list]
  simp only [Function.comp, mon_single, C_mul_X_pow_eq_monomial]
  rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]

lemma toMv_subst (n : ℕ) (ps : List (List (List ℕ × R))) (e : List (List R) × R) :
    toMv 1 (subst n ps e) = aeval (fun i : Fin n => toMv 1 (ps.getD i [])) (Fpoly n e) := by
  rw [subst, toMv_append, toMv_const, toMv_flatMap, sum_range_list, ← Fin.sum_univ_eq_sum_range,
    Fpoly, map_sub, map_sum, aeval_C, algebraMap_eq, sub_eq_add_neg, map_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [toMv_flatMap, sum_range_list, ← Fin.sum_univ_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [toMv_pscale, toMv_pmul, map_mul, aeval_C, algebraMap_eq, map_mul, aeval_X, aeval_X]

end Cert

section CompCert
variable {K : Type*} [CommRing K] [Primcodable K]
variable (hadd : Computable₂ ((· + ·) : K → K → K)) (hmul : Computable₂ ((· * ·) : K → K → K))
  (hneg : Computable (Neg.neg : K → K))
include hadd hmul hneg

theorem c_coef {e : α → List (List K)} {i j : α → ℕ} (he : Computable e) (hi : Computable i)
    (hj : Computable j) : Computable fun a => if i a ≤ j a then ((e a).getD (i a) []).getD (j a) 0 else 0 := by
  refine (Computable.cond (Primrec.nat_le.decide.to_comp.comp hi hj)
    ((Primrec.list_getD 0).to_comp.comp ((Primrec.list_getD []).to_comp.comp he hi) hj)
    (Computable.const 0)).of_eq fun a => ?_
  by_cases h : i a ≤ j a <;> simp [h]

theorem c_eqPoly {f : α → ℕ} {e : α → List (List K) × K} (hf : Computable f) (he : Computable e) :
    Computable fun a => eqPoly (f a) (e a) :=
  list_append.comp
    (cflatMap (Primrec.list_range.to_comp.comp hf)
      (cmap (Primrec.list_range.to_comp.comp (hf.comp fst))
        (Computable.pair
          (c_madd (hf.comp (fst.comp fst)) (c_unitM (hf.comp (fst.comp fst)) (snd.comp fst))
            (c_unitM (hf.comp (fst.comp fst)) snd))
          (c_coef hadd hmul hneg (fst.comp (he.comp (fst.comp fst))) (snd.comp fst) snd)).to₂).to₂)
    (list_cons.comp (Computable.pair (Computable.const []) (hneg.comp (snd.comp he)))
      (Computable.const []))

theorem c_uCheck : Computable₂ fun (a : ℕ × List (List (List K) × K)) (c : List (List (List ℕ × K))) =>
    uCheck a c :=
  (c_isZ hadd hmul hneg (fst.comp fst) (list_append.comp
    (cflatMap (Primrec.list_range.to_comp.comp (list_length.comp (snd.comp fst)))
      (c_pmul hadd hmul hneg (fst.comp (fst.comp fst))
        ((Primrec.list_getD []).to_comp.comp (snd.comp fst) snd)
        (c_eqPoly hadd hmul hneg (fst.comp (fst.comp fst))
          ((Primrec.list_getD ([], 0)).to_comp.comp (snd.comp (fst.comp fst)) snd))).to₂)
    (Computable.const _))).to₂

theorem c_fl {d : α → ℕ} {low : α → List K} (hd : Computable d) (hl : Computable low) :
    Computable fun a => fl (d a) (low a) :=
  list_cons.comp (Computable.pair (list_cons.comp (Primrec.succ.to_comp.comp hd) (Computable.const []))
    (Computable.const 1))
    (cmap (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hd))
      (Computable.pair (list_cons.comp snd (Computable.const []))
        ((Primrec.list_getD 0).to_comp.comp (hl.comp fst) snd)).to₂)

theorem c_subst {f : α → ℕ} {ps : α → List (List (List ℕ × K))} {e : α → List (List K) × K}
    (hf : Computable f) (hps : Computable ps) (he : Computable e) :
    Computable fun a => subst (f a) (ps a) (e a) :=
  list_append.comp
    (cflatMap (Primrec.list_range.to_comp.comp hf)
      (cflatMap (Primrec.list_range.to_comp.comp (hf.comp fst))
        (c_pscale hadd hmul hneg
          (c_coef hadd hmul hneg (fst.comp (he.comp (fst.comp fst))) (snd.comp fst) snd)
          (c_pmul hadd hmul hneg (Computable.const 1)
            ((Primrec.list_getD []).to_comp.comp (hps.comp (fst.comp fst)) (snd.comp fst))
            ((Primrec.list_getD []).to_comp.comp (hps.comp (fst.comp fst)) snd))).to₂).to₂)
    (list_cons.comp (Computable.pair (Computable.const []) (hneg.comp (snd.comp he)))
      (Computable.const []))

theorem c_sCheck : Computable₂ fun (a : ℕ × List (List (List K) × K))
    (c : (ℕ × List K) × List (List (List ℕ × K)) × List (List (List ℕ × K))) => sCheck a c :=
  (call (Primrec.list_range.to_comp.comp (list_length.comp (snd.comp fst)))
    (c_isZ hadd hmul hneg (Computable.const 1) (list_append.comp
      (c_subst hadd hmul hneg (fst.comp (fst.comp fst)) (fst.comp (snd.comp (snd.comp fst)))
        ((Primrec.list_getD ([], 0)).to_comp.comp (snd.comp (fst.comp fst)) snd))
      (c_pneg hadd hmul hneg (c_pmul hadd hmul hneg (Computable.const 1)
        ((Primrec.list_getD []).to_comp.comp (snd.comp (snd.comp (snd.comp fst))) snd)
        (c_fl hadd hmul hneg (fst.comp (fst.comp (snd.comp fst)))
          (snd.comp (fst.comp (snd.comp fst)))))))).to₂).to₂

end CompCert

section Math
open OMA.S_mo_424684

variable (K : Subfield ℂ)

lemma aeval_Fpoly (n : ℕ) (e : List (List K) × K) (x : Fin n → ℂ) :
    aeval x (Fpoly n e) = (∑ i : Fin n, ∑ j : Fin n,
      if i ≤ j then ((coeffOf e.1 i j : K) : ℂ) * (x i * x j) else 0) - ((e.2 : K) : ℂ) := by
  rw [Fpoly, map_sub, map_sum, aeval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, aeval_C, map_mul, aeval_X, aeval_X]
  by_cases h : i ≤ j
  · have h' : (i : ℕ) ≤ j := h
    simp only [h, h', if_true, coeffOf]
    rfl
  · have h' : ¬ (i : ℕ) ≤ j := h
    simp [h, h']

lemma hasSol_iff (a : ℕ × List (List (List K) × K)) :
    HasSolution K a ↔ ∃ x : Fin a.1 → ℂ, ∀ e ∈ a.2, aeval x (Fpoly a.1 e) = 0 := by
  simp only [HasSolution, aeval_Fpoly, sub_eq_zero]

lemma getD_mem (l : List (List (List K) × K)) (k : ℕ) (hk : k < l.length) :
    l.getD k ([], 0) = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

variable [Primcodable K]

lemma toMv_ucheck (a : ℕ × List (List (List K) × K)) (c : List (List (List ℕ × K))) :
    toMv a.1 (((List.range a.2.length).flatMap fun k =>
      pmul a.1 (c.getD k []) (eqPoly a.1 (a.2.getD k ([], 0)))) ++ [([], -1)]) =
    (∑ k ∈ Finset.range a.2.length, toMv a.1 (c.getD k []) * Fpoly a.1 (a.2.getD k ([], 0)))
      + C (-1) := by
  rw [toMv_append, toMv_const, toMv_flatMap, sum_range_list]
  simp only [toMv_pmul, toMv_eqPoly]

lemma sound_u (a : ℕ × List (List (List K) × K)) (c : List (List (List ℕ × K)))
    (h : uCheck a c = true) : ¬ HasSolution K a := by
  rw [uCheck, isZ_iff, toMv_ucheck] at h
  rw [hasSol_iff]
  rintro ⟨x, hx⟩
  have := congrArg (aeval x) h
  rw [map_add, map_sum, aeval_C, map_zero] at this
  rw [Finset.sum_eq_zero] at this
  · simp at this
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul, getD_mem K _ _ hk, hx _ (List.getElem_mem hk), mul_zero]

noncomputable def Gs (a : ℕ × List (List (List K) × K)) (k : Fin a.2.length) :
    MvPolynomial (Fin a.1) K := Fpoly a.1 a.2[k]

lemma complete_u (a : ℕ × List (List (List K) × K)) (h : ¬ HasSolution K a) :
    ∃ c, uCheck a c = true := by
  set I : Ideal (MvPolynomial (Fin a.1) K) := Ideal.span (Set.range (Gs K a)) with hI
  have hz : zeroLocus ℂ I = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    apply h
    rw [hasSol_iff]
    refine ⟨x, fun e he => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    exact hx _ (Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩)
  have hrad := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
  rw [hz, vanishingIdeal_empty] at hrad
  have htop : I = ⊤ := Ideal.radical_eq_top.1 hrad.symm
  have h1 : (1 : MvPolynomial (Fin a.1) K) ∈ I := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  refine ⟨List.ofFn fun k => ofMv a.1 (c k), ?_⟩
  rw [uCheck, isZ_iff, toMv_ucheck, ← Fin.sum_univ_eq_sum_range]
  have : ∀ k : Fin a.2.length, toMv a.1 ((List.ofFn fun k => ofMv a.1 (c k)).getD k []) *
      Fpoly a.1 (a.2.getD k ([], 0)) = c k * Gs K a k := by
    intro k
    rw [getD_mem K _ _ k.2, Gs]
    simp [List.getD_eq_getElem?_getD, toMv_ofMv]
  rw [Finset.sum_congr rfl (fun k _ => this k), hc, map_neg, map_one, add_neg_cancel]

end Math

section Math2
open OMA.S_mo_424684

lemma prim_list (F E : Type*) [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] : ∀ l : List E, ∃ γ : E, ∀ y ∈ l, y ∈ IntermediateField.adjoin F {γ} := by
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨γ, hγ⟩ := ih
    obtain ⟨γ', hγ'⟩ := Field.primitive_element_inf_aux F γ y
    refine ⟨γ', ?_⟩
    rw [← hγ']
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
    · refine IntermediateField.adjoin.mono F _ _ ?_ (hγ z hz)
      exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)

variable (K : Subfield ℂ)

instance infK : Infinite K :=
  Infinite.of_injective (fun n : ℕ => (n : K)) (fun m n h => by
    have := congrArg (fun z : K => (z : ℂ)) h
    simpa using this)

variable [Primcodable K]

lemma P_root (d : ℕ) (low : List K) : ∃ θ : ℂ,
    θ ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), ((low.getD i 0 : K) : ℂ) * θ ^ i = 0 := by
  set R : Polynomial ℂ := ∑ i ∈ Finset.range (d + 1), Polynomial.C ((low.getD i 0 : K) : ℂ) *
    Polynomial.X ^ i with hR
  have hRdeg : R.degree < (d + 1 : ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hR, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Polynomial.coeff_C_mul_X_pow]
    have : m ≠ i := by
      have := Finset.mem_range.1 hi
      omega
    simp [this]
  have hdeg : (Polynomial.X ^ (d + 1) + R).degree = ((d + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact hRdeg
  obtain ⟨θ, hθ⟩ := Complex.exists_root (f := Polynomial.X ^ (d + 1) + R)
    (by rw [hdeg]; exact_mod_cast Nat.succ_pos d)
  refine ⟨θ, ?_⟩
  rw [Polynomial.IsRoot, hR] at hθ
  simpa [Polynomial.eval_finsetSum] using hθ

lemma sound_s (a : ℕ × List (List (List K) × K))
    (c : (ℕ × List K) × List (List (List ℕ × K)) × List (List (List ℕ × K)))
    (h : sCheck a c = true) : HasSolution K a := by
  obtain ⟨⟨d, low⟩, ps, qs⟩ := c
  obtain ⟨θ, hθ⟩ := P_root K d low
  set ev : MvPolynomial (Fin 1) K →ₐ[K] ℂ := aeval fun _ => θ with hev
  have hfl : ev (toMv 1 (fl d low)) = 0 := by
    rw [toMv_fl, hev, map_add, map_pow, aeval_X, map_sum, ← hθ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, aeval_C, map_pow, aeval_X]
    rfl
  rw [hasSol_iff]
  refine ⟨fun i => ev (toMv 1 (ps.getD i [])), fun e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  rw [sCheck, List.all_eq_true] at h
  have h2 := h k (List.mem_range.2 hk)
  rw [isZ_iff, toMv_append, toMv_pneg, toMv_pmul, toMv_subst, getD_mem K _ _ hk] at h2
  have h3 := congrArg ev h2
  rw [map_add, map_neg, map_mul, hfl, mul_zero, neg_zero, add_zero, map_zero] at h3
  rw [← h3, ← AlgHom.comp_apply, comp_aeval]

end Math2

section Math3
open OMA.S_mo_424684

variable (K : Subfield ℂ) [Primcodable K]

lemma complete_s (a : ℕ × List (List (List K) × K)) (h : HasSolution K a) :
    ∃ c, sCheck a c = true := by
  rw [hasSol_iff] at h
  obtain ⟨x, hx⟩ := h
  set I : Ideal (MvPolynomial (Fin a.1) K) := Ideal.span (Set.range (Gs K a)) with hI
  have hIx : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin a.1) K →ₐ[K] ℂ).toRingHom := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hx _ (List.getElem_mem _)
  have hItop : I ≠ ⊤ := by
    intro ht
    have h1 : (1 : MvPolynomial (Fin a.1) K) ∈ RingHom.ker (aeval x).toRingHom := hIx (ht ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hItop
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure K) hJ
  have hyz : ∀ e ∈ a.2, aeval y (Fpoly a.1 e) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    have : Gs K a ⟨k, hk⟩ ∈ J := hIJ (Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩)
    rw [hy, mem_vanishingIdeal_iff] at this
    exact this y rfl
  obtain ⟨γ, hγ⟩ := prim_list K (AlgebraicClosure K) (List.ofFn y)
  have hγi : IsIntegral K γ := Algebra.IsSeparable.isIntegral K γ
  have hp : ∀ i, ∃ p : Polynomial K, Polynomial.aeval γ p = y i := by
    intro i
    have := hγ (y i) (List.mem_ofFn' _ _ |>.2 ⟨i, rfl⟩)
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose p hp using hp
  set f := minpoly K γ with hf
  have hmon : f.Monic := minpoly.monic hγi
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos hγi
  set φ : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (X 0) with hφ
  set Q : List (List K) × K → Polynomial K := fun e => aeval p (Fpoly a.1 e) with hQ
  have hQf : ∀ e ∈ a.2, Q e = f * (Q e /ₘ f) := by
    intro e he
    have hd : f ∣ Q e := by
      apply minpoly.dvd
      rw [hQ]
      simp only
      rw [← AlgHom.comp_apply, comp_aeval]
      have : (fun i => Polynomial.aeval γ (p i)) = y := funext hp
      rw [this]
      exact hyz e he
    have := Polynomial.modByMonic_add_div (Q e) f
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmon).2 hd, zero_add] at this
    exact this.symm
  refine ⟨((f.natDegree - 1, (List.range f.natDegree).map fun i => f.coeff i),
    List.ofFn (fun i => ofMv 1 (φ (p i))), a.2.map fun e => ofMv 1 (φ (Q e /ₘ f))), ?_⟩
  rw [sCheck, List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  simp only
  rw [isZ_iff, toMv_append, toMv_pneg, toMv_pmul, toMv_subst, getD_mem K _ _ hk]
  have e1 : (fun i : Fin a.1 => toMv 1 ((List.ofFn (fun i => ofMv 1 (φ (p i)))).getD i [])) =
      fun i => φ (p i) := by
    funext i
    simp [List.getD_eq_getElem?_getD, toMv_ofMv]
  have e2 : toMv 1 ((a.2.map fun e => ofMv 1 (φ (Q e /ₘ f))).getD k []) = φ (Q a.2[k] /ₘ f) := by
    simp [List.getD_eq_getElem?_getD, hk, toMv_ofMv]
  have hnd : f.natDegree - 1 + 1 = f.natDegree := by omega
  have e3 : toMv 1 (fl (f.natDegree - 1) ((List.range f.natDegree).map fun i => f.coeff i)) = φ f := by
    rw [toMv_fl, hnd]
    conv_rhs => rw [hmon.as_sum]
    rw [map_add, map_pow, hφ, Polynomial.aeval_X, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]
    simp [List.getD_eq_getElem?_getD, hi]
  rw [e1, e2, e3, ← comp_aeval]
  have : (φ.comp (aeval p)) (Fpoly a.1 a.2[k]) = φ (Q a.2[k]) := rfl
  rw [this]
  nth_rw 1 [hQf _ (List.getElem_mem hk)]
  rw [map_mul, mul_comm (φ f), add_neg_cancel]

end Math3

theorem final_sol (K : Subfield ℂ) [Primcodable K]
    (hadd : Computable₂ (fun a b : K => a + b)) (hmul : Computable₂ (fun a b : K => a * b))
    (hneg : Computable (fun a : K => -a)) : ComputablePred (OMA.S_mo_424684.HasSolution K) := by
  rw [ComputablePred.computable_iff_re_compl_re']
  exact ⟨re_of_exists (c_sCheck hadd hmul hneg) fun a =>
      ⟨complete_s K a, fun ⟨c, hc⟩ => sound_s K a c hc⟩,
    re_of_exists (c_uCheck hadd hmul hneg) fun a =>
      ⟨complete_u K a, fun ⟨c, hc⟩ => sound_u K a c hc⟩⟩

end X277

theorem OMA.solution : type_of% @OMA.S_mo_424684.main :=
  fun K _ hadd hmul hneg _ => X277.final_sol K hadd hmul hneg
