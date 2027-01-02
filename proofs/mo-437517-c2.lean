import OMAStatements.S_mo_437517_c2
import Mathlib

namespace OMA.S_mo_437517_c2
namespace P1
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p]

lemma cast_inj' : Function.Injective (fun i : ZMod p => (i.cast : K)) :=
  (ZMod.castHom (dvd_refl p) K).injective

lemma cast_add1 (i : ZMod p) : ((i + 1).cast : K) = i.cast + 1 := by
  have := (ZMod.castHom (dvd_refl p) K).map_add i 1
  simpa using this
lemma cast_sub1 (i : ZMod p) : ((i - 1).cast : K) = i.cast - 1 := by
  have := (ZMod.castHom (dvd_refl p) K).map_sub i 1
  simpa using this
lemma cast_pow_p (i : ZMod p) : (i.cast : K) ^ p = i.cast := by
  have := (ZMod.castHom (dvd_refl p) K).map_pow i p
  rw [ZMod.pow_card] at this
  simpa using this.symm

/-- a polynomial vanishing on the prime field kills every `x` with `x ^ p = x` -/
lemma kill {A : Type} [Ring A] [Algebra K A] (x : A) (hx : x ^ p = x) (q : K[X])
    (hq : ∀ i : ZMod p, q.eval (i.cast : K) = 0) : aeval x q = 0 := by
  have h1 : (∏ i : ZMod p, (X - Polynomial.C (i.cast : K))) ∣ q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C cast_inj' hij
    · intro i _
      exact dvd_iff_isRoot.mpr (hq i)
  have h2 : (∏ i : ZMod p, (X - Polynomial.C (i.cast : K))) = X ^ p - X := by
    have h3 : (∏ i : ZMod p, (X - Polynomial.C (i.cast : K))) ∣ X ^ p - X := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        exact pairwise_coprime_X_sub_C cast_inj' hij
      · intro i _
        refine dvd_iff_isRoot.mpr ?_
        simp [IsRoot, cast_pow_p]
    have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) _ h3
    · rw [hdeg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp [ZMod.card]
    · exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  obtain ⟨r, rfl⟩ := h1
  rw [h2]
  simp [hx]

lemma agree {A : Type} [Ring A] [Algebra K A] (x : A) (hx : x ^ p = x) (q r : K[X])
    (hq : ∀ i : ZMod p, q.eval (i.cast : K) = r.eval (i.cast : K)) : aeval x q = aeval x r := by
  have := kill x hx (q - r) (fun i => by simp [hq i])
  rwa [map_sub, sub_eq_zero] at this

/-- Lagrange polynomial -/
noncomputable def L (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (i : ZMod p) : K[X] :=
  Lagrange.basis Finset.univ (fun i : ZMod p => (i.cast : K)) i

lemma L_eval (i j : ZMod p) : (L p K i).eval (j.cast : K) = if j = i then 1 else 0 := by
  unfold L
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (cast_inj'.injOn) (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne (v := fun i : ZMod p => (i.cast : K)) (fun h' => h h'.symm) (Finset.mem_univ _)

section alg
variable {A : Type} [Ring A] [Algebra K A] (x y z : A)
  (hxz : x * z = z * (x + 1)) (hyz : y * z = z * (y - 1)) (hxy : x * y = y * x) (hx : x ^ p = x) (hy : y ^ p = y)

lemma shift (c : K) (h : x * z = z * (x + algebraMap K A c)) (q : K[X]) :
    aeval x q * z = z * aeval x (q.comp (X + Polynomial.C c)) := by
  induction q using Polynomial.induction_on' with
  | add q r h1 h2 => simp only [map_add, add_mul, mul_add, add_comp, h1, h2]
  | monomial n a =>
    have : x ^ n * z = z * (x + algebraMap K A c) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    simp only [aeval_monomial, monomial_comp, map_mul, aeval_C, map_pow, map_add, aeval_X]
    rw [mul_assoc, this, ← mul_assoc, ← mul_assoc, Algebra.commutes]

/-- the idempotents -/
noncomputable def Ev (v : ZMod p × ZMod p) : A := aeval x (L p K v.1) * aeval y (L p K v.2)

include hxy in
lemma comm_ae (q r : K[X]) : aeval x q * aeval y r = aeval y r * aeval x q := by
  have h1 : Commute x (aeval y r) := by
    induction r using Polynomial.induction_on' with
    | add q r h1 h2 => rw [map_add]; exact h1.add_right h2
    | monomial n a => rw [aeval_monomial]; exact (show Commute x _ from (Algebra.commutes a x).symm).mul_right (Commute.pow_right hxy n)
  have h2 : Commute (aeval x q) (aeval y r) := by
    induction q using Polynomial.induction_on' with
    | add q r h1 h2 => rw [map_add]; exact h1.add_left h2
    | monomial n a => rw [aeval_monomial]; exact (show Commute _ (aeval y r) from Algebra.commutes a (aeval y r)).mul_left (Commute.pow_left h1 n)
  exact h2

include hx hy hxy

lemma Ev_mul (v w : ZMod p × ZMod p) :
    Ev (K := K) x y v * Ev (K := K) x y w = if v = w then Ev (K := K) x y v else 0 := by
  have e : Ev (K := K) x y v * Ev (K := K) x y w =
      aeval x (L p K v.1 * L p K w.1) * aeval y (L p K v.2 * L p K w.2) := by
    unfold Ev
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (aeval y _) (aeval x _), ← comm_ae x y hxy]
    simp only [mul_assoc]
  rw [e]
  by_cases h1 : v.1 = w.1
  · by_cases h2 : v.2 = w.2
    · rw [if_pos (Prod.ext h1 h2), h1, h2, agree x hx _ (L p K w.1), agree y hy _ (L p K w.2)]
      · simp [Ev, h1, h2]
      · intro i; simp [L_eval]
      · intro i; simp [L_eval]
    · rw [if_neg (fun h => h2 (by rw [h])), kill y hy (L p K v.2 * L p K w.2), mul_zero]
      intro i; simp only [eval_mul, L_eval]; split_ifs with a b <;> simp_all
  · rw [if_neg (fun h => h1 (by rw [h])), kill x hx (L p K v.1 * L p K w.1), zero_mul]
    intro i; simp only [eval_mul, L_eval]; split_ifs with a b <;> simp_all

omit hxy in
lemma Ev_sum : ∑ v : ZMod p × ZMod p, Ev (K := K) x y v = 1 := by
  have h1 : ∀ x : A, x ^ p = x → ∑ i, aeval x (L p K i) = 1 := by
    intro x hx
    rw [← map_sum, agree x hx _ 1, map_one]
    intro i; simp [eval_finsetSum, L_eval]
  rw [Fintype.sum_prod_type]
  simp only [Ev, ← Finset.mul_sum, h1 y hy, mul_one, h1 x hx]

omit hy hxy in
lemma x_Ev (v : ZMod p × ZMod p) : x * Ev (K := K) x y v = (v.1.cast : K) • Ev (K := K) x y v := by
  have : aeval x (X * L p K v.1) = aeval x (Polynomial.C (v.1.cast : K) * L p K v.1) := by
    apply agree x hx
    intro i; simp only [eval_mul, eval_X, eval_C, L_eval]; split_ifs with h <;> simp [h]
  rw [map_mul, map_mul, aeval_X, aeval_C] at this
  unfold Ev
  rw [← mul_assoc, this, mul_assoc, Algebra.smul_def]

omit hx in
lemma y_Ev (v : ZMod p × ZMod p) : y * Ev (K := K) x y v = (v.2.cast : K) • Ev (K := K) x y v := by
  have : aeval y (X * L p K v.2) = aeval y (Polynomial.C (v.2.cast : K) * L p K v.2) := by
    apply agree y hy
    intro i; simp only [eval_mul, eval_X, eval_C, L_eval]; split_ifs with h <;> simp [h]
  rw [map_mul, map_mul, aeval_X, aeval_C] at this
  unfold Ev
  rw [comm_ae x y hxy, ← mul_assoc, this, mul_assoc, Algebra.smul_def]

include hxz hyz
omit hxy in
lemma Ev_z (v : ZMod p × ZMod p) :
    Ev (K := K) x y (next p v) * z = z * Ev (K := K) x y v := by
  unfold Ev next
  rw [mul_assoc, shift y z (-1 : K) (by rw [hyz]; simp [sub_eq_add_neg]), ← mul_assoc,
    shift x z (1 : K) (by rw [hxz]; simp), mul_assoc]
  congr 2
  · apply agree x hx
    intro i
    have : (i.cast : K) + 1 = ((i + 1).cast : K) := (cast_add1 i).symm
    rw [eval_comp, eval_add, eval_X, eval_C, this, L_eval, L_eval]
    exact if_congr (add_left_inj _) rfl rfl
  · apply agree y hy
    intro i
    have : (i.cast : K) + -1 = ((i - 1).cast : K) := by rw [cast_sub1]; ring
    rw [eval_comp, eval_add, eval_X, eval_C, this, L_eval, L_eval]
    exact if_congr sub_left_inj rfl rfl

omit hxy in
lemma Ev_zpow (v : ZMod p × ZMod p) (n : ℕ) :
    Ev (K := K) x y ((next p)^[n] v) * z ^ n = z ^ n * Ev (K := K) x y v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mul_assoc, Ev_z x y z hxz hyz hx hy, mul_assoc, ih, mul_assoc]

omit [Ring A] hxz hyz hxy hx hy in
lemma next_bij : Function.Bijective (next p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun v => (v.1 - 1, v.2 + 1), ?_, ?_⟩ <;> intro v <;> simp [next]

omit hxy in
lemma prod_list (l : List (ZMod p × ZMod p)) :
    ∃ c, (l.map fun v => z * Ev (K := K) x y v).prod = z ^ l.length * c := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons v l ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨w, hw⟩ := (next_bij (p := p)).surjective.iterate l.length v
    refine ⟨Ev (K := K) x y w * c, ?_⟩
    rw [List.map_cons, List.prod_cons, hc, ← hw, mul_assoc, ← mul_assoc (Ev _ _ _),
      Ev_zpow x y z hxz hyz hx hy]
    simp [pow_succ', mul_assoc]
end alg

/-! relations in `C` -/
section C
lemma relC {a b : FreeAlgebra K (Fin 3)} (h : RelC K p a b) :
    RingQuot.mkAlgHom K (RelC K p) a = RingQuot.mkAlgHom K (RelC K p) b := RingQuot.mkAlgHom_rel K h
lemma cxz : gen K p 0 * gen K p 2 = gen K p 2 * (gen K p 0 + 1) := by
  have := relC (RelC.xz (K := K) (p := p))
  simp only [map_add, map_sub, map_mul, map_zero] at this
  change gen K p 2 - gen K p 0 * gen K p 2 + gen K p 2 * gen K p 0 = 0 at this
  rw [mul_add, mul_one, ← sub_eq_zero, ← neg_eq_zero, ← this]; abel
lemma cyz : gen K p 1 * gen K p 2 = gen K p 2 * (gen K p 1 - 1) := by
  have := relC (RelC.yz (K := K) (p := p))
  simp only [map_add, map_sub, map_mul, map_zero, map_neg] at this
  change -gen K p 2 - gen K p 1 * gen K p 2 + gen K p 2 * gen K p 1 = 0 at this
  rw [mul_sub, mul_one, ← sub_eq_zero, ← neg_eq_zero, ← this]; abel
lemma cxy : gen K p 0 * gen K p 1 = gen K p 1 * gen K p 0 := by
  have := relC (RelC.xy (K := K) (p := p))
  simp only [map_add, map_mul, map_zero, map_neg] at this
  change -(gen K p 0 * gen K p 1) + gen K p 1 * gen K p 0 = 0 at this
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
lemma cxp : gen K p 0 ^ p = gen K p 0 := by
  have := relC (RelC.xp (K := K) (p := p))
  simp only [map_sub, map_pow, map_zero] at this
  exact (sub_eq_zero.mp this).symm
lemma cyp : gen K p 1 ^ p = gen K p 1 := by
  have := relC (RelC.yp (K := K) (p := p))
  simp only [map_sub, map_pow, map_zero] at this
  exact (sub_eq_zero.mp this).symm
lemma czp : gen K p 2 ^ p = 0 := by
  have := relC (RelC.zp (K := K) (p := p))
  rw [map_pow, map_zero] at this
  exact this

/-- lifting out of `C` -/
noncomputable def liftC {A : Type} [Ring A] [Algebra K A] (x y z : A)
    (hxz : x * z = z * (x + 1)) (hyz : y * z = z * (y - 1)) (hxy : x * y = y * x) (hx : x ^ p = x)
    (hy : y ^ p = y) (hz : z ^ p = 0) : C K p →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K ![x, y, z], by
    intro a b h
    cases h <;> simp [hxz, hyz, hxy, hx, hy, hz, mul_add, mul_sub] <;> abel⟩

lemma liftC_gen {A : Type} [Ring A] [Algebra K A] (x y z : A)
    (hxz : x * z = z * (x + 1)) (hyz : y * z = z * (y - 1)) (hxy : x * y = y * x) (hx : x ^ p = x)
    (hy : y ^ p = y) (hz : z ^ p = 0) (i : Fin 3) :
    liftC x y z hxz hyz hxy hx hy hz (gen K p i) = ![x, y, z] i := by
  unfold liftC gen
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
end C

/-! relations in the quiver algebra -/
section Q
abbrev La (p : ℕ) [Fact p.Prime] (K : Type) [Field K] := TruncPathAlgebra K (id : ZMod p × ZMod p → ZMod p × ZMod p) (next p) p
variable (p K) in
noncomputable abbrev e (v : ZMod p × ZMod p) : La p K := vert K id (next p) p v
variable (p K) in
noncomputable abbrev a (v : ZMod p × ZMod p) : La p K := arr K id (next p) p v

lemma relQ {u w : FreeAlgebra K ((ZMod p × ZMod p) ⊕ (ZMod p × ZMod p))} (h : RelQ K id (next p) p u w) :
    RingQuot.mkAlgHom K (RelQ K id (next p) p) u = RingQuot.mkAlgHom K (RelQ K id (next p) p) w :=
  RingQuot.mkAlgHom_rel K h

lemma ee (v w) : e p K v * e p K w = if v = w then e p K v else 0 := by
  split_ifs with h
  · subst h
    have := relQ (K := K) (RelQ.idem (N := p) (s := id) (t := next p) v)
    rwa [map_mul] at this
  · have := relQ (K := K) (RelQ.orth (N := p) (s := id) (t := next p) v w h)
    rwa [map_mul, map_zero] at this
lemma esum : ∑ v, e p K v = 1 := by
  have := relQ (K := K) (RelQ.one (N := p) (s := id) (t := next p))
  rwa [map_sum, map_one] at this
lemma ae (v) : a p K v * e p K v = a p K v := by
  have := relQ (K := K) (RelQ.src (N := p) (s := id) (t := next p) v)
  rwa [map_mul] at this
lemma ea (v) : e p K (next p v) * a p K v = a p K v := by
  have := relQ (K := K) (RelQ.tgt (N := p) (s := id) (t := next p) v)
  rwa [map_mul] at this
lemma atr (l : List (ZMod p × ZMod p)) (h : l.length = p) : (l.map (a p K)).prod = 0 := by
  have := relQ (K := K) (RelQ.trunc (N := p) (s := id) (t := next p) l h)
  rw [map_zero, map_list_prod, List.map_map] at this
  exact this

lemma extE {u w : La p K} (h : ∀ v, u * e p K v = w * e p K v) : u = w := by
  rw [← mul_one u, ← mul_one w, ← esum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => h v

variable (p K) in
noncomputable def D (c : ZMod p × ZMod p → K) : La p K := ∑ v, c v • e p K v
lemma D_e (c v) : D p K c * e p K v = c v • e p K v := by
  simp [D, Finset.sum_mul, ee]
variable (p K) in
noncomputable def Z : La p K := ∑ v, a p K v
lemma Z_e (v) : Z p K * e p K v = a p K v := by
  have : ∀ w, a p K w * e p K v = if w = v then a p K w else 0 := by
    intro w
    rw [← ae w, mul_assoc, ee]; split_ifs <;> simp [ae]
  simp [Z, Finset.sum_mul, this]
lemma D_a (c v) : D p K c * a p K v = c (next p v) • a p K v := by
  rw [← ea, ← mul_assoc, D_e, smul_mul_assoc]
lemma D_pow_e (c v) (n : ℕ) : D p K c ^ n * e p K v = c v ^ n • e p K v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, D_e, smul_smul, pow_succ]
lemma ae_D (c v) (q : K[X]) : aeval (D p K c) q * e p K v = q.eval (c v) • e p K v := by
  induction q using Polynomial.induction_on' with
  | add q r h1 h2 => simp only [map_add, add_mul, h1, h2, eval_add, add_smul]
  | monomial n b => rw [aeval_monomial, mul_assoc, D_pow_e, ← Algebra.smul_def, smul_smul, eval_monomial]
lemma Z_pow (v) (n : ℕ) : ∃ l : List (ZMod p × ZMod p), l.length = n ∧
    Z p K ^ n * e p K v = (l.map (a p K)).prod * e p K v ∧
    e p K ((next p)^[n] v) * (Z p K ^ n * e p K v) = Z p K ^ n * e p K v := by
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simp [ee]⟩
  | succ n ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    have h4 : Z p K ^ (n + 1) * e p K v = a p K ((next p)^[n] v) * (Z p K ^ n * e p K v) := by
      rw [pow_succ', mul_assoc, ← h3, ← mul_assoc, Z_e, h3]
    refine ⟨(next p)^[n] v :: l, by simp [h1], ?_, ?_⟩
    · rw [h4, h2]; simp [mul_assoc]
    · rw [h4, Function.iterate_succ_apply', ← mul_assoc, ea]

lemma Zp : Z p K ^ p = 0 := by
  apply extE
  intro v
  obtain ⟨l, h1, h2, -⟩ := Z_pow (K := K) v p
  rw [h2, atr l h1]

variable (p K) in
noncomputable def phi : C K p →ₐ[K] La p K :=
  liftC (D p K fun v => v.1.cast) (D p K fun v => v.2.cast) (Z p K)
    (by
      apply extE; intro v
      rw [mul_assoc, Z_e, D_a, mul_assoc, add_mul, D_e, one_mul, mul_add, mul_smul_comm, Z_e]
      simp only [next, cast_add1, add_smul, one_smul])
    (by
      apply extE; intro v
      rw [mul_assoc, Z_e, D_a, mul_assoc, sub_mul, D_e, one_mul, mul_sub, mul_smul_comm, Z_e]
      simp only [next, cast_sub1]; exact (sub_smul _ (1 : K) (a p K v)).trans (by rw [one_smul]))
    (by
      apply extE; intro v
      simp only [mul_assoc, D_e, mul_smul_comm, smul_smul, mul_comm])
    (by apply extE; intro v; rw [D_pow_e, D_e, cast_pow_p])
    (by apply extE; intro v; rw [D_pow_e, D_e, cast_pow_p]) Zp

variable (p K) in
noncomputable abbrev Ec (v : ZMod p × ZMod p) : C K p := Ev (K := K) (gen K p 0) (gen K p 1) v

variable (p K) in
noncomputable def psi : La p K →ₐ[K] C K p :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim (Ec p K) fun v => gen K p 2 * Ec p K v), by
    intro u w h
    cases h with
    | idem v => simp [Ev_mul _ _ cxy cxp cyp]
    | orth v w h => simp [Ev_mul _ _ cxy cxp cyp, h]
    | one =>
      have h := Ev_sum (K := K) (p := p) (gen K p 0) (gen K p 1) cxp cyp
      simpa using h
    | src v => simp [Ev_mul _ _ cxy cxp cyp, mul_assoc]
    | tgt v =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      rw [← mul_assoc, Ev_z (K := K) (gen K p 0) (gen K p 1) _ cxz cyz cxp cyp, mul_assoc, Ev_mul _ _ cxy cxp cyp, if_pos rfl]
    | trunc l h =>
      obtain ⟨c, hc⟩ := prod_list (K := K) (gen K p 0) (gen K p 1) _ cxz cyz cxp cyp l
      rw [map_list_prod, List.map_map, map_zero]
      have : ((FreeAlgebra.lift K (Sum.elim (Ec p K) fun v => gen K p 2 * Ec p K v)) ∘
        fun a => FreeAlgebra.ι K (Sum.inr a)) = fun v => gen K p 2 * Ec p K v := by
        funext v; simp
      rw [this, hc, h, czp, zero_mul]⟩

lemma psi_e (v) : psi p K (e p K v) = Ec p K v := by
  unfold psi e vert
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
lemma psi_a (v) : psi p K (a p K v) = gen K p 2 * Ec p K v := by
  unfold psi a arr
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl
lemma phi_0 : phi p K (gen K p 0) = D p K fun v => v.1.cast := liftC_gen ..
lemma phi_1 : phi p K (gen K p 1) = D p K fun v => v.2.cast := liftC_gen ..
lemma phi_2 : phi p K (gen K p 2) = Z p K := liftC_gen ..

lemma phi_E (v) : phi p K (Ec p K v) = e p K v := by
  apply extE
  intro w
  unfold Ec Ev
  rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, phi_0, phi_1, mul_assoc, ae_D, mul_smul_comm, ae_D, ee,
    L_eval, L_eval]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : w.1 = v.1
    · rw [if_neg (fun h2 => h (Prod.ext h1.symm h2.symm)), zero_smul]
    · rw [if_neg h1, zero_smul, smul_zero]

variable (p K) in
noncomputable def iso : C K p ≃ₐ[K] La p K :=
  AlgEquiv.ofAlgHom (phi p K) (psi p K)
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext s
      rcases s with v | v
      · change phi p K (psi p K (e p K v)) = e p K v
        rw [psi_e, phi_E]
      · change phi p K (psi p K (a p K v)) = a p K v
        rw [psi_a, map_mul, phi_E, phi_2, Z_e])
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext i
      change psi p K (phi p K (gen K p i)) = gen K p i
      fin_cases i
      · change psi p K (phi p K (gen K p 0)) = gen K p 0
        rw [phi_0, D, map_sum]
        simp only [map_smul, psi_e]
        simp only [← x_Ev _ _ cxp]
        rw [← Finset.mul_sum, Ev_sum _ _ cxp cyp, mul_one]
      · change psi p K (phi p K (gen K p 1)) = gen K p 1
        rw [phi_1, D, map_sum]
        simp only [map_smul, psi_e]
        simp only [← y_Ev _ _ cxy cyp]
        rw [← Finset.mul_sum, Ev_sum _ _ cxp cyp, mul_one]
      · change psi p K (phi p K (gen K p 2)) = gen K p 2
        rw [phi_2, Z, map_sum]
        simp only [psi_a]
        rw [← Finset.mul_sum, Ev_sum _ _ cxp cyp, mul_one])
end Q

/-! dimension -/
section dim
variable (p K) in
abbrev Md := (ZMod p × ZMod p) × ℕ → K
variable (p K) in
def Dg (c : ZMod p × ZMod p → K) : Module.End K (Md p K) where
  toFun g := fun s => c s.1 * g s
  map_add' g h := by funext s; simp only [Pi.add_apply]; ring
  map_smul' r g := by funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
variable (p K) in
def T : Module.End K (Md p K) where
  toFun g := fun s => if 0 < s.2 ∧ s.2 < p then g ((s.1.1 - 1, s.1.2 + 1), s.2 - 1) else 0
  map_add' g h := by funext s; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r g := by funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma T_small (n : ℕ) : ∀ (g : Md p K) v k, k < n → (T p K ^ n) g (v, k) = 0 := by
  induction n with
  | zero => intro g v k h; omega
  | succ n ih =>
    intro g v k h
    rw [pow_succ', Module.End.mul_apply]
    change (if _ then _ else _) = _
    split_ifs with h'
    · exact ih _ _ _ (by dsimp only at h' ⊢; omega)
    · rfl
lemma T_p : T p K ^ p = 0 := by
  ext1 g
  funext ⟨v, k⟩
  by_cases h : k < p
  · exact T_small _ _ _ _ h
  · obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have : T p K ^ p = T p K * T p K ^ n := by rw [← pow_succ', ← hn]
    rw [this, Module.End.mul_apply]
    change (if _ then _ else _) = _
    rw [if_neg (by dsimp only; omega)]; rfl
lemma Dg_pow (c) (n : ℕ) (g : Md p K) (s) : (Dg p K c ^ n) g s = c s.1 ^ n * g s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change c s.1 * _ = _
    rw [ih]; ring
lemma Dg_ae (c) (q : K[X]) (g : Md p K) (s) : (aeval (Dg p K c) q) g s = q.eval (c s.1) * g s := by
  induction q using Polynomial.induction_on' with
  | add q r h1 h2 => simp only [map_add, LinearMap.add_apply, Pi.add_apply, h1, h2, eval_add, add_mul]
  | monomial n b =>
    rw [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply, Dg_pow, eval_monomial, smul_eq_mul, mul_assoc]

variable (p K) in
noncomputable def rho : C K p →ₐ[K] Module.End K (Md p K) :=
  liftC (Dg p K fun v => v.1.cast) (Dg p K fun v => v.2.cast) (T p K)
    (by
      ext1 g; funext ⟨v, k⟩
      change (v.1.cast : K) * (if _ then _ else _) = if _ then (((v.1 - 1 : ZMod p).cast : K) * _ + _) else _
      rw [cast_sub1]; dsimp only
      split_ifs <;> simp [sub_mul])
    (by
      ext1 g; funext ⟨v, k⟩
      change (v.2.cast : K) * (if _ then _ else _) = if _ then (((v.2 + 1 : ZMod p).cast : K) * _ - _) else _
      rw [cast_add1]; dsimp only
      split_ifs <;> simp [add_mul])
    (by
      ext1 g; funext ⟨v, k⟩
      change (v.1.cast : K) * ((v.2.cast : K) * _) = (v.2.cast : K) * ((v.1.cast : K) * _)
      ring)
    (by ext1 g; funext s; rw [Dg_pow, cast_pow_p]; rfl)
    (by ext1 g; funext s; rw [Dg_pow, cast_pow_p]; rfl) T_p

lemma T_single (v : ZMod p × ZMod p) (k : ℕ) (hk : k + 1 < p) :
    T p K (Pi.single (v, k) 1) = Pi.single (next p v, k + 1) 1 := by
  funext ⟨w, j⟩
  change (if 0 < j ∧ j < p then _ else _) = _
  by_cases h : w.1 = v.1 + 1 ∧ w.2 = v.2 - 1 ∧ j = k + 1
  · obtain ⟨w1, w2⟩ := w
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2
    subst h1 h2 h3
    simp [hk, next, Pi.single_apply]
  · have hR : (Pi.single (next p v, k + 1) 1 : Md p K) (w, j) = 0 := by
      rw [Pi.single_apply, if_neg]
      intro h'
      simp only [next, Prod.ext_iff] at h'
      exact h ⟨h'.1.1, h'.1.2, h'.2⟩
    rw [hR]
    split_ifs with h1
    · rw [Pi.single_apply, if_neg]
      intro h2
      simp only [Prod.ext_iff] at h2
      exact h ⟨by rw [← h2.1.1]; ring, by rw [← h2.1.2]; ring, by omega⟩
    · rfl
lemma T_pow_single (v : ZMod p × ZMod p) (k : ℕ) (hk : k < p) :
    (T p K ^ k) (Pi.single (v, 0) 1) = Pi.single ((next p)^[k] v, k) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), T_single _ _ hk, Function.iterate_succ_apply']

variable (p K) in
noncomputable def bas (s : (ZMod p × ZMod p) × Fin p) : C K p := gen K p 2 ^ (s.2 : ℕ) * Ec p K s.1

variable (p K) in
def u0 : Md p K := fun s => if s.2 = 0 then 1 else 0

lemma rho_bas (s) : rho p K (bas p K s) (u0 p K) = Pi.single ((next p)^[(s.2 : ℕ)] s.1, (s.2 : ℕ)) 1 := by
  have h2 : rho p K (gen K p 2) = T p K := liftC_gen ..
  have h0 : rho p K (gen K p 0) = Dg p K fun v => v.1.cast := liftC_gen ..
  have h1 : rho p K (gen K p 1) = Dg p K fun v => v.2.cast := liftC_gen ..
  have hE : rho p K (Ec p K s.1) (u0 p K) = Pi.single (s.1, 0) 1 := by
    funext ⟨w, j⟩
    unfold Ec Ev
    rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, h0, h1, Module.End.mul_apply, Dg_ae, Dg_ae, L_eval, L_eval]
    simp only [u0, Pi.single_apply, Prod.mk.injEq, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [bas, map_mul, map_pow, h2, Module.End.mul_apply, hE, T_pow_single _ _ s.2.isLt]

lemma bas_li : LinearIndependent K (bas p K) := by
  let τ : C K p →ₗ[K] Md p K := (LinearMap.applyₗ (u0 p K)).comp (rho p K).toLinearMap
  apply LinearIndependent.of_comp τ
  have : (τ ∘ bas p K) = (fun i : (ZMod p × ZMod p) × ℕ => (Pi.single i 1 : Md p K)) ∘
      fun s : (ZMod p × ZMod p) × Fin p => ((next p)^[(s.2 : ℕ)] s.1, (s.2 : ℕ)) := by
    funext s; exact rho_bas s
  rw [this]
  apply (Pi.linearIndependent_single_one _ K).comp
  rintro ⟨v, k⟩ ⟨w, l⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : k = l := Fin.ext h2
  subst this
  rw [(next_bij.injective.iterate _) h1]

lemma bas_span : ⊤ ≤ Submodule.span K (Set.range (bas p K)) := by
  have hg : ∀ i : Fin 3, ∀ s, gen K p i * bas p K s ∈ Submodule.span K (Set.range (bas p K)) := by
    intro i s
    have hb : bas p K s = Ec p K ((next p)^[(s.2 : ℕ)] s.1) * gen K p 2 ^ (s.2 : ℕ) :=
      (Ev_zpow _ _ _ cxz cyz cxp cyp _ _).symm
    have hm : bas p K s ∈ Submodule.span K (Set.range (bas p K)) := Submodule.subset_span ⟨s, rfl⟩
    fin_cases i
    · change gen K p 0 * _ ∈ _
      rw [hb, ← mul_assoc, x_Ev _ _ cxp, smul_mul_assoc, ← hb]
      exact Submodule.smul_mem _ _ hm
    · change gen K p 1 * _ ∈ _
      rw [hb, ← mul_assoc, y_Ev _ _ cxy cyp, smul_mul_assoc, ← hb]
      exact Submodule.smul_mem _ _ hm
    · change gen K p 2 * _ ∈ _
      rw [bas, ← mul_assoc, ← pow_succ']
      by_cases h : (s.2 : ℕ) + 1 < p
      · exact Submodule.subset_span ⟨(s.1, ⟨(s.2 : ℕ) + 1, h⟩), rfl⟩
      · rw [show (s.2 : ℕ) + 1 = p by have := s.2.isLt; omega, czp, zero_mul]
        exact Submodule.zero_mem _
  have key : ∀ q : FreeAlgebra K (Fin 3), ∀ m ∈ Submodule.span K (Set.range (bas p K)),
      RingQuot.mkAlgHom K (RelC K p) q * m ∈ Submodule.span K (Set.range (bas p K)) := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 r =>
      intro m hm
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hm
    | grade1 i =>
      intro m hm
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨s, rfl⟩ := hm; exact hg i s
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul c a _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
    | mul a b h1 h2 => intro m hm; rw [map_mul, mul_assoc]; exact h1 _ (h2 _ hm)
    | add a b h1 h2 => intro m hm; rw [map_add, add_mul]; exact Submodule.add_mem _ (h1 _ hm) (h2 _ hm)
  intro u _
  obtain ⟨q, rfl⟩ := RingQuot.mkAlgHom_surjective K (RelC K p) u
  have h1 : (1 : C K p) ∈ Submodule.span K (Set.range (bas p K)) := by
    rw [← Ev_sum (K := K) _ _ (cxp (K := K) (p := p)) cyp]
    exact Submodule.sum_mem _ fun v _ => Submodule.subset_span ⟨(v, ⟨0, hp.out.pos⟩), by simp [bas]⟩
  have := key q 1 h1
  rwa [mul_one] at this

lemma dimC : Module.finrank K (C K p) = p ^ 3 := by
  rw [Module.finrank_eq_card_basis (Module.Basis.mk bas_li bas_span)]
  simp [ZMod.card]; ring
end dim
end P1
end OMA.S_mo_437517_c2

theorem OMA.solution : type_of% @OMA.S_mo_437517_c2.main := by
  intro p _ K _ _
  exact ⟨⟨OMA.S_mo_437517_c2.P1.iso p K, OMA.S_mo_437517_c2.P1.phi_0, OMA.S_mo_437517_c2.P1.phi_1, OMA.S_mo_437517_c2.P1.phi_2⟩, OMA.S_mo_437517_c2.P1.dimC⟩
