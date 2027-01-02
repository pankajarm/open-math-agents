import OMAStatements.S_mo_65633_c2
import Mathlib

namespace P65633
open OMA.S_mo_65633_c2 Filter Topology MvPolynomial

lemma aeval_mono {I A : Type} [CommRing A] [Algebra ℝ A] (x : I → A) (m : I →₀ ℕ) :
    aeval x (monomial m (1 : ℝ)) = m.prod fun i k => x i ^ k := by
  rw [aeval_monomial, map_one, one_mul]

lemma cs {A : Type} [CommRing A] [Algebra ℝ A] {E : A →ₗ[ℝ] ℝ} (h : ∀ a, 0 ≤ E (a * a)) {a : A}
    (ha : E (a * a) = 0) (b : A) : E (a * b) = 0 := by
  have key : ∀ t : ℝ, 0 ≤ 2 * t * E (a * b) + E (b * b) := fun t => by
    have h1 := h (t • a + b)
    have e : (t • a + b) * (t • a + b) = (t * t) • (a * a) + (2 * t) • (a * b) + b * b := by
      simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
    rw [e, map_add, map_add, map_smul, map_smul, ha] at h1
    simpa using h1
  by_contra hne
  have h2 := key (-(E (b * b) + 1) / (2 * E (a * b)))
  have e : 2 * (-(E (b * b) + 1) / (2 * E (a * b))) * E (a * b) = -(E (b * b) + 1) := by field_simp
  rw [e] at h2
  linarith

section exist
variable {I : Type} {A : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, Algebra ℝ (A n)] (E : ∀ n, A n →ₗ[ℝ] ℝ)
  (x : ∀ n, I → A n)

lemma lim_all (h : ∀ m : I →₀ ℕ, ∃ l, Tendsto (fun n => E n (m.prod fun i k => x n i ^ k)) atTop (𝓝 l))
    (p : MvPolynomial I ℝ) : ∃ l, Tendsto (fun n => E n (aeval (x n) p)) atTop (𝓝 l) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨l, hl⟩ := h m
    refine ⟨c * l, (hl.const_mul c).congr fun n => ?_⟩
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨k, hk⟩ := hq
    exact ⟨l + k, (hl.add hk).congr fun n => by rw [map_add, map_add]⟩

lemma exist (hE : ∀ n, IsExpectation (E n))
    (h : ∀ m : I →₀ ℕ, ∃ l, Tendsto (fun n => E n (m.prod fun i k => x n i ^ k)) atTop (𝓝 l)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra ℝ A') (E' : A' →ₗ[ℝ] ℝ) (x' : I → A'), IsLimit E x E' x' := by
  choose L hL using lim_all E x h
  let l : MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun p q => tendsto_nhds_unique (hL _) (((hL p).add (hL q)).congr fun n => by
        rw [map_add, map_add])
      map_smul' := fun c p => tendsto_nhds_unique (hL _) (((hL p).const_mul c).congr fun n => by
        rw [map_smul, map_smul, smul_eq_mul]) }
  have lpos : ∀ p, 0 ≤ l (p * p) := fun p => ge_of_tendsto' (hL (p * p)) fun n => by
    rw [map_mul]; exact (hE n).nonneg _
  let J : Ideal (MvPolynomial I ℝ) :=
    { carrier := {p | ∀ q, l (p * q) = 0}
      add_mem' := fun {p p'} hp hp' q => by rw [add_mul, map_add, hp, hp', add_zero]
      zero_mem' := fun q => by rw [zero_mul, map_zero]
      smul_mem' := fun c p hp q => by
        have : c • p * q = p * (c * q) := by rw [smul_eq_mul]; ring
        rw [this]; exact hp _ }
  have hJ : J.restrictScalars ℝ ≤ LinearMap.ker l := fun p hp => by
    have := hp 1
    rwa [mul_one] at this
  let E' : (MvPolynomial I ℝ ⧸ J) →ₗ[ℝ] ℝ :=
    ((J.restrictScalars ℝ).liftQ l hJ).comp (Submodule.Quotient.restrictScalarsEquiv ℝ J).symm.toLinearMap
  have hE' : ∀ p, E' (Ideal.Quotient.mk J p) = l p := fun p => rfl
  have hx : ∀ p, aeval (fun i => Ideal.Quotient.mk J (X i)) p = Ideal.Quotient.mk J p := fun p => by
    have : aeval (R := ℝ) (fun i => Ideal.Quotient.mk J (X i)) = Ideal.Quotient.mkₐ ℝ J := by
      ext i; simp
    rw [this]; rfl
  refine ⟨MvPolynomial I ℝ ⧸ J, inferInstance, inferInstance, E', fun i => Ideal.Quotient.mk J (X i),
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hL 1) ?_
    simp [(hE _).one]
  · intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hE']; exact lpos p
  · rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p, hx p⟩
  · intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, hE'] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 fun q => cs lpos ha q
  · intro p
    rw [hx, hE']; exact hL p
end exist

section unique
variable {I : Type} {A B : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, Algebra ℝ (A n)] [∀ n, CommRing (B n)]
  [∀ n, Algebra ℝ (B n)] {E : ∀ n, A n →ₗ[ℝ] ℝ} {F : ∀ n, B n →ₗ[ℝ] ℝ} {x : ∀ n, I → A n} {y : ∀ n, I → B n}
  {A' B' : Type} [CommRing A'] [Algebra ℝ A'] [CommRing B'] [Algebra ℝ B'] {E' : A' →ₗ[ℝ] ℝ} {F' : B' →ₗ[ℝ] ℝ}
  {x' : I → A'} {y' : I → B'}

lemma ker_iff (h : IsLimit E x E' x') (p : MvPolynomial I ℝ) :
    aeval x' p = 0 ↔ E' (aeval x' (p * p)) = 0 := by
  constructor
  · intro hp; rw [map_mul, hp, zero_mul, map_zero]
  · intro hp; rw [map_mul] at hp; exact h.faithful _ hp

lemma surj (h : IsLimit E x E' x') : Function.Surjective (aeval (R := ℝ) x') := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]; exact h.generated

lemma uniq (h : IsLimit E x E' x') (k : IsLimit F y F' y') :
    (∃ e : A' ≃ₐ[ℝ] B', (∀ i, e (x' i) = y' i) ∧ ∀ a, F' (e a) = E' a) ↔
        ∀ m : I →₀ ℕ, Tendsto (fun n => E n (m.prod fun i k => x n i ^ k) - F n (m.prod fun i k => y n i ^ k))
          atTop (𝓝 0) := by
  constructor
  · rintro ⟨e, he, hF⟩ m
    have h1 := (h.tendsto (monomial m 1)).sub (k.tendsto (monomial m 1))
    have h2 : aeval y' (monomial m (1 : ℝ)) = e (aeval x' (monomial m (1 : ℝ))) := by
      have : aeval (R := ℝ) y' = (e : A' →ₐ[ℝ] B').comp (aeval x') := by ext i; simp [he]
      rw [this]; rfl
    rw [h2, hF, sub_self] at h1
    simpa only [aeval_mono] using h1
  · intro hm
    have hEF : ∀ p : MvPolynomial I ℝ, E' (aeval x' p) = F' (aeval y' p) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial m c =>
        have h1 := (h.tendsto (monomial m 1)).sub (k.tendsto (monomial m 1))
        simp only [aeval_mono] at h1
        have h2 := sub_eq_zero.1 (tendsto_nhds_unique h1 (hm m))
        rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, h2]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    have hker : RingHom.ker (aeval (R := ℝ) x') = RingHom.ker (aeval (R := ℝ) y') := by
      ext p
      rw [RingHom.mem_ker, RingHom.mem_ker, ker_iff h, ker_iff k, hEF]
    let e1 := Ideal.quotientKerAlgEquivOfSurjective (surj h)
    let e2 := Ideal.quotientKerAlgEquivOfSurjective (surj k)
    let e := (e1.symm.trans (Ideal.quotientEquivAlgOfEq ℝ hker)).trans e2
    have he : ∀ p, e (aeval x' p) = aeval y' p := fun p => by
      have h1 : e1.symm (aeval x' p) = Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      show e2 (Ideal.quotientEquivAlgOfEq ℝ hker (e1.symm (aeval x' p))) = _
      rw [h1]; rfl
    refine ⟨e, fun i => ?_, fun a => ?_⟩
    · have := he (X i); simpa using this
    · obtain ⟨p, rfl⟩ := surj h a
      rw [he, hEF]
end unique

section arith
variable (N c : ℕ) [NeZero N]

lemma count (a : ℤ) (b : ℕ) (r : ZMod N) :
    |(((Finset.Icc a (a + b)).filter fun z : ℤ => (z : ZMod N) = r).card : ℝ) - (b + 1) / N| ≤ 1 := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective r
  have e : (Finset.Icc a (a + b)).filter (fun z : ℤ => (z : ZMod N) = v) =
      (Finset.Ioc (a - 1) (a + b)).filter fun z : ℤ => z ≡ v [ZMOD N] := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, ZMod.intCast_eq_intCast_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
  have h1 := Int.Ioc_filter_modEq_card (a - 1) (a + b) hN v
  rw [← e] at h1
  set C := ((Finset.Icc a (a + b)).filter fun z : ℤ => (z : ZMod N) = v).card with hC
  have q1 : (((a + b : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ) - (((a - 1 : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ) = ((b : ℚ) + 1) / N := by
    push_cast; ring
  have f1 := Int.floor_le ((((a + b : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ))
  have f2 := Int.lt_floor_add_one ((((a + b : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ))
  have f3 := Int.floor_le ((((a - 1 : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ))
  have f4 := Int.lt_floor_add_one ((((a - 1 : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ))
  have hmono : ⌊(((a - 1 : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ)⌋ ≤ ⌊(((a + b : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ)⌋ := by
    apply Int.floor_le_floor
    have : (0 : ℚ) ≤ ((b : ℚ) + 1) / N := by positivity
    linarith
  rw [max_eq_left (by omega)] at h1
  have h2 : (C : ℚ) = (⌊(((a + b : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ)⌋ : ℚ) - ⌊(((a - 1 : ℤ) : ℚ) - v) / ((N : ℤ) : ℚ)⌋ := by
    exact_mod_cast h1
  have h3 : |(C : ℚ) - ((b : ℚ) + 1) / N| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h4 := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at h4
  exact h4

lemma count_tendsto (a : ℕ → ℤ) (r : ZMod N) :
    Tendsto (fun b : ℕ => (((Finset.Icc (a b) (a b + b)).filter fun z : ℤ => (z : ZMod N) = r).card : ℝ) / (b + 1))
      atTop (𝓝 (1 / N)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : (0 : ℝ) < b + 1 := by positivity
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : (((Finset.Icc (a b) (a b + b)).filter fun z : ℤ => (z : ZMod N) = r).card : ℝ) / (b + 1) - 1 / N =
      (((Finset.Icc (a b) (a b + b)).filter fun z : ℤ => (z : ZMod N) = r).card - (b + 1) / N) / ((b : ℝ) + 1) := by
    field_simp
  rw [e, norm_div, Real.norm_of_nonneg hb.le]
  exact div_le_div_of_nonneg_right (count N (a b) b r) hb.le

lemma arith (a : ℕ → ℤ) (f : (Fin c → ZMod N) → ℝ) :
      Tendsto (fun b : ℕ => (∑ z ∈ Fintype.piFinset fun _ : Fin c => Finset.Icc (a b) (a b + b), f fun j => (z j : ZMod N)) /
        ((b : ℝ) + 1) ^ c) atTop (𝓝 ((∑ r, f r) / (N : ℝ) ^ c)) := by
  have h1 : ∀ b : ℕ, (∑ z ∈ Fintype.piFinset fun _ : Fin c => Finset.Icc (a b) (a b + b), f fun j => (z j : ZMod N)) /
        ((b : ℝ) + 1) ^ c = ∑ r : Fin c → ZMod N, f r * ∏ j : Fin c,
          ((((Finset.Icc (a b) (a b + b)).filter fun z : ℤ => (z : ZMod N) = r j).card : ℝ) / (b + 1)) := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun z : Fin c → ℤ => fun j => (z j : ZMod N))
      (fun _ _ => Finset.mem_univ _), Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : (Fintype.piFinset fun _ : Fin c => Finset.Icc (a b) (a b + b)).filter
        (fun z : Fin c → ℤ => (fun j => (z j : ZMod N)) = r) =
        Fintype.piFinset fun j => (Finset.Icc (a b) (a b + b)).filter fun z : ℤ => (z : ZMod N) = r j := by
      ext z
      simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
      exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    rw [Finset.sum_congr rfl (g := fun _ => f r) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]), Finset.sum_const,
      h2, Fintype.card_piFinset, nsmul_eq_mul, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  have h2 : (∑ r, f r) / (N : ℝ) ^ c = ∑ r : Fin c → ZMod N, f r * ∏ _j : Fin c, (1 / (N : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]; rfl
  rw [h2]
  simp only [h1]
  exact tendsto_finsetSum _ fun r _ => (tendsto_finsetProd _ fun j _ => count_tendsto N a (r j)).const_mul _
end arith

end P65633

theorem OMA.solution : type_of% @OMA.S_mo_65633_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I A _ _ E x hE h
    exact P65633.exist E x hE h
  · intro I A B _ _ _ _ E F x y A' B' _ _ _ _ E' F' x' y' h k
    exact P65633.uniq h k
  · intro N c _ a f
    exact P65633.arith N c a f
