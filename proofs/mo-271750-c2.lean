import OMAStatements.S_mo_271750_c2
import Mathlib

namespace P271750
open OMA.S_mo_271750_c2 MvPolynomial

/-- coordinates of `c₁^a c₂^b` in the Schubert basis -/
def t : ℕ → ℕ → (Fin 6 → ℤ)
  | 0, 0 => ![1, 0, 0, 0, 0, 0]
  | 1, 0 => ![0, 1, 0, 0, 0, 0]
  | 2, 0 => ![0, 0, 1, 1, 0, 0]
  | 0, 1 => ![0, 0, 0, 1, 0, 0]
  | 3, 0 => ![0, 0, 0, 0, 2, 0]
  | 1, 1 => ![0, 0, 0, 0, 1, 0]
  | 4, 0 => ![0, 0, 0, 0, 0, 2]
  | 2, 1 => ![0, 0, 0, 0, 0, 1]
  | 0, 2 => ![0, 0, 0, 0, 0, 1]
  | _, _ => 0

noncomputable def psi : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] (Fin 6 → ℤ) :=
  (basisMonomials (Fin 2) ℤ).constr ℤ fun m => t (m 0) (m 1)

lemma psi_mon (m : Fin 2 →₀ ℕ) : psi (monomial m 1) = t (m 0) (m 1) := by
  have := (basisMonomials (Fin 2) ℤ).constr_basis ℤ (fun m => t (m 0) (m 1)) m
  simpa [psi] using this

lemma mon_mul (m : Fin 2 →₀ ℕ) (a b : ℕ) :
    psi (monomial m 1 * (X 0 ^ a * X 1 ^ b)) = t (m 0 + a) (m 1 + b) := by
  have : monomial m (1 : ℤ) * (X 0 ^ a * X 1 ^ b) = monomial (m + (Finsupp.single 0 a + Finsupp.single 1 b)) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul]; simp
  rw [this, psi_mon]; simp

lemma psi_xy (a b : ℕ) : psi (X 0 ^ a * X 1 ^ b) = t a b := by
  have := mon_mul 0 a b
  simpa using this

lemma t3 (a b : ℕ) : t (a + 3) b - (2 : ℤ) • t (a + 1) (b + 1) = 0 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> first | rfl | (simp only [t]; decide)

lemma t4 (a b : ℕ) : t (a + 4) b - (3 : ℤ) • t (a + 2) (b + 1) + t a (b + 2) = 0 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> first | rfl | (simp only [t]; decide)

lemma psi3 (p : MvPolynomial (Fin 2) ℤ) : psi (p * (X 0 ^ 3 - 2 * X 0 * X 1)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : monomial m c * (X 0 ^ 3 - 2 * X 0 * X 1) =
        c • (monomial m 1 * (X 0 ^ 3 * X 1 ^ 0) - (2 : ℤ) • (monomial m 1 * (X 0 ^ 1 * X 1 ^ 1))) := by
      have : monomial m c = c • (monomial m 1 : MvPolynomial (Fin 2) ℤ) := by rw [smul_monomial]; simp
      rw [this, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
    rw [e, map_smul, map_sub, map_smul, mon_mul, mon_mul, add_zero, t3, smul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

lemma psi4 (p : MvPolynomial (Fin 2) ℤ) : psi (p * (X 0 ^ 4 - 3 * X 0 ^ 2 * X 1 + X 1 ^ 2)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : monomial m c * (X 0 ^ 4 - 3 * X 0 ^ 2 * X 1 + X 1 ^ 2) =
        c • (monomial m 1 * (X 0 ^ 4 * X 1 ^ 0) - (3 : ℤ) • (monomial m 1 * (X 0 ^ 2 * X 1 ^ 1)) +
          monomial m 1 * (X 0 ^ 0 * X 1 ^ 2)) := by
      have : monomial m c = c • (monomial m 1 : MvPolynomial (Fin 2) ℤ) := by rw [smul_monomial]; simp
      rw [this, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
    rw [e, map_smul, map_add, map_sub, map_smul, mon_mul, mon_mul, mon_mul, add_zero, add_zero, t4, smul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

lemma psi_rel {p : MvPolynomial (Fin 2) ℤ} (h : p ∈ relations) : psi p = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
  rw [map_add, psi3, psi4, add_zero]

lemma r3 : c₁ ^ 3 - 2 * c₁ * c₂ = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl rfl))
lemma r4 : c₁ ^ 4 - 3 * c₁ ^ 2 * c₂ + c₂ ^ 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr rfl))
lemma r5 : c₂ ^ 2 - c₁ ^ 2 * c₂ = 0 := by linear_combination r4 - c₁ * r3
lemma r6 : c₁ * c₂ ^ 2 = 0 := by linear_combination (-1) * (c₁ * r5) - c₂ * r3
lemma r7 : c₂ ^ 3 = 0 := by linear_combination c₂ * r5 + c₁ * r6

noncomputable def lift6 : Fin 6 → MvPolynomial (Fin 2) ℤ :=
  ![X 0 ^ 0 * X 1 ^ 0, X 0 ^ 1 * X 1 ^ 0, X 0 ^ 2 * X 1 ^ 0 - X 0 ^ 0 * X 1 ^ 1, X 0 ^ 0 * X 1 ^ 1, X 0 ^ 1 * X 1 ^ 1,
    X 0 ^ 0 * X 1 ^ 2]

lemma mk_lift6 (i : Fin 6) : Ideal.Quotient.mk relations (lift6 i) = schubert i := by
  fin_cases i <;> simp [lift6, schubert, c₁, c₂]

lemma psi_lift6 (i : Fin 6) : psi (lift6 i) = Pi.single i 1 := by
  fin_cases i <;> simp only [lift6, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, map_sub, psi_xy] <;>
    (simp only [t]; decide)

lemma li : LinearIndependent ℤ schubert := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : Ideal.Quotient.mk relations (∑ i, g i • lift6 i) = 0 := by
    rw [map_sum, ← hg]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, mk_lift6]
  have h2 := psi_rel (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  rw [map_sum] at h2
  have h3 := congrFun h2 i
  simp only [map_zsmul, psi_lift6] at h3
  simpa [Finset.sum_apply, Pi.single_apply] using h3

noncomputable abbrev M : Submodule ℤ H := Submodule.span ℤ (Set.range schubert)

lemma mem (i : Fin 6) : schubert i ∈ M := Submodule.subset_span ⟨i, rfl⟩

lemma mul1 (z : H) (hz : z ∈ M) : z * c₁ ∈ M := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · have : schubert 0 * c₁ = schubert 1 := by simp [schubert]
      change schubert 0 * c₁ ∈ M; rw [this]; exact mem _
    · have : schubert 1 * c₁ = schubert 2 + schubert 3 := by simp [schubert]; ring
      change schubert 1 * c₁ ∈ M; rw [this]; exact add_mem (mem _) (mem _)
    · have : schubert 2 * c₁ = schubert 4 := by simp [schubert]; linear_combination r3
      change schubert 2 * c₁ ∈ M; rw [this]; exact mem _
    · have : schubert 3 * c₁ = schubert 4 := by simp [schubert]; ring
      change schubert 3 * c₁ ∈ M; rw [this]; exact mem _
    · have : schubert 4 * c₁ = schubert 5 := by simp [schubert]; linear_combination -r5
      change schubert 4 * c₁ ∈ M; rw [this]; exact mem _
    · have : schubert 5 * c₁ = 0 := by simp [schubert]; linear_combination r6
      change schubert 5 * c₁ ∈ M; rw [this]; exact zero_mem _
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact M.smul_mem a hx

lemma mul2 (z : H) (hz : z ∈ M) : z * c₂ ∈ M := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · have : schubert 0 * c₂ = schubert 3 := by simp [schubert]
      change schubert 0 * c₂ ∈ M; rw [this]; exact mem _
    · have : schubert 1 * c₂ = schubert 4 := by simp [schubert]
      change schubert 1 * c₂ ∈ M; rw [this]; exact mem _
    · have : schubert 2 * c₂ = 0 := by simp [schubert]; linear_combination -r5
      change schubert 2 * c₂ ∈ M; rw [this]; exact zero_mem _
    · have : schubert 3 * c₂ = schubert 5 := by simp [schubert]; ring
      change schubert 3 * c₂ ∈ M; rw [this]; exact mem _
    · have : schubert 4 * c₂ = 0 := by simp [schubert]; linear_combination r6
      change schubert 4 * c₂ ∈ M; rw [this]; exact zero_mem _
    · have : schubert 5 * c₂ = 0 := by simp [schubert]; linear_combination r7
      change schubert 5 * c₂ ∈ M; rw [this]; exact zero_mem _
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact M.smul_mem a hx

lemma sp : ⊤ ≤ M := by
  rintro z -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk relations (C a) = a • schubert 0 := by
      have h : (C a : MvPolynomial (Fin 2) ℤ) = a • 1 := by rw [zsmul_eq_mul, mul_one]; exact (eq_intCast C a)
      rw [h, map_zsmul, map_one]; rfl
    rw [this]; exact M.smul_mem a (mem 0)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    fin_cases i
    · exact mul1 _ hp
    · exact mul2 _ hp

noncomputable def bas : Module.Basis (Fin 6) ℤ H := Module.Basis.mk li sp
lemma bas_apply (i : Fin 6) : bas i = schubert i := by simp [bas]

noncomputable def s : H →+* H := Ideal.Quotient.lift relations
  (MvPolynomial.aeval (R := ℤ) ![c₁, c₁ ^ 2 - c₂]).toRingHom (by
    intro p hp
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
    have h3 : c₁ ^ 3 - 2 * c₁ * (c₁ ^ 2 - c₂) = 0 := by linear_combination -r3
    have h4 : c₁ ^ 4 - 3 * c₁ ^ 2 * (c₁ ^ 2 - c₂) + (c₁ ^ 2 - c₂) ^ 2 = 0 := by linear_combination r4 - 2 * c₁ * r3
    simp [h3, h4])

lemma s1 : s c₁ = c₁ := by simp [s, c₁]
lemma s2 : s c₂ = c₁ ^ 2 - c₂ := by
  have : s c₂ = MvPolynomial.aeval (R := ℤ) ![c₁, c₁ ^ 2 - c₂] (X 1 : MvPolynomial (Fin 2) ℤ) := rfl
  rw [this, aeval_X]; rfl

lemma ss : s.comp s = RingHom.id H := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  · intro i
    fin_cases i
    · change s (s c₁) = c₁; rw [s1, s1]
    · change s (s c₂) = c₂; rw [s2, map_sub, map_pow, s1, s2]; ring

noncomputable def sig : H ≃+* H := RingEquiv.ofRingHom s s ss ss
lemma sig1 : sig c₁ = c₁ := s1
lemma sig2 : sig c₂ = c₁ ^ 2 - c₂ := s2

lemma sig_sch (i : Fin 6) : sig (schubert i) = schubert (Equiv.swap 2 3 i) := by
  fin_cases i
  · change sig 1 = 1; exact map_one _
  · exact sig1
  · change sig (c₁ ^ 2 - c₂) = c₂; rw [map_sub, map_pow, sig1, sig2]; ring
  · exact sig2
  · change sig (c₁ * c₂) = c₁ * c₂; rw [map_mul, sig1, sig2]; linear_combination r3
  · change sig (c₂ ^ 2) = c₂ ^ 2; rw [map_pow, sig2]; linear_combination c₁ * r3

lemma expand (a : H) : ∃ n : Fin 6 → ℤ, a = ∑ i, n i • schubert i :=
  ⟨fun i => bas.repr a i, by conv_lhs => rw [← bas.sum_repr a]
                             exact Finset.sum_congr rfl fun i _ => by rw [bas_apply]⟩

lemma uniq {n m : Fin 6 → ℤ} (h : ∑ i, n i • schubert i = ∑ i, m i • schubert i) : n = m := by
  have h0 : ∑ i, (n i - m i) • schubert i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ h0 i)

lemma sig_sum (n : Fin 6 → ℤ) : sig (∑ i, n i • schubert i) = ∑ i, n (Equiv.swap 2 3 i) • schubert i := by
  rw [map_sum, ← Equiv.sum_comp (Equiv.swap (2 : Fin 6) 3)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, sig_sch, Equiv.swap_apply_self]

lemma sw2 : Equiv.swap (2 : Fin 6) 3 2 = 3 := by decide
lemma sw3 : Equiv.swap (2 : Fin 6) 3 3 = 2 := by decide
lemma sw0 : Equiv.swap (2 : Fin 6) 3 0 = 0 := by decide
lemma sw1 : Equiv.swap (2 : Fin 6) 3 1 = 1 := by decide
lemma sw4 : Equiv.swap (2 : Fin 6) 3 4 = 4 := by decide
lemma sw5 : Equiv.swap (2 : Fin 6) 3 5 = 5 := by decide

noncomputable def v5 : Fin 5 → H := ![1, c₁, (c₁ ^ 2 - c₂) + c₂, c₁ * c₂, c₂ ^ 2]

lemma v5_sum (g : Fin 5 → ℤ) :
    ∑ i, g i • v5 i = ∑ i, (![g 0, g 1, g 2, g 2, g 3, g 4] : Fin 6 → ℤ) i • schubert i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, v5, schubert]
  simp
  ring

lemma v5_inv (i : Fin 5) : v5 i ∈ invariants sig := by
  change sig (v5 i) = v5 i
  fin_cases i
  · exact map_one _
  · exact sig1
  · change sig ((c₁ ^ 2 - c₂) + c₂) = (c₁ ^ 2 - c₂) + c₂
    rw [map_add, map_sub, map_pow, sig1, sig2]; ring
  · exact sig_sch 4
  · exact sig_sch 5

noncomputable def bas5 : Module.Basis (Fin 5) ℤ (invariants sig) :=
  Module.Basis.mk (v := fun i => (⟨v5 i, v5_inv i⟩ : invariants sig))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h := congrArg Subtype.val hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at h
      rw [v5_sum] at h
      have h6 := Fintype.linearIndependent_iff.1 li _ h
      intro i
      fin_cases i
      · exact h6 0
      · exact h6 1
      · exact h6 2
      · exact h6 4
      · exact h6 5)
    (by
      rintro ⟨a, ha⟩ -
      obtain ⟨n, rfl⟩ := expand a
      have ha' : sig (∑ i, n i • schubert i) = ∑ i, n i • schubert i := ha
      rw [sig_sum] at ha'
      have h23 := congrFun (uniq ha') 2
      rw [sw2] at h23
      have e : (⟨∑ i, n i • schubert i, ha⟩ : invariants sig) =
          ∑ i, (![n 0, n 1, n 2, n 4, n 5] : Fin 5 → ℤ) i • (⟨v5 i, v5_inv i⟩ : invariants sig) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [v5_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        fin_cases i <;> first | rfl | exact h23
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma odd0 (a : H) (h : sig a = -a) : ∃ b : H, a = b - sig b := by
  obtain ⟨n, rfl⟩ := expand a
  have e : -(∑ i, n i • schubert i) = ∑ i, (-n i) • schubert i := by simp only [neg_smul, Finset.sum_neg_distrib]
  rw [sig_sum, e] at h
  have u := uniq h
  have u0 := congrFun u 0
  have u1 := congrFun u 1
  have u2 := congrFun u 2
  have u4 := congrFun u 4
  have u5 := congrFun u 5
  simp only [sw0, sw1, sw2, sw4, sw5] at u0 u1 u2 u4 u5
  refine ⟨n 2 • schubert 2, ?_⟩
  rw [map_zsmul, sig_sch, sw2, Fin.sum_univ_six, show n 0 = 0 by omega, show n 1 = 0 by omega,
    show n 4 = 0 by omega, show n 5 = 0 by omega, u2, neg_smul]
  simp; abel

lemma norm_iff (n : Fin 6 → ℤ) (h : n 2 = n 3) :
    (∃ b : H, ∑ i, n i • schubert i = b + sig b) ↔ Even (n 0) ∧ Even (n 1) ∧ Even (n 4) ∧ Even (n 5) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := expand b
    rw [sig_sum, ← Finset.sum_add_distrib] at hb
    simp only [← add_smul] at hb
    have u := uniq hb
    have u0 := congrFun u 0
    have u1 := congrFun u 1
    have u4 := congrFun u 4
    have u5 := congrFun u 5
    simp only [sw0, sw1, sw4, sw5] at u0 u1 u4 u5
    exact ⟨⟨_, u0⟩, ⟨_, u1⟩, ⟨_, u4⟩, ⟨_, u5⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨∑ i, (![a, b, n 2, 0, c, d] : Fin 6 → ℤ) i • schubert i, ?_⟩
    rw [sig_sum, ← Finset.sum_add_distrib]
    simp only [← add_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    fin_cases i
    · exact ha
    · exact hb
    · change n 2 = n 2 + (![a, b, n 2, 0, c, d] : Fin 6 → ℤ) (Equiv.swap 2 3 2); rw [sw2]; exact (add_zero _).symm
    · change n 3 = 0 + (![a, b, n 2, 0, c, d] : Fin 6 → ℤ) (Equiv.swap 2 3 3); rw [sw3, ← h]; exact (zero_add _).symm
    · exact hc
    · exact hd

end P271750

open P271750 OMA.S_mo_271750_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_271750_c2.main :=
  ⟨⟨bas, bas_apply⟩, sig, sig1, sig2, fun a => congrArg (fun f : H →+* H => f a) ss, sig_sch,
    ⟨bas5, fun i => by
      have : bas5 i = (⟨v5 i, v5_inv i⟩ : invariants sig) := by simp [bas5]
      rw [this]; rfl⟩, odd0, norm_iff⟩
