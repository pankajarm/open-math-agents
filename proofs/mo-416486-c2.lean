import OMAStatements.S_mo_416486_c2
import Mathlib

namespace P416486
open Polynomial OMA.S_mo_416486_c2

variable {r : ℕ}

noncomputable def Pr (p : Fin r → ℂ) : ℂ[X] := ∏ i, (X - C (p i))
noncomputable def Pe (p : Fin r → ℂ) (i : Fin r) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (p j))
noncomputable def Sm (p c : Fin r → ℂ) : ℂ[X] := ∑ i, C (c i) * Pe p i

lemma der_Pr (p : Fin r → ℂ) : derivative (Pr p) = Sm p (fun _ => 1) := by
  unfold Pr Sm Pe
  rw [derivative_prod_finset]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma Pr_eval (p : Fin r → ℂ) (z : ℂ) : (Pr p).eval z = ∏ i, (z - p i) := by
  unfold Pr; simp [eval_prod]

lemma Pr_ne (p : Fin r → ℂ) (z : Punctured p) : (Pr p).eval (z : ℂ) ≠ 0 := by
  rw [Pr_eval]; exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (z.2 i)

lemma Pr_split (p : Fin r → ℂ) (i : Fin r) : Pr p = (X - C (p i)) * Pe p i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

lemma Sm_eval (p c : Fin r → ℂ) (z : Punctured p) :
    ∑ i, c i * ((z : ℂ) - p i)⁻¹ = (Sm p c).eval (z : ℂ) / (Pr p).eval (z : ℂ) := by
  rw [eq_div_iff (Pr_ne p z), Finset.sum_mul]
  unfold Sm
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (z : ℂ) - p i ≠ 0 := sub_ne_zero.2 (z.2 i)
  rw [Pr_split p i]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  field_simp

lemma Pe_ne (p : Fin r → ℂ) (hp : Function.Injective p) (i : Fin r) :
    (Pe p i).eval (p i) ≠ 0 := by
  unfold Pe
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hp h).symm

lemma Sm_at (p c : Fin r → ℂ) (i : Fin r) :
    (Sm p c).eval (p i) = c i * (Pe p i).eval (p i) := by
  unfold Sm
  rw [eval_finset_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    unfold Pe
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩),
      mul_zero]
    simp
  · simp

lemma Pr_at (p : Fin r → ℂ) (i : Fin r) : (Pr p).eval (p i) = 0 := by
  rw [Pr_split p i]; simp

/-- derivative of `P / Π^N` -/
lemma der_ratl (p : Fin r → ℂ) (P : ℂ[X]) (N : ℕ) (z : Punctured p) :
    deriv (ratl p P N) z = ((derivative P).eval (z : ℂ) * (Pr p).eval (z : ℂ)
      - N * P.eval (z : ℂ) * (Sm p (fun _ => 1)).eval (z : ℂ)) / (Pr p).eval (z : ℂ) ^ (N + 1) := by
  have h0 := Pr_ne p z
  have e : ratl p P N = fun x => P.eval x / (Pr p ^ N).eval x := by
    funext x; simp [ratl, Pr_eval]
  have hd := (P.hasDerivAt (z : ℂ)).div ((Pr p ^ N).hasDerivAt (z : ℂ))
    (by rw [eval_pow]; exact pow_ne_zero _ h0)
  rw [e]
  refine hd.deriv.trans ?_
  rw [derivative_pow, der_Pr]
  simp only [eval_mul, eval_pow, eval_C]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rcases N with _ | N
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- the polynomial form of the equation `hypForm a = g' + ω g`, `g = P / Π^N` -/
def EqN (κ : ℕ) (m : Fin r → ℕ) (p a : Fin r → ℂ) (P : ℂ[X]) (N : ℕ) : Prop :=
  derivative P * Pr p - C (N : ℂ) * P * Sm p (fun _ => 1)
    - C ((κ : ℂ)⁻¹) * P * Sm p (fun i => m i) =
  - (C ((κ : ℂ)⁻¹) * Pr p ^ N * Sm p (fun i => a i * m i))

lemma omega_eq (κ : ℕ) (m : Fin r → ℕ) (p : Fin r → ℂ) (z : Punctured p) :
    omega κ m p z = -((κ : ℂ)⁻¹ * ((Sm p (fun i => m i)).eval (z : ℂ) / (Pr p).eval (z : ℂ))) := by
  rw [← Sm_eval, Finset.mul_sum]
  unfold omega
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hyp_eq (κ : ℕ) (m : Fin r → ℕ) (p a : Fin r → ℂ) (z : Punctured p) :
    hypForm κ m p a z =
      -((κ : ℂ)⁻¹ * ((Sm p (fun i => a i * m i)).eval (z : ℂ) / (Pr p).eval (z : ℂ))) := by
  rw [← Sm_eval, Finset.mul_sum, ← Finset.sum_neg_distrib]
  unfold hypForm
  exact Finset.sum_congr rfl fun i _ => by ring

lemma toEqN (κ : ℕ) (m : Fin r → ℕ) (p a : Fin r → ℂ) (P : ℂ[X]) (N : ℕ)
    (h : ∀ z : Punctured p, hypForm κ m p a z =
      deriv (ratl p P N) z + omega κ m p z * ratl p P N z) : EqN κ m p a P N := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_range p).infinite_compl.mono ?_)
  intro z hz
  have hz' : ∀ i, z ≠ p i := fun i e => hz ⟨i, e.symm⟩
  have h1 := h ⟨z, hz'⟩
  have h0 : (Pr p).eval z ≠ 0 := Pr_ne p ⟨z, hz'⟩
  rw [der_ratl, omega_eq, hyp_eq] at h1
  simp only [ratl, ← Pr_eval] at h1
  simp only [Set.mem_setOf_eq, eval_sub, eval_mul, eval_neg, eval_pow, eval_C]
  generalize (κ : ℂ)⁻¹ = q at *
  generalize (Pr p).eval z = π at *
  have h2 := congrArg (· * π ^ (N + 1)) h1
  simp only [add_mul] at h2
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h0)] at h2
  have e1 : ∀ s : ℂ, -(q * (s / π)) * π ^ (N + 1) = -(q * π ^ N * s) := by
    intro s; field_simp; ring
  have e2 : ∀ s t : ℂ, -(q * (s / π)) * (t / π ^ N) * π ^ (N + 1) = -(q * t * s) := by
    intro s t; field_simp; ring
  rw [e1, e2] at h2
  linear_combination -h2

lemma Pr_monic (p : Fin r → ℂ) : (Pr p).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma descend (κ : ℕ) (m : Fin r → ℕ) (p a : Fin r → ℂ) (hp : Function.Injective p) :
    ∀ (N : ℕ) (P : ℂ[X]), EqN κ m p a P N → ∃ Q, EqN κ m p a Q 0 := by
  intro N
  induction N with
  | zero => exact fun P h => ⟨P, h⟩
  | succ N ih =>
    intro P h
    have hroot : ∀ i, P.eval (p i) = 0 := by
      intro i
      have h1 := congrArg (eval (p i)) h
      simp only [eval_sub, eval_mul, eval_neg, eval_pow, eval_C, Pr_at, Sm_at] at h1
      have h2 : P.eval (p i) * ((N + 1 : ℕ) + (κ : ℂ)⁻¹ * m i) * (Pe p i).eval (p i) = 0 := by
        rw [zero_pow (Nat.succ_ne_zero N)] at h1
        linear_combination -h1
      have h3 : ((N + 1 : ℕ) + (κ : ℂ)⁻¹ * m i) ≠ 0 := by
        have : ((N + 1 : ℕ) + (κ : ℂ)⁻¹ * m i) = (((N + 1 : ℕ) + (κ : ℝ)⁻¹ * m i : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_ne_zero]
        positivity
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact (mul_eq_zero.1 h4).resolve_right h3
      · exact absurd h4 (Pe_ne p hp i)
    have hdvd : Pr p ∣ P := by
      unfold Pr
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => dvd_iff_isRoot.2 (hroot i)
      intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hp hij
    obtain ⟨Q, rfl⟩ := hdvd
    refine ih Q ?_
    unfold EqN at h ⊢
    refine mul_left_cancel₀ (Pr_monic p).ne_zero ?_
    rw [derivative_mul, der_Pr] at h
    have hc : (C ((N + 1 : ℕ) : ℂ) : ℂ[X]) = C (N : ℂ) + 1 := by simp
    rw [hc] at h
    linear_combination h

lemma Pe_deg (p : Fin (r + 1) → ℂ) (i) : (Pe p i).natDegree = r ∧ (Pe p i).Monic := by
  refine ⟨?_, monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _⟩
  unfold Pe
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

lemma Sm_deg (p c : Fin (r + 1) → ℂ) : (Sm p c).natDegree ≤ r := by
  unfold Sm
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (Pe_deg p i).1.le

lemma Sm_coeff (p c : Fin (r + 1) → ℂ) : (Sm p c).coeff r = ∑ i, c i := by
  unfold Sm
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Pe_deg p i).2
  unfold Monic leadingCoeff at h
  rw [(Pe_deg p i).1] at h
  rw [coeff_C_mul, h, mul_one]

lemma base (κ : ℕ) (hκ : 0 < κ) (m : Fin (r + 1) → ℕ) (p a : Fin (r + 1) → ℂ)
    (hp : Function.Injective p) (hm : ∑ i, m i ≤ κ) (P : ℂ[X]) (h : EqN κ m p a P 0) :
    ∃ x y : ℂ, (∑ i, m i ≠ κ → y = 0) ∧ ∀ i, m i ≠ 0 → a i = x + y * p i := by
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  unfold EqN at h
  have hval : ∀ i, m i ≠ 0 → a i = P.eval (p i) := by
    intro i hi
    have h1 := congrArg (eval (p i)) h
    simp only [eval_sub, eval_mul, eval_neg, eval_pow, eval_C, Pr_at, Sm_at] at h1
    have hmi : (m i : ℂ) ≠ 0 := by exact_mod_cast hi
    have h2 : (a i - P.eval (p i)) * ((κ : ℂ)⁻¹ * m i * (Pe p i).eval (p i)) = 0 := by
      push_cast at h1
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) hmi) (Pe_ne p hp i))
  have hdeg : P.natDegree = 0 ∨ (P.natDegree = 1 ∧ ∑ i, m i = κ) := by
    rcases hd : P.natDegree with _ | e
    · exact Or.inl rfl
    · right
      have h1 := congrArg (fun q => coeff q (e + 1 + r)) h
      have c1 : (derivative P * Pr p).coeff (e + 1 + r) = P.coeff (e + 1) * (e + 1) := by
        have hPr : (Pr p).natDegree = r + 1 := by
          unfold Pr
          rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
        have h2 := (Pr_monic p)
        unfold Monic leadingCoeff at h2
        rw [hPr] at h2
        rw [show e + 1 + r = e + (r + 1) by ring,
          coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le P).trans (by omega)) hPr.le, h2,
          coeff_derivative, mul_one]
      have c2 : (P * Sm p (fun i => (m i : ℂ))).coeff (e + 1 + r) =
          P.coeff (e + 1) * ∑ i, (m i : ℂ) := by
        rw [coeff_mul_add_eq_of_natDegree_le hd.le (Sm_deg p _), Sm_coeff]
      have c3 : (Sm p (fun i => a i * m i)).coeff (e + 1 + r) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Sm_deg p _) (by omega))
      simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero, pow_zero, mul_one, mul_assoc,
        coeff_sub, coeff_neg, coeff_C_mul, c1, c2, c3, mul_zero, neg_zero] at h1
      have hl : P.coeff (e + 1) ≠ 0 := by
        rw [← hd]
        intro h0
        have : P = 0 := leadingCoeff_eq_zero.1 h0
        rw [this] at hd; simp at hd
      have h3 : ((e : ℂ) + 1) * κ = ∑ i, (m i : ℂ) := by
        have : P.coeff (e + 1) * (((e : ℂ) + 1) * κ - ∑ i, (m i : ℂ)) = 0 := by
          field_simp at h1
          linear_combination h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)
      have h4 : (e + 1) * κ = ∑ i, m i := by exact_mod_cast h3
      have he : e = 0 := by
        by_contra hne
        have : 1 ≤ e := Nat.one_le_iff_ne_zero.2 hne
        nlinarith
      subst he
      exact ⟨rfl, by omega⟩
  refine ⟨P.coeff 0, P.coeff 1, ?_, ?_⟩
  · intro hne
    rcases hdeg with h0 | ⟨-, h1⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact absurd h1 hne
  · intro i hi
    rw [hval i hi]
    have hle : P.natDegree ≤ 1 := by rcases hdeg with h0 | ⟨h0, -⟩ <;> omega
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hle]
    simp; ring

/-- the exact forms are closed under addition and scaling -/
lemma exact_form (κ : ℕ) (m : Fin r → ℕ) (p : Fin r → ℂ) (η : Punctured p → ℂ)
    (h : η ∈ Exact κ m p) : ∃ (P : ℂ[X]) (N : ℕ), ∀ z : Punctured p,
      η z = deriv (ratl p P N) z + omega κ m p z * ratl p P N z := by
  unfold Exact at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, 0, fun z => by rw [der_ratl]; simp [ratl]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, N, h1⟩ := hx
    obtain ⟨Q, M, h2⟩ := hy
    refine ⟨P * Pr p ^ M + Q * Pr p ^ N, N + M, fun z => ?_⟩
    have h0 := Pr_ne p z
    rw [Pi.add_apply, h1, h2, der_ratl, der_ratl, der_ratl]
    simp only [ratl, ← Pr_eval, derivative_add, derivative_mul, derivative_pow, der_Pr, eval_add,
      eval_mul, eval_pow, eval_C]
    generalize omega κ m p z = o
    generalize (Pr p).eval (z : ℂ) = π at *
    have hN : (N : ℂ) * π ^ (N - 1) = N * π ^ N / π := by
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    have hM : (M : ℂ) * π ^ (M - 1) = M * π ^ M / π := by
      rcases M with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    rw [hN, hM]
    push_cast
    field_simp
    ring
  | smul c x _ hx =>
    obtain ⟨P, N, h1⟩ := hx
    refine ⟨C c * P, N, fun z => ?_⟩
    rw [Pi.smul_apply, h1, der_ratl, der_ratl]
    simp only [ratl, derivative_C_mul, eval_mul, eval_C, smul_eq_mul]
    ring

noncomputable def hypL (κ : ℕ) (m : Fin r → ℕ) (p : Fin r → ℂ) :
    (Fin r → ℂ) →ₗ[ℂ] (Punctured p → ℂ) where
  toFun := hypForm κ m p
  map_add' a b := by
    funext z; simp only [hypForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext z
    simp only [hypForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_assoc]

lemma wd (κ : ℕ) (hκ : 0 < κ) (m : Fin r → ℕ) (p : Fin r → ℂ) :
    Relations κ m p ≤ (Exact κ m p).comap (hypL κ m p) := by
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  unfold Relations
  rw [Submodule.span_le]
  rintro a ((⟨i, hi, rfl⟩ | h) | ⟨hs, rfl⟩)
  · show hypForm κ m p _ ∈ Exact κ m p
    have : hypForm κ m p (Pi.single i 1) = 0 := by
      funext z
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [this]; exact Submodule.zero_mem _
  · rw [Set.mem_singleton_iff] at h
    subst h
    refine Submodule.subset_span ⟨1, 0, fun z => ?_⟩
    show hypForm κ m p _ z = _
    rw [der_ratl]
    simp [hypForm, omega, ratl]
  · refine Submodule.subset_span ⟨X, 0, fun z => ?_⟩
    show hypForm κ m a a z = _
    have h0 := Pr_ne a z
    rw [der_ratl]
    have h1 : (1 : ℂ) = ∑ i, (m i : ℂ) / κ := by
      rw [← Finset.sum_div, eq_div_iff hk, one_mul, ← hs]; push_cast; rfl
    simp only [hypForm, omega, ratl, derivative_X, eval_one, eval_X, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one, one_mul, zero_add, pow_one, div_self h0]
    rw [h1, neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (z : ℂ) - a i ≠ 0 := sub_ne_zero.2 (z.2 i)
    field_simp
    ring

lemma kerle (κ : ℕ) (hκ : 0 < κ) (m : Fin r → ℕ) (p a : Fin r → ℂ) (hp : Function.Injective p)
    (hm : ∑ i, m i ≤ κ) (h : hypForm κ m p a ∈ Exact κ m p) : a ∈ Relations κ m p := by
  rcases r with _ | r
  · rw [Subsingleton.elim a 0]; exact Submodule.zero_mem _
  obtain ⟨P, N, h1⟩ := exact_form κ m p _ h
  obtain ⟨Q, hQ⟩ := descend κ m p a hp N P (toEqN κ m p a P N h1)
  obtain ⟨x, y, hy, hxy⟩ := base κ hκ m p a hp hm Q hQ
  have e : a = x • (fun _ => (1 : ℂ)) + y • p
      + ∑ i, (a i - x - y * p i) • (Pi.single i 1 : Fin (r + 1) → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.sum_mem _ fun i _ => ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr rfl)))
  · by_cases hs : ∑ i, m i = κ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨hs, rfl⟩))
    · rw [hy hs, zero_smul]; exact Submodule.zero_mem _
  · by_cases hi : m i = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨i, hi, rfl⟩)))
    · rw [hxy i hi]
      have : x + y * p i - x - y * p i = 0 := by ring
      rw [this, zero_smul]; exact Submodule.zero_mem _

end P416486

open P416486 OMA.S_mo_416486_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_416486_c2.main := by
  intro r k m p hp hm
  refine ⟨Submodule.mapQ _ _ (hypL (k + 2) m p) (wd (k + 2) (by omega) m p), fun a => rfl, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.mk_eq_zero]
  have h : (Submodule.Quotient.mk (hypForm (k + 2) m p a) :
      (Punctured p → ℂ) ⧸ Exact (k + 2) m p) = 0 := hb
  rw [Submodule.Quotient.mk_eq_zero] at h
  exact kerle (k + 2) (by omega) m p a hp hm h
