import OMAStatements.S_mo_338656_c2
import Mathlib

namespace P338656

open OMA.S_mo_338656_c2

section Coinvariants
open MvPolynomial

/-- `x₀ ↦ ε`, `x₁ ↦ -ε`. -/
noncomputable def φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] DualNumber ℂ :=
  aeval ![DualNumber.eps, -DualNumber.eps]

lemma φ0 : φ (X 0) = DualNumber.eps := by simp [φ]
lemma φ1 : φ (X 1) = -DualNumber.eps := by simp [φ]

lemma φC (a : ℂ) : φ (C a) = TrivSqZeroExt.inl a := by
  rw [φ, aeval_C]; rfl

lemma am1 (a : ℂ) : (algebraMap ℂ (DualNumber ℂ) a).fst = a := rfl
lemma am2 (a : ℂ) : (algebraMap ℂ (DualNumber ℂ) a).snd = 0 := rfl

lemma φ_swap (p : MvPolynomial (Fin 2) ℂ) :
    (φ (rename (Equiv.swap (0 : Fin 2) 1) p)).fst = (φ p).fst ∧
    (φ (rename (Equiv.swap (0 : Fin 2) 1) p)).snd = -(φ p).snd := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [am1, am2]
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2, add_comm]
  | mul_X p i hp =>
    fin_cases i <;> simp [φ0, φ1, hp.1, hp.2]

lemma φ_fst (p : MvPolynomial (Fin 2) ℂ) : (φ p).fst = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [am1, am2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [φ0, φ1]

lemma ideal_ker {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ coinvariantIdeal) : φ p = 0 := by
  have : coinvariantIdeal ≤ RingHom.ker φ := by
    rw [coinvariantIdeal, Ideal.span_le]
    rintro s ⟨hs, h0⟩
    have h1 := (φ_swap s).2
    rw [hs] at h1
    rw [SetLike.mem_coe, RingHom.mem_ker]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [φ_fst, h0]; rfl
    · rw [TrivSqZeroExt.snd_zero]; linear_combination h1 / 2
  exact this hp

lemma perm2 (σ : Equiv.Perm (Fin 2)) : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
  omega

lemma e1_mem : (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ∈ coinvariantIdeal := by
  refine Ideal.subset_span ⟨fun σ => ?_, by simp⟩
  rcases perm2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, add_comm]

lemma e2_mem : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ coinvariantIdeal := by
  refine Ideal.subset_span ⟨fun σ => ?_, by simp⟩
  rcases perm2 σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]

lemma exists_repr (p : MvPolynomial (Fin 2) ℂ) : ∃ c : ℂ × ℂ,
    p - (C c.1 * 1 + C c.2 * (X 0 - X 1)) ∈ coinvariantIdeal := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨(a, 0), by simp⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨c', hc'⟩ := hq
    refine ⟨c + c', ?_⟩
    convert add_mem hc hc' using 1
    simp only [Prod.fst_add, Prod.snd_add, C_add]; ring
  | mul_X p i hp =>
    obtain ⟨⟨a, b⟩, hc⟩ := hp
    have ha : (C a : MvPolynomial (Fin 2) ℂ) = 2 * C (a / 2) := by
      have : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
      rw [this, ← C_mul]; congr 1; ring
    simp only at hc
    fin_cases i
    · refine ⟨(0, a / 2), ?_⟩
      have h := add_mem (add_mem (Ideal.mul_mem_right (X 0) _ hc)
        (Ideal.mul_mem_left _ (C (a / 2) + C b * X 0) e1_mem))
        (Ideal.mul_mem_left _ (-(2 * C b)) e2_mem)
      convert h using 1
      rw [ha]; simp only [Fin.zero_eta, C_0]; ring
    · refine ⟨(0, -(a / 2)), ?_⟩
      have h := add_mem (add_mem (Ideal.mul_mem_right (X 1) _ hc)
        (Ideal.mul_mem_left _ (C (a / 2) - C b * X 1) e1_mem))
        (Ideal.mul_mem_left _ (2 * C b) e2_mem)
      convert h using 1
      rw [ha]; simp only [Fin.mk_one, C_0, C_neg]; ring

lemma coinv (p : MvPolynomial (Fin 2) ℂ) : ∃! c : ℂ × ℂ,
    p - (C c.1 * 1 + C c.2 * (X 0 - X 1)) ∈ coinvariantIdeal := by
  obtain ⟨c, hc⟩ := exists_repr p
  have key : ∀ c : ℂ × ℂ, p - (C c.1 * 1 + C c.2 * (X 0 - X 1)) ∈ coinvariantIdeal →
      c = ((φ p).fst, (φ p).snd / 2) := by
    intro c hc
    have h := ideal_ker hc
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp [φ0, φ1, am1, am2] at h1 h2
    ext1
    · simp only; linear_combination -h1
    · simp only; linear_combination -h2 / 2
  exact ⟨c, hc, fun c' hc' => (key c' hc').trans (key c hc).symm⟩

end Coinvariants

section Steinberg

variable {F : Type} [Field F] [Fintype F] [Fintype (P1 F)]

lemma mem_st (f : P1 F → ℂ) : f ∈ steinberg F ↔ ∑ x, f x = 0 := by
  simp [steinberg, LinearMap.mem_ker]

lemma card_P1 : Fintype.card (P1 F) = Fintype.card F + 1 := by
  have := Projectivization.card_of_finrank_two F (Fin 2 → F) (by simp)
  simpa [Nat.card_eq_fintype_card] using this

lemma sum_smul (g : GL2 F) (f : P1 F → ℂ) : ∑ x, f (g⁻¹ • x) = ∑ x, f x :=
  Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (P1 F)) f

lemma two_trans {a b c d : P1 F} (h : a ≠ b) (h' : c ≠ d) : ∃ g : GL2 F, g • a = c ∧ g • b = d :=
  MulAction.is_two_pretransitive_iff.1
    (Projectivization.generalLinearGroup_is_two_pretransitive F (Fin 2 → F)) h h'

lemma compl : IsCompl (constants F) (steinberg F) := by
  have hN : ((Fintype.card (P1 F) : ℕ) : ℂ) ≠ 0 := by
    rw [card_P1]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  constructor
  · rw [Submodule.disjoint_def]
    intro f hf hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [mem_st] at hs
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    rw [(mul_eq_zero.1 hs).resolve_left hN, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    rw [Submodule.mem_sup]
    let m := (∑ x, f x) / (Fintype.card (P1 F) : ℂ)
    refine ⟨m • fun _ => 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      f - m • fun _ => 1, ?_, by abel⟩
    rw [mem_st]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
    field_simp; ring

lemma finrank_const : Module.finrank ℂ (constants F) = 1 := by
  refine finrank_span_singleton ?_
  intro h
  have hne : Nonempty (P1 F) := Fintype.card_pos_iff.1 (by rw [card_P1]; omega)
  simpa using congrFun h hne.some

lemma finrank_st : Module.finrank ℂ (steinberg F) = Fintype.card F := by
  have h := Submodule.finrank_add_eq_of_isCompl (compl (F := F))
  rw [finrank_const, Module.finrank_fintype_fun_eq_card, card_P1] at h
  omega

lemma irreducible (W : Submodule ℂ (P1 F → ℂ)) (hW : IsStable W) (hle : W ≤ steinberg F) :
    W = ⊥ ∨ W = steinberg F := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.1 hbot
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (funext h)
  have : Finite ((Fin 2 → F) →ₗ[F] (Fin 2 → F)) :=
    Finite.of_injective (fun g => (g : (Fin 2 → F) → (Fin 2 → F))) DFunLike.coe_injective
  have : Finite (GL2 F) :=
    Finite.of_injective (fun g : GL2 F => (g : (Fin 2 → F) →ₗ[F] (Fin 2 → F)))
      (fun _ _ h => Units.ext h)
  let H := MulAction.stabilizer (GL2 F) a
  have : Fintype H := Fintype.ofFinite H
  let S : P1 F → ℂ := fun x => ∑ h : H, f ((h : GL2 F)⁻¹ • x)
  have hS : S ∈ W := by
    have : S = ∑ h : H, fun x => f ((h : GL2 F)⁻¹ • x) := by ext x; simp [S]
    rw [this]; exact W.sum_mem fun h _ => hW h f hf
  have hSa : S a = Fintype.card H * f a := by
    have : ∀ h : H, f ((h : GL2 F)⁻¹ • a) = f a := by
      intro h
      have h1 : (h : GL2 F) • a = a := h.2
      rw [inv_smul_eq_iff.2 h1.symm]
    simp [S, this]
  have hSa0 : S a ≠ 0 := by
    rw [hSa]; exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ha
  have hconst : ∀ x y, x ≠ a → y ≠ a → S x = S y := by
    intro x y hx hy
    obtain ⟨g, hga, hgx⟩ := two_trans (F := F) hx.symm hy.symm
    let g' : H := ⟨g, hga⟩
    change ∑ h : H, f ((h : GL2 F)⁻¹ • x) = ∑ h : H, f ((h : GL2 F)⁻¹ • y)
    symm
    rw [← Equiv.sum_comp (Equiv.mulLeft g')]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← hgx]
    simp [g', mul_smul]
  obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
    have : 1 < Fintype.card (P1 F) := by
      rw [card_P1]; have := Fintype.card_pos (α := F); omega
    have := Fintype.one_lt_card_iff_nontrivial.1 this
    exact exists_ne a
  let c := S b
  have hform : ∀ x, S x = (S a - c) * (if x = a then 1 else 0) + c := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx, hconst x b hx hb, c]
  have hne : S a - c ≠ 0 := by
    intro h
    have h1 := (mem_st S).1 (hle hS)
    have h2 : ∀ x, S x = S a := by
      intro x; rw [hform x, h]; linear_combination -h
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · rw [card_P1] at h3; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _) h3
    · exact hSa0 h3
  have hdiff : ∀ y, (fun x => (if x = y then (1 : ℂ) else 0) - if x = a then 1 else 0) ∈ W := by
    intro y
    have htr : ∃ g : GL2 F, g • a = y := by
      by_cases hy : y = a
      · exact ⟨1, by simp [hy]⟩
      · obtain ⟨g, -, hg⟩ := two_trans (F := F) hb hb.symm
        by_cases hya : y = a
        · exact ⟨1, by simp [hya]⟩
        · obtain ⟨g, hg, -⟩ := two_trans (F := F) hb.symm hya
          exact ⟨g, hg⟩
    obtain ⟨g, hg⟩ := htr
    have h1 := W.smul_mem (S a - c)⁻¹ (W.sub_mem (hW g S hS) hS)
    convert h1 using 1
    ext x
    have h2 : g⁻¹ • x = a ↔ x = y := by rw [inv_smul_eq_iff, hg]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hform (g⁻¹ • x), hform x]
    simp only [h2]
    field_simp; ring
  refine le_antisymm hle fun k hk => ?_
  have hk0 := (mem_st k).1 hk
  have : k = ∑ y, k y • fun x => (if x = y then (1 : ℂ) else 0) - if x = a then 1 else 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hk0, zero_mul, sub_zero]
    simp
  rw [this]
  exact W.sum_mem fun y _ => W.smul_mem _ (hdiff y)

end Steinberg

end P338656

open P338656 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_338656_c2.main := by
  refine ⟨⟨coinv, (isHomogeneous_X ℂ 0).sub (isHomogeneous_X ℂ 1), by simp⟩, ?_⟩
  intro F _ _ _
  refine ⟨compl, ?_, ?_, by rw [pow_zero]; exact finrank_const, by rw [pow_one]; exact finrank_st,
    irreducible⟩
  · intro g f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact hf
  · intro g f hf
    rw [mem_st] at hf ⊢
    rw [sum_smul g f, hf]
