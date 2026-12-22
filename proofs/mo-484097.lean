import OMAStatements.S_mo_484097
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.P484097

noncomputable def Q1 : MvPolynomial (Fin 5) ℚ := X 0 * X 2 - X 1 ^ 2
noncomputable def Q2 : MvPolynomial (Fin 5) ℚ := X 1 * X 3 - X 2 ^ 2
noncomputable def Q3 : MvPolynomial (Fin 5) ℚ := X 0 * X 3 - X 1 * X 2

lemma hom_XX (i j : Fin 5) : (X i * X j : MvPolynomial (Fin 5) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)

lemma hQ1 : Q1 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]; exact (hom_XX 0 2).sub (by rw [sq]; exact hom_XX 1 1)
lemma hQ2 : Q2 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]; exact (hom_XX 1 3).sub (by rw [sq]; exact hom_XX 2 2)
lemma hQ3 : Q3 ∈ homogeneousSubmodule (Fin 5) ℚ (1 + 1) := by
  rw [mem_homogeneousSubmodule]; exact (hom_XX 0 3).sub (hom_XX 1 2)

noncomputable def EE : OMA.S_mo_484097.Equations ℚ (Fin 5) :=
  {⟨1, ⟨Q1, hQ1⟩⟩, ⟨1, ⟨Q2, hQ2⟩⟩, ⟨1, ⟨Q3, hQ3⟩⟩}

lemma mem_cone {L : Type} [Field L] [Algebra ℚ L] (x : Fin 5 → L) :
    x ∈ OMA.S_mo_484097.cone (L := L) EE ↔
      (x 0 * x 2 - x 1 ^ 2 = 0 ∧ x 1 * x 3 - x 2 ^ 2 = 0 ∧ x 0 * x 3 - x 1 * x 2 = 0) := by
  simp [OMA.S_mo_484097.cone, EE, Q1, Q2, Q3]

def phi {L : Type} [CommRing L] (v : Fin 3 → L) : Fin 5 → L :=
  ![v 0 ^ 3, v 0 ^ 2 * v 1, v 0 * v 1 ^ 2, v 1 ^ 3, v 2]

noncomputable def phiP (R : Type) [CommRing R] : Fin 5 → MvPolynomial (Fin 3) R :=
  ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3, X 2]

lemma aeval_phiP {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (v : Fin 3 → S)
    (i : Fin 5) : aeval v (phiP R i) = phi v i := by
  fin_cases i <;> simp [phiP, phi]

lemma aeval_bind_phi {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (v : Fin 3 → S)
    (p : MvPolynomial (Fin 5) R) : aeval v (bind₁ (phiP R) p) = aeval (phi v) p := by
  rw [aeval_bind₁, show (fun i => aeval v (phiP R i)) = phi v from funext (aeval_phiP v)]

lemma phi_mem {L : Type} [Field L] [Algebra ℚ L] (v : Fin 3 → L) :
    phi v ∈ OMA.S_mo_484097.cone (L := L) EE := by
  rw [mem_cone]; simp only [phi]; simp; refine ⟨by ring, by ring, by ring⟩

lemma surj {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] (x : Fin 5 → L)
    (hx : x ∈ OMA.S_mo_484097.cone (L := L) EE) : ∃ v, phi v = x := by
  rw [mem_cone] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  by_cases h0 : x 0 = 0
  · have hx1 : x 1 = 0 := by
      have : x 1 ^ 2 = 0 := by rw [h0] at h1; linear_combination -h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hx2 : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by rw [hx1] at h2; linear_combination -h2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (x 3) (n := 3) (by norm_num)
    refine ⟨![0, t, x 4], ?_⟩
    funext i; fin_cases i <;> simp [phi, h0, hx1, hx2, ht]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (n := 3) (by norm_num)
    have hs0 : s ≠ 0 := by rintro rfl; apply h0; rw [← hs]; ring
    refine ⟨![s, x 1 / s ^ 2, x 4], ?_⟩
    funext i; fin_cases i
    · simp [phi, hs]
    · simp [phi]; field_simp
    · simp [phi]; field_simp
      rw [← hs] at h1; linear_combination -h1
    · simp [phi]; field_simp
      rw [← hs] at h1 h3
      linear_combination (-x 1) * h1 - s ^ 3 * h3
    · simp [phi]

end OMA.P484097
namespace OMA.P484097

lemma eval_bind_phi {L : Type} [CommRing L] (v : Fin 3 → L)
    (p : MvPolynomial (Fin 5) L) : eval v (bind₁ (phiP L) p) = eval (phi v) p := by
  have := aeval_bind_phi (R := L) v p
  simpa [coe_aeval_eq_eval] using this

lemma isVariety_EE : OMA.S_mo_484097.IsVariety EE := by
  refine ⟨⟨phi ![0, 0, 1], phi_mem _, fun h => by simpa [phi] using congrFun h 4⟩, ?_⟩
  intro a b p q h
  have hz : bind₁ (phiP (AlgebraicClosure ℚ)) p.1 * bind₁ (phiP (AlgebraicClosure ℚ)) q.1 = 0 := by
    rw [← map_mul]
    apply MvPolynomial.funext
    intro v
    rw [eval_bind_phi, map_zero]
    exact h _ (phi_mem v)
  rcases mul_eq_zero.mp hz with hp | hp
  · left
    intro x hx
    obtain ⟨v, rfl⟩ := surj x hx
    rw [← eval_bind_phi, hp, map_zero]
  · right
    intro x hx
    obtain ⟨v, rfl⟩ := surj x hx
    rw [← eval_bind_phi, hp, map_zero]

lemma key (l : ℕ) (Y : Fin l → OMA.S_mo_484097.Equations ℚ (Fin 5))
    (hY : ∀ i, OMA.S_mo_484097.geometricCone (Y i) ⊂ OMA.S_mo_484097.geometricCone EE)
    (hcov : ∀ x ∈ OMA.S_mo_484097.cone (L := ℚ) EE, x ≠ 0 →
      ∃ i, x ∈ OMA.S_mo_484097.cone (L := ℚ) (Y i)) : False := by
  classical
  have hf : ∀ i, ∃ f ∈ Y i, ∃ v : Fin 3 → AlgebraicClosure ℚ,
      aeval (phi v) (f.2 : MvPolynomial (Fin 5) ℚ) ≠ 0 := by
    intro i
    obtain ⟨y, hyE, hyY⟩ := Set.exists_of_ssubset (hY i)
    simp only [OMA.S_mo_484097.geometricCone, OMA.S_mo_484097.cone, Set.mem_ofPred_eq,
      not_forall] at hyY
    obtain ⟨f, hf, hne⟩ := hyY
    obtain ⟨v, rfl⟩ := surj y hyE
    exact ⟨f, hf, v, hne⟩
  choose f hfY v hv using hf
  let g : Fin l → MvPolynomial (Fin 3) ℚ := fun i => bind₁ (phiP ℚ) (f i).2.1
  have hg : ∀ i, g i ≠ 0 := by
    intro i h0
    apply hv i
    rw [← aeval_bind_phi]
    change aeval (v i) (g i) = 0
    rw [h0, map_zero]
  let G : MvPolynomial (Fin 3) ℚ := X 2 * ∏ i, g i
  have hG : G ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => hg i)
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℚ, eval w G ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by simp [hcon x])
  simp only [G, map_mul, map_prod, eval_X] at hw
  have hw2 : w 2 ≠ 0 := left_ne_zero_of_mul hw
  have hprod := right_ne_zero_of_mul hw
  obtain ⟨i, hi⟩ := hcov (phi w) (phi_mem w)
    (fun h0 => hw2 (by simpa [phi] using congrFun h0 4))
  have h1 := hi _ (hfY i)
  rw [← aeval_bind_phi] at h1
  apply hprod
  rw [Finset.prod_eq_zero_iff]
  exact ⟨i, Finset.mem_univ _, by simpa [g, coe_aeval_eq_eval] using h1⟩

end OMA.P484097
namespace OMA.P484097

def TT (j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (j + 1)).sigma (fun c => Finset.range (3 * (j - c) + 1))).image
    (fun x => (x.2, 3 * (j - x.1) - x.2, x.1))

lemma mem_TT (j : ℕ) (x : ℕ × ℕ × ℕ) : x ∈ TT j ↔ x.1 + x.2.1 + 3 * x.2.2 = 3 * j := by
  obtain ⟨a, b, c⟩ := x
  simp only [TT, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c', a'⟩, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    dsimp only at *
    omega
  · intro h
    exact ⟨⟨c, a⟩, ⟨show c < j + 1 by omega, show a < 3 * (j - c) + 1 by omega⟩, rfl,
      show 3 * (j - c) - a = b by omega, rfl⟩

lemma card_TT (j : ℕ) : 2 * (TT j).card = 3 * j ^ 2 + 5 * j + 2 := by
  rw [TT, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    simp only [Finset.card_range]
    have : ∑ c ∈ Finset.range (j + 1), (3 * (j - c) + 1) =
        ∑ c ∈ Finset.range (j + 1), (3 * c + 1) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mem_range] at hc
      congr 2
      omega
    rw [this]
    clear this
    induction j with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  · rintro ⟨c1, a1⟩ ⟨c2, a2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    rfl

noncomputable def bb {L : Type} [Field L] (j : ℕ) (x : TT j) : MvPolynomial (Fin 3) L :=
  X 0 ^ x.1.1 * X 1 ^ x.1.2.1 * X 2 ^ x.1.2.2

lemma bb_eq {L : Type} [Field L] (j : ℕ) (x : TT j) :
    (bb j x : MvPolynomial (Fin 3) L) =
      monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2.1 + Finsupp.single 2 x.1.2.2) 1 := by
  simp [bb, X_pow_eq_monomial, monomial_mul]

lemma linInd_bb (L : Type) [Field L] (j : ℕ) :
    LinearIndependent L (fun x : TT j => (bb j x : MvPolynomial (Fin 3) L)) := by
  have hinj : Function.Injective (fun x : TT j =>
      (Finsupp.single (0 : Fin 3) x.1.1 + Finsupp.single 1 x.1.2.1 + Finsupp.single 2 x.1.2.2)) := by
    rintro ⟨⟨a1, b1, c1⟩, h1⟩ ⟨⟨a2, b2, c2⟩, h2⟩ h
    have e0 := congrArg (fun f => f (0 : Fin 3)) h
    have e1 := congrArg (fun f => f (1 : Fin 3)) h
    have e2 := congrArg (fun f => f (2 : Fin 3)) h
    simp at e0 e1 e2
    subst e0 e1 e2
    rfl
  have := (basisMonomials (Fin 3) L).linearIndependent.comp _ hinj
  have heq : (fun x : TT j => (bb j x : MvPolynomial (Fin 3) L)) =
      (basisMonomials (Fin 3) L) ∘ (fun x : TT j =>
      (Finsupp.single (0 : Fin 3) x.1.1 + Finsupp.single 1 x.1.2.1 + Finsupp.single 2 x.1.2.2)) := by
    funext x
    rw [bb_eq, coe_basisMonomials]
    rfl
  rw [heq]
  exact this

lemma bind_monomial (L : Type) [Field L] (d : Fin 5 →₀ ℕ) :
    bind₁ (phiP L) (monomial d (1 : L)) =
      X 0 ^ (3 * d 0 + 2 * d 1 + d 2) * X 1 ^ (d 1 + 2 * d 2 + 3 * d 3) * X 2 ^ d 4 := by
  rw [bind₁_monomial, map_one, one_mul]
  rw [Finset.prod_subset (Finset.subset_univ d.support) (by
    intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
  rw [Fin.prod_univ_five]
  simp only [phiP]
  simp
  ring

end OMA.P484097
namespace OMA.P484097

lemma hom5 (L : Type) [Field L] (q e m c : ℕ) (i : Fin 5) :
    (X 0 ^ q * X i ^ e * X 3 ^ m * X 4 ^ c : MvPolynomial (Fin 5) L).IsHomogeneous
      (q + e + m + c) :=
  (((isHomogeneous_X_pow 0 q).mul (isHomogeneous_X_pow i e)).mul
    (isHomogeneous_X_pow 3 m)).mul (isHomogeneous_X_pow 4 c)

lemma exists_pre (L : Type) [Field L] (j a b c : ℕ) (h : a + b + 3 * c = 3 * j) :
    ∃ p ∈ homogeneousSubmodule (Fin 5) L j,
      bind₁ (phiP L) p = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q := ⟨a / 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, b = 3 * m := ⟨b / 3, by omega⟩
    refine ⟨X 0 ^ q * X 1 ^ 0 * X 3 ^ m * X 4 ^ c, ?_, ?_⟩
    · rw [mem_homogeneousSubmodule]
      have := hom5 L q 0 m c 1
      rwa [show q + 0 + m + c = j by omega] at this
    · simp [phiP]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 1 := ⟨a / 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, b = 3 * m + 2 := ⟨b / 3, by omega⟩
    refine ⟨X 0 ^ q * X 2 ^ 1 * X 3 ^ m * X 4 ^ c, ?_, ?_⟩
    · rw [mem_homogeneousSubmodule]
      have := hom5 L q 1 m c 2
      rwa [show q + 1 + m + c = j by omega] at this
    · simp [phiP]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, b = 3 * m + 1 := ⟨b / 3, by omega⟩
    refine ⟨X 0 ^ q * X 1 ^ 1 * X 3 ^ m * X 4 ^ c, ?_, ?_⟩
    · rw [mem_homogeneousSubmodule]
      have := hom5 L q 1 m c 1
      rwa [show q + 1 + m + c = j by omega] at this
    · simp [phiP]; ring

lemma map_eq_span (L : Type) [Field L] (j : ℕ) :
    (homogeneousSubmodule (Fin 5) L j).map (bind₁ (phiP L)).toLinearMap =
      Submodule.span L (Set.range (fun x : TT j => (bb j x : MvPolynomial (Fin 3) L))) := by
  apply le_antisymm
  · rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    show (bind₁ (phiP L)) (monomial d (1 : L)) ∈ _
    rw [bind_monomial]
    apply Submodule.subset_span
    have hd' : d.degree = j := hd
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_five] at hd'
    refine ⟨⟨(3 * d 0 + 2 * d 1 + d 2, d 1 + 2 * d 2 + 3 * d 3, d 4), ?_⟩, rfl⟩
    rw [mem_TT]
    dsimp only
    omega
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨a, b, c⟩, hx⟩, rfl⟩
    rw [mem_TT] at hx
    obtain ⟨p, hp, hpe⟩ := exists_pre L j a b c hx
    exact ⟨p, hp, hpe⟩

lemma finrank_map (L : Type) [Field L] (j : ℕ) :
    Module.finrank L ((homogeneousSubmodule (Fin 5) L j).map (bind₁ (phiP L)).toLinearMap) =
      (TT j).card := by
  rw [map_eq_span, finrank_span_eq_card (linInd_bb L j), Fintype.card_coe]

end OMA.P484097
namespace OMA.P484097

lemma hilbert_eq (j : ℕ) : OMA.S_mo_484097.hilbert EE j = (TT j).card := by
  rw [← finrank_map (AlgebraicClosure ℚ) j]
  unfold OMA.S_mo_484097.hilbert
  set L := AlgebraicClosure ℚ
  set Cn := OMA.S_mo_484097.geometricCone EE
  let Ψ : (Cn → L) →ₗ[L] ((Fin 3 → L) → L) :=
    { toFun := fun f v => f ⟨phi v, phi_mem v⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hΨ : Function.Injective Ψ := by
    intro f g h
    funext x
    obtain ⟨x, hx⟩ := x
    obtain ⟨v, rfl⟩ := surj x hx
    exact congrFun h v
  let ev : MvPolynomial (Fin 3) L →ₗ[L] ((Fin 3 → L) → L) :=
    { toFun := fun p v => eval v p
      map_add' := fun p q => by funext v; simp
      map_smul' := fun c p => by funext v; simp }
  have hev : Function.Injective ev := fun p q h =>
    MvPolynomial.funext fun v => congrFun h v
  have hcomp : Ψ ∘ₗ OMA.S_mo_484097.restriction Cn = ev ∘ₗ (bind₁ (phiP L)).toLinearMap := by
    refine LinearMap.ext fun p => funext fun v => ?_
    change eval (phi v) p = eval v (bind₁ (phiP L) p)
    rw [eval_bind_phi]
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ψ hΨ _),
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ev hev
      ((homogeneousSubmodule (Fin 5) L j).map (bind₁ (phiP L)).toLinearMap)),
    ← Submodule.map_comp, ← Submodule.map_comp, hcomp]

lemma hasDimDeg_EE : OMA.S_mo_484097.HasDimDegree EE 2 3 := by
  refine ⟨Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (5 / 2 : ℚ) * Polynomial.X +
    Polynomial.C 1, Polynomial.natDegree_quadratic (by norm_num), ?_, 0, fun j _ => ?_⟩
  · rw [Polynomial.leadingCoeff_quadratic (by norm_num)]; norm_num
  · rw [hilbert_eq]
    have h := card_TT j
    have h' : (2 : ℚ) * ((TT j).card : ℚ) = 3 * (j : ℚ) ^ 2 + 5 * j + 2 := by exact_mod_cast h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linear_combination h' / 2

end OMA.P484097

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484097.main) := by
  intro h
  obtain ⟨M, N, -, -, hMN⟩ := h ℚ 2 3 le_rfl (by norm_num)
  obtain ⟨l, Y, -, hY, hcov⟩ := hMN (Fin 5) OMA.P484097.EE OMA.P484097.isVariety_EE
    OMA.P484097.hasDimDeg_EE
  exact OMA.P484097.key l Y (fun i => (hY i).2.1) hcov
