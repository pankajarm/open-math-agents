import OMAStatements.S_arxiv_2407_16000_c2
import Mathlib

namespace EZD
open MvPolynomial OMA.S_arxiv_2407_16000_c2

lemma lin_hom {k : Type} [Field k] {n : ℕ} (a : Fin n → k) : (linForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

lemma comp_mul {k : Type} [Field k] {n : ℕ} (p w : MvPolynomial (Fin n) k) (m i : ℕ)
    (hp : p.IsHomogeneous m) :
    homogeneousComponent (m + i) (p * w) = p * homogeneousComponent i w := by
  conv_lhs => rw [← sum_homogeneousComponent w]
  rw [Finset.mul_sum, map_sum]
  have h : ∀ j ∈ Finset.range (w.totalDegree + 1),
      homogeneousComponent (m + i) (p * homogeneousComponent j w) =
        if j = i then p * homogeneousComponent i w else 0 := by
    intro j _
    rw [homogeneousComponent_of_mem (n := m + j)
      ((mem_homogeneousSubmodule _ _).2 (hp.mul (homogeneousComponent_isHomogeneous j w)))]
    by_cases hj : j = i
    · simp [hj]
    · rw [if_neg (by omega), if_neg hj]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [homogeneousComponent_eq_zero, mul_zero]
    simpa using hi

lemma mem_piece {k : Type} [Field k] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) k)} {i : ℕ}
    {u : MvPolynomial (Fin n) k ⧸ I} :
    u ∈ piece I i ↔ ∃ f, f.IsHomogeneous i ∧ Ideal.Quotient.mk I f = u := by
  simp only [piece, Submodule.mem_map, mem_homogeneousSubmodule]
  rfl

instance fin_piece {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (i : ℕ) :
    Module.Finite k (piece I i) := by
  rw [Module.Finite.iff_fg]
  exact (homogeneousSubmodule_fg (σ := Fin n) (R := k) (n := i)).map _

lemma dvd_lift {k : Type} [Field k] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) k)} (hI : IsHomog I)
    {p f : MvPolynomial (Fin n) k} {m i : ℕ} (hp : p.IsHomogeneous m) (hf : f.IsHomogeneous (m + i))
    (h : Ideal.Quotient.mk I p ∣ Ideal.Quotient.mk I f) :
    ∃ w, w.IsHomogeneous i ∧ f - p * w ∈ I := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, Ideal.Quotient.eq] at hv
  refine ⟨homogeneousComponent i w, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have := hI _ hv (m + i)
  rwa [map_sub, comp_mul _ _ _ _ hp, homogeneousComponent_eq_self hf] at this

/-- rank count for the multiplication by `l` -/
lemma key {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ)
    (a : Fin n → k) (Q : MvPolynomial (Fin n) k)
    (hT : I ≠ ⊤) (hI : IsHomog I) (hd : 1 ≤ d) (hQ : Q.IsHomogeneous (d - 1))
    (hE : IsExactPair (Ideal.Quotient.mk I (linForm a)) (Ideal.Quotient.mk I Q)) :
    Q ∉ I ∧ hilb I (d - 1) ≤ hilb I d + 1 ∧
    (hilb I d + 1 = hilb I (d - 1) ↔ ∀ f : MvPolynomial (Fin n) k, f.IsHomogeneous d →
        ∃ w, w.IsHomogeneous (d - 1) ∧ f - linForm a * w ∈ I) := by
  have hQI : Q ∉ I := by
    intro h
    have h0 : Ideal.Quotient.mk I Q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h
    have h1 : Ideal.Quotient.mk I (linForm a) ∣ Ideal.Quotient.mk I 1 := (hE.2 _).1 (by rw [h0, zero_mul])
    obtain ⟨v, hv⟩ := h1
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, Ideal.Quotient.eq] at hv
    have h2 := hI _ hv 0
    have h3 : homogeneousComponent 0 (linForm a * w) = 0 := by
      rw [homogeneousComponent_zero, ← constantCoeff_eq, map_mul, constantCoeff_eq]
      have : coeff 0 (linForm a) = 0 := (lin_hom a).coeff_eq_zero (by simp)
      rw [this, zero_mul, C_0]
    rw [map_sub, h3, homogeneousComponent_eq_self (isHomogeneous_one _ _), sub_zero] at h2
    exact hT ((Ideal.eq_top_iff_one _).2 h2)
  let q := Ideal.Quotient.mk I
  have hmaps : ∀ u ∈ piece I (d - 1), (LinearMap.mulLeft k (q (linForm a))) u ∈ piece I d := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hu
    refine mem_piece.2 ⟨linForm a * f, ?_, by simp [q]⟩
    have := (lin_hom a).mul hf
    rwa [show 1 + (d - 1) = d by omega] at this
  let μ : piece I (d - 1) →ₗ[k] piece I d := (LinearMap.mulLeft k (q (linForm a))).restrict hmaps
  have hμ : ∀ u, ((μ u : piece I d) : MvPolynomial (Fin n) k ⧸ I) = q (linForm a) * u := fun u => rfl
  let Q' : piece I (d - 1) := ⟨q Q, mem_piece.2 ⟨Q, hQ, rfl⟩⟩
  have hQ' : Q' ≠ 0 := by
    intro h
    have : q Q = 0 := congrArg Subtype.val h
    exact hQI (Ideal.Quotient.eq_zero_iff_mem.1 this)
  have hker : LinearMap.ker μ = Submodule.span k {Q'} := by
    apply le_antisymm
    · intro u hu
      have h1 : q (linForm a) * u = 0 := by
        rw [← hμ, LinearMap.mem_ker.1 hu]; rfl
      obtain ⟨f, hf, hfu⟩ := mem_piece.1 u.2
      have h2 := (hE.1 _).1 h1
      rw [← hfu] at h2
      obtain ⟨w, hw, hwI⟩ := dvd_lift hI (i := 0) hQ (by simpa using hf) h2
      have hw' : w = C (coeff 0 w) := by
        rw [← homogeneousComponent_zero, homogeneousComponent_eq_self hw]
      rw [Submodule.mem_span_singleton]
      refine ⟨coeff 0 w, Subtype.ext ?_⟩
      change coeff 0 w • q Q = u
      rw [← hfu]
      have h3 : q f = q (Q * w) := Ideal.Quotient.eq.2 hwI
      change _ = q f
      rw [h3, hw', mul_comm Q, ← smul_eq_C_mul]
      simp only [coeff_zero_C]
      rfl
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      apply Subtype.ext
      rw [hμ]
      exact (hE.1 _).2 dvd_rfl
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [hker, finrank_span_singleton hQ'] at hrank
  have hle : Module.finrank k (LinearMap.range μ) ≤ Module.finrank k (piece I d) :=
    Submodule.finrank_le _
  refine ⟨hQI, ?_, ?_⟩
  · unfold hilb; omega
  have h1 : hilb I d + 1 = hilb I (d - 1) ↔ LinearMap.range μ = ⊤ := by
    constructor
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      unfold hilb at h; omega
    · intro h
      rw [h, finrank_top] at hrank
      exact hrank
  rw [h1, LinearMap.range_eq_top]
  constructor
  · intro h f hf
    obtain ⟨u, hu⟩ := h ⟨q f, mem_piece.2 ⟨f, hf, rfl⟩⟩
    obtain ⟨w, hw, hwu⟩ := mem_piece.1 u.2
    refine ⟨w, hw, ?_⟩
    have h2 : q (linForm a) * u = q f := by rw [← hμ, hu]
    rw [← hwu] at h2
    apply Ideal.Quotient.eq.1
    rw [map_mul]
    exact h2.symm
  · rintro h ⟨v, hv⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hv
    obtain ⟨w, hw, hwI⟩ := h f hf
    refine ⟨⟨q w, mem_piece.2 ⟨w, hw, rfl⟩⟩, Subtype.ext ?_⟩
    rw [hμ]
    have := Ideal.Quotient.eq.2 hwI
    rw [map_mul] at this
    exact this.symm

lemma part2 {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ)
    (a : Fin n → k) (Q : MvPolynomial (Fin n) k)
    (hT : I ≠ ⊤) (hI : IsHomog I) (hd : 1 ≤ d) (hQ : Q.IsHomogeneous (d - 1))
    (hE : IsExactPair (Ideal.Quotient.mk I (linForm a)) (Ideal.Quotient.mk I Q)) :
    (hilb I d + 1 = hilb I (d - 1) ↔
          ∀ f : MvPolynomial (Fin n) k, f.IsHomogeneous d →
            Ideal.Quotient.mk I Q * Ideal.Quotient.mk I f = 0) := by
  rw [(key I d a Q hT hI hd hQ hE).2.2]
  refine forall₂_congr fun f hf => ?_
  rw [hE.2]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨Ideal.Quotient.mk I w, by rw [← map_mul]; exact Ideal.Quotient.eq.2 h⟩
  · intro h
    exact dvd_lift hI (lin_hom a) (by rwa [show 1 + (d - 1) = d by omega]) h

/-- a binary form vanishing at the zero of a linear form is divisible by it -/
lemma binary {k : Type} [Field k] (a : Fin 2 → k) (ha : a 0 ≠ 0) (h : MvPolynomial (Fin 2) k) (d : ℕ)
    (hh : h.IsHomogeneous d) (h0 : eval ![a 1, - a 0] h = 0) : linForm a ∣ h := by
  let c : k := -(a 1 / a 0)
  have h1 : Ideal.Quotient.mk (Ideal.span {linForm a}) h =
      Ideal.Quotient.mk (Ideal.span {linForm a}) (aeval ![C c * X 1, X 1] h) := by
    have : (Ideal.Quotient.mkₐ k (Ideal.span {linForm a})) =
        (Ideal.Quotient.mkₐ k (Ideal.span {linForm a})).comp
          (aeval ![C c * X 1, (X 1 : MvPolynomial (Fin 2) k)]) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨C (a 0)⁻¹, ?_⟩
        have hc : (C (a 0) * C (a 0)⁻¹ : MvPolynomial (Fin 2) k) = 1 := by
          rw [← C_mul, mul_inv_cancel₀ ha, C_1]
        simp only [linForm, Fin.sum_univ_two, c, C_neg, div_eq_mul_inv, C_mul]
        simp
        linear_combination (-X 0) * hc
      · simp
    exact DFunLike.congr_fun this h
  have h2 : aeval ![C c * X 1, (X 1 : MvPolynomial (Fin 2) k)] h = C (eval ![c, 1] h) * X 1 ^ d := by
    conv_lhs => rw [h.as_sum]
    conv_rhs => rw [h.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdm : m 0 + m 1 = d := by
      have := hh (mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
      simpa [Fin.sum_univ_two] using this
    rw [aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two]
    simp only [algebraMap_eq, C_mul, C_pow, ← hdm, pow_add, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one, C_1, one_pow]
    ring
  have h3 : eval ![a 1, - a 0] h = (- a 0) ^ d * eval ![c, 1] h := by
    conv_lhs => rw [h.as_sum]
    conv_rhs => rw [h.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdm : m 0 + m 1 = d := by
      have := hh (mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
      simpa [Fin.sum_univ_two] using this
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    have : a 1 = (- a 0) * c := by simp only [c]; field_simp
    rw [this, ← hdm, pow_add, mul_pow]
    ring
  have h4 : eval ![c, 1] h = 0 := by
    rw [h3] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (neg_ne_zero.2 ha))
  rw [h2, h4, C_0, zero_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  exact h1

lemma part1 (k : Type) [Field k] [Infinite k] (I : Ideal (MvPolynomial (Fin 2) k)) (d : ℕ)
    (hT : I ≠ ⊤) (hI : IsHomog I) (hd : 1 ≤ d) (hG : GeneralExact I d) :
    hilb I d + 1 = hilb I (d - 1) := by
  by_contra hne
  obtain ⟨g, hg, hG⟩ := hG
  -- every form of degree d in I vanishes at the zeros of the good linear forms
  have hvan : ∀ h ∈ I, h.IsHomogeneous d → ∀ a : Fin 2 → k, a 0 ≠ 0 → eval a g ≠ 0 →
      eval ![a 1, - a 0] h = 0 := by
    intro h hhI hh a ha hga
    by_contra hv
    obtain ⟨Q, hQ, hE⟩ := hG a hga
    apply hne
    rw [(key I d a Q hT hI hd hQ hE).2.2]
    intro f hf
    let r := eval ![a 1, - a 0] f / eval ![a 1, - a 0] h
    have h1 : (f - C r * h).IsHomogeneous d := hf.sub (hh.C_mul r)
    have h2 : eval ![a 1, - a 0] (f - C r * h) = 0 := by
      simp only [map_sub, map_mul, eval_C, r]
      field_simp
      ring
    obtain ⟨w, hw⟩ := binary a ha _ d h1 h2
    have h3 := comp_mul (linForm a) w 1 (d - 1) (lin_hom a)
    rw [← hw, show 1 + (d - 1) = d by omega, homogeneousComponent_eq_self h1] at h3
    refine ⟨_, homogeneousComponent_isHomogeneous (d - 1) w, ?_⟩
    rw [← h3]
    simpa using I.mul_mem_left (C r) hhI
  -- one good linear form gives a nonzero form of degree d in I
  have hgX : g * X 0 ≠ 0 := mul_ne_zero hg (X_ne_zero 0)
  obtain ⟨a, ha⟩ : ∃ a, eval a (g * X 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hgX (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, eval_X] at ha
  obtain ⟨Q, hQ, hE⟩ := hG a (left_ne_zero_of_mul ha)
  have hQI := (key I d a Q hT hI hd hQ hE).1
  have hQ0 : Q ≠ 0 := fun h => hQI (h ▸ I.zero_mem)
  have hl0 : linForm a ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp [linForm, Fin.sum_univ_two] at this
    exact right_ne_zero_of_mul ha this
  have hP0 : linForm a * Q ≠ 0 := mul_ne_zero hl0 hQ0
  have hPI : linForm a * Q ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact (hE.1 _).2 dvd_rfl
  have hPh : (linForm a * Q).IsHomogeneous d := by
    have := (lin_hom a).mul hQ
    rwa [show 1 + (d - 1) = d by omega] at this
  have hall := hvan _ hPI hPh
  generalize linForm a * Q = h at hP0 hall
  let h' : MvPolynomial (Fin 2) k := aeval ![X 1, - X 0] h
  have hev : ∀ b : Fin 2 → k, eval b h' = eval ![b 1, - b 0] h := by
    intro b
    have : (aeval b : MvPolynomial (Fin 2) k →ₐ[k] k).comp (aeval ![X 1, - X 0]) = aeval ![b 1, - b 0] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp
    have := DFunLike.congr_fun this h
    simpa [h', MvPolynomial.coe_aeval_eq_eval] using this
  have hz : h' * (g * X 0) = 0 := by
    apply MvPolynomial.funext
    intro b
    rw [map_mul, map_mul, eval_X, map_zero, hev]
    by_cases h1 : eval b g = 0
    · simp [h1]
    by_cases h2 : b 0 = 0
    · simp [h2]
    rw [hall b h2 h1, zero_mul]
  have hh' : h' = 0 := (mul_eq_zero.1 hz).resolve_right hgX
  apply hP0
  apply MvPolynomial.funext
  intro b
  have := hev ![- b 1, b 0]
  rw [hh', map_zero] at this
  rw [map_zero, this]
  congr 2
  ext i; fin_cases i <;> simp

end EZD

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16000_c2.main := by
  refine ⟨fun k _ _ I d => EZD.part1 k I d, ?_⟩
  intro k _ n I d a Q hT hI hd hQ hE
  refine ⟨(EZD.key I d a Q hT hI hd hQ hE).2.1, EZD.part2 I d a Q hT hI hd hQ hE, ?_⟩
  intro h
  rw [EZD.part2 I d a Q hT hI hd hQ hE]
  intro f hf
  rw [← map_mul]
  have h1 : Ideal.Quotient.mk I (Q * f) ∈ OMA.S_arxiv_2407_16000_c2.piece I (2 * d - 1) := by
    refine EZD.mem_piece.2 ⟨Q * f, ?_, rfl⟩
    have := hQ.mul hf
    rwa [show d - 1 + d = 2 * d - 1 by omega] at this
  rw [h] at h1
  exact h1
