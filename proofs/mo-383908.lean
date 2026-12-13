import OMAStatements.S_mo_383908
import Mathlib
-- Credit: @pankajarm

open LieAlgebra.SpecialLinear
open Matrix

namespace X225w5

/-- coordinates of sl2 -/
def slCoord (K : Type) [Field K] : sl (Fin 2) K ≃ₗ[K] (Fin 3 → K) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace (!![v 0, v 1; v 2, -v 0]) = 0
    simp [Matrix.trace_fin_two]⟩
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  left_inv X := by
    apply Subtype.ext
    have h : X.1.trace = 0 := X.2
    rw [Matrix.trace_fin_two] at h
    ext i j; fin_cases i <;> fin_cases j <;> simp <;>
      linear_combination (-1 : K) * h
  right_inv v := by ext i; fin_cases i <;> rfl

theorem sl2_killing {K : Type} [Field K] (X Y : sl (Fin 2) K) :
    killingForm K (sl (Fin 2) K) X Y =
      8 * X.1 0 0 * Y.1 0 0 + 4 * X.1 0 1 * Y.1 1 0 + 4 * X.1 1 0 * Y.1 0 1 := by
  have hX : X.1.trace = 0 := X.2
  have hY : Y.1.trace = 0 := Y.2
  rw [Matrix.trace_fin_two] at hX hY
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K (Module.Basis.ofEquivFun (slCoord K))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, Fin.sum_univ_three, LinearMap.comp_apply, LieAlgebra.ad_apply]
  simp [slCoord, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]
  have h11 : X.1 1 1 = - X.1 0 0 := by linear_combination hX
  have h11' : Y.1 1 1 = - Y.1 0 0 := by linear_combination hY
  rw [h11, h11']
  ring

open OMA.S_mo_383908

theorem lieAut_mul_apply {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f g : LieAut R L) (x : L) : (f * g).toEquiv x = f.toEquiv (g.toEquiv x) := rfl

theorem lieAut_inv_apply {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : LieAut R L) (x : L) : (f⁻¹).toEquiv x = f.toEquiv.symm x := rfl

theorem lieAut_one_apply {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) : (1 : LieAut R L).toEquiv x = x := rfl

theorem lieAut_ext {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f g : LieAut R L) (h : ∀ x, f.toEquiv x = g.toEquiv x) : f = g := by
  cases f; cases g
  congr 1
  ext x
  exact h x

theorem part1 {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LieRing L] [LieAlgebra K L] (θ φ : LieAut K L) (hθ : IsCartanInvolution K L θ) :
    IsCartanInvolution K L (φ * θ * φ⁻¹) ∧
    (∀ x y : L,
      cartanMetric K L (φ * θ * φ⁻¹) (φ.toEquiv x) (φ.toEquiv y) = cartanMetric K L θ x y) ∧
    ((∀ x : L, x ∈ cartanP K L θ ↔ φ.toEquiv x ∈ cartanP K L θ) ↔ φ * θ * φ⁻¹ = θ) := by
  obtain ⟨hinv, hpos⟩ := hθ
  set B := killingForm K L with hBdef
  have hB : ∀ x y, B (φ.toEquiv x) (φ.toEquiv y) = B x y := fun x y =>
    LieAlgebra.killingForm_of_equiv_apply φ.toEquiv x y
  have hBθ : ∀ x y, B (θ.toEquiv x) (θ.toEquiv y) = B x y := fun x y =>
    LieAlgebra.killingForm_of_equiv_apply θ.toEquiv x y
  have hθθ : ∀ x, θ.toEquiv (θ.toEquiv x) = x := fun x => by
    have := congrArg (fun f : LieAut K L => f.toEquiv x) hinv
    simpa [lieAut_mul_apply, lieAut_one_apply] using this
  have hconj : ∀ x, (φ * θ * φ⁻¹).toEquiv x = φ.toEquiv (θ.toEquiv (φ.toEquiv.symm x)) :=
    fun x => rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply lieAut_ext
    intro x
    simp [lieAut_mul_apply, lieAut_one_apply, lieAut_inv_apply, hθθ]
  · intro x hx
    have hy : φ.toEquiv.symm x ≠ 0 := by
      intro h0; apply hx
      have := congrArg φ.toEquiv h0
      simpa using this
    have := hpos _ hy
    have h3 := hB (φ.toEquiv.symm x) (θ.toEquiv (φ.toEquiv.symm x))
    rw [LieEquiv.apply_symm_apply] at h3
    rw [hconj, h3]
    exact this
  · intro x y
    simp only [cartanMetric, hconj, LieEquiv.symm_apply_apply]
    rw [hB]
  · -- orthogonality of k and p
    have orth : ∀ a b, θ.toEquiv a = a → θ.toEquiv b = -b → B a b = 0 := by
      intro a b ha hb
      have := hBθ a b
      rw [ha, hb, map_neg] at this
      have h2 : (2 : K) * B a b = 0 := by linear_combination -this
      have : (2 : K) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left this
    constructor
    · intro hp
      have hp' : ∀ x, θ.toEquiv x = -x → θ.toEquiv (φ.toEquiv x) = -φ.toEquiv x :=
        fun x hx => (hp x).1 hx
      have hpinv : ∀ x, θ.toEquiv x = -x → θ.toEquiv (φ.toEquiv.symm x) = -φ.toEquiv.symm x := by
        intro x hx
        apply (hp (φ.toEquiv.symm x)).2
        show θ.toEquiv (φ.toEquiv (φ.toEquiv.symm x)) = -(φ.toEquiv (φ.toEquiv.symm x))
        simpa using hx
      -- φ preserves k
      have hk : ∀ k, θ.toEquiv k = k → θ.toEquiv (φ.toEquiv k) = φ.toEquiv k := by
        intro k hk
        set z := φ.toEquiv k
        set a := z + θ.toEquiv z
        set b := z - θ.toEquiv z
        have ha : θ.toEquiv a = a := by
          simp only [a, map_add, hθθ]; abel
        have hb : θ.toEquiv b = -b := by
          simp only [b, map_sub, hθθ]; abel
        have hab : B a b = 0 := orth a b ha hb
        have hzb : B z b = 0 := by
          have e : z = φ.toEquiv k := rfl
          have e2 : b = φ.toEquiv (φ.toEquiv.symm b) := by simp
          rw [e, e2, hB]
          exact orth k _ hk (hpinv b hb)
        have h2z : (2 : K) • z = a + b := by
          simp only [a, b]; rw [two_smul]; abel
        have hbb : B b b = 0 := by
          have : B ((2 : K) • z) b = B a b + B b b := by rw [h2z, map_add, LinearMap.add_apply]
          rw [map_smul, LinearMap.smul_apply, hzb, hab, smul_zero] at this
          linear_combination -this
        have hb0 : b = 0 := by
          by_contra hne
          have := hpos b hne
          rw [hb, map_neg, hbb] at this
          simp at this
        have : z - θ.toEquiv z = 0 := hb0
        exact (sub_eq_zero.mp this).symm
      apply lieAut_ext
      intro x
      rw [hconj]
      set y := φ.toEquiv.symm x
      have hxy : x = φ.toEquiv y := by simp [y]
      rw [hxy]
      -- 2 • φ (θ y) = 2 • θ (φ y)
      have k1 : θ.toEquiv (y + θ.toEquiv y) = y + θ.toEquiv y := by
        simp only [map_add, hθθ]; abel
      have p1 : θ.toEquiv (y - θ.toEquiv y) = -(y - θ.toEquiv y) := by
        simp only [map_sub, hθθ]; abel
      have A := hk _ k1
      have P := hp' _ p1
      have h2 : (2 : K) • φ.toEquiv (θ.toEquiv y) = (2 : K) • θ.toEquiv (φ.toEquiv y) := by
        have e1 : (2 : K) • θ.toEquiv y = (y + θ.toEquiv y) - (y - θ.toEquiv y) := by
          rw [two_smul]; abel
        have e2 : (2 : K) • y = (y + θ.toEquiv y) + (y - θ.toEquiv y) := by
          rw [two_smul]; abel
        set k := y + θ.toEquiv y
        set q := y - θ.toEquiv y
        calc (2 : K) • φ.toEquiv (θ.toEquiv y) = φ.toEquiv ((2 : K) • θ.toEquiv y) :=
              (map_smul _ _ _).symm
          _ = φ.toEquiv (k - q) := by rw [e1]
          _ = φ.toEquiv k - φ.toEquiv q := map_sub _ _ _
          _ = θ.toEquiv (φ.toEquiv k) + θ.toEquiv (φ.toEquiv q) := by rw [A, P]; abel
          _ = θ.toEquiv (φ.toEquiv (k + q)) := by
              rw [show φ.toEquiv (k + q) = φ.toEquiv k + φ.toEquiv q from map_add φ.toEquiv k q,
                map_add θ.toEquiv]
          _ = θ.toEquiv (φ.toEquiv ((2 : K) • y)) := by rw [e2]
          _ = (2 : K) • θ.toEquiv (φ.toEquiv y) := by rw [map_smul, map_smul]
      exact smul_right_injective L (two_ne_zero : (2 : K) ≠ 0) h2
    · intro h x
      have hc : ∀ y, φ.toEquiv (θ.toEquiv y) = θ.toEquiv (φ.toEquiv y) := by
        intro y
        have := congrArg (fun f : LieAut K L => f.toEquiv (φ.toEquiv y)) h
        simpa [hconj] using this
      simp only [cartanP, Set.mem_ofPred_eq]
      rw [← hc, ← map_neg]
      exact ⟨fun h1 => by rw [h1], fun h1 => φ.toEquiv.injective h1⟩

theorem theta_coe {K : Type} [Field K] (X : sl (Fin 2) K) :
    ((sl2CartanTheta K).toEquiv X).1 = -X.1.transpose := rfl

theorem ad_coe {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (X : sl (Fin 2) K) : ((sl2Ad K g hg).toEquiv X).1 = g * X.1 * g⁻¹ := rfl

theorem theta_cartan {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsCartanInvolution K (sl (Fin 2) K) (sl2CartanTheta K) := by
  constructor
  · apply lieAut_ext
    intro X
    apply Subtype.ext
    rw [lieAut_mul_apply, theta_coe, theta_coe, lieAut_one_apply]
    simp
  · intro X hX
    rw [sl2_killing]
    simp only [theta_coe, Matrix.neg_apply, Matrix.transpose_apply]
    by_contra hcon
    have h1 : X.1 0 0 = 0 := by nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 0 1), sq_nonneg (X.1 1 0)]
    have h2 : X.1 0 1 = 0 := by nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 0 1), sq_nonneg (X.1 1 0)]
    have h3 : X.1 1 0 = 0 := by nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 0 1), sq_nonneg (X.1 1 0)]
    have htr : X.1.trace = 0 := X.2
    rw [Matrix.trace_fin_two] at htr
    apply hX
    apply Subtype.ext
    show X.1 = (0 : Matrix (Fin 2) (Fin 2) K)
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simp only [Fin.mk_one, Fin.isValue, Matrix.zero_apply]
      linear_combination htr - h1

def gU (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]

theorem gU_det (K : Type) [Field K] : (gU K).det = 1 := by
  simp [gU, Matrix.det_fin_two_of]

theorem gU_inv (K : Type) [Field K] : (gU K)⁻¹ = !![1, -1; 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [gU, Matrix.mul_apply, Fin.sum_univ_two]

def xS (K : Type) [Field K] : sl (Fin 2) K :=
  ⟨!![0, 1; 1, 0], by change Matrix.trace (!![(0 : K), 1; 1, 0]) = 0; simp [Matrix.trace_fin_two]⟩

theorem part2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsCartanInvolution K (sl (Fin 2) K) (sl2CartanTheta K) ∧
        ∃ φ : LieAut K (sl (Fin 2) K),
          (∃ x ∈ cartanP K (sl (Fin 2) K) (sl2CartanTheta K),
            φ.toEquiv x ∉ cartanP K (sl (Fin 2) K) (sl2CartanTheta K)) ∧
          IsCartanInvolution K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹) ∧
          (∀ x y : sl (Fin 2) K,
            cartanMetric K (sl (Fin 2) K) (φ * sl2CartanTheta K * φ⁻¹)
              (φ.toEquiv x) (φ.toEquiv y) =
            cartanMetric K (sl (Fin 2) K) (sl2CartanTheta K) x y) := by
  have hc := theta_cartan (K := K)
  have hdet : (gU K).det ≠ 0 := by rw [gU_det]; exact one_ne_zero
  refine ⟨hc, sl2Ad K (gU K) hdet, ⟨xS K, ?_, ?_⟩, (part1 _ _ hc).1, (part1 _ _ hc).2.1⟩
  · apply Subtype.ext
    rw [theta_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [xS]
  · intro hmem
    have hM : ((sl2Ad K (gU K) hdet).toEquiv (xS K)).1 = !![1, 0; 1, -1] := by
      rw [ad_coe, gU_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [gU, xS, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : -(((sl2Ad K (gU K) hdet).toEquiv (xS K)).1).transpose =
        -((sl2Ad K (gU K) hdet).toEquiv (xS K)).1 := congrArg Subtype.val hmem
    rw [hM] at h2
    have h3 := congrFun (congrFun h2 0) 1
    simp at h3

theorem part3 {G : Type} [Group G] (G0 : Subgroup G) [G0.Normal] (K_sub : Subgroup G)
    (h : ∀ g : G, ∃ g0 ∈ G0, ∃ k ∈ K_sub, g = g0 * k) :
    Nonempty ((K_sub ⧸ (G0.subgroupOf K_sub)) ≃* (G ⧸ G0)) := by
  let f : K_sub →* G ⧸ G0 := (QuotientGroup.mk' G0).comp K_sub.subtype
  have hs : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨g0, hg0, k, hk, rfl⟩ := h g
      refine ⟨⟨k, hk⟩, ?_⟩
      simp only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      have : k⁻¹ * (g0 * k) = k⁻¹ * g0 * k⁻¹⁻¹ := by group
      rw [this]
      exact Subgroup.Normal.conj_mem inferInstance g0 hg0 k⁻¹
  have hk : f.ker = G0.subgroupOf K_sub := by
    ext x
    simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩



theorem tr2 {K : Type} [Field K] (X : sl (Fin 2) K) : X.1 0 0 + X.1 1 1 = 0 := by
  have h : X.1.trace = 0 := X.2
  rwa [Matrix.trace_fin_two] at h

def hS (K : Type) [Field K] : sl (Fin 2) K :=
  ⟨!![1, 0; 0, -1], by change Matrix.trace (!![(1 : K), 0; 0, -1]) = 0; simp [Matrix.trace_fin_two]⟩
def eS (K : Type) [Field K] : sl (Fin 2) K :=
  ⟨!![0, 1; 0, 0], by change Matrix.trace (!![(0 : K), 1; 0, 0]) = 0; simp [Matrix.trace_fin_two]⟩
def fS (K : Type) [Field K] : sl (Fin 2) K :=
  ⟨!![0, 0; 1, 0], by change Matrix.trace (!![(0 : K), 0; 1, 0]) = 0; simp [Matrix.trace_fin_two]⟩

theorem bracket_coe {K : Type} [Field K] (X Y : sl (Fin 2) K) :
    (⁅X, Y⁆ : sl (Fin 2) K).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

theorem ef_br {K : Type} [Field K] : ⁅eS K, fS K⁆ = hS K := by
  apply Subtype.ext; rw [bracket_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [eS, fS, hS, Matrix.mul_apply, Fin.sum_univ_two]

theorem he_br {K : Type} [Field K] : ⁅hS K, eS K⁆ = (2 : K) • eS K := by
  apply Subtype.ext; rw [bracket_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [eS, hS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hf_br {K : Type} [Field K] : ⁅hS K, fS K⁆ = -((2 : K) • fS K) := by
  apply Subtype.ext; rw [bracket_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fS, hS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem decomp {K : Type} [Field K] (X : sl (Fin 2) K) :
    X = X.1 0 0 • hS K + X.1 0 1 • eS K + X.1 1 0 • fS K := by
  have h := tr2 X
  apply Subtype.ext
  show X.1 = X.1 0 0 • (hS K).1 + X.1 0 1 • (eS K).1 + X.1 1 0 • (fS K).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [eS, fS, hS]
  linear_combination h

theorem anti2 {K : Type} [Field K] (A B : Matrix (Fin 2) (Fin 2) K)
    (hA : A 0 0 + A 1 1 = 0) (hB : B 0 0 + B 1 1 = 0) :
    A * B + B * A = (A * B).trace • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have a11 : A 1 1 = - A 0 0 := by linear_combination hA
  have b11 : B 1 1 = - B 0 0 := by linear_combination hB
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, a11, b11] <;> ring

theorem tr_comm3 {K : Type} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * (B * A - A * B)).trace = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * B) A,
    sub_self]

theorem every_ad {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : LieAut K (sl (Fin 2) K)) :
    ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0), φ = sl2Ad K g hg := by
  set H := (φ.toEquiv (hS K)).1 with hHdef
  set E := (φ.toEquiv (eS K)).1 with hEdef
  set F := (φ.toEquiv (fS K)).1 with hFdef
  have tH : H 0 0 + H 1 1 = 0 := tr2 _
  have tE : E 0 0 + E 1 1 = 0 := tr2 _
  have tF : F 0 0 + F 1 1 = 0 := tr2 _
  have rEF : E * F - F * E = H := by
    rw [hHdef, ← ef_br, LieEquiv.map_lie, bracket_coe]
  have rHE : H * E - E * H = (2 : K) • E := by
    rw [hEdef, hHdef, ← bracket_coe, ← LieEquiv.map_lie, he_br, map_smul]; rfl
  have rHF : H * F - F * H = -((2 : K) • F) := by
    rw [hFdef, hHdef, ← bracket_coe, ← LieEquiv.map_lie, hf_br, map_neg, map_smul]; rfl
  have two : (2 : K) ≠ 0 := two_ne_zero
  -- E * E = 0
  have hEE : E * E = 0 := by
    have h1 := anti2 E E tE tE
    have h2 : (E * E).trace = 0 := by
      have := tr_comm3 E H
      rw [rHE, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left two
    rw [h2, zero_smul, ← two_smul K] at h1
    exact (smul_eq_zero.mp h1).resolve_left two
  have hFF : F * F = 0 := by
    have h1 := anti2 F F tF tF
    have h2 : (F * F).trace = 0 := by
      have := tr_comm3 F H
      rw [rHF, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left two
    rw [h2, zero_smul, ← two_smul K] at h1
    exact (smul_eq_zero.mp h1).resolve_left two
  have hHE : H * E = E := by
    have h1 := anti2 H E tH tE
    have h2 : (H * E).trace = 0 := by
      have := tr_comm3 H E
      rw [← neg_sub, Matrix.mul_neg, Matrix.trace_neg, rHE, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left two
    rw [h2, zero_smul] at h1
    have h3 : (2 : K) • (H * E) = (2 : K) • E := by
      rw [two_smul, ← rHE]
      have : E * H = -(H * E) := eq_neg_of_add_eq_zero_right h1
      rw [this]; abel
    exact smul_right_injective _ two h3
  have hEFE : E * F * E = E := by
    have : E * F = F * E + H := by rw [← rEF]; abel
    rw [this, Matrix.add_mul, Matrix.mul_assoc, hEE, Matrix.mul_zero, zero_add, hHE]
  -- E ≠ 0
  have hE0 : E ≠ 0 := by
    intro h0
    have : φ.toEquiv (eS K) = φ.toEquiv 0 := by
      rw [map_zero]; exact Subtype.ext h0
    have h4 := φ.toEquiv.injective this
    have := congrArg (fun Y : sl (Fin 2) K => Y.1 0 1) h4
    simp [eS] at this
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → K, E *ᵥ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hE0
    ext i j
    have := congrFun (hcon (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  set v1 := E *ᵥ w with hv1
  set v2 := F *ᵥ v1 with hv2
  have hEv1 : E *ᵥ v1 = 0 := by rw [hv1, Matrix.mulVec_mulVec, hEE, Matrix.zero_mulVec]
  have hEv2 : E *ᵥ v2 = v1 := by
    rw [hv2, hv1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEFE]
  have hFv2 : F *ᵥ v2 = 0 := by rw [hv2, Matrix.mulVec_mulVec, hFF, Matrix.zero_mulVec]
  set g : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => ![v1, v2] j i with hg
  have colmul : ∀ M : Matrix (Fin 2) (Fin 2) K, ∀ i j, (M * g) i j = (M *ᵥ ![v1, v2] j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, g]
  have hEg : E * g = g * (eS K).1 := by
    ext i j
    rw [colmul]
    fin_cases j
    · simp [hEv1, eS, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [hEv2, eS, Matrix.mul_apply, Fin.sum_univ_two, g]
  have hFg : F * g = g * (fS K).1 := by
    ext i j
    rw [colmul]
    fin_cases j
    · simp [fS, Matrix.mul_apply, Fin.sum_univ_two, g, v2]
    · simp [hFv2, fS, Matrix.mul_apply, Fin.sum_univ_two]
  have hHg : H * g = g * (hS K).1 := by
    have hh : (hS K).1 = (eS K).1 * (fS K).1 - (fS K).1 * (eS K).1 := by
      rw [← bracket_coe, ef_br]
    calc H * g = E * (F * g) - F * (E * g) := by
          rw [← rEF, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = E * (g * (fS K).1) - F * (g * (eS K).1) := by rw [hFg, hEg]
      _ = (E * g) * (fS K).1 - (F * g) * (eS K).1 := by simp only [Matrix.mul_assoc]
      _ = g * (eS K).1 * (fS K).1 - g * (fS K).1 * (eS K).1 := by rw [hEg, hFg]
      _ = g * (hS K).1 := by rw [hh, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have hv1ne : v1 ≠ 0 := hw
  have hdet : g.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (E * g) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
    rw [hEg] at h1
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hv1ne
      ext i
      have := congrFun h1 i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eS, Matrix.mul_apply, g] at this
      rcases this with h | h
      · exact h
      · exact absurd h hne
    have hc0' : c 0 = 0 := by
      by_contra hne
      apply hv1ne
      ext i
      have := congrFun hc i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g, hc1] at this
      rcases this with h | h
      · exact h
      · exact absurd h hne
    apply hc0
    ext i; fin_cases i
    · exact hc0'
    · exact hc1
  refine ⟨g, hdet, ?_⟩
  apply lieAut_ext
  intro X
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hdet
  have key : (φ.toEquiv X).1 * g = g * X.1 := by
    obtain ⟨a, b, c, hd⟩ : ∃ a b c : K, X = a • hS K + b • eS K + c • fS K :=
      ⟨_, _, _, decomp X⟩
    rw [hd]
    simp only [map_add, map_smul]
    show (a • H + b • E + c • F) * g = g * (a • (hS K).1 + b • (eS K).1 + c • (fS K).1)
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
    rw [hHg, hEg, hFg]
  apply Subtype.ext
  rw [ad_coe, ← key, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

def sgnU {K : Type} [Field K] [LinearOrder K] (d : K) : ℤˣ := if 0 < d then 1 else -1

def sAut {K : Type} [Field K] [LinearOrder K] (φ : LieAut K (sl (Fin 2) K)) : ℤˣ :=
  sgnU ((φ.toEquiv (eS K)).1 0 1 - (φ.toEquiv (fS K)).1 0 1)

theorem sAut_val {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) :
    ((sl2Ad K g hg).toEquiv (eS K)).1 0 1 - ((sl2Ad K g hg).toEquiv (fS K)).1 0 1 =
      (g 0 0 ^ 2 + g 0 1 ^ 2) * g.det⁻¹ := by
  rw [ad_coe, ad_coe, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp [eS, fS, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem sAut_ad {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) :
    sAut (sl2Ad K g hg) = sgnU g.det := by
  unfold sAut
  rw [sAut_val]
  have hpos : 0 < g 0 0 ^ 2 + g 0 1 ^ 2 := by
    by_contra hcon
    have h1 : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
    have h2 : g 0 1 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
    apply hg
    rw [Matrix.det_fin_two, h1, h2]; ring
  unfold sgnU
  rcases hg.lt_or_gt with h | h
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hpos (inv_lt_zero.mpr h)).le),
      if_neg (not_lt.mpr h.le)]
  · rw [if_pos (mul_pos hpos (inv_pos.mpr h)), if_pos h]

theorem ad_mul {K : Type} [Field K] (g₁ g₂ : Matrix (Fin 2) (Fin 2) K) (h₁ : g₁.det ≠ 0)
    (h₂ : g₂.det ≠ 0) (h₁₂ : (g₁ * g₂).det ≠ 0) :
    sl2Ad K g₁ h₁ * sl2Ad K g₂ h₂ = sl2Ad K (g₁ * g₂) h₁₂ := by
  apply lieAut_ext
  intro X
  apply Subtype.ext
  change g₁ * (g₂ * X.1 * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * X.1 * (g₁ * g₂)⁻¹
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem sgn_mul {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) : sgnU (a * b) = sgnU a * sgnU b := by
  unfold sgnU
  rcases ha.lt_or_gt with h1 | h1 <;> rcases hb.lt_or_gt with h2 | h2
  · rw [if_pos (mul_pos_of_neg_of_neg h1 h2), if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h2.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h1 h2).le), if_neg (not_lt.mpr h1.le), if_pos h2]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h1 h2).le), if_pos h1, if_neg (not_lt.mpr h2.le)]
    simp
  · rw [if_pos (mul_pos h1 h2), if_pos h1, if_pos h2]
    simp

noncomputable def sHom (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    LieAut K (sl (Fin 2) K) →* ℤˣ :=
  MonoidHom.mk' sAut (fun a b => by
    obtain ⟨g₁, h₁, rfl⟩ := every_ad a
    obtain ⟨g₂, h₂, rfl⟩ := every_ad b
    have h₁₂ : (g₁ * g₂).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂
    rw [ad_mul g₁ g₂ h₁ h₂ h₁₂, sAut_ad, sAut_ad, sAut_ad, Matrix.det_mul, sgn_mul _ _ h₁ h₂])

theorem sHom_apply {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : LieAut K (sl (Fin 2) K)) : sHom K φ = sAut φ := rfl

theorem ad_smul {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (r : K)
    (hr : r ≠ 0) (h' : (r • g).det ≠ 0) : sl2Ad K (r • g) h' = sl2Ad K g hg := by
  apply lieAut_ext
  intro X
  apply Subtype.ext
  rw [ad_coe, ad_coe]
  have hinv : (r • g)⁻¹ = r⁻¹ • g⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg)]
  rw [hinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem part4 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hsq : ∀ r : K, 0 < r → ∃ s : K, s * s = r) :
    ∃ hnorm : (sl2InnerAut K).Normal,
      (∀ φ : LieAut K (sl (Fin 2) K),
        ∃ (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0), φ = sl2Ad K g hg) ∧
      (letI := hnorm
       Nonempty ((LieAut K (sl (Fin 2) K) ⧸ sl2InnerAut K) ≃* ℤˣ)) := by
  have hker : sl2InnerAut K = (sHom K).ker := by
    ext φ
    rw [MonoidHom.mem_ker, sHom_apply]
    constructor
    · rintro ⟨g, hg1, rfl⟩
      rw [sAut_ad, hg1]
      unfold sgnU
      rw [if_pos one_pos]
    · intro h1
      obtain ⟨g, hg, rfl⟩ := every_ad φ
      rw [sAut_ad] at h1
      have hpos : 0 < g.det := by
        by_contra hneg
        unfold sgnU at h1
        rw [if_neg hneg] at h1
        exact absurd h1 (by decide)
      obtain ⟨r, hr⟩ := hsq _ hpos
      have hr0 : r ≠ 0 := by
        rintro rfl; simp at hr; exact hg hr.symm
      have hdet1 : (r⁻¹ • g).det = 1 := by
        rw [Matrix.det_smul, Fintype.card_fin, ← hr]
        field_simp
      refine ⟨r⁻¹ • g, hdet1, ?_⟩
      exact (ad_smul g hg r⁻¹ (inv_ne_zero hr0) _).symm
  have hsurj : Function.Surjective (sHom K) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · have hd : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
        simp [Matrix.det_fin_two_of]
      refine ⟨sl2Ad K _ hd, ?_⟩
      rw [sHom_apply, sAut_ad]
      unfold sgnU
      rw [if_neg]
      simp [Matrix.det_fin_two_of]
  have hN : (sl2InnerAut K).Normal := hker ▸ (sHom K).normal_ker
  refine ⟨hN, every_ad, ?_⟩
  letI := hN
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)⟩

end X225w5

theorem OMA.solution : type_of% @OMA.S_mo_383908.main :=
  ⟨fun θ φ hθ => X225w5.part1 θ φ hθ, X225w5.part2,
    fun G0 _ K_sub h => X225w5.part3 G0 K_sub h, fun hsq => X225w5.part4 hsq⟩
