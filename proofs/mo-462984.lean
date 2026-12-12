import OMAStatements.S_mo_462984
import Mathlib
-- Credit: @pankajarm

namespace OMA.X190w1A

open OMA.S_mo_462984

theorem rec_heq {M : Type} {E : M → Type} {a b : M} (h : a = b) (v : E a) :
    HEq (@Eq.rec M a (fun x _ => E x) v b h) v := by
  subst h; rfl

theorem st_apply {M : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (θ : ℝ → M → M) (hθinv : ∀ t q, θ t (θ (-t) q) = q)
    (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p)) (t : ℝ) (σ : ∀ p, E p) (q : M) :
    HEq (sectionTransport θ hθinv P t σ q) (P t (θ (-t) q) (σ (θ (-t) q))) :=
  rec_heq _ _

theorem part1 {M : Type} {E : M → Type}
      [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
      (θ : ℝ → M → M)
      (hθ0 : ∀ p, θ 0 p = p)
      (hθadd : ∀ s t p, θ (s + t) p = θ s (θ t p))
      (hθinv : ∀ t q, θ t (θ (-t) q) = q)
      (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
      (hP0 : ∀ p v, P 0 p v = (hθ0 p).symm ▸ v)
      (hPadd : ∀ s t p v, P (s + t) p v = (hθadd s t p).symm ▸ P s (θ t p) (P t p v)) :
      (∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p)) ∧
      (∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
        sectionTransport θ hθinv P (s + t)) ∧
      (sectionTransport θ hθinv P 0 = LinearMap.id) ∧
      (∀ t, (sectionTransport θ hθinv P (-t)).comp (sectionTransport θ hθinv P t) = LinearMap.id ∧
            (sectionTransport θ hθinv P t).comp (sectionTransport θ hθinv P (-t)) = LinearMap.id) ∧
      (∀ t p σ, sectionTransport θ hθinv P (-t) σ p =
        (hθinv (-t) p) ▸ P (-t) (θ (-(-t)) p) (σ (θ (-(-t)) p))) := by
  have hback : ∀ t p, θ (-t) (θ t p) = p := by
    intro t p; rw [← hθadd, neg_add_cancel, hθ0]
  have hcongr : ∀ (t : ℝ) (σ : ∀ p, E p) (a b : M), a = b →
      HEq (P t a (σ a)) (P t b (σ b)) := by
    intro t σ a b h; subst h; rfl
  have hc : ∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
        sectionTransport θ hθinv P (s + t) := by
    intro s t
    refine LinearMap.ext fun σ => funext fun q => ?_
    apply eq_of_heq
    rw [LinearMap.comp_apply]
    refine (st_apply θ hθinv P s _ q).trans ?_
    refine HEq.trans ?_ (st_apply θ hθinv P (s + t) σ q).symm
    rw [hPadd]
    refine HEq.trans ?_ (rec_heq _ _).symm
    have h2 : θ (-t) (θ (-s) q) = θ (-(s + t)) q := by
      rw [← hθadd]; congr 1; ring
    have h3 : θ t (θ (-(s + t)) q) = θ (-s) q := by
      rw [← hθadd]; congr 1; ring
    have hA : HEq (sectionTransport θ hθinv P t σ (θ (-s) q))
        (P t (θ (-(s + t)) q) (σ (θ (-(s + t)) q))) :=
      (st_apply θ hθinv P t σ _).trans (hcongr t σ _ _ h2)
    generalize sectionTransport θ hθinv P t σ (θ (-s) q) = X at hA
    generalize P t (θ (-(s + t)) q) (σ (θ (-(s + t)) q)) = Y at hA
    revert X
    rw [← h3]
    intro X hA
    rw [eq_of_heq hA]
  have h0 : sectionTransport θ hθinv P 0 = LinearMap.id := by
    refine LinearMap.ext fun σ => funext fun q => ?_
    apply eq_of_heq
    refine (st_apply θ hθinv P 0 σ q).trans ?_
    rw [hP0]
    refine (rec_heq _ _).trans ?_
    have : θ (-0) q = q := by rw [neg_zero, hθ0]
    rw [LinearMap.id_apply, this]
  refine ⟨?_, hc, h0, ?_, ?_⟩
  · intro t p σ
    apply eq_of_heq
    refine (st_apply θ hθinv P t σ _).trans ?_
    exact hcongr t σ _ _ (hback t p)
  · intro t
    rw [hc, hc, neg_add_cancel, add_neg_cancel, h0]
    exact ⟨rfl, rfl⟩
  · intro t p σ; rfl

theorem part2 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv : ℝ → 𝔸) (nablaX dP0 : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hinv : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P dP0 0) :
      dP0 = -nablaX := by
  have h1 := hdPi.mul hdP
  have hf : P_inv * P = fun _ => (1 : 𝔸) := funext hinv
  rw [hf] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))
  rw [hP0, hPi0, mul_one, one_mul] at h2
  exact eq_neg_of_add_eq_zero_right h2

theorem dsLemma {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv : ℝ → 𝔸) (nablaY : 𝔸)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0) (t : ℝ) :
      HasDerivAt (fun s => commFlow P P_inv Q Q_inv t s) (P_inv t * nablaY * P t - nablaY) 0 := by
  have h := (((hasDerivAt_const (0 : ℝ) (P_inv t)).mul hdQi).mul
    (hasDerivAt_const (0 : ℝ) (P t))).mul hdQ
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, hQ0, hQi0, zero_mul, zero_add, mul_zero, add_zero, mul_one, mul_neg, hinvP, one_mul]
  abel

theorem dsDeriv {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv : ℝ → 𝔸) (nablaX nablaY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0) :
      HasDerivAt (fun t => P_inv t * nablaY * P t - nablaY) (nablaX * nablaY - nablaY * nablaX) 0 := by
  have h := ((hdPi.mul_const nablaY).mul hdP).sub_const nablaY
  refine h.congr_deriv ?_
  simp only [hP0, hPi0, mul_one, one_mul, mul_neg]
  abel

theorem part3 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv : ℝ → 𝔸) (nablaX nablaY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0) :
      ∃ d_s : ℝ → 𝔸,
        (∀ t : ℝ, HasDerivAt (fun s => commFlow P P_inv Q Q_inv t s) (d_s t) 0) ∧
        HasDerivAt d_s (nablaX * nablaY - nablaY * nablaX) 0 :=
  ⟨fun t => P_inv t * nablaY * P t - nablaY,
    dsLemma P P_inv Q Q_inv nablaY hQ0 hQi0 hinvP hdQi hdQ,
    dsDeriv P P_inv nablaX nablaY hP0 hPi0 hdPi hdP⟩

theorem part4 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv R : ℝ → 𝔸) (nablaX nablaY nablaXY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hR0 : R 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0)
      (hdR : HasDerivAt R (-nablaXY) 0) :
      ∃ d_s_corr : ℝ → 𝔸,
        (∀ t : ℝ, HasDerivAt (fun s => R (t * s) * commFlow P P_inv Q Q_inv t s) (d_s_corr t) 0) ∧
        HasDerivAt d_s_corr (nablaX * nablaY - nablaY * nablaX - nablaXY) 0 := by
  refine ⟨fun t => -(t • nablaXY) + (P_inv t * nablaY * P t - nablaY), ?_, ?_⟩
  · intro t
    have hR' : HasDerivAt R (-nablaXY) ((fun s : ℝ => t * s) 0) := by simpa using hdR
    have hlin : HasDerivAt (fun s : ℝ => t * s) t 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
    have h1 := (hR'.scomp (0 : ℝ) hlin).mul (dsLemma P P_inv Q Q_inv nablaY hQ0 hQi0 hinvP hdQi hdQ t)
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, mul_zero, hR0, one_mul, commFlow, hQ0, hQi0, mul_one, hinvP,
      smul_neg, neg_mul]
  · have h := ((hasDerivAt_id (0 : ℝ)).smul_const nablaXY).neg.add
      (dsDeriv P P_inv nablaX nablaY hP0 hPi0 hdPi hdP)
    refine h.congr_deriv ?_
    simp only [one_smul]
    abel

end OMA.X190w1A

theorem OMA.solution : type_of% @OMA.S_mo_462984.main :=
  ⟨fun θ hθ0 hθadd hθinv P hP0 hPadd => OMA.X190w1A.part1 θ hθ0 hθadd hθinv P hP0 hPadd,
   fun P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP =>
     OMA.X190w1A.part2 P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP,
   fun P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ =>
     OMA.X190w1A.part3 P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ,
   fun P P_inv Q Q_inv R nablaX nablaY nablaXY hP0 hPi0 hQ0 hQi0 hR0 hinvP hdPi hdP hdQi hdQ hdR =>
     OMA.X190w1A.part4 P P_inv Q Q_inv R nablaX nablaY nablaXY hP0 hPi0 hQ0 hQi0 hR0 hinvP
       hdPi hdP hdQi hdQ hdR⟩
