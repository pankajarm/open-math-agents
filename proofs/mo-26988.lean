import OMAStatements.S_mo_26988
import Mathlib

namespace OMA_H_S
open OMA.S_mo_26988

lemma evalA (p q : Polynomial ℝ) (w : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    Polynomial.eval w (MvPolynomial.aeval ![p, q] P)
      = MvPolynomial.eval ![p.eval w, q.eval w] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    fin_cases i <;> simp [hf]

lemma key (P : MvPolynomial (Fin 2) ℝ)
    (h : Set.Infinite {u : ℝ | Set.Infinite {v : ℝ | MvPolynomial.eval ![u, v] P = 0}}) : P = 0 := by
  apply MvPolynomial.funext
  intro x
  have hx : x = ![x 0, x 1] := by
    ext i; fin_cases i <;> rfl
  have hQ : (MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] P : Polynomial ℝ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine h.mono ?_
    intro u hu
    have hR : (MvPolynomial.aeval ![Polynomial.C u, Polynomial.X] P : Polynomial ℝ) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ hu
      intro v hv
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, evalA, Polynomial.eval_C, Polynomial.eval_X] at hv ⊢
      exact hv
    have := congrArg (Polynomial.eval (x 1)) hR
    simp only [evalA, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at this
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, evalA, Polynomial.eval_C, Polynomial.eval_X]
    exact this
  have := congrArg (Polynomial.eval (x 0)) hQ
  simp only [evalA, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at this
  rw [← hx] at this
  simpa using this

def Rel (f g : ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ t : ℝ, MvPolynomial.eval ![f t, g t] P = 0

lemma linrel (f g : ℝ → ℝ) (a b α β : ℝ) (h : a ≠ 0 ∨ b ≠ 0)
    (hr : ∀ t, a * (f t - α) - b * (g t - β) = 0) : Rel f g := by
  refine ⟨MvPolynomial.C a * (MvPolynomial.X 0 - MvPolynomial.C α)
      - MvPolynomial.C b * (MvPolynomial.X 1 - MvPolynomial.C β), ?_, ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval ![α + a, β - b]) h0
    simp at this
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rcases h with h | h
    · exact h h1
    · exact h h2
  · intro t
    simpa using hr t

lemma constrel (f g : ℝ → ℝ) (α : ℝ) (h : ∀ t, f t = α) : Rel f g := by
  refine linrel f g 1 0 α 0 (Or.inl one_ne_zero) (fun t => ?_)
  simp [h t]

lemma trigrel (f g C S : ℝ → ℝ) (α β p q r s : ℝ) (hCS : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hf : ∀ t, f t = α + p * C t + q * S t) (hg : ∀ t, g t = β + r * C t + s * S t) : Rel f g := by
  by_cases hD : p * s - q * r = 0
  · by_cases h1 : r ≠ 0 ∨ p ≠ 0
    · refine linrel f g r p α β h1 (fun t => ?_)
      rw [hf, hg]; linear_combination (-(S t)) * hD
    · by_cases h2 : s ≠ 0 ∨ q ≠ 0
      · refine linrel f g s q α β h2 (fun t => ?_)
        rw [hf, hg]; linear_combination (C t) * hD
      · push Not at h1 h2
        refine constrel f g α (fun t => ?_)
        rw [hf, h1.2, h2.2]; ring
  · refine ⟨(MvPolynomial.C s * (MvPolynomial.X 0 - MvPolynomial.C α)
        - MvPolynomial.C q * (MvPolynomial.X 1 - MvPolynomial.C β)) ^ 2
      + (MvPolynomial.C p * (MvPolynomial.X 1 - MvPolynomial.C β)
        - MvPolynomial.C r * (MvPolynomial.X 0 - MvPolynomial.C α)) ^ 2
      - MvPolynomial.C ((p * s - q * r) ^ 2), ?_, ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval ![α, β]) h0
      simp at this
      exact hD this
    · intro t
      simp [hf, hg]
      linear_combination ((p * s - q * r) ^ 2) * hCS t

lemma perp (L : Vec3 →L[ℝ] ℝ) (m x : Vec3) (hm : inner ℝ m m ≠ (0:ℝ))
    (hL : ∀ w, inner ℝ m w = (0:ℝ) → L w = 0)
    (hx : ∀ w, L w = 0 → inner ℝ x w = (0:ℝ)) :
    x = (inner ℝ m x / inner ℝ m m : ℝ) • m := by
  set l : ℝ := inner ℝ m x / inner ℝ m m with hl
  have hw : inner ℝ m (x - l • m) = (0:ℝ) := by
    rw [inner_sub_right, inner_smul_right, hl]
    field_simp
    ring
  have h1 := hx _ (hL _ hw)
  have h2 : inner ℝ (x - l • m) (x - l • m) = (0:ℝ) := by
    rw [inner_sub_left, inner_smul_left, h1, hw]; simp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

lemma const_of (F : ℝ → Vec3) (h : ∀ t, HasDerivAt F 0 t) (t : ℝ) : F t = F 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

lemma plane (n : Vec3) (d : ℝ) (hn : ‖n‖ = 1) :
    IsRegularSurface (planeFunc n d) ∧ AllGeodesicsAlgebraic (planeFunc n d) := by
  have hnn : inner ℝ n n = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hd : ∀ p, HasFDerivAt (planeFunc n d) (innerSL ℝ n) p := by
    intro p
    exact ((innerSL ℝ n).hasFDerivAt (x := p)).sub_const d
  constructor
  · intro p _ h
    rw [(hd p).fderiv] at h
    have := congrArg (fun L : Vec3 →L[ℝ] ℝ => L n) h
    simp [hnn, hn] at this
  · rintro γ ⟨hon, γ', γ'', h1, h2, _, horth⟩ a b
    have e1 : ∀ t, inner ℝ n (γ' t) = (0:ℝ) := by
      intro t
      have A : HasDerivAt (fun s => inner ℝ n (γ s)) (inner ℝ n (γ' t)) t :=
        (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (h1 t)
      have B : (fun s => inner ℝ n (γ s)) = fun _ => d := by
        funext s
        have := hon s
        unfold planeFunc at this
        linarith
      rw [B] at A
      exact A.unique (hasDerivAt_const t d)
    have e2 : ∀ t, inner ℝ n (γ'' t) = (0:ℝ) := by
      intro t
      have A : HasDerivAt (fun s => inner ℝ n (γ' s)) (inner ℝ n (γ'' t)) t :=
        (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (h2 t)
      have B : (fun s => inner ℝ n (γ' s)) = fun _ => (0:ℝ) := funext e1
      rw [B] at A
      exact A.unique (hasDerivAt_const t 0)
    have z : ∀ t, γ'' t = 0 := by
      intro t
      have := perp (fderiv ℝ (planeFunc n d) (γ t)) n (γ'' t) (by rw [hnn]; norm_num)
        (fun w hw => by rw [(hd _).fderiv]; simpa using hw) (horth t)
      rw [e2 t] at this
      simpa using this
    have c1 : ∀ t, γ' t = γ' 0 := const_of γ' (fun t => z t ▸ h2 t)
    have c2 : ∀ t, γ t = γ 0 + t • γ' 0 := by
      intro t
      have := const_of (fun s => γ s - s • γ' 0) (fun s => by
        have := (h1 s).sub ((hasDerivAt_id s).smul_const (γ' 0))
        rw [c1 s, one_smul, sub_self] at this
        exact this) t
      simp only [zero_smul, sub_zero] at this
      rw [← this]; abel
    have hu : ∀ (a : Vec3) t, inner ℝ a (γ t) = inner ℝ a (γ 0) + t * inner ℝ a (γ' 0) := by
      intro a t
      rw [c2 t, inner_add_right, inner_smul_right]
    show Rel (fun t => inner ℝ a (γ t)) (fun t => inner ℝ b (γ t))
    by_cases h : inner ℝ b (γ' 0) ≠ (0:ℝ) ∨ inner ℝ a (γ' 0) ≠ (0:ℝ)
    · refine linrel _ _ _ _ (inner ℝ a (γ 0)) (inner ℝ b (γ 0)) h (fun t => ?_)
      rw [hu a t, hu b t]; ring
    · push Not at h
      refine constrel _ _ (inner ℝ a (γ 0)) (fun t => ?_)
      rw [hu a t, h.2]; ring

lemma sphere (c : Vec3) (R : ℝ) (hR : R > 0) :
    IsRegularSurface (sphereFunc c R) ∧ AllGeodesicsAlgebraic (sphereFunc c R) := by
  have hR0 : R ≠ 0 := hR.ne'
  have hd : ∀ p, HasFDerivAt (sphereFunc c R) ((2:ℝ) • innerSL ℝ (p - c)) p := by
    intro p
    have := (((hasFDerivAt_id (𝕜 := ℝ) p).sub_const c).norm_sq).sub_const (R^2)
    refine this.congr_fderiv ?_
    ext w
    simp
  have hmm : ∀ p, sphereFunc c R p = 0 → inner ℝ (p - c) (p - c) = R^2 := by
    intro p hp
    unfold sphereFunc at hp
    rw [real_inner_self_eq_norm_sq]; linarith
  have hR2 : R^2 ≠ 0 := pow_ne_zero 2 hR0
  constructor
  · intro p hp h
    rw [(hd p).fderiv] at h
    have := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (p - c)) h
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, ContinuousLinearMap.zero_apply,
      smul_eq_mul, hmm p hp] at this
    exact hR2 (by linarith)
  · rintro γ ⟨hon, γ', γ'', h1, h2, hsp, horth⟩ a b
    have hx : ∀ t, HasDerivAt (fun s => γ s - c) (γ' t) t := fun t => (h1 t).sub_const c
    have e1 : ∀ t, inner ℝ (γ t - c) (γ' t) = (0:ℝ) := by
      intro t
      have A := (hx t).inner ℝ (hx t)
      have B : (fun s => inner ℝ (γ s - c) (γ s - c)) = fun _ => R^2 := by
        funext s
        exact hmm _ (hon s)
      rw [B] at A
      have := A.unique (hasDerivAt_const t (R^2))
      rw [real_inner_comm (γ t - c) (γ' t)] at this
      linarith
    have e2 : ∀ t, inner ℝ (γ t - c) (γ'' t) = (-1:ℝ) := by
      intro t
      have A := (hx t).inner ℝ (h2 t)
      have B : (fun s => inner ℝ (γ s - c) (γ' s)) = fun _ => (0:ℝ) := funext e1
      rw [B] at A
      have := A.unique (hasDerivAt_const t 0)
      rw [real_inner_self_eq_norm_sq (γ' t), hsp t] at this
      linarith
    set k : ℝ := 1 / R with hk
    have hk0 : k ≠ 0 := by rw [hk]; exact one_div_ne_zero hR0
    have z : ∀ t, γ'' t = -(k^2) • (γ t - c) := by
      intro t
      have := perp (fderiv ℝ (sphereFunc c R) (γ t)) (γ t - c) (γ'' t)
        (by rw [hmm _ (hon t)]; exact hR2)
        (fun w hw => by
          rw [(hd _).fderiv]
          simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, hw, smul_zero]) (horth t)
      rw [e2 t, hmm _ (hon t)] at this
      rw [this, hk]
      congr 1
      ring
    set x0 := γ 0 - c with hx0
    set v0 := γ' 0 with hv0
    have dC : ∀ t, HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k*t) * k) t := by
      intro t
      simpa using ((hasDerivAt_id t).const_mul k).cos
    have dS : ∀ t, HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k*t) * k) t := by
      intro t
      simpa using ((hasDerivAt_id t).const_mul k).sin
    set y : ℝ → Vec3 := fun t => γ t - c - (Real.cos (k*t) • x0 + (Real.sin (k*t) / k) • v0) with hy
    set y' : ℝ → Vec3 := fun t => γ' t - ((-Real.sin (k*t) * k) • x0 + (Real.cos (k*t)) • v0) with hy'
    have dy : ∀ t, HasDerivAt y (y' t) t := by
      intro t
      have := (hx t).sub (((dC t).smul_const x0).add (((dS t).div_const k).smul_const v0))
      rwa [mul_div_assoc, div_self hk0, mul_one] at this
    have dy' : ∀ t, HasDerivAt y' (-(k^2) • y t) t := by
      intro t
      have := (h2 t).sub ((((dS t).neg.mul_const k).smul_const x0).add ((dC t).smul_const v0))
      refine this.congr_deriv ?_
      rw [z t, hy]
      match_scalars <;> field_simp <;> ring
    set E : ℝ → ℝ := fun t => inner ℝ (y' t) (y' t) + k^2 * inner ℝ (y t) (y t) with hE
    have dE : ∀ t, HasDerivAt E 0 t := by
      intro t
      have := ((dy' t).inner ℝ (dy' t)).add (((dy t).inner ℝ (dy t)).const_mul (k^2))
      refine this.congr_deriv ?_
      simp only [inner_smul_left, inner_smul_right, real_inner_comm (y t) (y' t), map_neg, map_pow,
        conj_trivial]
      ring
    have Ec : ∀ t, E t = E 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (dE s).differentiableAt) (fun s => (dE s).deriv) t 0
    have y0 : y 0 = 0 := by simp [hy, hx0]
    have y'0 : y' 0 = 0 := by simp [hy', hv0]
    have E0 : E 0 = 0 := by simp [hE, y0, y'0]
    have yz : ∀ t, γ t = c + Real.cos (k*t) • x0 + (Real.sin (k*t) / k) • v0 := by
      intro t
      have h := Ec t
      rw [E0] at h
      simp only [hE] at h
      have n1 : (0:ℝ) ≤ inner ℝ (y' t) (y' t) := real_inner_self_nonneg
      have n2 : (0:ℝ) ≤ inner ℝ (y t) (y t) := real_inner_self_nonneg
      have k2 : 0 < k^2 := by positivity
      have : inner ℝ (y t) (y t) = (0:ℝ) := by
        have : k^2 * inner ℝ (y t) (y t) = (0:ℝ) := by
          have := mul_nonneg k2.le n2
          linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h k2.ne'
        · exact h
      have := inner_self_eq_zero.mp this
      simp only [hy] at this
      rw [sub_eq_zero, sub_eq_iff_eq_add] at this
      rw [this]; abel
    have hu : ∀ (a : Vec3) t, inner ℝ a (γ t) = inner ℝ a c + inner ℝ a x0 * Real.cos (k*t)
        + (inner ℝ a v0 / k) * Real.sin (k*t) := by
      intro a t
      rw [yz t, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    exact trigrel _ _ (fun t => Real.cos (k*t)) (fun t => Real.sin (k*t)) _ _ _ _ _ _
      (fun t => Real.cos_sq_add_sin_sq _) (hu a) (hu b)

lemma fibers (γ : ℝ → Vec3) (h : IsAlgebraicCurve γ) (a b : Vec3) :
    ¬ Set.Infinite {u : ℝ | Set.Infinite {v : ℝ | ∃ t : ℝ, inner ℝ a (γ t) = u ∧ inner ℝ b (γ t) = v}} := by
  intro hi
  obtain ⟨P, hP, hz⟩ := h a b
  apply hP
  apply key
  refine hi.mono (fun u hu => ?_)
  refine Set.Infinite.mono ?_ hu
  rintro v ⟨t, rfl, rfl⟩
  exact hz t

lemma helix (γ : ℝ → Vec3) (h : IsAlgebraicCurve γ) : ¬ IsHelix γ := by
  rintro ⟨p, e1, e2, e3, r, ω, c, n1, n2, n3, o12, o13, o23, hr, hω, hc, hγ⟩
  have i11 : inner ℝ e1 e1 = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have i33 : inner ℝ e3 e3 = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, n3]; norm_num
  have o31 : inner ℝ e3 e1 = (0:ℝ) := by rw [real_inner_comm]; exact o13
  have o32 : inner ℝ e3 e2 = (0:ℝ) := by rw [real_inner_comm]; exact o23
  have h1 : ∀ t, inner ℝ e1 (γ t) = inner ℝ e1 p + r * Real.cos (ω * t) := by
    intro t
    rw [hγ t]
    simp only [inner_add_right, inner_smul_right, i11, o12, o13]
    ring
  have h3 : ∀ t, inner ℝ e3 (γ t) = inner ℝ e3 p + c * t := by
    intro t
    rw [hγ t]
    simp only [inner_add_right, inner_smul_right, i33, o31, o32]
    ring
  apply fibers γ h e1 e3
  set α : ℝ := inner ℝ e1 p with hα
  refine Set.Infinite.mono ?_ (Set.Icc_infinite (show α - r < α + r by linarith))
  intro u hu
  have hq1 : -1 ≤ (u - α) / r := by
    rw [le_div_iff₀ hr]; linarith [hu.1]
  have hq2 : (u - α) / r ≤ 1 := by
    rw [div_le_one hr]; linarith [hu.2]
  set θ := Real.arccos ((u - α) / r) with hθ
  have hcos : Real.cos θ = (u - α) / r := Real.cos_arccos hq1 hq2
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => inner ℝ e3 p + c * ((θ + n * (2 * Real.pi)) / ω)) ?_ ?_
  · intro m n hmn
    have h4 := mul_left_cancel₀ hc (add_left_cancel hmn)
    rw [div_left_inj' hω] at h4
    have h5 := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (add_left_cancel h4)
    exact_mod_cast h5
  · intro n
    refine ⟨(θ + n * (2 * Real.pi)) / ω, ?_, h3 _⟩
    rw [h1, mul_div_cancel₀ _ hω, Real.cos_add_nat_mul_two_pi, hcos, mul_div_cancel₀ _ hr.ne']
    ring

lemma cyl (R : ℝ) (hR : R > 0) :
    IsRegularSurface (cylinderFunc R) ∧ ¬ AllGeodesicsAlgebraic (cylinderFunc R) := by
  have hR0 : R ≠ 0 := hR.ne'
  have hd : ∀ p : Vec3, HasFDerivAt (cylinderFunc R)
      ((2 * p 0) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)
        + (2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    intro p
    have A := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := p)
    have B := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := p)
    have := ((A.pow 2).add (B.pow 2)).sub_const (R^2)
    refine this.congr_fderiv ?_
    ext w
    simp
  constructor
  · intro p hp h
    rw [(hd p).fderiv] at h
    have := congrArg (fun L : Vec3 →L[ℝ] ℝ => L p) h
    simp at this
    unfold cylinderFunc at hp
    have : 0 < R^2 := by positivity
    nlinarith
  · intro hall
    set e0 : Vec3 := EuclideanSpace.single (0 : Fin 3) (1:ℝ) with he0
    set e1 : Vec3 := EuclideanSpace.single (1 : Fin 3) (1:ℝ) with he1
    set e2 : Vec3 := EuclideanSpace.single (2 : Fin 3) (1:ℝ) with he2
    set ω : ℝ := 3 / (5 * R) with hω
    have hω0 : ω ≠ 0 := by rw [hω]; positivity
    have hRω : R * ω = 3/5 := by rw [hω]; field_simp
    set γ : ℝ → Vec3 := fun t => (0:Vec3) + (R * Real.cos (ω * t)) • e0 + (R * Real.sin (ω * t)) • e1
      + ((4/5) * t) • e2 with hγ
    have hh : IsHelix γ := by
      refine ⟨0, e0, e1, e2, R, ω, 4/5, ?_, ?_, ?_, ?_, ?_, ?_, hR, hω0, by norm_num, fun t => rfl⟩
      all_goals simp [he0, he1, he2, EuclideanSpace.inner_single_left]
    have g0 : ∀ t, (γ t) 0 = R * Real.cos (ω * t) := by
      intro t; simp [hγ, he0, he1, he2]
    have g1 : ∀ t, (γ t) 1 = R * Real.sin (ω * t) := by
      intro t; simp [hγ, he0, he1, he2]
    have dC : ∀ t, HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω*t) * ω) t := by
      intro t
      simpa using ((hasDerivAt_id t).const_mul ω).cos
    have dS : ∀ t, HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω*t) * ω) t := by
      intro t
      simpa using ((hasDerivAt_id t).const_mul ω).sin
    set γ' : ℝ → Vec3 := fun t => (R * (-Real.sin (ω*t) * ω)) • e0 + (R * (Real.cos (ω*t) * ω)) • e1
      + (4/5 : ℝ) • e2 with hγ'
    set γ'' : ℝ → Vec3 := fun t => (R * (-(Real.cos (ω*t) * ω) * ω)) • e0
      + (R * ((-Real.sin (ω*t) * ω) * ω)) • e1 with hγ''
    have geo : IsUnitSpeedGeodesic (cylinderFunc R) γ := by
      refine ⟨?_, γ', γ'', ?_, ?_, ?_, ?_⟩
      · intro t
        unfold cylinderFunc
        rw [g0, g1]
        linear_combination (R^2) * Real.cos_sq_add_sin_sq (ω*t)
      · intro t
        have := ((((dC t).const_mul R).smul_const e0).const_add (0:Vec3)).add
          (((dS t).const_mul R).smul_const e1) |>.add (((hasDerivAt_id t).const_mul (4/5:ℝ)).smul_const e2)
        rw [mul_one] at this
        exact this
      · intro t
        have := (((((dS t).neg.mul_const ω).const_mul R).smul_const e0).add
          ((((dC t).mul_const ω).const_mul R).smul_const e1)).add_const ((4/5 : ℝ) • e2)
        exact this
      · intro t
        have : ‖γ' t‖^2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [hγ', he0, he1, he2, mul_pow]
          have hs := Real.cos_sq_add_sin_sq (ω*t)
          have h9 : R^2 * ω^2 = 9/25 := by rw [← mul_pow, hRω]; norm_num
          linear_combination (R^2 * ω^2) * hs + h9
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [this, one_pow])
      · intro t w hw
        rw [(hd _).fderiv] at hw
        simp [g0, g1] at hw
        have h' : Real.cos (ω*t) * w 0 + Real.sin (ω*t) * w 1 = 0 := by
          have : (2 * R) * (Real.cos (ω*t) * w 0 + Real.sin (ω*t) * w 1) = 0 := by
            linear_combination hw
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h (by positivity)
          · exact h
        simp only [hγ'', he0, he1, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
          map_one, one_mul, conj_trivial]
        linear_combination (-(R * ω^2)) * h'
    exact helix γ (hall γ geo) hh

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_26988.main :=
  ⟨OMA_H_S.plane, OMA_H_S.sphere,
    fun f hf γ hγ a b => OMA_H_S.fibers γ (hf γ hγ) a b,
    fun f hf γ hγ => OMA_H_S.helix γ (hf γ hγ),
    OMA_H_S.cyl⟩
