import OMAStatements.S_mo_476477_c2
import Mathlib

open scoped ComplexConjugate

namespace OMA.P_mo_476477_c2

open OMA.S_mo_476477_c2

noncomputable def D {n : ℕ} (δ : Fin n → ℝ) (p v : Cover n) : Cover n :=
  (fun j => Complex.exp (Complex.I * ((-(δ j * p.2.re / (2 * Real.pi)) : ℝ) : ℂ)) *
      (v.1 j + Complex.I * ((-(δ j * v.2.re / (2 * Real.pi)) : ℝ) : ℂ) * p.1 j),
    v.2 - Complex.I * ((∑ j, δ j * (2 * (conj (p.1 j) * v.1 j).re) / (4 * Real.pi) : ℝ) : ℂ))

theorem normSq_eq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]; ring

theorem cd_coord {n : ℕ} (j : Fin n) : ContDiff ℝ ⊤ fun p : Cover n => p.1 j :=
  (contDiff_apply ℝ ℂ j).comp contDiff_fst
theorem cd_re {n : ℕ} : ContDiff ℝ ⊤ fun p : Cover n => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
theorem cd_im {n : ℕ} : ContDiff ℝ ⊤ fun p : Cover n => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
theorem cd_nsq {n : ℕ} (j : Fin n) : ContDiff ℝ ⊤ fun p : Cover n => Complex.normSq (p.1 j) := by
  simp only [normSq_eq]
  exact ((Complex.reCLM.contDiff.comp (cd_coord j)).pow 2).add
    ((Complex.imCLM.contDiff.comp (cd_coord j)).pow 2)

theorem cd_twist {n : ℕ} (δ : Fin n → ℝ) : ContDiff ℝ ⊤ (twist δ) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun j => ?_) ?_
  · refine ContDiff.mul (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))) (cd_coord j)
    exact ((contDiff_const.mul cd_re).div_const _).neg
  · have h : ContDiff ℝ ⊤ fun p : Cover n => ∑ j, δ j * Complex.normSq (p.1 j) / (4 * Real.pi) :=
      ContDiff.sum fun j _ => (contDiff_const.mul (cd_nsq j)).div_const _
    exact contDiff_snd.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h))

theorem cd_pot {n : ℕ} : ContDiff ℝ ⊤ (pot (n := n)) :=
  (ContDiff.sum fun j _ => cd_nsq j).add (cd_im.pow 2)

theorem fd_line {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cover n → F}
    (hf : Differentiable ℝ f) (p v : Cover n) {w : F}
    (h : HasDerivAt (fun s : ℝ => f (p + s • v)) w 0) : fderiv ℝ f p v = w :=
  ((hf p).hasFDerivAt.hasLineDerivAt v).unique h

theorem dline {n : ℕ} (p v : Cover n) (j : Fin n) :
    HasDerivAt (fun s : ℝ => (p + s • v).1 j) (v.1 j) 0 := by
  have : HasDerivAt (fun s : ℝ => p.1 j + (s : ℂ) * v.1 j) (1 * v.1 j) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (v.1 j)).const_add (p.1 j)
  simpa using this
theorem dline2 {n : ℕ} (p v : Cover n) : HasDerivAt (fun s : ℝ => (p + s • v).2) v.2 0 := by
  have : HasDerivAt (fun s : ℝ => p.2 + (s : ℂ) * v.2) (1 * v.2) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v.2).const_add p.2
  simpa using this
theorem dre {f : ℝ → ℂ} {w : ℂ} {s : ℝ} (h : HasDerivAt f w s) : HasDerivAt (fun s => (f s).re) w.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
theorem dimm {f : ℝ → ℂ} {w : ℂ} {s : ℝ} (h : HasDerivAt f w s) : HasDerivAt (fun s => (f s).im) w.im s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
theorem dnsq {f : ℝ → ℂ} {w : ℂ} {s : ℝ} (h : HasDerivAt f w s) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * (conj (f s) * w).re) s := by
  simp only [normSq_eq]
  refine (((dre h).pow 2).add ((dimm h).pow 2)).congr_deriv ?_
  simp; ring

theorem fd_twist {n : ℕ} (δ : Fin n → ℝ) (p v : Cover n) : fderiv ℝ (twist δ) p v = D δ p v := by
  refine fd_line ((cd_twist δ).differentiable (by simp)) p v ?_
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_) ?_
  · have h1 := ((((dre (dline2 p v)).const_mul (δ j)).div_const (2 * Real.pi)).neg).ofReal_comp
    have h2 := ((h1.const_mul Complex.I).cexp).mul (dline p v j)
    refine h2.congr_deriv ?_
    simp; ring
  · have h1 : HasDerivAt (fun s : ℝ => ∑ j, δ j * Complex.normSq ((p + s • v).1 j) / (4 * Real.pi))
        (∑ j, δ j * (2 * (conj (p.1 j) * v.1 j).re) / (4 * Real.pi)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have := ((dnsq (dline p v j)).const_mul (δ j)).div_const (4 * Real.pi)
      simpa using this
    exact (dline2 p v).sub (h1.ofReal_comp.const_mul Complex.I)

noncomputable def dpot {n : ℕ} (p v : Cover n) : ℝ :=
  (∑ j, 2 * (conj (p.1 j) * v.1 j).re) + 2 * p.2.im * v.2.im

theorem fd_pot {n : ℕ} (p v : Cover n) : fderiv ℝ pot p v = dpot p v := by
  refine fd_line (cd_pot.differentiable (by simp)) p v ?_
  refine HasDerivAt.add ?_ ?_
  · refine HasDerivAt.fun_sum fun j _ => ?_
    simpa using dnsq (dline p v j)
  · refine ((dimm (dline2 p v)).pow 2).congr_deriv ?_
    simp

theorem nexp (r : ℝ) : conj (Complex.exp (Complex.I * r)) * Complex.exp (Complex.I * r) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; simp

theorem aux (a b : ℝ) (u v x : ℂ) : (conj (u + Complex.I * a * x) * (v + Complex.I * b * x)).im =
    (conj u * v).im + b * (conj x * u).re - a * (conj x * v).re := by
  simp; ring

theorem D_symp {n : ℕ} (δ : Fin n → ℝ) (p u v : Cover n) : symp (D δ p u) (D δ p v) = symp u v := by
  have hpi := Real.pi_ne_zero
  have key : ∀ j, (conj ((D δ p u).1 j) * (D δ p v).1 j).im = (conj (u.1 j) * v.1 j).im
      + u.2.re * (δ j * (2 * (conj (p.1 j) * v.1 j).re) / (4 * Real.pi))
      - v.2.re * (δ j * (2 * (conj (p.1 j) * u.1 j).re) / (4 * Real.pi)) := by
    intro j
    simp only [D, map_mul]
    rw [mul_mul_mul_comm, nexp, one_mul, aux]
    field_simp
    ring
  simp only [symp, key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [D, Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem D_lam {n : ℕ} (δ : Fin n → ℝ) (p v : Cover n) : lam (twist δ p) (D δ p v) = lam p v := by
  have hpi := Real.pi_ne_zero
  have key : ∀ j, (conj ((twist δ p).1 j) * (D δ p v).1 j).im = (conj (p.1 j) * v.1 j).im
      - 2 * v.2.re * (δ j * Complex.normSq (p.1 j) / (4 * Real.pi)) := by
    intro j
    simp only [D, twist, map_mul]
    have h0 := aux 0 (-(δ j * v.2.re / (2 * Real.pi))) (p.1 j) (v.1 j) (p.1 j)
    have h1 : (conj (p.1 j) * p.1 j).re = Complex.normSq (p.1 j) := by rw [normSq_eq]; simp; ring
    rw [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, h1] at h0
    rw [mul_mul_mul_comm, nexp, one_mul, h0]
    field_simp
    ring
  simp only [lam, key, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [D, twist, Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem D_liouville {n : ℕ} (δ : Fin n → ℝ) (p : Cover n) :
    D δ p (liouville p) = liouville (twist δ p) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp [D, twist, liouville]; ring
  · have : ∀ j, (2 * (conj (p.1 j) * (p.1 j / 2)).re) = Complex.normSq (p.1 j) := fun j => by
      rw [normSq_eq]; simp; ring
    simp only [D, twist, liouville, this]
    rw [Complex.sub_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_sub, mul_sub]

theorem twist_twist {n : ℕ} (δ : Fin n → ℝ) (p : Cover n) : twist (-δ) (twist δ p) = p := by
  have hn : ∀ j, Complex.normSq ((twist δ p).1 j) = Complex.normSq (p.1 j) := fun j => by
    simp only [twist, map_mul]
    rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp
  have hr : (twist δ p).2.re = p.2.re := by
    simp only [twist, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, sub_zero]
  refine Prod.ext (funext fun j => ?_) ?_
  · change Complex.exp (Complex.I * ((-((-δ) j * (twist δ p).2.re / (2 * Real.pi)) : ℝ) : ℂ)) *
      (Complex.exp _ * p.1 j) = _
    rw [hr, ← mul_assoc, ← Complex.exp_add]
    have : (Complex.I * ((-((-δ) j * p.2.re / (2 * Real.pi)) : ℝ) : ℂ) +
      Complex.I * ((-(δ j * p.2.re / (2 * Real.pi)) : ℝ) : ℂ)) = 0 := by
      simp only [Pi.neg_apply]; push_cast; ring
    rw [this]; simp
  · change (twist δ p).2 - Complex.I * ((∑ j, (-δ) j * Complex.normSq ((twist δ p).1 j) / (4 * Real.pi) : ℝ) : ℂ) = _
    simp only [hn, Pi.neg_apply, neg_mul, neg_div, Finset.sum_neg_distrib]
    simp [twist]

theorem glue_twist {n : ℕ} (θ δ : Fin n → ℝ) {p q : Cover n} (h : Glue θ p q) :
    Glue (θ + δ) (twist δ p) (twist δ q) := by
  obtain ⟨k, h1, h2⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨k, fun j => ?_, ?_⟩
  · simp only [twist, h1, h2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have : (p.2 - 2 * Real.pi * k).re = p.2.re - 2 * Real.pi * k := by simp
    rw [this]
    simp only [Pi.add_apply]; push_cast; field_simp; ring
  · have : ∀ j, Complex.normSq (q.1 j) = Complex.normSq (p.1 j) := fun j => by
      rw [h1, map_mul]
      have : Complex.I * (k * θ j) = ((k * θ j : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
    simp only [twist, this, h2]; ring

theorem pot_glue {n : ℕ} (θ : Fin n → ℝ) {p q : Cover n} (h : Glue θ p q) : pot p = pot q := by
  obtain ⟨k, h1, h2⟩ := h
  have : ∀ j, Complex.normSq (q.1 j) = Complex.normSq (p.1 j) := fun j => by
    rw [h1, map_mul]
    have : Complex.I * (k * θ j) = ((k * θ j : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
  have h3 : q.2.im = p.2.im := by rw [h2]; simp
  simp only [pot, this, h3]

theorem dpot_liouville {n : ℕ} (p : Cover n) :
    dpot p (liouville p) = (∑ j, Complex.normSq (p.1 j)) + 2 * p.2.im ^ 2 := by
  have : ∀ j, (2 * (conj (p.1 j) * (p.1 j / 2)).re) = Complex.normSq (p.1 j) := fun j => by
    rw [normSq_eq]; simp; ring
  simp only [dpot, liouville, this]; simp; ring

theorem liouville_zero {n : ℕ} (p : Cover n) : liouville p = 0 ↔ (∀ j, p.1 j = 0) ∧ p.2.im = 0 := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := congrFun (congrArg Prod.fst h) j
      simpa [liouville] using this
    · have := congrArg Prod.snd h
      simpa [liouville] using this
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [liouville, h1]
    · simp [liouville, h2]

theorem dpot_nonneg {n : ℕ} (p : Cover n) : 0 ≤ dpot p (liouville p) := by
  rw [dpot_liouville]
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (p.1 j)
  positivity

theorem dpot_pos {n : ℕ} (p : Cover n) (h : liouville p ≠ 0) : 0 < dpot p (liouville p) := by
  refine lt_of_le_of_ne (dpot_nonneg p) fun h0 => h ?_
  rw [dpot_liouville] at h0
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (p.1 j)
  have h2 := sq_nonneg p.2.im
  have h3 : ∑ j, Complex.normSq (p.1 j) = 0 := by linarith
  refine (liouville_zero p).2 ⟨fun j => ?_, ?_⟩
  · exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (p.1 j)).1 h3 j (Finset.mem_univ j))
  · have : p.2.im ^ 2 = 0 := by linarith
    simpa using this

theorem fd_path {n : ℕ} (δ : Fin n → ℝ) (t : ℝ) (p v : Cover n) :
    fderiv ℝ (potPath δ t) p v = (1 - t) * dpot p v + t * dpot (twist δ p) (D δ p v) := by
  have h1 := (cd_pot.differentiable (by simp) p).hasFDerivAt
  have h2 := (cd_pot.differentiable (by simp) (twist δ p)).hasFDerivAt.comp p
    ((cd_twist δ).differentiable (by simp) p).hasFDerivAt
  have h3 := (h1.const_mul (1 - t)).add (h2.const_mul t)
  have h4 : fderiv ℝ (potPath δ t) p = _ := h3.fderiv
  rw [h4]
  simp [fd_pot, fd_twist]

theorem dlam {n : ℕ} (p u v : Cover n) : fderiv ℝ (fun q => lam q v) p u = lam u v := by
  refine fd_line (f := fun q => lam q v) (ContDiff.differentiable (n := ⊤) ?_ (by simp)) p u ?_
  · refine ((ContDiff.sum fun j _ => ?_).div_const 2).sub (cd_im.mul contDiff_const)
    exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (cd_coord j)).mul contDiff_const)
  · have : (fun s : ℝ => lam (p + s • u) v) = fun s : ℝ => lam p v + s * lam u v := by
      funext s
      have : ∀ j, (conj ((p + s • u).1 j) * v.1 j).im = (conj (p.1 j) * v.1 j).im + s * (conj (u.1 j) * v.1 j).im := by
        intro j; simp; ring
      simp only [lam, this, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp; ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lam u v)).const_add (lam p v)

theorem bounded {n : ℕ} (δ : Fin n → ℝ) (c : ℝ) : ∃ R : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Cover n,
    potPath δ t p ≤ c → ‖p.1‖ ≤ R ∧ |p.2.im| ≤ R := by
  let S : ℝ := ∑ j, |δ j| * |c| / (4 * Real.pi)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨1 + |c| + S, fun t ht p hp => ?_⟩
  have hn : ∀ j, Complex.normSq ((twist δ p).1 j) = Complex.normSq (p.1 j) := fun j => by
    simp only [twist, map_mul]
    rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp
  set X := ∑ j, Complex.normSq (p.1 j) with hX
  set h := ∑ j, δ j * Complex.normSq (p.1 j) / (4 * Real.pi) with hh
  have him : (twist δ p).2.im = p.2.im - h := by
    simp only [twist, Complex.sub_im, Complex.I_mul_im, Complex.ofReal_re]; rfl
  have e : potPath δ t p = X + ((1 - t) * p.2.im ^ 2 + t * (p.2.im - h) ^ 2) := by
    simp only [potPath, pot, hn, him]; ring
  rw [e] at hp
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have a1 : 0 ≤ (1 - t) * p.2.im ^ 2 := by positivity
  have a2 : 0 ≤ t * (p.2.im - h) ^ 2 := by positivity
  have hc : 0 ≤ c := by linarith
  rw [abs_of_nonneg hc]
  have hj : ∀ j, Complex.normSq (p.1 j) ≤ c := fun j =>
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (p.1 j)) (Finset.mem_univ j)).trans (by linarith)
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := hj j
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (p.1 j), sq_nonneg (‖p.1 j‖ - 1)]
  · have hhS : |h| ≤ S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_div, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), abs_of_pos (by positivity : 0 < 4 * Real.pi),
        abs_of_nonneg hc]
      gcongr
      exact hj j
    have hb : p.2.im ^ 2 ≤ c ∨ (p.2.im - h) ^ 2 ≤ c := by
      by_contra hcon
      push Not at hcon
      have b1 := mul_le_mul_of_nonneg_left hcon.1.le t1
      have b2 := mul_le_mul_of_nonneg_left hcon.2.le t0
      rcases eq_or_lt_of_le t0 with h0 | h0
      · rw [← h0] at hp; linarith [hcon.1]
      · have := mul_lt_mul_of_pos_left hcon.2 h0
        linarith
    have sq : ∀ x : ℝ, x ^ 2 ≤ c → |x| ≤ 1 + c := fun x hx => by
      rw [← sq_abs] at hx; nlinarith [abs_nonneg x, sq_nonneg (|x| - 1)]
    rcases hb with hb | hb
    · linarith [sq _ hb]
    · have := abs_add_le (p.2.im - h) h
      rw [sub_add_cancel] at this
      linarith [sq _ hb]

theorem all : type_of% @OMA.S_mo_476477_c2.main := by
  intro n
  refine ⟨fun p u v => ⟨?_, ?_⟩, fun θ θ' => ?_⟩
  · have : ∀ j, (conj (p.1 j / 2) * v.1 j).im = (conj (p.1 j) * v.1 j).im / 2 := fun j => by
      rw [show p.1 j / 2 = ((1 / 2 : ℝ) : ℂ) * p.1 j by push_cast; ring, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.im_ofReal_mul]
      ring
    simp only [symp, liouville, lam, this, Finset.sum_div]; simp; ring
  · rw [dlam, dlam]
    have : ∀ j, (conj (v.1 j) * u.1 j).im = -(conj (u.1 j) * v.1 j).im := fun j => by simp; ring
    simp only [lam, symp, this, Finset.sum_neg_distrib]; ring
  have hneg : θ - θ' = -(θ' - θ) := by abel
  have hneg' : θ' - θ = -(θ - θ') := by abel
  have li : Function.LeftInverse (twist (θ - θ')) (twist (θ' - θ)) := fun p => by
    rw [hneg]; exact twist_twist _ p
  have ri : Function.RightInverse (twist (θ - θ')) (twist (θ' - θ)) := fun p => by
    rw [hneg']; exact twist_twist _ p
  refine ⟨⟨cd_twist _, li, ri⟩, fun p q => ⟨fun h => ?_, fun h => ?_⟩, fun p u v => ⟨?_, ?_, ?_⟩,
    fun t ht => ⟨?_, fun p q h => ?_, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩, bounded _⟩
  · have := glue_twist θ (θ' - θ) h
    rwa [add_sub_cancel] at this
  · have := glue_twist θ' (θ - θ') h
    rwa [add_sub_cancel, li, li] at this
  · rw [fd_twist, fd_twist, D_symp]
  · rw [fd_twist, D_lam]
  · rw [fd_twist, D_liouville]
  · exact (contDiff_const.mul cd_pot).add (contDiff_const.mul (cd_pot.comp (cd_twist _)))
  · rw [potPath, potPath, pot_glue θ h, pot_glue _ (glue_twist θ (θ' - θ) h)]
  · rw [fd_path, D_liouville]
    have hT : liouville (twist (θ' - θ) p) ≠ 0 := by
      intro h0
      refine h ?_
      rw [← li p, ← D_liouville (θ - θ') (twist (θ' - θ) p), h0]
      refine Prod.ext (funext fun j => ?_) ?_ <;> simp [D]
    have h1 := dpot_pos p h
    have h2 := dpot_pos _ hT
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]; simpa using h1
    · have := mul_pos h0 h2
      have := mul_nonneg (sub_nonneg.2 ht.2) h1.le
      linarith
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [fd_path]
    have hz : ∀ (q w : Cover n), liouville q = 0 → dpot q w = 0 := fun q w hq => by
      obtain ⟨h1, h2⟩ := (liouville_zero q).1 hq
      simp [dpot, h1, h2]
    have hT : liouville (twist (θ' - θ) p) = 0 := by
      rw [← D_liouville, h]
      refine Prod.ext (funext fun j => ?_) ?_ <;> simp [D]
    rw [hz _ _ h, hz _ _ hT]; simp

end OMA.P_mo_476477_c2

theorem OMA.solution : type_of% @OMA.S_mo_476477_c2.main :=
  OMA.P_mo_476477_c2.all
