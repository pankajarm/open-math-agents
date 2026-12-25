import OMAStatements.S_mo_134675
import Mathlib

namespace OMA_H_S
open OMA.S_mo_134675

theorem ckext {σ : ℝ} {x y : CK σ} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

noncomputable def ckiso (σ τ s : ℝ) (hs : s ≠ 0) (h : τ * s ^ 2 = σ) : CK σ ≃ₐ[ℝ] CK τ where
  toFun z := ⟨z.re, s * z.im⟩
  invFun z := ⟨z.re, z.im / s⟩
  left_inv z := ckext rfl (by change s * z.im / s = z.im; field_simp)
  right_inv z := ckext rfl (by change s * (z.im / s) = z.im; field_simp)
  map_mul' x y := ckext
    (by change x.re * y.re + σ * x.im * y.im = x.re * y.re + τ * (s * x.im) * (s * y.im)
        subst h; ring)
    (by change s * (x.re * y.im + x.im * y.re) = x.re * (s * y.im) + (s * x.im) * y.re; ring)
  map_add' x y := ckext rfl (by change s * (x.im + y.im) = s * x.im + s * y.im; ring)
  commutes' r := ckext rfl (by change s * 0 = 0; ring)

noncomputable def ckprod : CK 1 ≃ₐ[ℝ] ℝ × ℝ where
  toFun z := (z.re + z.im, z.re - z.im)
  invFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩
  left_inv z := ckext (by change (z.re + z.im + (z.re - z.im)) / 2 = z.re; ring)
    (by change (z.re + z.im - (z.re - z.im)) / 2 = z.im; ring)
  right_inv p := Prod.ext (by change (p.1 + p.2) / 2 + (p.1 - p.2) / 2 = p.1; ring)
    (by change (p.1 + p.2) / 2 - (p.1 - p.2) / 2 = p.2; ring)
  map_mul' x y := Prod.ext
    (by change (x.re * y.re + 1 * x.im * y.im) + (x.re * y.im + x.im * y.re) = (x.re + x.im) * (y.re + y.im); ring)
    (by change (x.re * y.re + 1 * x.im * y.im) - (x.re * y.im + x.im * y.re) = (x.re - x.im) * (y.re - y.im); ring)
  map_add' x y := Prod.ext
    (by change (x.re + y.re) + (x.im + y.im) = (x.re + x.im) + (y.re + y.im); ring)
    (by change (x.re + y.re) - (x.im + y.im) = (x.re - x.im) + (y.re - y.im); ring)
  commutes' r := Prod.ext (by change r + 0 = r; ring) (by change r - 0 = r; ring)

theorem ckinv (z : CK (-1)) (hz : z ≠ 0) : ∃ w : CK (-1), z * w = 1 := by
  have hN : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h
    have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact hz (ckext h1 h2)
  refine ⟨⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩, ckext ?_ ?_⟩
  · change z.re * (z.re / (z.re ^ 2 + z.im ^ 2)) + (-1) * z.im * (-z.im / (z.re ^ 2 + z.im ^ 2)) = 1
    field_simp
  · change z.re * (-z.im / (z.re ^ 2 + z.im ^ 2)) + z.im * (z.re / (z.re ^ 2 + z.im ^ 2)) = 0
    ring

section NC
variable {k : Type} [CommRing k] (q : kˣ)

theorem m_ss (a b : ℤ × ℤ) (x y : k) : ncMul q (Finsupp.single a x) (Finsupp.single b y)
    = Finsupp.single (a + b) (((q ^ (a.2 * b.1) : kˣ) : k) * x * y) := by
  unfold ncMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem m_zl (g) : ncMul q 0 g = 0 := by simp [ncMul]
theorem m_zr (f) : ncMul q f 0 = 0 := by simp [ncMul]
theorem m_al (f g h) : ncMul q (f + g) h = ncMul q f h + ncMul q g h := by
  unfold ncMul
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a x y
    rw [← Finsupp.sum_add]
    congr 1; funext b z
    rw [← Finsupp.single_add]; congr 1; ring
theorem m_ar (f g h) : ncMul q f (g + h) = ncMul q f g + ncMul q f h := by
  unfold ncMul
  rw [← Finsupp.sum_add]
  congr 1; funext a x
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro b y z
    rw [← Finsupp.single_add]; congr 1; ring

theorem m_assoc (f g h) : ncMul q (ncMul q f g) h = ncMul q f (ncMul q g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [m_zl]
  | add a b ha hb => simp [m_al, ha, hb]
  | single a x =>
    induction g using Finsupp.induction_linear with
    | zero => simp [m_zl, m_zr]
    | add b c hb hc => simp [m_al, m_ar, hb, hc]
    | single b y =>
      induction h using Finsupp.induction_linear with
      | zero => simp [m_zr]
      | add c d hc hd => simp [m_ar, hc, hd]
      | single c z =>
        simp only [m_ss]
        rw [add_assoc]
        congr 1
        have e : q ^ (a.2 * b.1) * q ^ ((a + b).2 * c.1) = q ^ (b.2 * c.1) * q ^ (a.2 * (b + c).1) := by
          rw [← zpow_add, ← zpow_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
        have e' := congrArg (Units.val) e
        simp only [Units.val_mul] at e'
        linear_combination (x * y * z) * e'

theorem m_cl (c : k) (g) : ncMul q (Finsupp.single (0,0) c) g = c • g := by
  induction g using Finsupp.induction_linear with
  | zero => simp [m_zr]
  | add a b ha hb => simp [m_ar, ha, hb]
  | single a x =>
    rw [m_ss, Finsupp.smul_single]
    have : ((0,0) : ℤ × ℤ) + a = a := by
      ext <;> simp
    simp [this]

theorem m_cr (c : k) (g) : ncMul q g (Finsupp.single (0,0) c) = c • g := by
  induction g using Finsupp.induction_linear with
  | zero => simp [m_zl]
  | add a b ha hb => simp [m_al, ha, hb]
  | single a x =>
    rw [m_ss, Finsupp.smul_single]
    have : a + ((0,0) : ℤ × ℤ) = a := by
      ext <;> simp
    simp [this, mul_comm]

theorem co_r (f) (a b : ℤ × ℤ) : (ncMul q f (Finsupp.single b 1)) (a + b)
    = ((q ^ (a.2 * b.1) : kˣ) : k) * f a := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [m_zl]
  | add f g hf hg => simp [m_al, hf, hg, mul_add]
  | single c x =>
    rw [m_ss, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : c = a
    · subst h; simp
    · simp [h]

theorem co_l (f) (a b : ℤ × ℤ) : (ncMul q (Finsupp.single b 1) f) (a + b)
    = ((q ^ (b.2 * a.1) : kˣ) : k) * f a := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [m_zr]
  | add f g hf hg => simp [m_ar, hf, hg, mul_add]
  | single c x =>
    rw [m_ss, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : c = a
    · subst h; simp [add_comm]
    · have : ¬ (b + c = a + b) := by
        rw [add_comm a b]; simpa using h
      simp [h, this]

theorem tr (f g) : ncTrace (ncMul q f g) = ncTrace (ncMul q g f) := by
  classical
  unfold ncTrace
  induction f using Finsupp.induction_linear with
  | zero => simp [m_zl, m_zr]
  | add a b ha hb => simp [m_al, m_ar, ha, hb]
  | single a x =>
    induction g using Finsupp.induction_linear with
    | zero => simp [m_zl, m_zr]
    | add b c hb hc => simp [m_al, m_ar, hb, hc]
    | single b y =>
      rw [m_ss, m_ss, add_comm b a, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · have h1 : a.1 + b.1 = 0 := congrArg Prod.fst h
        have h2 : a.2 + b.2 = 0 := congrArg Prod.snd h
        have e1 : b.1 = -a.1 := by omega
        have e2 : b.2 = -a.2 := by omega
        have : a.2 * b.1 = b.2 * a.1 := by rw [e1, e2]; ring
        rw [this]; ring
      · rfl

theorem act_s (u v : kˣ) (a : ℤ × ℤ) (x : k) : ncTorusAct u v (Finsupp.single a x)
    = Finsupp.single a (((u ^ a.1 * v ^ a.2 : kˣ) : k) * x) := by
  unfold ncTorusAct
  rw [Finsupp.sum_single_index]; simp
theorem act_z (u v : kˣ) : ncTorusAct u v 0 = 0 := by simp [ncTorusAct]
theorem act_a (u v : kˣ) (f g) : ncTorusAct u v (f + g) = ncTorusAct u v f + ncTorusAct u v g := by
  unfold ncTorusAct
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a x y; rw [← Finsupp.single_add, mul_add]

theorem act_ap (u v : kˣ) (f) (a : ℤ × ℤ) : ncTorusAct u v f a = ((u ^ a.1 * v ^ a.2 : kˣ) : k) * f a := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp [act_z]
  | add f g hf hg => simp [act_a, hf, hg, mul_add]
  | single c x =>
    rw [act_s, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : c = a
    · subst h; simp
    · simp [h]

theorem act_m (u v : kˣ) (f g) : ncTorusAct u v (ncMul q f g) = ncMul q (ncTorusAct u v f) (ncTorusAct u v g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [m_zl, act_z]
  | add a b ha hb => simp [m_al, act_a, ha, hb]
  | single a x =>
    induction g using Finsupp.induction_linear with
    | zero => simp [m_zr, act_z]
    | add b c hb hc => simp [m_ar, act_a, hb, hc]
    | single b y =>
      simp only [m_ss, act_s]
      congr 1
      have e : u ^ (a+b).1 * v ^ (a+b).2 = (u ^ a.1 * v ^ a.2) * (u ^ b.1 * v ^ b.2) := by
        simp only [Prod.fst_add, Prod.snd_add, zpow_add]; exact mul_mul_mul_comm _ _ _ _
      rw [e]; simp only [Units.val_mul]; ring

theorem single_of (f : (ℤ × ℤ) →₀ k) (h : ∀ a, f a ≠ 0 → a.1 = 0 ∧ a.2 = 0) :
    ∃ c : k, f = c • ncOne := by
  refine ⟨f (0,0), ?_⟩
  unfold ncOne
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  ext a
  classical
  rw [Finsupp.single_apply]
  split_ifs with h0
  · rw [← h0]
  · by_contra hc
    obtain ⟨h1, h2⟩ := h a hc
    exact h0 (Prod.ext h1.symm h2.symm)
end NC

end OMA_H_S

open OMA.S_mo_134675 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_134675.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro k G B _ _ _ _ α H₁ H₂
    refine ⟨fun le b hb h hh => hb h (le hh), fun hn g b hb => ⟨?_, ?_⟩⟩
    · intro h hh
      have hc : g⁻¹ * h * g ∈ H₁ := by
        simpa using hn.conj_mem h hh g⁻¹
      calc α.act h (α.act g b) = α.act (h * g) b := (α.mul_act _ _ _).symm
        _ = α.act (g * (g⁻¹ * h * g)) b := by congr 2; group
        _ = α.act g b := by rw [α.mul_act, hb _ hc]
    · intro h hh
      rw [α.mul_act, hb h hh]
  · intro k G _ _ H
    have mem : ∀ f : (G ⧸ H) → k, (fun x : G => f (x : G ⧸ H)) ∈ fixedSubalgebra (rightTransAction k G H) ⊤ := by
      intro f h _
      funext x
      change f ((x * (h : G) : G) : G ⧸ H) = f (x : G ⧸ H)
      rw [QuotientGroup.mk_mul_of_mem x h.2]
    refine ⟨{ toFun := fun f => ⟨fun x => f (x : G ⧸ H), mem f⟩
              invFun := fun F q => F.val q.out
              left_inv := fun f => funext fun q => congrArg f (QuotientGroup.out_eq' q)
              right_inv := fun F => Subtype.ext (funext fun x => by
                obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H x
                change F.val ((x : G ⧸ H).out) = F.val x
                rw [hh]
                exact congrFun (F.2 h trivial) x)
              map_mul' := fun _ _ => rfl
              map_add' := fun _ _ => rfl
              commutes' := fun _ => rfl }, fun g f x => rfl⟩
  · intro k _
    constructor
    · intro A
      constructor
      · intro h
        have key : ∀ P : Matrix.GeneralLinearGroup (Fin 2) k,
            (P : Matrix (Fin 2) (Fin 2) k) * A = A * (P : Matrix (Fin 2) (Fin 2) k) := by
          intro P
          have := congrArg (· * (P : Matrix (Fin 2) (Fin 2) k)) (h P)
          simpa [Matrix.mul_assoc] using this
        have h1 := key ⟨!![1,1;0,1], !![1,-1;0,1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
        have h2 := key ⟨!![1,0;1,1], !![1,0;-1,1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
        have a := congrFun (congrFun h1 0) 0
        have b := congrFun (congrFun h1 0) 1
        have c := congrFun (congrFun h2 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
        refine ⟨A 0 0, ?_⟩
        have e11 : A 1 1 = A 0 0 := by linear_combination b
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, e11]
      · rintro ⟨c, rfl⟩ P
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
    · intro h2 A
      constructor
      · intro h
        have h1 := h (-1) 1
        have a := congrFun (congrFun h1 0) 1
        have b := congrFun (congrFun h1 1) 0
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul] at a b
        constructor
        · apply h2.mul_right_eq_zero.mp; linear_combination -a
        · apply h2.mul_right_eq_zero.mp; linear_combination -b
      · rintro ⟨a, b⟩ d0 d1
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        fin_cases i <;> fin_cases j <;> simp [a, b, mul_comm]
  · intro σ
    constructor
    · rw [sq]
      exact ckext (by change 0 * 0 + σ * 1 * 1 = σ; ring) (by change (0:ℝ) * 1 + 1 * 0 = 0; ring)
    · intro z w
      change (z.re * w.re + σ * z.im * w.im) ^ 2 - σ * (z.re * w.im + z.im * w.re) ^ 2
        = (z.re ^ 2 - σ * z.im ^ 2) * (w.re ^ 2 - σ * w.im ^ 2)
      ring
  · intro σ h
    have hp : 0 < -σ := by linarith
    exact ⟨ckiso σ (-1) (Real.sqrt (-σ)) (Real.sqrt_pos.2 hp).ne' (by rw [Real.sq_sqrt hp.le]; ring)⟩
  · exact ckinv
  · constructor
    · intro h
      have : (1:ℝ) = 0 := congrArg CK.im h
      exact one_ne_zero this
    · rw [sq]
      exact ckext (by change (0:ℝ) * 0 + 0 * 1 * 1 = 0; ring) (by change (0:ℝ) * 1 + 1 * 0 = 0; ring)
  · intro σ h
    exact ⟨ckiso σ 1 (Real.sqrt σ) (Real.sqrt_pos.2 h).ne' (by rw [Real.sq_sqrt h.le]; ring)⟩
  · exact ⟨ckprod⟩
  · intro z hz
    apply ckprod.injective
    have := congrArg ckprod hz
    rw [map_pow, map_zero] at this
    rw [map_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (show (ckprod z) ^ 2 = 0 from this) |> fun h => h
  · refine ⟨⟨1/2, 1/2⟩, ?_, ?_, ?_⟩
    · rw [sq]
      exact ckext (by change (1/2:ℝ) * (1/2) + 1 * (1/2) * (1/2) = 1/2; norm_num)
        (by change (1/2:ℝ) * (1/2) + (1/2) * (1/2) = 1/2; norm_num)
    · intro h
      have : (1/2:ℝ) = 0 := congrArg CK.re h
      norm_num at this
    · intro h
      have : (1/2:ℝ) = 1 := congrArg CK.re h
      norm_num at this
  · rintro ⟨e⟩
    have hi : CK.iota 0 ^ 2 = 0 := by
      rw [sq]
      exact ckext (by change (0:ℝ) * 0 + 0 * 1 * 1 = 0; ring) (by change (0:ℝ) * 1 + 1 * 0 = 0; ring)
    have hx : e.symm (CK.iota 0) ^ 2 = 0 := by rw [← map_pow, hi, map_zero]
    have hne : e.symm (CK.iota 0) ≠ 0 := by
      intro h
      have h' : CK.iota 0 = 0 := e.symm.injective (by rw [h, map_zero])
      have : (1:ℝ) = 0 := congrArg CK.im h'
      exact one_ne_zero this
    obtain ⟨w, hw⟩ := ckinv _ hne
    apply hne
    calc e.symm (CK.iota 0) = e.symm (CK.iota 0) * (e.symm (CK.iota 0) * w) := by rw [hw, mul_one]
      _ = 0 := by rw [← mul_assoc, ← sq, hx, zero_mul]
  · rintro ⟨e⟩
    let p : CK 1 := ⟨1/2, 1/2⟩
    have hp : p * p = p := ckext (by change (1/2:ℝ) * (1/2) + 1 * (1/2) * (1/2) = 1/2; norm_num)
        (by change (1/2:ℝ) * (1/2) + (1/2) * (1/2) = 1/2; norm_num)
    have hx : e.symm p * e.symm p = e.symm p := by rw [← map_mul, hp]
    have hne : e.symm p ≠ 0 := by
      intro h
      have h' : p = 0 := e.symm.injective (by rw [h, map_zero])
      have : (1/2:ℝ) = 0 := congrArg CK.re h'
      norm_num at this
    obtain ⟨w, hw⟩ := ckinv _ hne
    have h1 : e.symm p = 1 := by
      calc e.symm p = e.symm p * (e.symm p * w) := by rw [hw, mul_one]
        _ = 1 := by rw [← mul_assoc, hx, hw]
    have h' : p = 1 := e.symm.injective (by rw [h1, map_one])
    have : (1/2:ℝ) = 1 := congrArg CK.re h'
    norm_num at this
  · rintro ⟨e⟩
    have hi : CK.iota 0 ^ 2 = 0 := by
      rw [sq]
      exact ckext (by change (0:ℝ) * 0 + 0 * 1 * 1 = 0; ring) (by change (0:ℝ) * 1 + 1 * 0 = 0; ring)
    have hx : (ckprod (e (CK.iota 0))) ^ 2 = 0 := by rw [← map_pow, ← map_pow, hi, map_zero, map_zero]
    have h0 := pow_eq_zero_iff (two_ne_zero) |>.1 hx
    have h' : CK.iota 0 = 0 := e.injective (ckprod.injective (by rw [h0, map_zero, map_zero]))
    have : (1:ℝ) = 0 := congrArg CK.im h'
    exact one_ne_zero this
  · intro k _ q
    have vu : ncMul q ncV ncU = (q : k) • ncMul q ncU ncV := by
      unfold ncU ncV
      rw [m_ss, m_ss, Finsupp.smul_single, add_comm]
      simp
    refine ⟨m_assoc q, fun f => ⟨?_, ?_⟩, vu, ⟨?_, tr q⟩, ?_, ?_⟩
    · unfold ncOne; rw [m_cl, one_smul]
    · unfold ncOne; rw [m_cr, one_smul]
    · simp [ncTrace, ncOne]
    · intro _
      constructor
      · intro h
        rw [h ncV ncU] at vu
        have e : ncMul q ncU ncV = Finsupp.single (1,1) (1:k) := by
          unfold ncU ncV; rw [m_ss]; simp
        rw [e] at vu
        have := congrArg (fun f => f (1,1)) vu
        simp at this
        exact Units.ext this.symm
      · rintro rfl f g
        induction f using Finsupp.induction_linear with
        | zero => simp [m_zl, m_zr]
        | add a b ha hb => simp [m_al, m_ar, ha, hb]
        | single a x =>
          induction g using Finsupp.induction_linear with
          | zero => simp [m_zl, m_zr]
          | add b c hb hc => simp [m_al, m_ar, hb, hc]
          | single b y =>
            rw [m_ss, m_ss, add_comm]
            simp [mul_comm]
    · intro u v
      refine ⟨?_, act_m q u v, fun f => ?_⟩
      · unfold ncOne; rw [act_s]; simp
      · unfold ncTrace; rw [act_ap]; simp
  · intro k _ _ q hq f
    constructor
    · intro h
      apply single_of
      intro a ha
      have key : ∀ n : ℤ, ((q ^ n : kˣ) : k) * f a = f a → n = 0 := by
        intro n hn
        by_contra h0
        apply hq n h0
        apply Units.ext
        exact mul_right_cancel₀ ha (by rw [hn, Units.val_one, one_mul])
      constructor
      · have h1 := co_r q f a (0,1)
        have h2 := co_l q f a (0,1)
        rw [h, h2] at h1
        simp at h1
        exact key _ h1
      · have h1 := co_r q f a (1,0)
        have h2 := co_l q f a (1,0)
        rw [h, h2] at h1
        simp at h1
        exact key _ h1.symm
    · rintro ⟨c, rfl⟩ g
      unfold ncOne
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, m_cl, m_cr]
  · intro f
    constructor
    · intro h
      apply single_of
      intro a ha
      have two : (2:ℝ) ≠ 0 := two_ne_zero
      have key : ∀ n : ℤ, (2:ℝ) ^ n * f a = f a → n = 0 := by
        intro n hn
        have : (2:ℝ) ^ n = (2:ℝ) ^ (0:ℤ) := by
          rw [zpow_zero]
          exact mul_right_cancel₀ ha (by rw [hn, one_mul])
        exact zpow_right_injective₀ (by norm_num) (by norm_num) this
      constructor
      · have := congrArg (fun g => g a) (h (Units.mk0 2 two) 1)
        simp only [act_ap] at this
        simp at this
        exact key _ (by simpa [ha] using this)
      · have := congrArg (fun g => g a) (h 1 (Units.mk0 2 two))
        simp only [act_ap] at this
        simp at this
        exact key _ (by simpa [ha] using this)
    · rintro ⟨c, rfl⟩ u v
      unfold ncOne
      rw [Finsupp.smul_single, act_s]
      simp
