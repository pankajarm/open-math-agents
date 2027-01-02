import OMAStatements.S_mo_270375_c2
import Mathlib

namespace Y3_270375
open Matrix OMA.S_mo_270375_c2

lemma neg_ne : (-1 : Circle) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z:ℂ).re) h
  norm_num at this

lemma pm_inv {z : Circle} (h : z = 1 ∨ z = -1) : z⁻¹ = z := by rcases h with rfl | rfl <;> simp

lemma units2 (s : ℤˣ) : s = 1 ∨ s = -1 := Int.units_eq_one_or s

lemma act_pm {G : Type} [Group G] (χ : G →* ℤˣ) (x : G) {z : Circle} (h : z = 1 ∨ z = -1) :
    act χ x z = z := by
  unfold act
  rcases units2 (χ x) with e | e <;> rw [e] <;> simp [pm_inv h]

lemma act_one {G : Type} [Group G] (χ : G →* ℤˣ) {x : G} (h : χ x = 1) (z : Circle) : act χ x z = z := by
  simp [act, h]
lemma act_neg {G : Type} [Group G] (χ : G →* ℤˣ) {x : G} (h : χ x = -1) (z : Circle) : act χ x z = z⁻¹ := by
  simp [act, h]

lemma kpm (s t) : kappa s t = 1 ∨ kappa s t = -1 := by unfold kappa; split_ifs <;> simp

lemma kco (x y z : ℤˣ) : kappa x y * kappa (x * y) z = kappa y z * kappa x (y * z) := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  have h' : (1 : ℤˣ) ≠ -1 := by decide
  rcases units2 x with rfl | rfl <;> rcases units2 y with rfl | rfl <;> rcases units2 z with rfl | rfl <;>
    simp [kappa, h']

lemma parta1 : IsCocycle (MonoidHom.id ℤˣ) kappa := by
  intro x y z
  rw [act_pm _ _ (kpm _ _), kco]

lemma parta2 : ¬ Cohomologous (MonoidHom.id ℤˣ) (fun _ _ => 1) kappa := by
  rintro ⟨β, h⟩
  have h' : (1 : ℤˣ) ≠ -1 := by decide
  have h1 := h 1 1
  have h2 := h (-1) (-1)
  rw [act_one _ (by rfl)] at h1
  rw [act_neg _ (by rfl)] at h2
  simp [kappa, h'] at h1 h2
  rw [← h1] at h2
  exact neg_ne (by simpa using h2)

lemma sq1 {z : Circle} (h : z * z = 1) : z = 1 ∨ z = -1 := by
  have h1 : (z:ℂ) * z = 1 := by exact_mod_cast congrArg (fun w : Circle => (w:ℂ)) h
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · left; ext; simpa using h2
  · right; ext; simpa using h2

lemma parta3 (ω : ℤˣ → ℤˣ → Circle) (h : IsCocycle (MonoidHom.id ℤˣ) ω) :
    Cohomologous (MonoidHom.id ℤˣ) ω (fun _ _ => 1) ∨ Cohomologous (MonoidHom.id ℤˣ) ω kappa := by
  have h' : (1 : ℤˣ) ≠ -1 := by decide
  have a1 := h 1 1 (-1)
  have a2 := h (-1) 1 1
  have a3 := h (-1) (-1) (-1)
  rw [act_one _ (by rfl)] at a1
  rw [act_neg _ (by rfl)] at a2 a3
  simp only [one_mul, mul_one, neg_mul_neg] at a1 a2 a3
  have b1 : ω 1 (-1) = ω 1 1 := (mul_right_cancel a1).symm
  have b2 : ω (-1) 1 = (ω 1 1)⁻¹ := mul_right_cancel a2
  rw [b1, b2] at a3
  have b3 : (ω (-1) (-1) * ω 1 1) * (ω (-1) (-1) * ω 1 1) = 1 := by
    nth_rewrite 1 [a3]
    rw [← mul_inv, inv_mul_cancel]
  have hb : ∀ s : ℤˣ, s = 1 ∨ s = -1 := units2
  rcases sq1 b3 with e | e
  · left
    refine ⟨fun s => if s = 1 then (ω 1 1)⁻¹ else 1, fun x y => ?_⟩
    rcases hb x with rfl | rfl <;> rcases hb y with rfl | rfl <;>
      simp [act, b1, b2, e, h'.symm]
  · right
    refine ⟨fun s => if s = 1 then (ω 1 1)⁻¹ else 1, fun x y => ?_⟩
    rcases hb x with rfl | rfl <;> rcases hb y with rfl | rfl <;>
      simp [act, b1, b2, e, h'.symm, kappa, h']

/-! ### Lifting rotations -/

def Lift (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ v, U * pauli v = pauli (g *ᵥ v) * U

lemma lift_mul {g h : Matrix (Fin 3) (Fin 3) ℝ} (hg : Lift g) (hh : Lift h) : Lift (g * h) := by
  obtain ⟨U, hU, h1⟩ := hg
  obtain ⟨W, hW, h2⟩ := hh
  refine ⟨U * W, mul_mem hU hW, fun v => ?_⟩
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mulVec_mulVec]

lemma lift_quat (g : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : ℝ) (hn : a^2+b^2+c^2+d^2 = 1)
    (h00 : g 0 0 = a^2+b^2-c^2-d^2) (h01 : g 0 1 = 2*(b*c-a*d)) (h02 : g 0 2 = 2*(b*d+a*c))
    (h10 : g 1 0 = 2*(b*c+a*d)) (h11 : g 1 1 = a^2-b^2+c^2-d^2) (h12 : g 1 2 = 2*(c*d-a*b))
    (h20 : g 2 0 = 2*(b*d-a*c)) (h21 : g 2 1 = 2*(c*d+a*b)) (h22 : g 2 2 = a^2-b^2-c^2+d^2) :
    Lift g := by
  refine ⟨!![⟨a,-d⟩, ⟨-c,-b⟩; ⟨c,-b⟩, ⟨a,d⟩], ?_, fun v => ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> linarith
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp <;> linarith
  · have e : ∀ i, (g *ᵥ v) i = g i 0 * v 0 + g i 1 * v 1 + g i 2 * v 2 := by
      intro i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [pow_two] at hn h00 h11 h22
    rw [← one_smul ℂ (_ * pauli v), ← Complex.ofReal_one, ← hn]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, e, h00, h01, h02, h10, h11, h12, h20, h21, h22] <;> ring

structure Ort (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  r : g * gᵀ = 1
  c : gᵀ * g = 1
  d : g.det = 1

lemma ort_of (g : SO3) : Ort g.1 := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 g.2
  exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).1 h.1, (Matrix.mem_orthogonalGroup_iff' _ _).1 h.1, h.2⟩

lemma cof {g : Matrix (Fin 3) (Fin 3) ℝ} (h : Ort g) : g.adjugate = gᵀ := by
  have h1 := Matrix.adjugate_mul g
  rw [h.d, one_smul] at h1
  calc g.adjugate = g.adjugate * (g * gᵀ) := by rw [h.r, Matrix.mul_one]
    _ = gᵀ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma alg {x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ}
    (R00 : x00*x00+x01*x01+x02*x02 = 1) (R11 : x10*x10+x11*x11+x12*x12 = 1) (R22 : x20*x20+x21*x21+x22*x22 = 1)
    (R01 : x00*x10+x01*x11+x02*x12 = 0) (R02 : x00*x20+x01*x21+x02*x22 = 0) (R12 : x10*x20+x11*x21+x12*x22 = 0)
    (C00 : x00*x00+x10*x10+x20*x20 = 1) (C11 : x01*x01+x11*x11+x21*x21 = 1) (C22 : x02*x02+x12*x12+x22*x22 = 1)
    (C01 : x00*x01+x10*x11+x20*x21 = 0) (C02 : x00*x02+x10*x12+x20*x22 = 0) (C12 : x01*x02+x11*x12+x21*x22 = 0)
    (K00 : x00 = x11*x22-x12*x21) (K11 : x11 = x00*x22-x02*x20) (K22 : x22 = x00*x11-x01*x10)
    (K01 : x01 = x12*x20-x10*x22) (K10 : x10 = x02*x21-x01*x22) (K02 : x02 = x10*x21-x11*x20)
    (K20 : x20 = x01*x12-x02*x11) (K12 : x12 = x01*x20-x00*x21) (K21 : x21 = x02*x10-x00*x12) :
    (1+x00+x11+x22)*(1+x00-x11-x22) = (x21-x12)*(x21-x12) ∧
    (1+x00+x11+x22)*(1-x00+x11-x22) = (x02-x20)*(x02-x20) ∧
    (1+x00+x11+x22)*(1-x00-x11+x22) = (x10-x01)*(x10-x01) ∧
    (1+x00+x11+x22)*(x01+x10) = (x21-x12)*(x02-x20) ∧
    (1+x00+x11+x22)*(x02+x20) = (x21-x12)*(x10-x01) ∧
    (1+x00+x11+x22)*(x12+x21) = (x02-x20)*(x10-x01) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination 2*K00 + C00 - R11 - R22
  · linear_combination 2*K11 + C11 - R00 - R22
  · linear_combination 2*K22 + C22 - R00 - R11
  · linear_combination K01 + K10 + C01 + R01
  · linear_combination K02 + K20 + C02 + R02
  · linear_combination K12 + K21 + C12 + R12

lemma ent {g : Matrix (Fin 3) (Fin 3) ℝ} (h : Ort g) :
    (1+g 0 0+g 1 1+g 2 2)*(1+g 0 0-g 1 1-g 2 2) = (g 2 1-g 1 2)*(g 2 1-g 1 2) ∧
    (1+g 0 0+g 1 1+g 2 2)*(1-g 0 0+g 1 1-g 2 2) = (g 0 2-g 2 0)*(g 0 2-g 2 0) ∧
    (1+g 0 0+g 1 1+g 2 2)*(1-g 0 0-g 1 1+g 2 2) = (g 1 0-g 0 1)*(g 1 0-g 0 1) ∧
    (1+g 0 0+g 1 1+g 2 2)*(g 0 1+g 1 0) = (g 2 1-g 1 2)*(g 0 2-g 2 0) ∧
    (1+g 0 0+g 1 1+g 2 2)*(g 0 2+g 2 0) = (g 2 1-g 1 2)*(g 1 0-g 0 1) ∧
    (1+g 0 0+g 1 1+g 2 2)*(g 1 2+g 2 1) = (g 0 2-g 2 0)*(g 1 0-g 0 1) := by
  have R : ∀ i j, g i 0 * g j 0 + g i 1 * g j 1 + g i 2 * g j 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j; rw [← h.r]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have C : ∀ i j, g 0 i * g 0 j + g 1 i * g 1 j + g 2 i * g 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j; rw [← h.c]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have K : ∀ i j, g i j = g.adjugate j i := by intro i j; rw [cof h]; rfl
  rw [Matrix.adjugate_fin_three] at K
  apply alg
  · simpa using R 0 0
  · simpa using R 1 1
  · simpa using R 2 2
  · simpa using R 0 1
  · simpa using R 0 2
  · simpa using R 1 2
  · simpa using C 0 0
  · simpa using C 1 1
  · simpa using C 2 2
  · simpa using C 0 1
  · simpa using C 0 2
  · simpa using C 1 2
  · exact (K 0 0).trans (by simp)
  · exact (K 1 1).trans (by simp)
  · exact (K 2 2).trans (by simp)
  · exact (K 0 1).trans (by simp; ring)
  · exact (K 1 0).trans (by simp; ring)
  · exact (K 0 2).trans (by simp)
  · exact (K 2 0).trans (by simp)
  · exact (K 1 2).trans (by simp; ring)
  · exact (K 2 1).trans (by simp; ring)

lemma lift_gen {g : Matrix (Fin 3) (Fin 3) ℝ} (h : Ort g) (ht : 0 < 1 + g 0 0 + g 1 1 + g 2 2) : Lift g := by
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ := ent h
  set t := 1 + g 0 0 + g 1 1 + g 2 2 with htd
  obtain ⟨s, hs, hst⟩ : ∃ s : ℝ, 0 < s ∧ s * s = t := ⟨Real.sqrt t, Real.sqrt_pos.2 ht, Real.mul_self_sqrt ht.le⟩
  have pr : ∀ B C D : ℝ, t * D = B * C → (B/(2*s)) * (C/(2*s)) = D/4 := by
    intro B C D hD
    rw [div_mul_div_comm, ← hD, div_eq_div_iff (by positivity) (by norm_num), ← hst]; ring
  have pa : ∀ B : ℝ, (s/2) * (B/(2*s)) = B/4 := by intro B; field_simp; ring
  have b2 := pr _ _ _ I1; have c2 := pr _ _ _ I2; have d2 := pr _ _ _ I3
  have bc := pr _ _ _ I4; have bd := pr _ _ _ I5; have cd := pr _ _ _ I6
  have ab := pa (g 2 1 - g 1 2); have ac := pa (g 0 2 - g 2 0); have ad := pa (g 1 0 - g 0 1)
  have a2 : (s/2)*(s/2) = t/4 := by rw [← hst]; ring
  apply lift_quat g (s/2) ((g 2 1 - g 1 2)/(2*s)) ((g 0 2 - g 2 0)/(2*s)) ((g 1 0 - g 0 1)/(2*s)) <;>
    simp only [sq, a2, b2, c2, d2, bc, bd, cd, ab, ac, ad] <;> linarith

def dz : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,0;0,-1,0;0,0,1]
def dx : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;0,-1,0;0,0,-1]
def dy : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,0;0,1,0;0,0,-1]

lemma ort_mul {g h : Matrix (Fin 3) (Fin 3) ℝ} (hg : Ort g) (hh : Ort h) : Ort (g * h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h, hh.r, Matrix.one_mul, hg.r]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg.c, Matrix.one_mul, hh.c]
  · rw [Matrix.det_mul, hg.d, hh.d, one_mul]

lemma ort_diag (D : Matrix (Fin 3) (Fin 3) ℝ) (h : D = dx ∨ D = dy ∨ D = dz) : Ort D := by
  rcases h with rfl | rfl | rfl <;> constructor <;>
    first
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [dx, dy, dz, Matrix.mul_apply, Fin.sum_univ_three])
    | simp [dx, dy, dz, Matrix.det_fin_three]

lemma diag_sq (D : Matrix (Fin 3) (Fin 3) ℝ) (h : D = dx ∨ D = dy ∨ D = dz) : D * D = 1 := by
  have h1 := (ort_diag D h).r
  have h2 : Dᵀ = D := by
    rcases h with rfl | rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [dx, dy, dz]
  rwa [h2] at h1

lemma lift_diag (D : Matrix (Fin 3) (Fin 3) ℝ) (h : D = dx ∨ D = dy ∨ D = dz) : Lift D := by
  rcases h with rfl | rfl | rfl
  · apply lift_quat dx 0 1 0 0 <;> simp [dx]
  · apply lift_quat dy 0 0 1 0 <;> simp [dy]
  · apply lift_quat dz 0 0 0 1 <;> simp [dz]

lemma lift_all {g : Matrix (Fin 3) (Fin 3) ℝ} (h : Ort g) : Lift g := by
  have red : ∀ D, (D = dx ∨ D = dy ∨ D = dz) → 0 < 1 + (g*D) 0 0 + (g*D) 1 1 + (g*D) 2 2 → Lift g := by
    intro D hD hp
    have := lift_mul (lift_gen (ort_mul h (ort_diag D hD)) hp) (lift_diag D hD)
    rwa [Matrix.mul_assoc, diag_sq D hD, Matrix.mul_one] at this
  by_cases h0 : 0 < 1 + g 0 0 + g 1 1 + g 2 2
  · exact lift_gen h h0
  by_cases h1 : 0 < 1 + g 0 0 - g 1 1 - g 2 2
  · exact red dx (by simp) (by simp [dx, Matrix.mul_apply, Fin.sum_univ_three]; linarith)
  by_cases h2 : 0 < 1 - g 0 0 + g 1 1 - g 2 2
  · exact red dy (by simp) (by simp [dy, Matrix.mul_apply, Fin.sum_univ_three]; linarith)
  · exact red dz (by simp) (by simp [dz, Matrix.mul_apply, Fin.sum_univ_three]; linarith)

/-! ### The spin cocycle -/

lemma schur {M : Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ v, M * pauli v = pauli v * M) : M = M 0 0 • 1 := by
  have h1 := h ![0,0,1]
  have h2 := h ![1,0,0]
  have a := congrFun (congrFun h1 0) 1
  have b := congrFun (congrFun h1 1) 0
  have c := congrFun (congrFun h2 0) 1
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at a b c
  have a' : M 0 1 = 0 := by linear_combination (-(1:ℂ)/2)*a
  have b' : M 1 0 = 0 := by linear_combination ((1:ℂ)/2)*b
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a', b', c]

lemma pm_of {U V W : Matrix.specialUnitaryGroup (Fin 2) ℂ} {g h : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : ∀ v, U.1 * pauli v = pauli (g *ᵥ v) * U.1) (hV : ∀ v, V.1 * pauli v = pauli (h *ᵥ v) * V.1)
    (hW : ∀ v, W.1 * pauli v = pauli ((g * h) *ᵥ v) * W.1) :
    U.1 * V.1 = W.1 ∨ U.1 * V.1 = -W.1 := by
  have w1 : (W⁻¹).1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
  have w2 : W.1 * (W⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
  have hc : ∀ v, ((W⁻¹).1 * (U.1 * V.1)) * pauli v = pauli v * ((W⁻¹).1 * (U.1 * V.1)) := by
    intro v
    have e1 : (U.1 * V.1) * pauli v = pauli ((g*h) *ᵥ v) * (U.1 * V.1) := by
      rw [Matrix.mul_assoc, hV, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have e2 : (W⁻¹).1 * pauli ((g*h) *ᵥ v) = pauli v * (W⁻¹).1 := by
      calc (W⁻¹).1 * pauli ((g*h) *ᵥ v) = (W⁻¹).1 * (pauli ((g*h) *ᵥ v) * W.1) * (W⁻¹).1 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, w2, Matrix.mul_one]
        _ = _ := by rw [← hW, ← Matrix.mul_assoc, w1, Matrix.one_mul]
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]
  have hs := schur hc
  set c := ((W⁻¹).1 * (U.1 * V.1)) 0 0 with hcd
  have hd : c * c = 1 := by
    have d1 := congrArg Matrix.det hs
    have du : ∀ X : Matrix.specialUnitaryGroup (Fin 2) ℂ, X.1.det = 1 := fun X =>
      (Matrix.mem_specialUnitaryGroup_iff.1 X.2).2
    rw [Matrix.det_mul, Matrix.det_mul, du, du, du, Matrix.det_smul, Matrix.det_one] at d1
    simp at d1
    linear_combination -d1
  have e : U.1 * V.1 = c • W.1 := by
    calc U.1 * V.1 = W.1 * ((W⁻¹).1 * (U.1 * V.1)) := by rw [← Matrix.mul_assoc, w2, Matrix.one_mul]
      _ = _ := by rw [hs]; simp
  rcases mul_self_eq_one_iff.1 hd with h1 | h1
  · left; rw [e, h1, one_smul]
  · right; rw [e, h1, neg_one_smul]

lemma su_ne (W : Matrix.specialUnitaryGroup (Fin 2) ℂ) {a b : ℂ} (h : a • W.1 = b • W.1) : a = b := by
  have w2 : W.1 * (W⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
  have := congrArg (fun M => (M * (W⁻¹).1) 0 0) h
  simpa [w2] using this

noncomputable def rho (g : SO3) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨(lift_all (ort_of g)).choose, (lift_all (ort_of g)).choose_spec.1⟩

lemma rho_cov (g : SO3) (v) : (rho g).1 * pauli v = pauli (g.1 *ᵥ v) * (rho g).1 :=
  (lift_all (ort_of g)).choose_spec.2 v

open Classical in
noncomputable def eps (g h : SO3) : Circle := if (rho g).1 * (rho h).1 = (rho (g * h)).1 then 1 else -1

lemma eps_pm (g h) : eps g h = 1 ∨ eps g h = -1 := by unfold eps; split_ifs <;> simp

lemma eps_mul (g h : SO3) : (rho g).1 * (rho h).1 = (eps g h : ℂ) • (rho (g * h)).1 := by
  rcases pm_of (rho_cov g) (rho_cov h) (rho_cov (g * h)) with e | e
  · unfold eps; rw [if_pos e, e]; simp
  · by_cases e' : (rho g).1 * (rho h).1 = (rho (g * h)).1
    · unfold eps; rw [if_pos e', e']; simp
    · unfold eps; rw [if_neg e', e]; simp

lemma eps_co (x y z : SO3) : eps x y * eps (x * y) z = eps y z * eps x (y * z) := by
  ext
  rw [Circle.coe_mul, Circle.coe_mul]
  apply su_ne (rho (x * y * z))
  have a : ((rho x).1 * (rho y).1) * (rho z).1 = ((eps x y : ℂ) * eps (x*y) z) • (rho (x * y * z)).1 := by
    rw [eps_mul, Matrix.smul_mul, eps_mul, smul_smul]
  have b : (rho x).1 * ((rho y).1 * (rho z).1) = ((eps y z : ℂ) * eps x (y*z)) • (rho (x * y * z)).1 := by
    rw [eps_mul, Matrix.mul_smul, eps_mul, smul_smul, mul_assoc x y z]
  rw [← a, ← b, Matrix.mul_assoc]

def mk (D : Matrix (Fin 3) (Fin 3) ℝ) (h : Ort D) : SO3 :=
  ⟨D, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h.r, h.d⟩⟩

def gz : SO3 := mk dz (ort_diag _ (by simp))
def gx : SO3 := mk dx (ort_diag _ (by simp))

lemma comm_zx : gz * gx = gx * gz := by
  apply Subtype.ext
  change dz * dx = dx * dz
  ext i j; fin_cases i <;> fin_cases j <;> simp [dx, dz, Matrix.mul_apply, Fin.sum_univ_three]

lemma anti : (rho gz).1 * (rho gx).1 = - ((rho gx).1 * (rho gz).1) := by
  have z1 := rho_cov gz ![0,0,1]
  have z2 := rho_cov gz ![1,0,0]
  have x1 := rho_cov gx ![0,0,1]
  have x2 := rho_cov gx ![1,0,0]
  have e1 : gz.1 *ᵥ ![0,0,1] = ![0,0,1] := by
    change dz *ᵥ _ = _; ext i; fin_cases i <;> simp [dz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e2 : gz.1 *ᵥ ![1,0,0] = ![-1,0,0] := by
    change dz *ᵥ _ = _; ext i; fin_cases i <;> simp [dz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e3 : gx.1 *ᵥ ![0,0,1] = ![0,0,-1] := by
    change dx *ᵥ _ = _; ext i; fin_cases i <;> simp [dx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e4 : gx.1 *ᵥ ![1,0,0] = ![1,0,0] := by
    change dx *ᵥ _ = _; ext i; fin_cases i <;> simp [dx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [e1] at z1; rw [e2] at z2; rw [e3] at x1; rw [e4] at x2
  generalize (rho gz).1 = M at *
  generalize (rho gx).1 = K at *
  have a1 := congrFun (congrFun z1 0) 1
  have a2 := congrFun (congrFun z1 1) 0
  have a3 := congrFun (congrFun z2 0) 1
  have b1 := congrFun (congrFun x1 0) 0
  have b2 := congrFun (congrFun x1 1) 1
  have b3 := congrFun (congrFun x2 0) 0
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3 b1 b2 b3
  have m01 : M 0 1 = 0 := by linear_combination (-(1:ℂ)/2)*a1
  have m10 : M 1 0 = 0 := by linear_combination ((1:ℂ)/2)*a2
  have k00 : K 0 0 = 0 := by linear_combination ((1:ℂ)/2)*b1
  have k11 : K 1 1 = 0 := by linear_combination (-(1:ℂ)/2)*b2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, m01, m10, k00, k11, a3, b3] <;> ring

lemma eps_anti : eps gz gx = - eps gx gz := by
  ext
  rw [Circle.coe_neg]
  apply su_ne (rho (gz * gx))
  rw [← eps_mul, anti, eps_mul, neg_smul, comm_zx]

lemma nz {z : Circle} (h : z = -z) : False := by
  have := congrArg (fun w => z⁻¹ * w) h
  simp at this
  exact neg_ne this.symm

lemma spin_nt : ¬ Cohomologous (1 : SO3 →* ℤˣ) (fun _ _ => 1) eps := by
  rintro ⟨β, h⟩
  have h1 := h gz gx
  have h2 := h gx gz
  rw [act_one _ (by rfl)] at h1 h2
  rw [eps_anti, h2, comm_zx, mul_comm (β gz)] at h1
  exact nz h1.symm

lemma pow_pm {z : Circle} (h : z = 1 ∨ z = -1) (i : Fin 2) : z ^ (i:ℕ) = 1 ∨ z ^ (i:ℕ) = -1 := by
  fin_cases i <;> simp [h]

lemma mul_pm {z w : Circle} (h : z = 1 ∨ z = -1) (h' : w = 1 ∨ w = -1) : z * w = 1 ∨ z * w = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

noncomputable def Om (i j : Fin 2) (x y : SO3 × ℤˣ) : Circle := eps x.1 y.1 ^ (i : ℕ) * kappa x.2 y.2 ^ (j : ℕ)

lemma Om_co (i j) : IsCocycle (MonoidHom.snd SO3 ℤˣ) (Om i j) := by
  intro x y z
  have hp : Om i j y z = 1 ∨ Om i j y z = -1 := mul_pm (pow_pm (eps_pm _ _) i) (pow_pm (kpm _ _) j)
  rw [act_pm _ _ hp]
  simp only [Om, Prod.fst_mul, Prod.snd_mul]
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, eps_co, kco, mul_pow, mul_pow, mul_mul_mul_comm]

lemma Om_inj (i j i' j' : Fin 2) (h : Cohomologous (MonoidHom.snd SO3 ℤˣ) (Om i j) (Om i' j')) : i = i' ∧ j = j' := by
  obtain ⟨β, h⟩ := h
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have h1 := h (gz, 1) (gx, 1)
  have h2 := h (gx, 1) (gz, 1)
  rw [act_one _ (by rfl)] at h1 h2
  have hi : i = i' := by
    have cz : ((gz, 1) : SO3 × ℤˣ) * (gx, 1) = (gx, 1) * (gz, 1) := by
      rw [Prod.mk_mul_mk, Prod.mk_mul_mk, comm_zx]
    rw [cz, mul_comm (β (gz,1))] at h1
    generalize β (gx, 1) * β (gz, 1) * (β ((gx, 1) * (gz, 1)))⁻¹ = b at h1 h2
    simp only [Om, kappa, hne, false_and, if_false, one_pow, mul_one, eps_anti] at h1 h2
    have e0 := eps_pm gx gz
    generalize eps gx gz = e at *
    fin_cases i <;> fin_cases i' <;> simp at h1 h2 ⊢
    · exact nz (h2.trans h1.symm)
    · rw [← h2] at h1
      first
      | exact neg_ne h1.symm
      | exact neg_ne h1
  subst hi
  refine ⟨rfl, ?_⟩
  have h3 := h (1, 1) (1, 1)
  have h4 := h (1, -1) (1, -1)
  rw [act_one _ (by rfl)] at h3
  rw [act_neg _ (by rfl)] at h4
  simp only [Om, kappa, hne, false_and, if_false, one_pow, mul_one, Prod.mk_mul_mk, neg_mul_neg, and_self, if_true] at h3 h4
  have hb : β (1, 1) = 1 := by simpa using h3
  rw [hb] at h4
  simp only [mul_inv_cancel, inv_one, mul_one] at h4
  have h5 := mul_left_cancel h4
  fin_cases j <;> fin_cases j' <;> simp at h5 ⊢
  · exact neg_ne h5
  · exact neg_ne h5.symm

end Y3_270375

open Y3_270375 in
theorem OMA.solution : type_of% @OMA.S_mo_270375_c2.main := by
  refine ⟨⟨parta1, parta2, parta3⟩, rho, eps, rho_cov, eps_mul, eps_pm, ?_, spin_nt, Om_co, Om_inj⟩
  intro x y z
  rw [act_pm _ _ (eps_pm _ _), eps_co]
