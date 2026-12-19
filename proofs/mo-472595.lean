import OMAStatements.S_mo_472595
import Mathlib

namespace OMA.W3005.G

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_472595

variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def InK (C : ℝ) (A : Mat d) : Prop :=
  Aᵀ = A ∧ ∀ y : Vec d, C⁻¹ * energy y ≤ quad A y ∧ quad A y ≤ C * energy y

theorem energy_nonneg (y : Vec d) : 0 ≤ energy y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_eq (y : Vec d) : energy y = y ⬝ᵥ y := by
  simp [energy, dotProduct, sq]

theorem energy_pos {y : Vec d} (hy : y ≠ 0) : 0 < energy y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hy (funext h)
  calc (0 : ℝ) < y i ^ 2 := by positivity
    _ ≤ energy y := Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)

theorem sum_abs_sq (y : Vec d) : (∑ i, |y i|) ^ 2 ≤ d * energy y := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |y i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
  exact this

theorem cs (u v : Vec d) : (u ⬝ᵥ v) ^ 2 ≤ energy u * energy v := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [energy, dotProduct] using this

theorem energy_add_le (u v : Vec d) : energy (u + v) ≤ 2 * energy u + 2 * energy v := by
  simp only [energy, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u i - v i)]

theorem energy_sub_le (u v : Vec d) : energy (u - v) ≤ 2 * energy u + 2 * energy v := by
  simp only [energy, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u i + v i)]

theorem quad_add_sub (A : Mat d) (hA : Aᵀ = A) (u v : Vec d) :
    quad A (u + v) - quad A (u - v) = 4 * (u ⬝ᵥ (A *ᵥ v)) := by
  have e : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  simp only [quad, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, e]
  ring

theorem bil_bound {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) (u v : Vec d) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ C * (energy u + energy v) := by
  have h4 := quad_add_sub A hA.1 u v
  have a1 := (hA.2 (u + v)).2
  have a2 := (hA.2 (u - v)).1
  have a3 := (hA.2 (u + v)).1
  have a4 := (hA.2 (u - v)).2
  have b1 := energy_add_le u v
  have b2 := energy_sub_le u v
  have c1 : 0 ≤ C⁻¹ * energy (u - v) := mul_nonneg (inv_nonneg.2 hC.le) (energy_nonneg _)
  have c2 : 0 ≤ C⁻¹ * energy (u + v) := mul_nonneg (inv_nonneg.2 hC.le) (energy_nonneg _)
  have e1 := energy_nonneg u
  have e2 := energy_nonneg v
  rw [abs_le]
  constructor <;> nlinarith

theorem entry_bound {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) (i j : Fin d) :
    |A i j| ≤ 2 * C := by
  have := bil_bound hC hA (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single, single_dotProduct] at this
  have e : ∀ k : Fin d, energy (Pi.single k (1 : ℝ) : Vec d) = 1 := by
    intro k
    simp only [energy]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [e] at this
  have h2 : |A i j| ≤ C * (1 + 1) := by
    convert this using 2
    simp [Matrix.col]
  linarith

theorem InK.posDef {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [isHermitian_iff_isSymm]
    exact hA.1
  · intro x hx
    have h1 := (hA.2 x).1
    have h2 : 0 < C⁻¹ * energy x := mul_pos (inv_pos.2 hC) (energy_pos hx)
    simp only [star_trivial]
    exact lt_of_lt_of_le h2 h1

theorem InK.det_pos {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) : 0 < A.det :=
  (hA.posDef hC).det_pos

theorem InK.isUnit {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) : IsUnit A.det :=
  (hA.det_pos hC).ne'.isUnit

theorem quad_entry_bound {R : ℝ} (hR : 0 ≤ R) {M : Mat d} (hM : ∀ i j, |M i j| ≤ R)
    (z : Vec d) : |quad M z| ≤ R * d * energy z := by
  calc |quad M z| = |∑ i, z i * ∑ j, M i j * z j| := by simp [quad, dotProduct, mulVec]
    _ ≤ ∑ i, |z i| * ∑ j, R * |z j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    _ = R * (∑ i, |z i|) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ R * (d * energy z) := mul_le_mul_of_nonneg_left (sum_abs_sq z) hR
    _ = R * d * energy z := by ring

theorem mulVec_abs_le {R : ℝ} {M : Mat d} (hM : ∀ i j, |M i j| ≤ R) (w : Vec d) (i : Fin d) :
    |(M *ᵥ w) i| ≤ R * ∑ j, |w j| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)

theorem energy_mulVec_le {R : ℝ} {M : Mat d} (hM : ∀ i j, |M i j| ≤ R) (w : Vec d) :
    energy (M *ᵥ w) ≤ d * d * R ^ 2 * energy w := by
  calc energy (M *ᵥ w) = ∑ i, ((M *ᵥ w) i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin d, R ^ 2 * (d * energy w) := Finset.sum_le_sum fun i _ => by
        have h2 : ((M *ᵥ w) i) ^ 2 ≤ (R * ∑ j, |w j|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (mulVec_abs_le hM w i) 2
        calc ((M *ᵥ w) i) ^ 2 ≤ (R * ∑ j, |w j|) ^ 2 := h2
          _ = R ^ 2 * (∑ j, |w j|) ^ 2 := by ring
          _ ≤ R ^ 2 * (d * energy w) := mul_le_mul_of_nonneg_left (sum_abs_sq w) (sq_nonneg R)
    _ = d * d * R ^ 2 * energy w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

noncomputable def Cinv (d : ℕ) (C : ℝ) : ℝ := C + 4 * d ^ 2 * C ^ 3

theorem Cinv_pos {C : ℝ} (hC : 0 < C) : 0 < Cinv d C := by
  unfold Cinv
  positivity

theorem inv_InK (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) :
    InK (Cinv d C) A⁻¹ := by
  have hu := hA.isUnit hC
  refine ⟨by rw [transpose_nonsing_inv, hA.1], fun z => ?_⟩
  set w := A⁻¹ *ᵥ z with hw
  have hz : A *ᵥ w = z := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hq : quad A⁻¹ z = quad A w := by
    show z ⬝ᵥ (A⁻¹ *ᵥ z) = w ⬝ᵥ (A *ᵥ w)
    rw [hz, ← hw, dotProduct_comm]
  rw [hq]
  have hl := (hA.2 w).1
  have hup := (hA.2 w).2
  have hE : energy z ≤ d * d * (2 * C) ^ 2 * energy w := by
    rw [← hz]
    exact energy_mulVec_le (entry_bound hC hA) w
  have ew := energy_nonneg w
  have ez := energy_nonneg z
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC' := Cinv_pos (d := d) hC
  constructor
  · rw [inv_mul_le_iff₀ hC']
    have : C * (C⁻¹ * energy w) = energy w := by field_simp
    have h3 : energy z ≤ Cinv d C * (C⁻¹ * energy w) := by
      unfold Cinv
      have : (C + 4 * d ^ 2 * C ^ 3) * (C⁻¹ * energy w) =
          energy w + 4 * d ^ 2 * C ^ 2 * energy w := by
        field_simp
      rw [this]
      nlinarith
    calc energy z ≤ Cinv d C * (C⁻¹ * energy w) := h3
      _ ≤ Cinv d C * quad A w := mul_le_mul_of_nonneg_left hl hC'.le
  · have hcs := cs w z
    have hwz : quad A w = w ⬝ᵥ z := by rw [quad, hz]
    rw [← hwz] at hcs
    have h1 : energy w ≤ C * quad A w := by
      have := mul_le_mul_of_nonneg_left hl hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    have hq0 : 0 ≤ quad A w := le_trans (mul_nonneg (inv_nonneg.2 hC.le) ew) hl
    have h2 : quad A w ≤ C * energy z := by
      by_contra hcon
      push Not at hcon
      have : quad A w ^ 2 ≤ C * quad A w * energy z := by
        calc quad A w ^ 2 ≤ energy w * energy z := hcs
          _ ≤ C * quad A w * energy z := mul_le_mul_of_nonneg_right h1 ez
      have hqpos : 0 < quad A w := lt_of_le_of_lt (mul_nonneg hC.le ez) hcon
      have h5 := mul_lt_mul_of_pos_left hcon hqpos
      nlinarith
    have : C ≤ Cinv d C := by
      unfold Cinv
      have : 0 ≤ 4 * (d : ℝ) ^ 2 * C ^ 3 := by positivity
      linarith
    nlinarith

theorem mat_inv_sub {A B : Mat d} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [mul_sub, sub_mul, Matrix.mul_assoc A⁻¹ B, mul_nonsing_inv _ hB, Matrix.mul_one,
    nonsing_inv_mul _ hA, Matrix.one_mul]

theorem mul_entry_le {X Y : Mat d} {RX RY : ℝ} (hX : ∀ i j, |X i j| ≤ RX)
    (hY : ∀ i j, |Y i j| ≤ RY) (i j : Fin d) : |(X * Y) i j| ≤ d * (RX * RY) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |X i k * Y k j| ≤ ∑ _k : Fin d, RX * RY := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hX i k) (hY k j) (abs_nonneg _) (le_trans (abs_nonneg _) (hX i k))
    _ = d * (RX * RY) := by simp

theorem prod_diff {ι : Type} (s : Finset ι) (f g : ι → ℝ) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hf : ∀ i, |f i| ≤ R) (hg : ∀ i, |g i| ≤ R) (hfg : ∀ i, |f i - g i| ≤ ε) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * ε * R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hP : |∏ i ∈ s, f i| ≤ R ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |f i| ≤ ∏ _i ∈ s, R :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hf i)
        _ = R ^ s.card := by simp
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e]
    have hR0 : 0 ≤ R := le_trans zero_le_one hR
    have hRn : R ^ s.card ≤ R ^ (s.card + 1) := pow_le_pow_right₀ hR (Nat.le_succ _)
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ ε * R ^ s.card + R * (s.card * ε * R ^ s.card) := by
          gcongr
          · exact hfg a
          · exact hg a
      _ ≤ ε * R ^ (s.card + 1) + s.card * ε * R ^ (s.card + 1) := by
          rw [pow_succ]
          have h1 : ε * R ^ s.card ≤ ε * R ^ (s.card + 1) := mul_le_mul_of_nonneg_left hRn hε
          rw [pow_succ] at h1
          nlinarith [h1]
      _ = ((s.card + 1 : ℕ) : ℝ) * ε * R ^ (s.card + 1) := by push_cast; ring

theorem det_diff {A B : Mat d} {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R) (hAB : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.det - B.det| ≤ (d.factorial : ℝ) * (d * ε * R ^ d) := by
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i, A (σ i) i -
        Equiv.Perm.sign σ • ∏ i, B (σ i) i|
      = ∑ σ : Equiv.Perm (Fin d), |∏ i, A (σ i) i - ∏ i, B (σ i) i| := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [← smul_sub]
        exact AbsoluteValue.abs.map_units_int_smul _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (d * ε * R ^ d : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        have := prod_diff Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) hR hε
          (fun i => hA _ _) (fun i => hB _ _) (fun i => hAB _ _)
        simpa using this
    _ = (d.factorial : ℝ) * (d * ε * R ^ d) := by
        simp [Fintype.card_perm]

theorem inv_sqrt_lip {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |(Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹| ≤ |a - b| / (2 * δ * Real.sqrt δ) := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hp : Real.sqrt δ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hq : Real.sqrt δ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hp0 : 0 < Real.sqrt a := lt_of_lt_of_le hs hp
  have hq0 : 0 < Real.sqrt b := lt_of_lt_of_le hs hq
  have hpa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
  have hqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (by linarith)
  have hδδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  have hden : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by positivity
  have e : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    rw [inv_sub_inv hp0.ne' hq0.ne', eq_div_iff hden.ne']
    field_simp
    linear_combination hqb - hpa
  rw [e, abs_div, abs_of_pos hden, abs_sub_comm]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  calc 2 * δ * Real.sqrt δ = Real.sqrt δ * Real.sqrt δ * (Real.sqrt δ + Real.sqrt δ) := by
        rw [hδδ]; ring
    _ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by gcongr

theorem exp_diff_aux {x y m : ℝ} (hx : m ≤ x) (hxy : x ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| * Real.exp (-m) := by
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(y - x))
  have h3 : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp (-x) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  have h5 := Real.exp_pos (-x)
  rw [h1, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
  nlinarith

theorem exp_diff {x y m : ℝ} (hx : m ≤ x) (hy : m ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| * Real.exp (-m) := by
  rcases le_total x y with h | h
  · exact exp_diff_aux hx h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact exp_diff_aux hy h

noncomputable def Dc (d : ℕ) (C : ℝ) : ℝ := (d.factorial : ℝ) * (2 * Cinv d C) ^ d
noncomputable def δc (d : ℕ) (C : ℝ) : ℝ := (2 * Real.pi) ^ d * (Dc d C)⁻¹
noncomputable def N0 (d : ℕ) (C : ℝ) : ℝ := (Real.sqrt (δc d C))⁻¹
noncomputable def Rc (C : ℝ) : ℝ := max (2 * C) 1
noncomputable def L1 (d : ℕ) (C : ℝ) : ℝ :=
  (2 * Real.pi) ^ d * ((d.factorial : ℝ) * (d * Rc C ^ d)) /
    (2 * δc d C * Real.sqrt (δc d C))
noncomputable def LG (d : ℕ) (C : ℝ) : ℝ := L1 d C + 2 * N0 d C * d ^ 3 * Cinv d C ^ 2

theorem Dc_pos {C : ℝ} (hC : 0 < C) : 0 < Dc d C := by
  have := Cinv_pos (d := d) hC
  unfold Dc
  have : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  positivity

theorem δc_pos {C : ℝ} (hC : 0 < C) : 0 < δc d C := by
  have := Dc_pos (d := d) hC
  unfold δc
  have := Real.pi_pos
  positivity

theorem N0_pos {C : ℝ} (hC : 0 < C) : 0 < N0 d C := by
  unfold N0
  have := Real.sqrt_pos.2 (δc_pos (d := d) hC)
  positivity

theorem L1_nonneg {C : ℝ} (hC : 0 < C) : 0 ≤ L1 d C := by
  unfold L1
  have := δc_pos (d := d) hC
  have := Real.sqrt_pos.2 (δc_pos (d := d) hC)
  have : 0 ≤ Rc C := le_trans zero_le_one (le_max_right _ _)
  have := Real.pi_pos
  positivity

theorem LG_nonneg {C : ℝ} (hC : 0 < C) : 0 ≤ LG d C := by
  unfold LG
  have := L1_nonneg (d := d) hC
  have := N0_pos (d := d) hC
  positivity

theorem entry_bound' {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) (i j : Fin d) :
    |A i j| ≤ Rc C := le_trans (entry_bound hC hA i j) (le_max_left _ _)

theorem det_lower (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) :
    (Dc d C)⁻¹ ≤ A.det := by
  have hinv := inv_InK hd hC hA
  have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := A⁻¹)
    (fun i j => entry_bound (Cinv_pos hC) hinv i j)
  rw [det_nonsing_inv, Ring.inverse_eq_inv'] at h1
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h1
  have hpos := hA.det_pos hC
  rw [abs_of_pos (inv_pos.2 hpos)] at h1
  rw [inv_le_comm₀ (Dc_pos hC) hpos]
  exact h1

theorem gauss_nonneg (A : Mat d) (z : Vec d) : 0 ≤ gaussian A z := by
  unfold gaussian
  have := Real.exp_pos (-quad A⁻¹ z / 2)
  positivity

theorem norm_le (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) :
    (Real.sqrt ((2 * Real.pi) ^ d * A.det))⁻¹ ≤ N0 d C := by
  unfold N0
  apply inv_anti₀ (Real.sqrt_pos.2 (δc_pos hC))
  apply Real.sqrt_le_sqrt
  unfold δc
  have := det_lower hd hC hA
  have : (0 : ℝ) < (2 * Real.pi) ^ d := by have := Real.pi_pos; positivity
  gcongr

theorem quad_inv_lower (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A)
    (z : Vec d) : (Cinv d C)⁻¹ * energy z ≤ quad A⁻¹ z :=
  ((inv_InK hd hC hA).2 z).1

theorem gauss_le (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A : Mat d} (hA : InK C A) (z : Vec d) :
    gaussian A z ≤ N0 d C * Real.exp (-((Cinv d C)⁻¹ * energy z / 2)) := by
  unfold gaussian
  apply mul_le_mul (norm_le hd hC hA) _ (Real.exp_pos _).le (N0_pos hC).le
  apply Real.exp_le_exp.2
  have := quad_inv_lower hd hC hA z
  linarith

theorem gauss_lip (hd : 0 < d) {C : ℝ} (hC : 0 < C) {A B : Mat d} (hA : InK C A) (hB : InK C B)
    {ε : ℝ} (hε : 0 ≤ ε) (hAB : ∀ i j, |A i j - B i j| ≤ ε) (z : Vec d) :
    |gaussian A z - gaussian B z| ≤
      ε * LG d C * (1 + energy z) * Real.exp (-((Cinv d C)⁻¹ * energy z / 2)) := by
  set m := (Cinv d C)⁻¹ * energy z / 2 with hm
  set nA := (Real.sqrt ((2 * Real.pi) ^ d * A.det))⁻¹
  set nB := (Real.sqrt ((2 * Real.pi) ^ d * B.det))⁻¹
  set xA := quad A⁻¹ z / 2
  set xB := quad B⁻¹ z / 2
  have hgA : gaussian A z = nA * Real.exp (-xA) := by
    simp only [gaussian, nA, xA, neg_div]
  have hgB : gaussian B z = nB * Real.exp (-xB) := by
    simp only [gaussian, nB, xB, neg_div]
  have hmA : m ≤ xA := by
    have := quad_inv_lower hd hC hA z
    simp only [hm, xA]
    linarith
  have hmB : m ≤ xB := by
    have := quad_inv_lower hd hC hB z
    simp only [hm, xB]
    linarith
  have hδ := δc_pos (d := d) hC
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by have := Real.pi_pos; positivity
  have haA : δc d C ≤ (2 * Real.pi) ^ d * A.det := by
    unfold δc
    have := det_lower hd hC hA
    gcongr
  have haB : δc d C ≤ (2 * Real.pi) ^ d * B.det := by
    unfold δc
    have := det_lower hd hC hB
    gcongr
  have hR1 : 1 ≤ Rc C := le_max_right _ _
  have hdet := det_diff hR1 hε (entry_bound' hC hA) (entry_bound' hC hB) hAB
  have hn : |nA - nB| ≤ ε * L1 d C := by
    have := inv_sqrt_lip hδ haA haB
    rw [← mul_sub, abs_mul, abs_of_pos hpi] at this
    refine this.trans ?_
    unfold L1
    rw [div_le_iff₀ (by positivity)]
    have : (2 * Real.pi) ^ d * |A.det - B.det| ≤
        (2 * Real.pi) ^ d * ((d.factorial : ℝ) * (d * ε * Rc C ^ d)) :=
      mul_le_mul_of_nonneg_left hdet hpi.le
    have hpos : 0 < 2 * δc d C * Real.sqrt (δc d C) := by
      have := Real.sqrt_pos.2 hδ
      positivity
    rw [mul_div_assoc', div_mul_cancel₀ _ hpos.ne']
    linarith [show (2 * Real.pi) ^ d * ((d.factorial : ℝ) * (d * ε * Rc C ^ d)) =
      ε * ((2 * Real.pi) ^ d * ((d.factorial : ℝ) * (d * Rc C ^ d))) by ring]
  have hC' := Cinv_pos (d := d) hC
  have hinvA := inv_InK hd hC hA
  have hinvB := inv_InK hd hC hB
  have hM1 : ∀ i j, |(A⁻¹ * (B - A)) i j| ≤ d * (2 * Cinv d C * ε) :=
    mul_entry_le (fun i j => entry_bound hC' hinvA i j)
      (fun i j => by rw [Matrix.sub_apply, abs_sub_comm]; exact hAB i j)
  have hM2 : ∀ i j, |(A⁻¹ * (B - A) * B⁻¹) i j| ≤ d * (d * (2 * Cinv d C * ε) * (2 * Cinv d C)) :=
    mul_entry_le hM1 (fun i j => entry_bound hC' hinvB i j)
  have hq : |xA - xB| ≤ 2 * d ^ 3 * Cinv d C ^ 2 * ε * energy z := by
    have e : xA - xB = quad (A⁻¹ * (B - A) * B⁻¹) z / 2 := by
      simp only [xA, xB, ← mat_inv_sub (hA.isUnit hC) (hB.isUnit hC)]
      simp only [quad, sub_mulVec, dotProduct_sub]
      ring
    rw [e, abs_div, abs_two]
    have hR0 : 0 ≤ d * (d * (2 * Cinv d C * ε) * (2 * Cinv d C)) := by positivity
    have := quad_entry_bound hR0 hM2 z
    have ez := energy_nonneg z
    calc |quad (A⁻¹ * (B - A) * B⁻¹) z| / 2
        ≤ d * (d * (2 * Cinv d C * ε) * (2 * Cinv d C)) * d * energy z / 2 := by gcongr
      _ = 2 * d ^ 3 * Cinv d C ^ 2 * ε * energy z := by ring
  have hexp := exp_diff hmA hmB
  have heA : Real.exp (-xA) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  have hnB : nB ≤ N0 d C := norm_le hd hC hB
  have hnB0 : 0 ≤ nB := by positivity
  have ez := energy_nonneg z
  have hN0 := N0_pos (d := d) hC
  have hL1 := L1_nonneg (d := d) hC
  rw [hgA, hgB]
  have e2 : nA * Real.exp (-xA) - nB * Real.exp (-xB) =
      (nA - nB) * Real.exp (-xA) + nB * (Real.exp (-xA) - Real.exp (-xB)) := by ring
  rw [e2]
  have hexpm := Real.exp_pos (-m)
  calc |(nA - nB) * Real.exp (-xA) + nB * (Real.exp (-xA) - Real.exp (-xB))|
      ≤ |nA - nB| * Real.exp (-xA) + nB * |Real.exp (-xA) - Real.exp (-xB)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnB0]
    _ ≤ (ε * L1 d C) * Real.exp (-m) + N0 d C * (|xA - xB| * Real.exp (-m)) := by
        gcongr
    _ ≤ (ε * L1 d C) * Real.exp (-m) +
        N0 d C * ((2 * d ^ 3 * Cinv d C ^ 2 * ε * energy z) * Real.exp (-m)) := by
        gcongr
    _ = ε * (L1 d C + 2 * N0 d C * d ^ 3 * Cinv d C ^ 2 * energy z) * Real.exp (-m) := by
        ring
    _ ≤ ε * (LG d C * (1 + energy z)) * Real.exp (-m) := by
        gcongr
        unfold LG
        have : 0 ≤ 2 * N0 d C * d ^ 3 * Cinv d C ^ 2 := by positivity
        nlinarith
    _ = ε * LG d C * (1 + energy z) * Real.exp (-m) := by ring

theorem quad_single (M : Mat d) (i : Fin d) : quad M (Pi.single i 1) = M i i := by
  simp [quad, mulVec, dotProduct, Pi.single_apply]

theorem energy_single (i : Fin d) : energy (Pi.single i (1 : ℝ) : Vec d) = 1 := by
  simp only [energy]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem ii_of_bound {g : ℝ → ℝ} {t B T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hg : Measurable g)
    (hb : ∀ s ∈ Set.Icc 0 T, |g s| ≤ B) : IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable B ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs]
  exact hb s ⟨hs.1.le, hs.2.trans htT⟩

section Cov

variable {m : ℕ} (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ)

def Sg (s : ℝ) (x : Vec d) : Mat d := σ (s, x) * (σ (s, x))ᵀ

theorem Sg_apply (s : ℝ) (x : Vec d) (i j : Fin d) :
    Sg σ s x i j = ∑ k, σ (s, x) i k * σ (s, x) j k := by
  simp [Sg, mul_apply]

theorem sigma_bound {C : ℝ} (s : ℝ) (x : Vec d)
    (h : ∀ y, quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y) (i : Fin d) (k : Fin m) :
    |σ (s, x) i k| ≤ Real.sqrt C := by
  have h1 := h (Pi.single i 1)
  rw [quad_single, energy_single, mul_one] at h1
  have e := Sg_apply σ s x i i
  simp only [Sg] at e
  rw [e] at h1
  have h2 : σ (s, x) i k ^ 2 ≤ ∑ l, σ (s, x) i l * σ (s, x) i l := by
    rw [sq]
    exact Finset.single_le_sum (f := fun l => σ (s, x) i l * σ (s, x) i l)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
  exact Real.abs_le_sqrt (le_trans h2 h1)

theorem S_holder {C β : ℝ} (s : ℝ) (x y : Vec d)
    (hbx : ∀ i k, |σ (s, x) i k| ≤ Real.sqrt C) (hby : ∀ i k, |σ (s, y) i k| ≤ Real.sqrt C)
    (hsp : ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β) (i j : Fin d) :
    |Sg σ s x i j - Sg σ s y i j| ≤ 2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by
  have hd : ∀ i k, |σ (s, x) i k - σ (s, y) i k| ≤ C * lengthE (x - y) ^ β := by
    intro i k
    have := norm_entry_le_entrywise_sup_norm (σ (s, x) - σ (s, y)) (i := i) (j := k)
    rw [Matrix.sub_apply, Real.norm_eq_abs] at this
    exact this.trans hsp
  have hs0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  rw [Sg_apply, Sg_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |σ (s, x) i k * σ (s, x) j k - σ (s, y) i k * σ (s, y) j k|
      ≤ ∑ _k : Fin m, 2 * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by
        apply Finset.sum_le_sum
        intro k _
        have e : σ (s, x) i k * σ (s, x) j k - σ (s, y) i k * σ (s, y) j k =
            (σ (s, x) i k - σ (s, y) i k) * σ (s, x) j k +
              σ (s, y) i k * (σ (s, x) j k - σ (s, y) j k) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hd i k) (hbx j k) (abs_nonneg _) (le_trans (abs_nonneg _) (hd i k))
        have h2 := mul_le_mul (hby i k) (hd j k) (abs_nonneg _) hs0
        linarith
    _ = 2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Cov

theorem quad_expand (M : Mat d) (y : Vec d) :
    quad M y = ∑ i, y i * ∑ j, M i j * y j := by
  simp [quad, dotProduct, mulVec]

theorem ii_fsum {g : Fin d → ℝ → ℝ} {a b : ℝ} (h : ∀ j, IntervalIntegrable (g j) volume a b) :
    IntervalIntegrable (fun s => ∑ j, g j s) volume a b := by
  have := IntervalIntegrable.sum Finset.univ (fun j _ => h j)
  rwa [Finset.sum_fn] at this

section Cov2

variable {m : ℕ} (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) {C T : ℝ}
  (hσ : ∀ i j, Measurable (fun p => σ p i j)) (hC : 0 < C)
  (hell : ∀ s ∈ Set.Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)

include hell in
theorem Sg_InK (s : ℝ) (hs : s ∈ Set.Icc 0 T) (x : Vec d) : InK C (Sg σ s x) :=
  ⟨by simp [Sg, transpose_mul], fun y => hell s hs x y⟩

include hσ in
theorem meas_S (x : Vec d) (i j : Fin d) : Measurable (fun s => Sg σ s x i j) := by
  simp only [Sg_apply]
  exact Finset.measurable_sum Finset.univ (fun k _ =>
    ((hσ i k).comp (measurable_id.prodMk measurable_const)).mul
      ((hσ j k).comp (measurable_id.prodMk measurable_const)))

include hσ hC hell in
theorem ii_S {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (x : Vec d) (i j : Fin d) :
    IntervalIntegrable (fun s => Sg σ s x i j) volume 0 t :=
  ii_of_bound ht htT (meas_S σ hσ x i j) (fun s hs => entry_bound hC (Sg_InK σ hell s hs x) i j)

theorem avg_apply (t : ℝ) (x : Vec d) (i j : Fin d) :
    averageCov σ t x i j = t⁻¹ * ∫ s in (0 : ℝ)..t, Sg σ s x i j := rfl

include hσ hC hell in
theorem quad_avg {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (x y : Vec d) :
    quad (averageCov σ t x) y = t⁻¹ * ∫ s in (0 : ℝ)..t, quad (Sg σ s x) y := by
  have hii := ii_S σ hσ hC hell ht htT x
  simp only [quad_expand, avg_apply]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (ii_fsum (fun j => (hii i j).mul_const (y j))).const_mul (y i))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ =>
    (hii i j).mul_const (y j))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const]
  ring

include hσ hC hell in
theorem avg_InK {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Vec d) : InK C (averageCov σ t x) := by
  refine ⟨?_, fun y => ?_⟩
  · ext i j
    simp only [transpose_apply, avg_apply, Sg_apply]
    congr 2
    funext s
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [quad_avg σ hσ hC hell ht.le htT x y]
    have hq : IntervalIntegrable (fun s => quad (Sg σ s x) y) volume 0 t := by
      have hii := ii_S σ hσ hC hell ht.le htT x
      simp only [quad_expand]
      exact ii_fsum (fun i => (ii_fsum (fun j => (hii i j).mul_const (y j))).const_mul (y i))
    have h1 : ∫ s in (0 : ℝ)..t, C⁻¹ * energy y ≤ ∫ s in (0 : ℝ)..t, quad (Sg σ s x) y :=
      intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hq
        (fun s hs => (hell s ⟨hs.1, hs.2.trans htT⟩ x y).1)
    have h2 : ∫ s in (0 : ℝ)..t, quad (Sg σ s x) y ≤ ∫ s in (0 : ℝ)..t, C * energy y :=
      intervalIntegral.integral_mono_on ht.le hq intervalIntegrable_const
        (fun s hs => (hell s ⟨hs.1, hs.2.trans htT⟩ x y).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
    have hti : 0 < t⁻¹ := inv_pos.2 ht
    constructor
    · calc C⁻¹ * energy y = t⁻¹ * (t * (C⁻¹ * energy y)) := by field_simp
        _ ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, quad (Sg σ s x) y := mul_le_mul_of_nonneg_left h1 hti.le
    · calc t⁻¹ * ∫ s in (0 : ℝ)..t, quad (Sg σ s x) y ≤ t⁻¹ * (t * (C * energy y)) :=
            mul_le_mul_of_nonneg_left h2 hti.le
        _ = C * energy y := by field_simp

include hσ hC hell in
theorem avg_holder {β : ℝ} (hspace : ∀ s ∈ Set.Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x y : Vec d) (i j : Fin d) :
    |averageCov σ t x i j - averageCov σ t y i j| ≤
      2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by
  rw [avg_apply, avg_apply, ← mul_sub,
    ← intervalIntegral.integral_sub (ii_S σ hσ hC hell ht.le htT x i j)
      (ii_S σ hσ hC hell ht.le htT y i j)]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖Sg σ s x i j - Sg σ s y i j‖ ≤
      2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
    rw [Real.norm_eq_abs]
    exact S_holder σ s x y
      (sigma_bound σ s x (fun y' => (hell s hs' x y').2))
      (sigma_bound σ s y (fun y' => (hell s hs' y y').2)) (hspace s hs' x y) i j
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht] at this
  rw [abs_mul, abs_of_pos (inv_pos.2 ht)]
  calc t⁻¹ * |∫ s in (0 : ℝ)..t, Sg σ s x i j - Sg σ s y i j|
      ≤ t⁻¹ * (2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) * t) :=
        mul_le_mul_of_nonneg_left this (inv_pos.2 ht).le
    _ = 2 * m * (Real.sqrt C * (C * lengthE (x - y) ^ β)) := by field_simp

end Cov2

theorem lengthE_cont : Continuous (fun x : Vec d => lengthE x) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2))

theorem lengthE_zero : lengthE (0 : Vec d) = 0 := by
  simp [lengthE, energy]

theorem avg_cont {m : ℕ} (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) {t L β : ℝ} (hβ : 0 < β)
    (h : ∀ x y : Vec d, ∀ i j, |averageCov σ t x i j - averageCov σ t y i j| ≤
      L * lengthE (x - y) ^ β) : Continuous (averageCov σ t) := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  intro x0
  have hg : Filter.Tendsto (fun x => L * lengthE (x - x0) ^ β) (nhds x0) (nhds 0) := by
    have hc : Continuous (fun x : Vec d => L * lengthE (x - x0) ^ β) :=
      continuous_const.mul ((lengthE_cont.comp (continuous_id.sub continuous_const)).rpow_const
        (fun _ => Or.inr hβ.le))
    have := hc.tendsto x0
    simpa [lengthE_zero, Real.zero_rpow hβ.ne'] using this
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hg
  rw [Real.norm_eq_abs]
  exact h x x0 i j

theorem env_bound {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-(c * u / 2)) ≤ (1 + 4 / c) * Real.exp (-(c / 4) * u) := by
  have h1 := Real.add_one_le_exp (c * u / 4)
  have h2 : (1 + u) ≤ (1 + 4 / c) * Real.exp (c * u / 4) := by
    have h3 : 1 ≤ Real.exp (c * u / 4) := Real.one_le_exp (by positivity)
    have h4 : u ≤ 4 / c * Real.exp (c * u / 4) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    nlinarith
  have e : Real.exp (-(c / 4) * u) = Real.exp (c * u / 4) * Real.exp (-(c * u / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem env_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Vec d => (1 + energy z) * Real.exp (-(c * energy z / 2))) := by
  have hprod : Integrable (fun z : Vec d => Real.exp (-(c / 4) * energy z)) := by
    have e : (fun z : Vec d => Real.exp (-(c / 4) * energy z)) =
        fun z : Vec d => ∏ i, Real.exp (-(c / 4) * z i ^ 2) := by
      funext z
      rw [energy, Finset.mul_sum, Real.exp_sum]
    rw [e]
    exact Integrable.fintype_prod (f := fun _ v => Real.exp (-(c / 4) * v ^ 2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity))
  have hcont : Continuous (fun z : Vec d => (1 + energy z) * Real.exp (-(c * energy z / 2))) := by
    have he : Continuous (fun z : Vec d => energy z) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
    exact (continuous_const.add he).mul (Real.continuous_exp.comp
      ((continuous_const.mul he).div_const 2).neg)
  refine Integrable.mono' (hprod.const_mul (1 + 4 / c)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hu := energy_nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact env_bound hc hu

theorem gauss_cont {A : Vec d → Mat d} (hA : Continuous A) (hdet : ∀ z, (A z).det ≠ 0)
    (hdpos : ∀ z, 0 < (A z).det) :
    Continuous (fun z => gaussian (A z) z) := by
  have hinv : Continuous (fun z => (A z)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro z
    refine (continuousAt_matrix_inv (A z) ?_).comp hA.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hdet z)
  have hq : Continuous (fun z => quad (A z)⁻¹ z) :=
    continuous_id.dotProduct (hinv.matrix_mulVec continuous_id)
  unfold gaussian
  refine Continuous.mul ?_ (Real.continuous_exp.comp (hq.neg.div_const 2))
  refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul hA.matrix_det)) ?_
  intro z
  have : 0 < (2 * Real.pi) ^ d * (A z).det := by
    have := Real.pi_pos
    have := hdpos z
    positivity
  exact (Real.sqrt_pos.2 this).ne'

noncomputable def Env (d : ℕ) (C : ℝ) (z : Vec d) : ℝ :=
  (1 + energy z) * Real.exp (-((Cinv d C)⁻¹ * energy z / 2))

theorem Env_integrable {C : ℝ} (hC : 0 < C) : Integrable (Env d C) :=
  env_integrable (inv_pos.2 (Cinv_pos hC))

theorem Env_nonneg (C : ℝ) (z : Vec d) : 0 ≤ Env d C z := by
  unfold Env
  have := energy_nonneg z
  positivity

theorem exp_le_Env (C : ℝ) (z : Vec d) :
    Real.exp (-((Cinv d C)⁻¹ * energy z / 2)) ≤ Env d C z := by
  unfold Env
  have := energy_nonneg z
  have := Real.exp_pos (-((Cinv d C)⁻¹ * energy z / 2))
  nlinarith

noncomputable def LSc (m : ℕ) (C : ℝ) : ℝ := 2 * m * (Real.sqrt C * C)

theorem aux : ∀ (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (T α β : ℝ) (hT : 0 < T) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) (hσ : ∀ i j, Measurable (fun p => σ p i j))
    (C : ℝ) (hC : 0 < C)
    (hell : ∀ s ∈ Set.Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)
    (hspace : ∀ s ∈ Set.Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β)
    (f : Vec d → ℝ) (hf : Measurable f) (hfint : Integrable f)
    (hfnonneg : ∀ x, 0 ≤ f x) (hfmass : (∫ x, f x) = 1)
    (M H : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hH : ∀ x y, |f x - f y| ≤ H * lengthE (x - y) ^ α),
    ∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x y : Vec d,
      0 < lengthE (x - y) → lengthE (x - y) ≤ 1 →
      |density σ f t x - density σ f t y| ≤ K * lengthE (x - y) ^ α := by
  intro d m hd hm T α β hT hα hαβ hβ σ hσ C hC hell hspace f hf hfint hfnonneg hfmass M H hM hH
  have hβ0 : 0 < β := hα.trans hαβ
  have hE := Env_integrable (d := d) hC
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hLS0 : 0 ≤ LSc m C := by
    unfold LSc
    have := Real.sqrt_nonneg C
    positivity
  have hN0 := N0_pos (d := d) hC
  have hLG := LG_nonneg (d := d) hC
  refine ⟨max (max H 0) ((max H 0 * N0 d C + M * (LSc m C * LG d C)) * ∫ z, Env d C z),
    fun t ht x y hr0 hr1 => ?_⟩
  have hrα : 0 ≤ lengthE (x - y) ^ α := Real.rpow_nonneg hr0.le α
  by_cases t0 : t = 0
  · simp only [density, if_pos t0]
    calc |f x - f y| ≤ H * lengthE (x - y) ^ α := hH x y
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left H 0) (le_max_left _ _)) hrα
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm t0)
    have htT : t ≤ T := ht.2
    simp only [density, if_neg t0]
    have hAK : ∀ w, InK C (averageCov σ t w) := fun w => avg_InK σ hσ hC hell htp htT w
    have hAhol : ∀ w w' : Vec d, ∀ i j, |averageCov σ t w i j - averageCov σ t w' i j| ≤
        LSc m C * lengthE (w - w') ^ β := by
      intro w w' i j
      calc _ ≤ _ := avg_holder σ hσ hC hell hspace htp htT w w' i j
        _ = LSc m C * lengthE (w - w') ^ β := by unfold LSc; ring
    have hAc : Continuous (averageCov σ t) := avg_cont σ hβ0 hAhol
    have hmeas : ∀ w : Vec d, AEStronglyMeasurable (fun z : Vec d =>
        f (w - Real.sqrt t • z) * gaussian (averageCov σ t (w - Real.sqrt t • z)) z) := by
      intro w
      have hl : Continuous (fun z : Vec d => w - Real.sqrt t • z) :=
        continuous_const.sub (continuous_const_smul (Real.sqrt t))
      have hg := gauss_cont (hAc.comp hl) (fun z => ((hAK _).det_pos hC).ne')
        (fun z => (hAK _).det_pos hC)
      exact ((hf.comp hl.measurable).mul hg.measurable).aestronglyMeasurable
    have hint : ∀ w : Vec d, Integrable (fun z : Vec d =>
        f (w - Real.sqrt t • z) * gaussian (averageCov σ t (w - Real.sqrt t • z)) z) := by
      intro w
      refine Integrable.mono' (hE.const_mul (M * N0 d C)) (hmeas w)
        (Filter.Eventually.of_forall fun z => ?_)
      have g1 := gauss_le hd hC (hAK (w - Real.sqrt t • z)) z
      have g0 := gauss_nonneg (averageCov σ t (w - Real.sqrt t • z)) z
      have h3 := exp_le_Env (d := d) C z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0]
      calc |f (w - Real.sqrt t • z)| * gaussian (averageCov σ t (w - Real.sqrt t • z)) z
          ≤ M * (N0 d C * Env d C z) := by
            gcongr
            · exact hM _
            · exact g1.trans (mul_le_mul_of_nonneg_left h3 hN0.le)
        _ = M * N0 d C * Env d C z := by ring
    have hpt : ∀ z : Vec d,
        ‖f (x - Real.sqrt t • z) * gaussian (averageCov σ t (x - Real.sqrt t • z)) z -
          f (y - Real.sqrt t • z) * gaussian (averageCov σ t (y - Real.sqrt t • z)) z‖ ≤
        lengthE (x - y) ^ α * (max H 0 * N0 d C + M * (LSc m C * LG d C)) * Env d C z := by
      intro z
      have hw : (x - Real.sqrt t • z) - (y - Real.sqrt t • z) = x - y := by abel
      have g1 := gauss_le hd hC (hAK (x - Real.sqrt t • z)) z
      have g0 := gauss_nonneg (averageCov σ t (x - Real.sqrt t • z)) z
      have h3 := exp_le_Env (d := d) C z
      have hfd : |f (x - Real.sqrt t • z) - f (y - Real.sqrt t • z)| ≤
          max H 0 * lengthE (x - y) ^ α := by
        refine (hH _ _).trans ?_
        rw [hw]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrα
      have hε : 0 ≤ LSc m C * lengthE (x - y) ^ α := mul_nonneg hLS0 hrα
      have hAB : ∀ i j, |averageCov σ t (x - Real.sqrt t • z) i j -
          averageCov σ t (y - Real.sqrt t • z) i j| ≤ LSc m C * lengthE (x - y) ^ α := by
        intro i j
        refine (hAhol _ _ i j).trans ?_
        rw [hw]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hαβ.le) hLS0
      have g2 := gauss_lip hd hC (hAK _) (hAK _) hε hAB z
      have g2' : |gaussian (averageCov σ t (x - Real.sqrt t • z)) z -
          gaussian (averageCov σ t (y - Real.sqrt t • z)) z| ≤
          LSc m C * lengthE (x - y) ^ α * LG d C * Env d C z := by
        refine g2.trans (le_of_eq ?_)
        unfold Env
        ring
      have hfy := hM (y - Real.sqrt t • z)
      rw [Real.norm_eq_abs]
      have e : f (x - Real.sqrt t • z) * gaussian (averageCov σ t (x - Real.sqrt t • z)) z -
          f (y - Real.sqrt t • z) * gaussian (averageCov σ t (y - Real.sqrt t • z)) z =
          (f (x - Real.sqrt t • z) - f (y - Real.sqrt t • z)) *
              gaussian (averageCov σ t (x - Real.sqrt t • z)) z +
            f (y - Real.sqrt t • z) * (gaussian (averageCov σ t (x - Real.sqrt t • z)) z -
              gaussian (averageCov σ t (y - Real.sqrt t • z)) z) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg g0]
      have hg1 : gaussian (averageCov σ t (x - Real.sqrt t • z)) z ≤ N0 d C * Env d C z :=
        g1.trans (mul_le_mul_of_nonneg_left h3 hN0.le)
      calc |f (x - Real.sqrt t • z) - f (y - Real.sqrt t • z)| *
            gaussian (averageCov σ t (x - Real.sqrt t • z)) z +
          |f (y - Real.sqrt t • z)| * |gaussian (averageCov σ t (x - Real.sqrt t • z)) z -
            gaussian (averageCov σ t (y - Real.sqrt t • z)) z|
          ≤ (max H 0 * lengthE (x - y) ^ α) * (N0 d C * Env d C z) +
            M * (LSc m C * lengthE (x - y) ^ α * LG d C * Env d C z) := by
            gcongr
        _ = lengthE (x - y) ^ α * (max H 0 * N0 d C + M * (LSc m C * LG d C)) * Env d C z := by
            ring
    have key := norm_integral_le_of_norm_le
      (hE.const_mul (lengthE (x - y) ^ α * (max H 0 * N0 d C + M * (LSc m C * LG d C))))
      (Filter.Eventually.of_forall hpt)
    rw [integral_sub (hint x) (hint y), integral_const_mul, Real.norm_eq_abs] at key
    refine key.trans ?_
    calc lengthE (x - y) ^ α * (max H 0 * N0 d C + M * (LSc m C * LG d C)) * ∫ z, Env d C z
        = ((max H 0 * N0 d C + M * (LSc m C * LG d C)) * ∫ z, Env d C z) *
            lengthE (x - y) ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hrα

end OMA.W3005.G

theorem OMA.solution : type_of% @OMA.S_mo_472595.main := OMA.W3005.G.aux


