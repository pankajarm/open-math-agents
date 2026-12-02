import OMAStatements.S_mo_204066
import Mathlib

namespace OMA.P204066w

open OMA.S_mo_204066 Matrix

abbrev SLp (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

def L4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 2; 0, 1], !![1, -2; 0, 1], !![1, 0; 2, 1], !![1, 0; -2, 1]]

def inv4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]

def img (p : ℕ) : Fin 4 → SLp p := ![genA p, (genA p)⁻¹, genB p, (genB p)⁻¹]

theorem genA_coe (p : ℕ) :
    ((genA p : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 2; 0, 1] := rfl

theorem genB_coe (p : ℕ) :
    ((genB p : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; 2, 1] := rfl

theorem genA_inv (p : ℕ) :
    (((genA p)⁻¹ : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, -2; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, genA_coe, Matrix.adjugate_fin_two_of]
  simp

theorem genB_inv (p : ℕ) :
    (((genB p)⁻¹ : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; -2, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, genB_coe, Matrix.adjugate_fin_two_of]
  simp

theorem img_coe (p : ℕ) (k : Fin 4) :
    ((img p k : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = (L4 k).map (Int.castRingHom (ZMod p)) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [img, L4, genA_coe, genB_coe]

theorem img_inv4 (p : ℕ) (k : Fin 4) : img p (inv4 k) = (img p k)⁻¹ := by
  fin_cases k <;> simp [img, inv4]

theorem inv4_inv4 (k : Fin 4) : inv4 (inv4 k) = k := by
  fin_cases k <;> rfl

theorem mem_gens (p : ℕ) (g : SLp p) (h : g ∈ gens p) : ∃ k, img p k = g := by
  simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · exact ⟨0, by simp [img, h]⟩
  · exact ⟨1, by simp [img, h]⟩
  · exact ⟨2, by simp [img, h]⟩
  · exact ⟨3, by simp [img, h]⟩

theorem adj_letter (p : ℕ) {u v : SLp p} (h : (SimpleGraph.mulCayley (gens p)).Adj u v) :
    ∃ k, img p k = u⁻¹ * v := by
  rw [SimpleGraph.mulCayley_adj'] at h
  obtain ⟨_, g, hg, h1 | h1⟩ := h
  · obtain ⟨k, hk⟩ := mem_gens p g hg
    exact ⟨k, by rw [hk, ← h1, inv_mul_cancel_left]⟩
  · obtain ⟨k, hk⟩ := mem_gens p g hg
    exact ⟨inv4 k, by rw [img_inv4, hk, h1, _root_.mul_inv_rev, inv_mul_cancel_right]⟩

def reg : Fin 4 → (Fin 2 → ℤ) → Prop
  | 0, v => v 1 ^ 2 < v 0 ^ 2 ∧ 0 < v 0 * v 1
  | 1, v => v 1 ^ 2 < v 0 ^ 2 ∧ v 0 * v 1 < 0
  | 2, v => v 0 ^ 2 < v 1 ^ 2 ∧ 0 < v 0 * v 1
  | 3, v => v 0 ^ 2 < v 1 ^ 2 ∧ v 0 * v 1 < 0

theorem mulVec_two (M : Matrix (Fin 2) (Fin 2) ℤ) (w : Fin 2 → ℤ) :
    (M *ᵥ w) 0 = M 0 0 * w 0 + M 0 1 * w 1 ∧ (M *ᵥ w) 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pingpong (m l : Fin 4) (v : Fin 2 → ℤ) (hv : reg m v) (h : l ≠ inv4 m) :
    reg l (L4 l *ᵥ v) := by
  obtain ⟨e0, e1⟩ := mulVec_two (L4 l) v
  have h1 := sq_nonneg (v 0 + v 1)
  have h2 := sq_nonneg (v 0 - v 1)
  fin_cases m <;> fin_cases l <;> simp [inv4] at h <;> simp only [reg] at hv ⊢ <;>
    rw [e0, e1] <;> simp [L4] <;> obtain ⟨hv1, hv2⟩ := hv <;> constructor <;> nlinarith

theorem reg_disj (a b : Fin 4) (v : Fin 2 → ℤ) (ha : reg a v) (hb : reg b v) : a = b := by
  fin_cases a <;> fin_cases b <;> simp only [reg] at ha hb <;>
    first | rfl | (exfalso; linarith [ha.1, ha.2, hb.1, hb.2])

def v0 : Fin 4 → (Fin 2 → ℤ) := ![![2, 1], ![2, -1], ![1, 2], ![-1, 2]]

theorem v0_reg (k : Fin 4) : reg k (v0 k) := by
  fin_cases k <;> simp [reg, v0]

theorem v0_bd (k : Fin 4) (i : Fin 2) : |v0 k i| ≤ 2 := by
  fin_cases k <;> fin_cases i <;> simp [v0]

theorem bound (l : Fin 4) (v : Fin 2 → ℤ) (B : ℤ) (h : ∀ i, |v i| ≤ B) :
    ∀ i, |(L4 l *ᵥ v) i| ≤ 3 * B := by
  intro i
  obtain ⟨e0, e1⟩ := mulVec_two (L4 l) v
  have a := abs_le.1 (h 0)
  have b := abs_le.1 (h 1)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, e0, e1] <;> fin_cases l <;> simp [L4] <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem pow_ineq (L : ℕ) (h : 3 ≤ L) : 2 * 3 ^ L + 2 ≤ 4 ^ L := by
  induction L, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem key (p : ℕ) (hp : p.Prime) (v : SLp p)
    (w : (SimpleGraph.mulCayley (gens p)).Walk v v) (hw : w.IsCycle) :
    (p : ℤ) ≤ 2 * 3 ^ w.length + 2 := by
  have := Fact.mk hp
  have hL3 := hw.three_le_length
  have hadj : ∀ i, i < w.length → ∃ k, img p k = (w.getVert i)⁻¹ * w.getVert (i + 1) :=
    fun i hi => adj_letter p (w.adj_getVert_succ hi)
  choose! ℓ hℓ using hadj
  have hred : ∀ i, i + 1 < w.length → ℓ i ≠ inv4 (ℓ (i + 1)) := by
    intro i hi he
    have h1 := hℓ i (by omega)
    have h2 := hℓ (i + 1) hi
    rw [he, img_inv4, h2, _root_.mul_inv_rev, inv_inv] at h1
    have h3 : w.getVert (i + 1 + 1) = w.getVert i := inv_injective (mul_right_cancel h1)
    apply hw.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
    rw [Nat.add_sub_cancel]
    exact h3.symm
  obtain ⟨R, hR1, hR2⟩ : ∃ R : Fin 4, R ≠ ℓ 0 ∧ R ≠ inv4 (ℓ (w.length - 1)) := by
    generalize ℓ 0 = a
    generalize inv4 (ℓ (w.length - 1)) = b
    fin_cases a <;> fin_cases b <;> decide
  set L := w.length with hL
  let U : ℕ → (Fin 2 → ℤ) := fun j => Nat.rec (v0 R) (fun j u => L4 (ℓ (L - 1 - j)) *ᵥ u) j
  have hU0 : U 0 = v0 R := rfl
  have hUs : ∀ j, U (j + 1) = L4 (ℓ (L - 1 - j)) *ᵥ U j := fun j => rfl
  have hpp : ∀ j, j ≤ L → reg (if j = 0 then R else ℓ (L - j)) (U j) := by
    intro j
    induction j with
    | zero => intro _; simpa [hU0] using v0_reg R
    | succ j ih =>
      intro hj
      rw [if_neg (Nat.succ_ne_zero j), hUs, show L - (j + 1) = L - 1 - j by omega]
      apply pingpong _ _ _ (ih (by omega))
      by_cases hj0 : j = 0
      · subst hj0
        simp only [if_true, Nat.sub_zero]
        intro h
        apply hR2
        rw [h, inv4_inv4]
      · rw [if_neg hj0]
        have := hred (L - 1 - j) (by omega)
        rwa [show L - 1 - j + 1 = L - j by omega] at this
  have hbd : ∀ j i, |U j i| ≤ 2 * 3 ^ j := by
    intro j
    induction j with
    | zero => intro i; simpa [hU0] using v0_bd R i
    | succ j ih =>
      intro i
      rw [hUs]
      have := bound (ℓ (L - 1 - j)) (U j) _ ih i
      rw [pow_succ]
      linarith
  have hmod : ∀ j, j ≤ L → (Int.castRingHom (ZMod p)) ∘ U j =
      (((w.getVert (L - j))⁻¹ * w.getVert L : SLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ
        ((Int.castRingHom (ZMod p)) ∘ v0 R) := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      funext i
      rw [Function.comp_apply, hUs, RingHom.map_mulVec, ← img_coe, ih (by omega),
        Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, hℓ (L - 1 - j) (by omega),
        show L - 1 - j + 1 = L - j by omega, show L - (j + 1) = L - 1 - j by omega]
      rw [mul_assoc, mul_inv_cancel_left]
  have hfin : (Int.castRingHom (ZMod p)) ∘ U L = (Int.castRingHom (ZMod p)) ∘ v0 R := by
    rw [hmod L le_rfl, Nat.sub_self, w.getVert_zero, hL, w.getVert_length]
    simp
  have hne : U L ≠ v0 R := by
    intro h
    have := hpp L le_rfl
    rw [if_neg (by omega), h, Nat.sub_self] at this
    exact hR1 (reg_disj _ _ _ (v0_reg R) this)
  obtain ⟨i, hi⟩ : ∃ i, U L i ≠ v0 R i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hd : ((U L i - v0 R i : ℤ) : ZMod p) = 0 := by
    have := congrFun hfin i
    simp only [Function.comp_apply, eq_intCast] at this
    push_cast
    rw [this, sub_self]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hd
  have h5 := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 hdvd)
  linarith [abs_sub (U L i) (v0 R i), hbd L i, v0_bd R i]

end OMA.P204066w

open OMA.S_mo_204066 OMA.P204066w in
theorem OMA.solution : type_of% @OMA.S_mo_204066.main := by
  refine ⟨1 / (4 * Real.log 4), by positivity, ?_⟩
  intro p hp v w hw
  have := Fact.mk hp
  have hk := key p hp v w hw
  have hL3 := hw.three_le_length
  have h4 := pow_ineq w.length hL3
  have hpZ : (p : ℤ) ≤ 4 ^ w.length := hk.trans (by exact_mod_cast h4)
  have hpR : (p : ℝ) ≤ 4 ^ w.length := by exact_mod_cast hpZ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN : Nat.card (SLp p) ≤ p ^ 4 := by
    have h1 : Nat.card (SLp p) ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h2 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      show Nat.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2),
        Fintype.card_fin]
      ring
    omega
  have hN1 : 0 < Nat.card (SLp p) := Nat.card_pos
  have hlog : Real.log (Nat.card (SLp p)) ≤ 4 * (w.length * Real.log 4) :=
    calc Real.log (Nat.card (SLp p)) ≤ Real.log ((p : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hN)
      _ = 4 * Real.log p := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 4 * Real.log ((4 : ℝ) ^ w.length) := by
          have := Real.log_le_log hp0 hpR
          linarith
      _ = 4 * (w.length * Real.log 4) := by rw [Real.log_pow]
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith
