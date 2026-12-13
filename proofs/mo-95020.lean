import OMAStatements.S_mo_95020
import Mathlib.Tactic

namespace W18J

variable {K : Type} [Field K]

def addV (v w : K × K × K) : K × K × K := (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2)
def smulV (t : K) (v : K × K × K) : K × K × K := (t * v.1, t * v.2.1, t * v.2.2)
def IsLin (l : K × K × K → K) : Prop :=
  (∀ v w, l (addV v w) = l v + l w) ∧ (∀ t v, l (smulV t v) = t * l v)
def IsLinMap (L : K × K × K → K × K × K) : Prop :=
  (∀ v w, L (addV v w) = addV (L v) (L w)) ∧ (∀ t v, L (smulV t v) = smulV t (L v))
def IsQuadMap (Q : K × K × K → K × K × K) : Prop :=
  ∀ t v, Q (smulV t v) = smulV (t * t) (Q v)
def CE (f2 f3 g2 g3 : K × K × K → K) : Prop :=
  ∃ (L Linv Q : K × K × K → K × K × K) (u0 : K) (u1 : K × K × K → K),
    IsLinMap L ∧ IsLinMap Linv ∧ (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
    IsQuadMap Q ∧ u0 ≠ 0 ∧ IsLin u1 ∧
    (∀ v, f2 (L v) = u0 * g2 v) ∧
    (∀ v, (f2 (addV (L v) (Q v)) - f2 (L v) - f2 (Q v)) + f3 (L v) =
      u0 * g3 v + u1 v * g2 v)

theorem L_nz (f2 f3 g2 g3 : K × K × K → K) (H : CE f2 f3 g2 g3) (hg : g2 (1, 0, 0) = 1) :
    ¬ ∀ v, f2 v = 0 := by
  intro hf
  obtain ⟨L, Linv, Q, u0, u1, -, -, -, -, -, hu0, -, h2eq, -⟩ := H
  have := h2eq (1, 0, 0)
  rw [hf, hg, mul_one] at this
  exact hu0 this.symm

theorem L_rank (h2 : (2:K) ≠ 0) (f2 f3 g2 g3 lam : K × K × K → K) (c : K) (hc : c ≠ 0)
    (hlam : IsLin lam) (hf : ∀ v, f2 v = c * (lam v * lam v)) (g1 : g2 (1, 0, 0) = 1)
    (g2' : g2 (0, 1, 0) = 1) (g3' : g2 (1, 1, 0) = 2) : ¬ CE f2 f3 g2 g3 := by
  rintro ⟨L, Linv, Q, u0, u1, ⟨hLa, -⟩, -, -, -, -, hu0, -, h2eq, -⟩
  have e1 := h2eq (1, 0, 0)
  have e2 := h2eq (0, 1, 0)
  have e3 := h2eq (1, 1, 0)
  have hsum : ((1:K), (1:K), (0:K)) = addV (1, 0, 0) (0, 1, 0) := by simp [addV]
  rw [g3', hsum, hLa, hf, hlam.1] at e3
  rw [hf, g1] at e1
  rw [hf, g2'] at e2
  have hab : (2 * c) * (lam (L (1, 0, 0)) * lam (L (0, 1, 0))) = 0 := by
    linear_combination e3 - e1 - e2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left (mul_ne_zero h2 hc)) with ha | hb
  · rw [ha] at e1; exact hu0 (by linear_combination -e1)
  · rw [hb] at e2; exact hu0 (by linear_combination -e2)

theorem L_resid (f2 f3 g2 g3 lam h : K × K × K → K) (c : K) (hc : c ≠ 0) (hlam : IsLin lam)
    (hf : ∀ v, f2 v = c * (lam v * lam v)) (hf3 : ∀ v, f3 v = lam v * h v) (w : K × K × K)
    (hw2 : g2 w = 0) (hw3 : g3 w ≠ 0) : ¬ CE f2 f3 g2 g3 := by
  rintro ⟨L, Linv, Q, u0, u1, -, -, -, -, -, hu0, -, h2eq, h3eq⟩
  have e2 := h2eq w
  rw [hf, hw2, mul_zero] at e2
  have hμ : lam (L w) = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hc)
  have e3 := h3eq w
  simp only [hf, hf3, hlam.1, hμ, hw2] at e3
  have : u0 * g3 w = 0 := by linear_combination -e3
  exact hw3 ((mul_eq_zero.mp this).resolve_left hu0)

theorem L_bin (F3 G3 : K × K × K → K)
    (H : CE (fun v => v.1 * v.1) F3 (fun v => v.1 * v.1) G3) :
    ∃ p q r s u0 : K, u0 ≠ 0 ∧ p * s - q * r ≠ 0 ∧
      ∀ y z : K, F3 (0, p * y + q * z, r * y + s * z) = u0 * G3 (0, y, z) := by
  obtain ⟨L, Linv, Q, u0, u1, ⟨hLa, hLs⟩, -, -, hinv, -, hu0, -, h2eq, h3eq⟩ := H
  have hx : ∀ v : K × K × K, v.1 = 0 → (L v).1 = 0 := by
    intro v hv
    have := h2eq v
    simp only [hv, mul_zero] at this
    exact mul_self_eq_zero.mp this
  have hLyz : ∀ y z : K, L (0, y, z) = (0, (L (0,1,0)).2.1 * y + (L (0,0,1)).2.1 * z,
      (L (0,1,0)).2.2 * y + (L (0,0,1)).2.2 * z) := by
    intro y z
    have hdec : ((0:K), y, z) = addV (smulV y (0, 1, 0)) (smulV z (0, 0, 1)) := by
      simp [addV, smulV]
    rw [hdec, hLa, hLs, hLs]
    have h1 := hx (0, 1, 0) rfl
    have h2 := hx (0, 0, 1) rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [addV, smulV, h1, h2]; ring
    · simp only [addV, smulV]; ring
    · simp only [addV, smulV]; ring
  have hF : ∀ y z : K, F3 (L (0, y, z)) = u0 * G3 (0, y, z) := by
    intro y z
    have := h3eq (0, y, z)
    simp only [addV, hx (0, y, z) rfl] at this
    linear_combination this
  have hL0 : L (0, 0, 0) = (0, 0, 0) := by rw [hLyz]; simp
  have hinj : ∀ y z : K, L (0, y, z) = (0, 0, 0) → y = 0 ∧ z = 0 := by
    intro y z hyz
    have := congrArg Linv (hyz.trans hL0.symm)
    rw [hinv, hinv] at this
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.1, this.2.2⟩
  generalize (L (0,1,0)).2.1 = p at hLyz
  generalize (L (0,0,1)).2.1 = q at hLyz
  generalize (L (0,1,0)).2.2 = r at hLyz
  generalize (L (0,0,1)).2.2 = s at hLyz
  refine ⟨p, q, r, s, u0, hu0, ?_, fun y z => by rw [← hLyz]; exact hF y z⟩
  intro hdet
  have hA := hinj s (-r) (by
    rw [hLyz]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
    · linear_combination hdet
    · ring)
  have hB := hinj (-q) p (by
    rw [hLyz]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
    · ring
    · linear_combination hdet)
  have hC := hinj 1 0 (by
    rw [hLyz]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
    · rw [hB.2, neg_eq_zero.mp hB.1]; ring
    · rw [neg_eq_zero.mp hA.2, hA.1]; ring)
  exact one_ne_zero hC.1

theorem coeffs (h2 : (2:K) ≠ 0) (a0 a1 a2 a3 b0 b1 b2 b3 u0 : K)
    (hE : ∀ y z : K, a0*y^3 + a1*y^2*z + a2*y*z^2 + a3*z^3 =
      u0 * (b0*y^3 + b1*y^2*z + b2*y*z^2 + b3*z^3)) :
    a0 = u0*b0 ∧ a1 = u0*b1 ∧ a2 = u0*b2 ∧ a3 = u0*b3 := by
  have e10 := hE 1 0
  have e01 := hE 0 1
  have e11 := hE 1 1
  have e1m := hE 1 (-1)
  have ha1 : 2 * a1 = 2 * (u0*b1) := by linear_combination e11 - e1m - 2 * e01
  have ha2 : 2 * a2 = 2 * (u0*b2) := by linear_combination e11 + e1m - 2 * e10
  exact ⟨by linear_combination e10, mul_left_cancel₀ h2 ha1, mul_left_cancel₀ h2 ha2,
    by linear_combination e01⟩

def disc (c0 c1 c2 c3 : K) : K :=
  c1^2*c2^2 - 4*c0*c2^3 - 4*c1^3*c3 - 27*c0^2*c3^2 + 18*c0*c1*c2*c3

theorem disc_D4 (p q r s : K) : disc (r*p^2 + r^3) (2*p*q*r + s*p^2 + 3*r^2*s)
    (r*q^2 + 2*p*q*s + 3*r*s^2) (s*q^2 + s^3) = (p*s - q*r)^6 * (-4) := by
  unfold disc; ring

theorem disc_D5 (p q r s : K) : disc (r*p^2) (2*p*q*r + s*p^2) (r*q^2 + 2*p*q*s) (s*q^2) = 0 := by
  unfold disc; ring

theorem disc_E (p q r s : K) : disc (p^3) (3*p^2*q) (3*p*q^2) (q^3) = 0 := by
  unfold disc; ring

theorem h4ne (h2 : (2:K) ≠ 0) : (4:K) ≠ 0 := by
  rw [show (4:K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

theorem pairA (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (r*p^2 + r^3) (2*p*q*r + s*p^2 + 3*r^2*s)
    (r*q^2 + 2*p*q*s + 3*r*s^2) (s*q^2 + s^3) 0 1 0 0 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hd := disc_D4 p q r s
  rw [c0, c1, c2, c3] at hd
  unfold disc at hd
  have : (p*s - q*r)^6 * 4 = 0 := by linear_combination hd
  rcases mul_eq_zero.mp this with h | h
  · exact hdet ((pow_eq_zero_iff (by norm_num)).mp h)
  · exact h4ne h2 h

theorem pairB (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (r*p^2) (2*p*q*r + s*p^2) (r*q^2 + 2*p*q*s) (s*q^2)
    0 1 0 1 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hd := disc_D5 p q r s
  rw [c0, c1, c2, c3] at hd
  unfold disc at hd
  have : u0^4 * 4 = 0 := by linear_combination -hd
  rcases mul_eq_zero.mp this with h | h
  · exact hu0 ((pow_eq_zero_iff (by norm_num)).mp h)
  · exact h4ne h2 h

theorem pairC (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.1) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (r*p^2 + r^3) (2*p*q*r + s*p^2 + 3*r^2*s)
    (r*q^2 + 2*p*q*s + 3*r*s^2) (s*q^2 + s^3) 1 0 0 0 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hd := disc_D4 p q r s
  rw [c0, c1, c2, c3] at hd
  unfold disc at hd
  have : (p*s - q*r)^6 * 4 = 0 := by linear_combination hd
  rcases mul_eq_zero.mp this with h | h
  · exact hdet ((pow_eq_zero_iff (by norm_num)).mp h)
  · exact h4ne h2 h

theorem pairD (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.1) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (p^3) (3*p^2*q) (3*p*q^2) (q^3) 0 1 0 1 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hd := disc_E p q r s
  rw [c0, c1, c2, c3] at hd
  unfold disc at hd
  have : u0^4 * 4 = 0 := by linear_combination -hd
  rcases mul_eq_zero.mp this with h | h
  · exact hu0 ((pow_eq_zero_iff (by norm_num)).mp h)
  · exact h4ne h2 h

theorem pairE (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.1) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (r*p^2) (2*p*q*r + s*p^2) (r*q^2 + 2*p*q*s) (s*q^2)
    1 0 0 0 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hp : p ≠ 0 := by rintro rfl; apply hu0; linear_combination -c0
  have hr : r ≠ 0 := by rintro rfl; apply hu0; linear_combination -c0
  by_cases hq : q = 0
  · subst hq
    have : s * p^2 = 0 := by linear_combination c1
    have hs : s = 0 := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hp)
    apply hdet; rw [hs]; ring
  · have : s * q^2 = 0 := by linear_combination c3
    have hs : s = 0 := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hq)
    have : r * q^2 = 0 := by rw [hs] at c2; linear_combination c2
    exact hr ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hq))

theorem pairF (h2 : (2:K) ≠ 0) : ¬ CE (fun v : K × K × K => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.1) (fun v => v.1 * v.1)
    (fun v => v.2.1 * v.2.1 * v.2.2) := by
  intro H
  obtain ⟨p, q, r, s, u0, hu0, hdet, hE⟩ := L_bin _ _ H
  obtain ⟨c0, c1, c2, c3⟩ := coeffs h2 (p^3) (3*p^2*q) (3*p*q^2) (q^3) 0 1 0 0 u0
    (fun y z => by have := hE y z; try dsimp only at this
                   linear_combination this)
  have hp : p = 0 := (pow_eq_zero_iff (n := 3) (by norm_num)).mp (by linear_combination c0)
  apply hu0; rw [hp] at c1; linear_combination -c1

end W18J

theorem OMA.solution : type_of% @OMA.S_mo_95020.main := by
  intro K _ h2
  dsimp only
  have P1 : ∀ (f2 f3 : K × K × K → K),
      (W18J.CE f2 f3 (fun v => v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) (fun _ => 0) ∨
        W18J.CE f2 f3 (fun v => v.1 * v.1 + v.2.1 * v.2.1) (fun v => v.2.2 * v.2.2 * v.2.2) ∨
        W18J.CE f2 f3 (fun v => v.1 * v.1 + v.2.1 * v.2.1) (fun _ => 0) ∨
        W18J.CE f2 f3 (fun v => v.1 * v.1)
          (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) ∨
        W18J.CE f2 f3 (fun v => v.1 * v.1) (fun v => v.2.1 * v.2.1 * v.2.2) ∨
        W18J.CE f2 f3 (fun v => v.1 * v.1) (fun v => v.2.1 * v.2.1 * v.2.1)) →
      (¬ ∀ v, f2 v = 0) ∧
      (∀ (c : K) (lam : K × K × K → K), c ≠ 0 → W18J.IsLin lam →
        (∀ v, f2 v = c * (lam v * lam v)) →
        ¬ ∃ h2 : K × K × K → K, ∀ v, f3 v = lam v * h2 v) := by
    intro f2 f3 H
    refine ⟨?_, ?_⟩
    · rcases H with H | H | H | H | H | H <;> exact W18J.L_nz f2 f3 _ _ H (by norm_num)
    · rintro c lam hc hlam hf ⟨h, hh⟩
      rcases H with H | H | H | H | H | H
      · exact W18J.L_rank h2 f2 f3 _ _ lam c hc hlam hf (by norm_num) (by norm_num) (by norm_num) H
      · exact W18J.L_rank h2 f2 f3 _ _ lam c hc hlam hf (by norm_num) (by norm_num) (by norm_num) H
      · exact W18J.L_rank h2 f2 f3 _ _ lam c hc hlam hf (by norm_num) (by norm_num) (by norm_num) H
      · exact W18J.L_resid f2 f3 _ _ lam h c hc hlam hf hh (0, 0, 1) (by norm_num) (by norm_num) H
      · exact W18J.L_resid f2 f3 _ _ lam h c hc hlam hf hh (0, 1, 1) (by norm_num) (by norm_num) H
      · exact W18J.L_resid f2 f3 _ _ lam h c hc hlam hf hh (0, 1, 0) (by norm_num) (by norm_num) H
  refine ⟨P1, ?_, ?_, ?_⟩
  · refine ⟨?_, W18J.pairA h2, W18J.pairB h2, W18J.pairC h2, W18J.pairD h2, W18J.pairE h2,
      W18J.pairF h2⟩
    intro c lam f3 hc hlam
    exact ⟨W18J.L_rank h2 (fun v => c * (lam v * lam v)) f3 _ _ lam c hc hlam (fun v => rfl)
        (by norm_num) (by norm_num) (by norm_num),
      W18J.L_rank h2 (fun v => c * (lam v * lam v)) f3 _ _ lam c hc hlam (fun v => rfl)
        (by norm_num) (by norm_num) (by norm_num),
      W18J.L_rank h2 (fun v => c * (lam v * lam v)) f3 _ _ lam c hc hlam (fun v => rfl)
        (by norm_num) (by norm_num) (by norm_num)⟩
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun t v => by ring, ?_⟩
    intro H
    exact (P1 (fun v => v.1 * v.1) (fun _ => 0) H).2 1 (fun v => v.1) one_ne_zero
      ⟨fun v w => rfl, fun t v => rfl⟩ (fun v => (one_mul _).symm)
      ⟨fun _ => 0, fun v => (mul_zero _).symm⟩
  · have P4a : W18J.CE (K := K) (fun v => v.1 * v.1)
        (fun v => 2 * v.1 * (v.2.1 * v.2.1) + v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
        (fun v => v.1 * v.1) (fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2) := by
      refine ⟨fun v => v, fun v => v, fun v => (-(v.2.1 * v.2.1), 0, 0), 1, fun _ => 0,
        ⟨fun v w => rfl, fun t v => rfl⟩, ⟨fun v w => rfl, fun t v => rfl⟩, fun v => rfl,
        fun v => rfl, fun t v => ?_, one_ne_zero, ⟨fun v w => ?_, fun t v => ?_⟩,
        fun v => ?_, fun v => ?_⟩
      · simp only [W18J.smulV]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
      · simp
      · simp
      · simp
      · simp only [W18J.addV]; ring
    have P4b : W18J.CE (K := K) (fun v => v.1 * v.1)
        (fun v => 2 * v.1 * (v.2.1 * v.2.1) + v.2.1 * v.2.1 * v.2.1)
        (fun v => v.1 * v.1) (fun v => v.2.1 * v.2.1 * v.2.1) := by
      refine ⟨fun v => v, fun v => v, fun v => (-(v.2.1 * v.2.1), 0, 0), 1, fun _ => 0,
        ⟨fun v w => rfl, fun t v => rfl⟩, ⟨fun v w => rfl, fun t v => rfl⟩, fun v => rfl,
        fun v => rfl, fun t v => ?_, one_ne_zero, ⟨fun v w => ?_, fun t v => ?_⟩,
        fun v => ?_, fun v => ?_⟩
      · simp only [W18J.smulV]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
      · simp
      · simp
      · simp
      · simp only [W18J.addV]; ring
    exact ⟨P4a, P4b⟩
