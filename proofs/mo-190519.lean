import OMAStatements.S_mo_190519

namespace OMA.S_mo_190519.Sol2

variable {G : Type} [Group G] (c : G → G → Circle)

theorem mss (a b : G) (x y : ℂ) :
    mul c (Finsupp.single a x) (Finsupp.single b y) = Finsupp.single (a * b) (x * y * (c a b : ℂ)) := by
  simp [mul]

theorem m0l (y : G →₀ ℂ) : mul c 0 y = 0 := by simp [mul]

theorem m0r (x : G →₀ ℂ) : mul c x 0 = 0 := by simp [mul]

theorem mal (x x' y : G →₀ ℂ) : mul c (x + x') y = mul c x y + mul c x' y := by
  unfold mul
  rw [Finsupp.sum_add_index']
  · intro g; simp
  · intro g a1 a2
    rw [← Finsupp.sum_add]
    congr 1; funext h b
    rw [add_mul, add_mul, Finsupp.single_add]

theorem mar (x y y' : G →₀ ℂ) : mul c x (y + y') = mul c x y + mul c x y' := by
  unfold mul
  rw [← Finsupp.sum_add]
  congr 1; funext g a
  rw [Finsupp.sum_add_index']
  · intro h; simp
  · intro h b1 b2
    rw [mul_add, add_mul, Finsupp.single_add]

theorem coeq {a b : G} {x y : ℂ} (h : Finsupp.single a x = Finsupp.single b y) (hab : a = b) : x = y := by
  subst hab
  exact Finsupp.single_injective a h

end OMA.S_mo_190519.Sol2

open OMA.S_mo_190519 OMA.S_mo_190519.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_190519.main := by
  have realize : ∀ (G : Type) [Group G] (c : G → G → Circle) (ω : G → G → G → Circle),
      (Realizes c ω ↔ ∀ g h k, ω g h k = c g h * c (g * h) k / (c h k * c g (h * k))) := by
    intro G _ c ω
    constructor
    · intro hR g h k
      have := hR g h k
      simp only [e, mss, Finsupp.smul_single, smul_eq_mul] at this
      have h2 := coeq this (mul_assoc g h k)
      rw [eq_div_iff_mul_eq']
      apply Subtype.ext
      simp only [Circle.coe_mul]
      linear_combination -h2
    · intro hω g h k
      simp only [e, mss, Finsupp.smul_single, smul_eq_mul]
      rw [mul_assoc g h k, hω]
      congr 1
      simp only [Circle.coe_div, Circle.coe_mul]
      have := Circle.coe_ne_zero (c h k)
      have := Circle.coe_ne_zero (c g (h * k))
      field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro G _ c
    constructor
    · intro hA g h k
      have := hA (e g) (e h) (e k)
      simp only [e, mss] at this
      have h2 := coeq this (mul_assoc g h k)
      apply Subtype.ext
      simp only [Circle.coe_mul]
      linear_combination h2
    · intro hc x y z
      have hc' : ∀ g h k, (c g h : ℂ) * c (g * h) k = c h k * c g (h * k) := by
        intro g h k; rw [← Circle.coe_mul, ← Circle.coe_mul, hc]
      induction x using Finsupp.induction_linear with
      | zero => simp [m0l]
      | add x x' ihx ihx' => rw [mal, mal, mal, ihx, ihx']
      | single a xa =>
      induction y using Finsupp.induction_linear with
      | zero => simp [m0l, m0r]
      | add y y' ihy ihy' => rw [mar, mal, mal, mar, ihy, ihy']
      | single b yb =>
      induction z using Finsupp.induction_linear with
      | zero => simp [m0r]
      | add z z' ihz ihz' => rw [mar, mar, mar, ihz, ihz']
      | single k zk =>
      rw [mss, mss, mss, mss, mul_assoc a b k]
      congr 1
      linear_combination (xa * yb * zk) * hc' a b k
  · intro G _ c ω
    refine ⟨realize G c ω, fun hR => ?_⟩
    rw [realize] at hR
    intro g h k l
    rw [hR, hR, hR, hR, hR]
    apply Subtype.ext
    simp only [Circle.coe_div, Circle.coe_mul, mul_assoc]
    have := fun x y : G => Circle.coe_ne_zero (c x y)
    have h1 := this g h; have h2 := this k l; have h3 := this h k
    have h4 := this g (h * k); have h5 := this h (k * l); have h6 := this g (h * (k * l))
    have h7 := this g (h * k * l); have h8 := this (g * h) (k * l)
    simp only [mul_assoc] at h7
    field_simp
  · set a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1 with ha
    have key : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = a := by decide
    have haa : a * a = 1 := by decide
    have h1a : (1 : Multiplicative (ZMod 2)) ≠ a := by decide
    clear_value a
    refine ⟨fun g h k => if g = a ∧ h = a ∧ k = a then -1 else 1, ?_, ?_, ?_⟩
    · intro g h k l
      rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
        rcases key k with rfl | rfl <;> rcases key l with rfl | rfl <;> simp [h1a, haa]
    · intro g h k
      dsimp only
      split_ifs <;> simp
    · intro c hR
      rw [realize] at hR
      have h1 := hR a 1 a
      have h2 := hR a a a
      simp only [h1a, haa, mul_one, one_mul, true_and, false_and, and_false, if_false, if_true] at h1 h2
      have e1 := congrArg (fun z : Circle => (z : ℂ)) h1
      have e2 := congrArg (fun z : Circle => (z : ℂ)) h2
      simp only [Circle.coe_div, Circle.coe_mul, Circle.coe_one, Circle.coe_neg] at e1 e2
      have n1 := Circle.coe_ne_zero (c a a)
      have n2 := Circle.coe_ne_zero (c a 1)
      have n3 := Circle.coe_ne_zero (c 1 a)
      field_simp at e1 e2
      have : (2 : ℂ) * (c a 1 : ℂ) = 0 := by linear_combination -e2 - e1
      simp [n2] at this
