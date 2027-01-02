import OMAStatements.S_mo_441169_c2
open OMA.S_mo_441169_c2
open scoped ComplexConjugate

private lemma realH (q : ℂ) (x y : R) : (H (twist q (lift x)) (twist q (lift y))).im = 0 := by
  simp [H, twist, lift]
  ring

private lemma realF (x : R) (s t : ℝ) :
    frame x (0,s,t) = lift (-s*x.2.1^3, s*x.1^3, -t*x.2.2.2^3, t*x.2.2.1^3) := by
  simp [frame, lift]

private lemma ident (x y : R) (hx : circles x) (hy : circles y) (l : ℂ)
    (e : lift y = l • lift x) : (l = 1 ∧ y = x) ∨ (l = -1 ∧ y = -x) := by
  have hs : (y.1:ℂ) = l*x.1 ∧ (y.2.1:ℂ) = l*x.2.1 ∧
      (y.2.2.1:ℂ) = l*x.2.2.1 ∧ (y.2.2.2:ℂ) = l*x.2.2.2 := by
    simpa [lift, Prod.ext_iff] using e
  obtain ⟨a,b,c,d⟩ := hs
  have h : (x.1:ℂ)^4 + (x.2.1:ℂ)^4 = 1 := by exact_mod_cast hx.1
  have m : (y.1:ℂ)^4 + (y.2.1:ℂ)^4 = 1 := by exact_mod_cast hy.1
  rw [a,b] at m
  have l4 : l^4 = 1 := by linear_combination m - l^4*h
  let r := y.1*x.1^3 + y.2.1*x.2.1^3
  have lr : (r:ℂ) = l := by
    dsimp [r]
    push_cast
    rw [a,b]
    linear_combination l*h
  rw [← lr] at l4
  have r4 : r^4 = 1 := by exact_mod_cast l4
  have r2 : r^2 = 1 := by nlinarith [sq_nonneg (r^2-1), sq_nonneg r]
  have val : (r-1)*(r+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp val with e1|e1
  · have el : l = 1 := by rw [← lr, sub_eq_zero.mp e1, Complex.ofReal_one]
    refine Or.inl ⟨el, ?_⟩
    simpa [el, lift, Prod.ext_iff] using e
  · have el : l = -1 := by rw [← lr, eq_neg_of_add_eq_zero_left e1]; simp
    refine Or.inr ⟨el, ?_⟩
    simpa [el, lift, Prod.ext_iff, ← Complex.ofReal_neg] using e

set_option maxHeartbeats 800000 in
private lemma basis (q : ℂ) (hq : q^4 = -1) (x : R) (hx : circles x) (v : V) :
    polar (twist q (lift x)) (twist q v) = 0 ↔ ∃! p, v = frame x p := by
  rcases x with ⟨a,b,c,d⟩
  rcases v with ⟨u,w,y,z⟩
  change a^4+b^4 = 1 ∧ c^4+d^4 = 1 at hx
  have h : (a:ℂ)^4 + (b:ℂ)^4 = 1 := by exact_mod_cast hx.1
  have k : (c:ℂ)^4 + (d:ℂ)^4 = 1 := by exact_mod_cast hx.2
  have form (U W Y Z : ℂ) :
      polar (twist q (lift (a,b,c,d))) (twist q (U,W,Y,Z)) =
        (a:ℂ)^3*U+b^3*W-(c^3*Y+d^3*Z) := by
    dsimp [polar, twist, lift]
    linear_combination ((c:ℂ)^3*Y+d^3*Z)*hq
  rw [form]
  let coords (m : V) : ℂ × ℂ × ℂ :=
    ((a:ℂ)^3*m.1 + b^3*m.2.1, a*m.2.1 - b*m.1, c*m.2.2.2 - d*m.2.2.1)
  constructor
  · intro ht
    refine ⟨coords (u,w,y,z), ?_, ?_⟩
    · dsimp [coords,frame]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp
      · linear_combination -u*h
      · linear_combination -w*h
      · linear_combination -y*k - (c:ℂ)*ht
      · linear_combination -z*k - (d:ℂ)*ht
    · rintro ⟨r,s,t⟩ eq
      rw [eq]
      dsimp [coords,frame]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
      · linear_combination -r*h
      · linear_combination -s*h
      · linear_combination -t*k
  · rintro ⟨⟨r,s,t⟩, he, _⟩
    simp only [frame, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    linear_combination r*h - r*k

theorem OMA.solution : type_of% @OMA.S_mo_441169_c2.main := by
  refine ⟨IsAlgClosed.exists_pow_nat_eq _ (by decide), ?_⟩
  intro q hq
  have hn : q ≠ 0 := by rintro rfl; simp at hq
  have bij : Function.Bijective (twist q) := by
    constructor
    · rintro ⟨a,b,c,d⟩ ⟨u,v,w,z⟩
      simp [twist,hn]
    · rintro ⟨a,b,c,d⟩
      exact ⟨(a,b,c/q,d/q), by dsimp [twist]; rw [mul_comm q, div_mul_cancel₀ _ hn, mul_comm q, div_mul_cancel₀ _ hn]⟩
  refine ⟨bij, ?_⟩
  intro x hx z
  have h : (x.1:ℂ)^4 + (x.2.1:ℂ)^4 = 1 := by exact_mod_cast hx.1
  have k : (x.2.2.1:ℂ)^4 + (x.2.2.2:ℂ)^4 = 1 := by exact_mod_cast hx.2
  refine ⟨?_, ?_, ?_, basis q hq x hx, ?_⟩
  · intro e
    have a : (x.1:ℂ) = 0 := congrArg Prod.fst e
    have b : (x.2.1:ℂ) = 0 := congrArg (fun v : V => v.2.1) e
    simp [a,b] at h
  · dsimp [quartic,z,twist,lift]
    rw [h, mul_pow, mul_pow, hq]
    linear_combination -k
  · intro y hy l
    constructor
    · intro e
      apply ident x y hx hy l
      apply bij.1
      rw [e]
      change l • twist q (lift x) = twist q (l • lift x)
      simp [twist, lift, mul_left_comm]
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [z, twist, lift]
  · intro s t u v
    rw [realF,realF]
    simp [FS, z,Complex.mul_im,realH]
