import OMAStatements.S_mo_511195_c2
open OMA.S_mo_511195_c2 Projectivization Topology

private noncomputable def g (a b c d : ℂ) (h : a*d-b*c = 1) : V ≃ₗ[ℂ] V where
  toFun v := (a*v.1+b*v.2, c*v.1+d*v.2)
  invFun v := (d*v.1-b*v.2, -c*v.1+a*v.2)
  map_add' := by intro v u; ext <;> simp <;> ring
  map_smul' := by intro k v; ext <;> simp <;> ring
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change d*(a*x+b*y)-b*(c*x+d*y) = x
      linear_combination x * h
    · change -c*(a*x+b*y)+a*(c*x+d*y) = y
      linear_combination y * h
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change a*(d*x-b*y)+b*(-c*x+a*y) = x
      linear_combination x * h
    · change c*(d*x-b*y)+d*(-c*x+a*y) = y
      linear_combination y * h

private lemma detg (a b c d : ℂ) (h : a*d-b*c = 1) : special (g a b c d h) := by
  simpa [special,g] using h

private lemma actMk {E : Type} [AddCommGroup E] [Module ℂ E]
    (A : E ≃ₗ[ℂ] E) (x : E) (h : x ≠ 0) :
    act A (mk ℂ x h) = mk ℂ (A x) (by simpa using h) :=
  Projectivization.map_mk _ _ _ _

private lemma orbit (p : Line) : ∃ A, special A ∧ act A (chart 0) = p := by
  induction p using Projectivization.ind with
  | h x hx =>
    obtain ⟨u,v⟩ := x
    obtain ⟨b,d,e⟩ : ∃ b d : ℂ, u*d-b*v = 1 := by
      by_cases hu : u = 0
      · subst u
        have hv : v ≠ 0 := by simpa using hx
        exact ⟨-v⁻¹,0,by simp [hv]⟩
      · exact ⟨0,u⁻¹,by simp [hu]⟩
    refine ⟨_,detg u b v d e,?_⟩
    rw [chart, actMk, mk_eq_mk_iff']
    exact ⟨1,by simp [g]⟩

private lemma stdEquiv : Equivariant standard := by
  intro A _ p
  induction p using Projectivization.ind with
  | h v hv =>
    rw [actMk, standard, Projectivization.map_mk, Projectivization.map_mk, actMk]
    rfl

private lemma fixed (A : V ≃ₗ[ℂ] V) (p : Line) :
    act (block A) (fixedLine p) = fixedLine p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [fixedLine, Projectivization.map_mk, actMk, mk_eq_mk_iff']
    refine ⟨1,?_⟩
    change (1 : ℂ) • ((0,v) : W) = (A 0,v)
    rw [one_smul, map_zero]

private lemma stabilizer (p : Tw)
    (h : ∀ A, special A → act A (chart 0) = chart 0 → act (block A) p = p) :
    p = standard (chart 0) ∨ ∃ z, p = fixedLine z := by
  induction p using Projectivization.ind with
  | h w hw =>
    obtain ⟨⟨x,y⟩,z⟩ := w
    have u := h _ (detg 1 1 0 1 (by norm_num)) (by
      rw [chart, actMk, mk_eq_mk_iff']
      exact ⟨1,by simp [g]⟩)
    rw [actMk, mk_eq_mk_iff'] at u
    obtain ⟨t,ht⟩ := u
    change (t : ℂ) • (((x,y),z) : W) = ((1*x+1*y,0*x+1*y),z) at ht
    have e := congrArg (fun q : W => q.1.1) ht
    have f := congrArg (fun q : W => q.1.2) ht
    change t*x = 1*x+1*y at e
    change t*y = 0*x+1*y at f
    have hy : y = 0 := by
      have : y^2 = 0 := by linear_combination x*f - y*e
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp this
    subst y
    by_cases hx : x = 0
    · subst x
      have hz : z ≠ 0 := by intro ez; subst z; exact hw rfl
      right
      exact ⟨mk ℂ z hz,by rw [fixedLine, Projectivization.map_mk]; rfl⟩
    have m := h _ (detg (-1) 0 0 (-1) (by norm_num)) (by
      rw [chart, actMk, mk_eq_mk_iff']
      exact ⟨-1,by simp [g]⟩)
    rw [actMk, mk_eq_mk_iff'] at m
    obtain ⟨s,hs⟩ := m
    change (s : ℂ) • (((x,0),z) : W) = (((-1)*x+0*0,0*x+(-1)*0),z) at hs
    have w := congrArg (fun q : W => q.1.1) hs
    change s*x = -1*x+0*0 at w
    have es : s = -1 := mul_right_cancel₀ hx (by simpa using w)
    have hz : z = 0 := by
      have H : s • z = z := congrArg Prod.snd hs
      rw [es, neg_one_smul] at H
      have z1 : -z.1 = z.1 := congrArg Prod.fst H
      have z2 : -z.2 = z.2 := congrArg Prod.snd H
      apply Prod.ext
      · change z.1 = 0
        linear_combination -z1/2
      · change z.2 = 0
        linear_combination -z2/2
    subst z
    left
    rw [standard, chart, Projectivization.map_mk, mk_eq_mk_iff']
    exact ⟨x,by simp⟩

private lemma classify (F : Line → Tw) : Equivariant F ↔
    F = standard ∨ ∃ z, F = fun _ => fixedLine z := by
  constructor
  · intro he
    have h := stabilizer (F (chart 0)) (fun A d e => by rw [← he A d, e])
    rcases h with hf|⟨z,hf⟩
    · left
      funext p
      obtain ⟨A,hd,hA⟩ := orbit p
      rw [← hA, he A hd, hf, stdEquiv A hd]
    · right
      refine ⟨z,?_⟩
      funext p
      obtain ⟨A,hd,hA⟩ := orbit p
      rw [← hA, he A hd, hf, fixed]
  · rintro (rfl|⟨z,rfl⟩)
    · exact stdEquiv
    · exact fun A _ _ => (fixed A z).symm

private lemma compare (a b c d : ℂ) (U : Set ℂ) (hU : U ∈ 𝓝 (0 : ℂ))
    (h : ∀ w ∈ U, c + w*d = (a + w*b)*(w+w^2)) : a = 0 := by
  let L : Polynomial ℂ := Polynomial.C c + Polynomial.X * Polynomial.C d
  let R : Polynomial ℂ := (Polynomial.C a + Polynomial.X * Polynomial.C b) *
    (Polynomial.X + Polynomial.X ^ 2)
  have eq : L = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_of_mem_nhds 0 hU).mono
    intro z hz
    change Polynomial.eval z L = Polynomial.eval z R
    simpa only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using h z hz
  have E (z : ℂ) : c + z*d = (a + z*b)*(z+z^2) := by
    simpa only [L, R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using congrArg (Polynomial.eval z) eq
  linear_combination (E 2 - 6*E 1 + 9*E 0 - 4*E (-1))/6

private lemma obstruction (A : W ≃ₗ[ℂ] W) (U : Set ℂ) (hU : U ∈ 𝓝 (0 : ℂ))
    (h : ∀ w ∈ U, act A (standard (chart w)) = standard (chart (w+w^2))) : False := by
  let e : W := ((1,0),0)
  let f : W := ((0,1),0)
  have col (w : ℂ) (hw : w ∈ U) :
      ∃ t : ℂ, A e + w • A f = t • (((1, w + w^2),0) : W) := by
    have H := h w hw
    rw [standard, chart, chart, Projectivization.map_mk, Projectivization.map_mk,
      actMk, mk_eq_mk_iff'] at H
    obtain ⟨t,ht⟩ := H
    refine ⟨t,?_⟩
    rw [← map_smul, ← map_add, show e + w • f = (((1,w),0) : W) by simp [e,f]]
    exact ht.symm
  have hz : (A e).1.1 = 0 := by
    apply compare (A e).1.1 (A f).1.1 (A e).1.2 (A f).1.2 U hU
    intro z hz
    obtain ⟨t,ht⟩ := col z hz
    have x := congrArg (fun q : W => q.1.1) ht
    have y := congrArg (fun q : W => q.1.2) ht
    change (A e).1.1 + z*(A f).1.1 = t * 1 at x
    change (A e).1.2 + z*(A f).1.2 = t * (z+z^2) at y
    rw [x, mul_one, y]
  obtain ⟨t,ht⟩ := col 0 (mem_of_mem_nhds hU)
  rw [zero_smul,add_zero] at ht
  have : t = 0 := by
    rw [ht] at hz
    change t * 1 = 0 at hz
    simpa using hz
  rw [this, zero_smul] at ht
  have he := A.map_eq_zero_iff.mp ht
  simp [e] at he

theorem OMA.solution : type_of% @OMA.S_mo_511195_c2.main := by
  refine ⟨Projectivization.map_injective _ _, classify, fun w => by ring, ?_⟩
  intro F he hi A U hU h
  rcases (classify F).mp he with rfl|⟨z,rfl⟩
  · exact obstruction A U hU h
  · have eq : chart 0 = chart 1 := hi rfl
    rw [chart, chart, mk_eq_mk_iff'] at eq
    obtain ⟨c,hc⟩ := eq
    simp at hc
    exact one_ne_zero (hc.1.symm.trans hc.2)
