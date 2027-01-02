import OMAStatements.S_mo_401421_c2
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Compact

open OMA.S_mo_401421_c2

section
variable {M : Type} {D : Calculus M} {f : M → ℝ} {r : ℝ}

private lemma affineEnergy (h : HyperbolicLaws D) (ef : eigen D f r)
    {c s : ℝ} {g : M → ℝ} (eg : eigen D g s) (hg : ∀ p, f p ^ 2 = c + g p) :
    ∃ a b : ℝ, energy D f = (fun p => a + b * square f p) := by
  have e : square f = fun p => c + 1 * g p := by
    funext p
    simp only [square,one_mul,hg]
  refine ⟨c*s/2, r-s/2, ?_⟩
  funext p
  have eq := (h.product _ ef.1 p).1
  rw [e, (h.affine _ eg.1 _ _ p).1, eg.2,ef.2] at eq
  simp only [square]
  linear_combination -eq / 2 + s / 2 * hg p

private lemma hessianIdentity (h : HyperbolicLaws D) (ef : eigen D f r)
    {a b : ℝ} (e : energy D f = (fun p => a + b * square f p)) (p : M) :
    hessianSq D f p = b * (energy D f p - r * f p ^ 2) + (r+1) * energy D f p := by
  have lapf : lap D f = fun p => 0 + (-r) * f p := by
    funext x
    rw [ef.2,zero_add]
  have eq := h.bochner _ ef.1 p
  have hg : lap D (energy D f) p = b * lap D (square f) p := by
    rw [e]
    exact (h.affine _ (h.sq _ ef.1) _ _ _).1
  have ex := (h.affine f ef.1 0 (-r) p).2.1
  have ey := (h.affine f ef.1 0 (-r) p).2.2
  rw [lapf,ex,ey,hg,(h.product _ ef.1 p).1,ef.2] at eq
  unfold energy at eq ⊢
  linear_combination -eq / 2

private lemma atNodal (h : HyperbolicLaws D) (ef : eigen D f r)
    {a b : ℝ} (e : energy D f = (fun p => a + b * square f p)) (p : M)
    (hp : f p = 0) (hg : 0 < energy D f p) : b = -r-1 := by
  obtain ⟨ex,ey⟩ := h.gradEnergy _ ef.1 p
  obtain ⟨_,px,py⟩ := h.product _ ef.1 p
  obtain ⟨_,ax,ay⟩ := h.affine _ (h.sq _ ef.1) a b p
  rw [e,ax,px,hp] at ex
  rw [e,ay,py,hp] at ey
  have ht := ef.2 p
  rw [lap,hp] at ht
  have u : D.xx f p * D.dx f p + D.xy f p * D.dy f p = 0 := by linarith
  have v : D.xy f p * D.dx f p - D.xx f p * D.dy f p = 0 := by
    linear_combination -ey / 2 - D.dy f p * ht
  have hu : D.xx f p * energy D f p = 0 := by
    unfold energy
    linear_combination D.dx f p * u - D.dy f p * v
  have hv : D.xy f p * energy D f p = 0 := by
    unfold energy
    linear_combination D.dy f p * u + D.dx f p * v
  have zx := (mul_eq_zero.mp hu).resolve_right hg.ne'
  have zy := (mul_eq_zero.mp hv).resolve_right hg.ne'
  have zz : D.yy f p = 0 := by linarith
  have k : hessianSq D f p = 0 := by simp [hessianSq,zx,zy,zz]
  have idn := hessianIdentity h ef e p
  rw [k,hp] at idn
  have hk : (b+r+1) * energy D f p = 0 := by linear_combination -idn
  linarith [(mul_eq_zero.mp hk).resolve_right hg.ne']

private lemma obstacle (h : HyperbolicLaws D) (ef : eigen D f r) (hr : 0 < r)
    {a b : ℝ} (e : energy D f = (fun p => a + b * square f p))
    (p z : M) (hp : f p ≠ 0) (hc : extremeTest D f p) (hz : f z = 0) : False := by
  obtain ⟨hc,hd⟩ := hc
  have ht := ef.2 p
  have tr : 0 < lap D f p ^ 2 := sq_pos_of_ne_zero
    (by rw [ht]; exact mul_ne_zero (neg_ne_zero.mpr hr.ne') hp)
  have bounds : 0 < hessianSq D f p ∧ hessianSq D f p ≤ lap D f p ^ 2 := by
    unfold hessianSq
    unfold lap at tr ⊢
    constructor
    · nlinarith [sq_nonneg (D.xx f p-D.yy f p),sq_nonneg (D.xy f p)]
    · linarith
  have k := hessianIdentity h ef e p
  rw [hc] at k
  have h0 := congrFun e p
  rw [hc] at h0
  simp only [square] at h0
  have eq : hessianSq D f p = r * a := by linear_combination k + r * h0
  have hg : 0 < energy D f z := by
    rw [e]
    simp only [square,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    by_contra hneg
    linarith [bounds.1,mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hneg)]
  rw [atNodal h ef e z hz hg] at k
  have h1 := bounds.2
  rw [ht,k] at h1
  linarith [mul_pos hr (sq_pos_of_ne_zero hp)]

end

theorem OMA.solution : type_of% @OMA.S_mo_401421_c2.main := by
  intro _ _ X _ _ _ D h f r hr ef cont nonzero
  rintro ⟨c,s,g,eg,hg⟩
  obtain ⟨a,b,e⟩ := affineEnergy h ef eg hg
  obtain ⟨p,_,pmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  obtain ⟨q,_,qmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.continuousOn
  have hi (x : X) : f x ≤ f p := pmax (Set.mem_univ x)
  have lo (x : X) : f q ≤ f x := qmin (Set.mem_univ x)
  obtain ⟨pcrit,pu⟩ := h.atMax f ef.1 p hi
  obtain ⟨qcrit,ql⟩ := h.atMin f ef.1 q lo
  rw [ef.2] at pu ql
  have hq : f q ≤ 0 := by
    by_contra e'
    linarith [mul_pos hr (lt_of_not_ge e')]
  have hp : 0 ≤ f p := by
    by_contra e'
    linarith [mul_neg_of_pos_of_neg hr (lt_of_not_ge e')]
  obtain ⟨z,hz⟩ := intermediate_value_univ q p cont (show (0:ℝ) ∈ Set.Icc (f q) (f p)
    from ⟨hq,hp⟩)
  by_cases p0 : f p = 0
  · obtain ⟨x,hx⟩ := nonzero
    have q0 : f q ≠ 0 := by
      intro e'
      apply hx
      linarith [lo x, hi x]
    exact obstacle h ef hr e q z q0 qcrit hz
  · exact obstacle h ef hr e p z p0 pcrit hz
