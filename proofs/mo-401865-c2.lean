import OMAStatements.S_mo_401865_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_401865_c2

private lemma invariant (x : Point) (s t : ℝ) (hs : s^2 = 1) (_ht : t^2 = 1) :
    value (act x s t) = value x := by
  calc
    _ = s^2 * value x := by simp only [value, act]; ring
    _ = _ := by rw [hs,one_mul]

private lemma unique {x : Point} {i j : Label} (hi : orbit x i) (hj : orbit x j) :
    i = j := by
  obtain ⟨s,t,hs,ht,rfl⟩ := hi
  obtain ⟨u,v,hu,hv,eq⟩ := hj
  have he := congrArg value eq
  rw [invariant _ _ _ hs ht, invariant _ _ _ hu hv] at he
  cases i <;> cases j <;> norm_num [rep,value] at *

private lemma offDiag {z k t : ℝ} (ht : k ≠ t) (hz : t*z = k*z) : z = 0 := by
  by_contra h
  exact ht (mul_right_cancel₀ h hz.symm)

private lemma components {x y : Point} :
    x.u = y.u → x.v = y.v → x.a = y.a → x.b = y.b → x.c = y.c → x.d = y.d → x = y := by
  cases x
  cases y
  simp only [Point.mk.injEq]
  exact fun a b c d e f => ⟨a,b,c,d,e,f⟩

private lemma polar {x : Point} {r k : ℝ} (h : critical x r k) (hv : x.v = 0) :
    regular x r k ∧ ∃ i, orbit x i := by
  obtain ⟨⟨hc,hs⟩,ha,_,hu,hb,hc',hd⟩ := h
  have hu2 : x.u^2 = 1 := by simpa [hv] using hc
  have ha2 : x.a^2 ≤ 1 := by
    linarith only [hs, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  have big : 16 ≤ k^2 := by
    have e := congrArg (fun x => x^2) hu
    rw [mul_pow,mul_pow,hu2] at e
    linarith only [e, mul_le_mul_of_nonneg_left ha2 (sq_nonneg k)]
  have k1 : k ≠ 1 := by intro e; rw [e] at big; norm_num at big
  have k2 : k ≠ 2 := by intro e; rw [e] at big; norm_num at big
  have k3 : k ≠ 3 := by intro e; rw [e] at big; norm_num at big
  have zb : x.b = 0 := offDiag k1 (by simpa using hb)
  have zc := offDiag k2 hc'
  have zd := offDiag k3 hd
  have aa : x.a^2 = 1 := by simpa [zb,zc,zd] using hs
  have ua : x.a ≠ 0 := by intro e; simp [e] at aa
  have uu : x.u ≠ 0 := by intro e; simp [e] at hu2
  have rr : r ≠ 0 := by
    intro e
    rw [e,zero_mul] at ha
    exact ua (by linarith only [ha])
  constructor
  · intro y l m ht ht' _ ev _ eb ec ed
    rw [hv,zero_mul,add_zero] at ht
    simp only [zb,zc,zd,zero_mul,add_zero] at ht'
    rw [hv,mul_zero] at ev
    rw [zb,mul_zero] at eb
    rw [zc,mul_zero] at ec
    rw [zd,mul_zero] at ed
    exact ⟨(mul_eq_zero.mp ht).resolve_left uu,
      (mul_eq_zero.mp ev).resolve_left (neg_ne_zero.mpr rr),
      (mul_eq_zero.mp ht').resolve_left ua,
      offDiag k1 (by linarith only [eb]), offDiag k2 (by linarith only [ec]),
      offDiag k3 (by linarith only [ed])⟩
  · rcases mul_eq_zero.mp (show (x.a-x.u)*(x.a+x.u)=0 by linarith only [aa,hu2]) with e|e
    · refine ⟨.north,x.u,1,hu2,by norm_num,?_⟩
      have ea : x.a = x.u := by linarith only [e]
      apply components <;> simp [rep,act,hv,ea,zb,zc,zd]
    · refine ⟨.south,x.u,1,hu2,by norm_num,?_⟩
      have ea : x.a = -x.u := by linarith only [e]
      apply components <;> simp [rep,act,hv,ea,zb,zc,zd]

private lemma freeCase {x : Point} {r k : ℝ} (h : critical x r k) (hv : x.v ≠ 0) :
    regular x r k ∧ ∃ i, orbit x i := by
  obtain ⟨⟨hc,hs⟩,ha,hr,hu,hb,hc',hd⟩ := h
  have zr := (mul_eq_zero.mp hr.symm).resolve_right hv
  subst r
  have za : x.a = 0 := by rw [zero_mul] at ha; linarith only [ha]
  have zu : x.u = 0 := by rw [za,mul_zero] at hu; linarith only [hu]
  have vv : x.v^2 = 1 := by simpa [zu] using hc
  have alt : k = 1 ∨ k = 2 ∨ k = 3 := by
    by_cases h1 : k = 1
    · exact .inl h1
    by_cases h2 : k = 2
    · exact .inr (.inl h2)
    by_cases h3 : k = 3
    · exact .inr (.inr h3)
    have zb : x.b = 0 := offDiag h1 (by simpa using hb)
    simp [za,zb,offDiag h2 hc',offDiag h3 hd] at hs
  constructor
  · intro y l m ht ht' ea _ eu eb ec ed
    rw [zu,zero_mul,zero_add] at ht
    rw [zu,mul_zero,zero_mul,sub_zero] at ea
    have ya : y.a = 0 := by linarith only [ea]
    rw [za,mul_zero,ya,mul_zero,sub_zero] at eu
    refine ⟨by linarith only [eu],(mul_eq_zero.mp ht).resolve_left hv,ya,?_⟩
    rcases alt with rfl|rfl|rfl
    · have zc : x.c = 0 := by linarith only [hc']
      have zd : x.d = 0 := by linarith only [hd]
      have nz : x.b ≠ 0 := by intro e; simp [za,e,zc,zd] at hs
      simp only [za,zc,zd,zero_mul,mul_zero,zero_add,add_zero] at ht' ec ed
      exact ⟨(mul_eq_zero.mp ht').resolve_left nz,by linarith only [ec],by linarith only [ed]⟩
    · have zb : x.b = 0 := by linarith only [hb]
      have zd : x.d = 0 := by linarith only [hd]
      have nz : x.c ≠ 0 := by intro e; simp [za,zb,e,zd] at hs
      simp only [za,zb,zd,zero_mul,mul_zero,zero_add,add_zero] at ht' eb ed
      exact ⟨by linarith only [eb],(mul_eq_zero.mp ht').resolve_left nz,by linarith only [ed]⟩
    · have zb : x.b = 0 := by linarith only [hb]
      have zc : x.c = 0 := by linarith only [hc']
      have nz : x.d ≠ 0 := by intro e; simp [za,zb,zc,e] at hs
      simp only [za,zb,zc,zero_mul,mul_zero,zero_add,add_zero] at ht' eb ec
      exact ⟨by linarith only [eb],by linarith only [ec],(mul_eq_zero.mp ht').resolve_left nz⟩
  · rcases alt with rfl|rfl|rfl
    · have zc : x.c = 0 := by linarith only [hc']
      have zd : x.d = 0 := by linarith only [hd]
      refine ⟨.first,x.b,x.v,by simpa [za,zc,zd] using hs,vv,?_⟩
      apply components <;> simp [rep,act,zu,za,zc,zd]
    · have zb : x.b = 0 := by linarith only [hb]
      have zd : x.d = 0 := by linarith only [hd]
      refine ⟨.second,x.c,x.v,by simpa [za,zb,zd] using hs,vv,?_⟩
      apply components <;> simp [rep,act,zu,za,zb,zd]
    · have zb : x.b = 0 := by linarith only [hb]
      have zc : x.c = 0 := by linarith only [hc']
      refine ⟨.third,x.d,x.v,by simpa [za,zb,zc] using hs,vv,?_⟩
      apply components <;> simp [rep,act,zu,za,zb,zc]

theorem OMA.solution : type_of% @OMA.S_mo_401865_c2.main := by
  refine ⟨invariant,?_,?_,?_,?_⟩
  · intro i
    cases i
    · exact ⟨4,4,by norm_num [critical,onSphere,rep]⟩
    · exact ⟨-4,-4,by norm_num [critical,onSphere,rep]⟩
    · exact ⟨0,1,by norm_num [critical,onSphere,rep]⟩
    · exact ⟨0,2,by norm_num [critical,onSphere,rep]⟩
    · exact ⟨0,3,by norm_num [critical,onSphere,rep]⟩
  · intro x r k hx
    obtain ⟨reg,i,hi⟩ := (em (x.v = 0)).elim (polar hx) (freeCase hx)
    exact ⟨reg,i,hi,fun _ hj => unique hj hi⟩
  · intro p q f h
    unfold handleBounds at h
    unfold total
    omega
  · intro n D b fixed free hb hf hu orbits
    have le := Finset.sum_le_sum hu
    have eq := Finset.sum_eq_sum_iff_of_le hu
    rw [hb,Finset.sum_add_distrib,← Finset.mul_sum] at le eq
    unfold orbits
    rw [Finset.sum_add_distrib,← eq]
    omega
