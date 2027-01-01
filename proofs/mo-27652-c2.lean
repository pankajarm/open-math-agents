import OMAStatements.S_mo_27652_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Finite.Basic

open OMA.S_mo_27652_c2

variable {K : Type} [Field K]

private theorem divDiff {n : ℕ} {f : K → K} (h : Pol K (n+1) f) (s : K) :
    ∃ g : K → K, Pol K n g ∧ ∀ t, f t - f s = (t-s)*g t := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step a h' =>
      cases h' with
      | c b => exact ⟨_, Pol.c b, fun t => by ring⟩
  | succ n ih =>
    cases h with
    | @step _ a b h' =>
      obtain ⟨g,hg,eq⟩ := ih h'
      refine ⟨_, Pol.step (b s) hg, ?_⟩
      intro t
      have hbt : b t = (t-s)*g t + b s := sub_eq_iff_eq_add.mp (eq t)
      change a+t*b t - (a+s*b s) = _
      rw [hbt]
      ring

private theorem finiteZeros {n : ℕ} {f : K → K} (h : Pol K n f)
    (r : K) (hr : f r ≠ 0) : Set.Finite {t | f t = 0} := by
  induction n generalizing f with
  | zero =>
    cases h with
    | c a =>
      exact Set.finite_empty.subset (fun _ ht => (hr ht).elim)
  | succ n ih =>
    by_cases hx : ∃ s, f s = 0
    · obtain ⟨s,hs⟩ := hx
      obtain ⟨g,hg,eq⟩ := divDiff h s
      have hgr : g r ≠ 0 := by
        intro h0
        have hh := eq r
        rw [hs, h0, mul_zero, sub_zero] at hh
        exact hr hh
      refine ((ih hg hgr).insert s).subset ?_
      intro t ht
      have ht' : f t = 0 := ht
      have hh := (eq t).symm
      rw [ht',hs,sub_zero] at hh
      exact (mul_eq_zero.mp hh).imp_left sub_eq_zero.mp
    · exact Set.finite_empty.subset (fun t ht => (hx ⟨t,ht⟩).elim)

private theorem irreduciblePlanes [Infinite K] (Z W : (Mat K → Prop) → Prop)
    (hz : closedFamily Z) (hw : closedFamily W)
    (cov : ∀ p : Triple K, regular p → Z (plane p) ∨ W (plane p)) :
    (∀ p : Triple K, regular p → Z (plane p)) ∨
      (∀ p : Triple K, regular p → W (plane p)) := by
  by_contra! h
  obtain ⟨⟨p,hp,hpz⟩,q,hq,hqw⟩ := h
  obtain ⟨F,hF,lF,zF⟩ := hz p hp hpz
  obtain ⟨G,hG,lG,zG⟩ := hw q hq hqw
  obtain ⟨n,hn⟩ := lF p q
  obtain ⟨m,hm⟩ := lG p q
  have ha : F (join p q 0) ≠ 0 := by simpa [join] using hF
  have hb : G (join p q 1) ≠ 0 := by simpa [join] using hG
  apply Set.infinite_univ (α := K)
  refine ((finiteZeros hn 0 ha).union (finiteZeros hm 1 hb)).subset ?_
  intro t _
  by_cases ht : regular (join p q t)
  · rcases cov _ ht with h₁ | h₂
    · exact Or.inl (zF _ (Or.inr h₁))
    · exact Or.inr (zG _ (Or.inr h₂))
  · exact Or.inl (zF _ (Or.inl ht))

theorem OMA.solution : type_of% @OMA.S_mo_27652_c2.main := by
  intro R inst
  refine ⟨fun hi => @irreduciblePlanes R inst hi, ?_⟩
  constructor
  · intro A M
    constructor
    · rintro ⟨x,y,rfl⟩
      refine ⟨x+y*A.2.2.2,y,?_⟩
      exact Prod.ext (by simp only [line,point]; ring) rfl
    · rintro ⟨x,y,rfl⟩
      refine ⟨x-y*A.2.2.2,y,?_⟩
      exact Prod.ext (by simp only [line,point]; ring)
        (Prod.ext rfl (Prod.ext rfl (by simp only [line,point]; ring)))
  · intro p hp
    refine ⟨?_,?_,?_⟩
    · intro x y z w he
      simp only [point,Prod.mk.injEq] at he
      obtain ⟨e1,e2,e3,rfl⟩ := he
      refine ⟨rfl,?_⟩
      rcases hp with h|h|h
      · exact mul_right_cancel₀ h (add_left_cancel e1)
      · exact mul_right_cancel₀ h e2
      · exact mul_right_cancel₀ h e3
    · rintro _ _ ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
      refine ⟨x*z+y*w*p.2.1*p.2.2,x*w+y*z+y*w*p.1,?_⟩
      simp only [point,product,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring,by ring⟩
    · intro q hq
      constructor
      · intro he
        obtain ⟨x,y,e⟩ := (he (point q 0 1)).mpr ⟨0,1,rfl⟩
        simp only [point,Prod.mk.injEq,zero_add,one_mul] at e
        obtain ⟨e1,e2,e3,hx⟩ := e
        subst x
        rw [zero_add] at e1
        refine ⟨y,?_,Prod.ext e1 (Prod.ext e2 e3)⟩
        intro hy
        subst y
        rcases hq with h|h|h <;> simp_all
      · rintro ⟨r,hr,rfl⟩ M
        constructor
        · rintro ⟨x,y,rfl⟩
          refine ⟨x,y/r,?_⟩
          simp only [point,← mul_assoc,div_mul_cancel₀ y hr]
        · rintro ⟨x,y,rfl⟩
          refine ⟨x,y*r,?_⟩
          simp only [point,mul_assoc]
