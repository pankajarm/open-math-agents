import OMAStatements.S_mo_272841_c2
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Projective

open OMA.S_mo_272841_c2
variable {K : Type} [DivisionRing K] {X Y W : DMod K}

private lemma splitExists (X : DMod K) : Nonempty (Split X) := by
  obtain ⟨l, hl⟩ := X.d.rangeRestrict.exists_rightInverse_of_surjective X.d.range_rangeRestrict
  obtain ⟨j, hj⟩ := (boundaries X).mkQ.exists_rightInverse_of_surjective
    (boundaries X).range_mkQ
  have dl (b : B X) : X.d (l b) = b.val :=
    congrArg Subtype.val (LinearMap.congr_fun hl b)
  have db (b : B X) : X.d b.val = 0 := by
    obtain ⟨v,hv⟩ := b.property
    rw [← hv, X.sq]
  have dj (h : H X) : X.d (j h).val = 0 := (j h).property
  have qj (h : H X) : (boundaries X).mkQ (j h) = h := LinearMap.congr_fun hj h
  let m : ((B X × B X) × H X) →ₗ[K] X.V :=
    ((B X).subtype.coprod l).coprod ((Z X).subtype.comp j)
  have form (a b : B X) (h : H X) : m ((a,b),h) = a.val + l b + (j h).val := rfl
  have dm (a b : B X) (h : H X) : X.d (m ((a,b),h)) = b.val := by
    rw [form, map_add, map_add, dl, db, dj, zero_add, add_zero]
  have mq (u : Z X) : u ∈ boundaries X ↔ (boundaries X).mkQ u = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have classOf (z : Z X) (a : B X) (h : H X) (e : z.val = m ((a,0),h)) :
      (boundaries X).mkQ z = h := by
    have hp : z - j h ∈ boundaries X := by
      change z.val - (j h).val ∈ B X
      rw [e, form, map_zero, add_zero, add_sub_cancel_right]
      exact a.property
    rw [mq, map_sub, qj] at hp
    exact sub_eq_zero.mp hp

  have inj : Function.Injective m := by
    apply (injective_iff_map_eq_zero m).2
    rintro ⟨⟨a,b⟩,h⟩ e
    have eb : b = 0 := Subtype.ext ((dm a b h).symm.trans (by rw [e, map_zero]; rfl))
    subst b
    have eh := classOf 0 a h e.symm
    rw [map_zero] at eh
    subst h
    rw [form, map_zero, map_zero, ZeroMemClass.coe_zero, add_zero, add_zero] at e
    have ea : a = 0 := Subtype.ext e
    subst a
    rfl
  have surj : Function.Surjective m := by
    intro x
    let b : B X := X.d.rangeRestrict x
    let z : Z X := ⟨x - l b, show X.d (x - l b) = 0 by
      rw [map_sub, dl]; exact sub_self _⟩
    let h := (boundaries X).mkQ z
    have hp : z - j h ∈ boundaries X := by
      rw [mq, map_sub, qj]
      exact sub_self _
    refine ⟨((⟨z.val - (j h).val, hp⟩, b), h), ?_⟩
    rw [form]
    change x - l b - (j h).val + l b + (j h).val = x
    abel
  let E := LinearEquiv.ofBijective m ⟨inj,surj⟩
  refine ⟨⟨E, ?_, ?_⟩⟩
  · intro a b h
    change X.d (m ((a,b),h)) = m ((b,0),0)
    rw [dm, form, map_zero, map_zero, ZeroMemClass.coe_zero, add_zero, add_zero]
  · intro z
    obtain ⟨⟨⟨a,b⟩,h⟩,e⟩ := surj z.val
    have eb : b = 0 := Subtype.ext ((dm a b h).symm.trans (by rw [e]; exact z.property))
    subst b
    rw [classOf z a h e.symm]
    change E ((a,0),h) = z.val at e
    rw [← e, E.symm_apply_apply]

private lemma proj_inc (s : Split X) (h : H X) : p s (i s h) = h := by
  change (s.e.symm (s.e ((0,0),h))).2 = h
  rw [s.e.symm_apply_apply]

private lemma d_inc (s : Split X) (h : H X) : X.d (i s h) = 0 := by
  change X.d (s.e ((0,0),h)) = 0
  rw [s.shift]
  exact s.e.map_zero

private lemma proj_d (s : Split X) (x : X.V) : p s (X.d x) = 0 := by
  obtain ⟨⟨⟨a,b⟩,h⟩,rfl⟩ := s.e.surjective x
  change (s.e.symm (X.d (s.e ((a,b),h)))).2 = 0
  rw [s.shift, s.e.symm_apply_apply]

private noncomputable def k (s : Split X) : X.V →ₗ[K] X.V :=
  s.e.toLinearMap.comp ((LinearMap.inl K _ _).comp ((LinearMap.inr K _ _).comp
    ((LinearMap.fst K _ _).comp ((LinearMap.fst K _ _).comp s.e.symm.toLinearMap))))

private lemma k_apply (s : Split X) (a b : B X) (h : H X) :
    k s (s.e ((a,b),h)) = s.e ((0,a),0) := by
  change s.e ((0,(s.e.symm (s.e ((a,b),h))).1.1),0) = _
  rw [s.e.symm_apply_apply]

private lemma retract (s : Split X) (x : X.V) :
    X.d (k s x) + k s (X.d x) + i s (p s x) = x := by
  obtain ⟨⟨⟨a,b⟩,h⟩,rfl⟩ := s.e.surjective x
  rw [k_apply, s.shift, s.shift, k_apply]
  change s.e ((a,0),0) + s.e ((0,b),0) +
    s.e ((0,0),(s.e.symm (s.e ((a,b),h))).2) = s.e ((a,b),h)
  rw [s.e.symm_apply_apply, ← map_add, ← map_add]
  simp

private lemma natural (s : Split X) (t : Split Y) (f : Hom X Y) (x : X.V) :
    p t (f.val x) = p t (f.val (k s (X.d x))) + p t (f.val (i s (p s x))) := by
  conv_lhs => rw [← retract s x]
  rw [map_add, map_add, map_add, map_add, ← f.property, proj_d, zero_add]

private lemma full (s : Split X) (t : Split Y) :
    Function.Surjective (induced s t) := by
  intro w
  refine ⟨⟨(i t).comp (w.comp (p s)), ?_⟩, ?_⟩
  · intro x
    change Y.d (i t (w (p s x))) = i t (w (p s (X.d x)))
    rw [d_inc, proj_d, map_zero, map_zero]
  · apply LinearMap.ext
    intro h
    change p t (i t (w (p s (i s h)))) = w h
    rw [proj_inc, proj_inc]

private lemma free_zero (s : Split X) (t : Split Y) {f g : Hom X Y}
    (h : ThroughFree f g) : induced s t f = induced s t g := by
  obtain ⟨U, _, _, a, b, ha, hb, eq⟩ := h
  apply LinearMap.ext
  intro z
  have pz := congrArg Prod.fst (ha (i s z))
  rw [d_inc, map_zero] at pz
  have ez : (a (i s z)).2 = 0 := pz.symm
  apply sub_eq_zero.mp
  change p t (f.val (i s z)) - p t (g.val (i s z)) = 0
  have eta : a (i s z) = ((a (i s z)).1,(a (i s z)).2) := rfl
  rw [ez] at eta
  rw [← map_sub, eq, eta, ← hb 0, proj_d]

private lemma factors (s : Split X) (t : Split Y) {f g : Hom X Y}
    (e : induced s t f = induced s t g) : ThroughFree f g := by
  let F : Hom X Y := ⟨f.val - g.val, fun x => by
    rw [LinearMap.sub_apply, map_sub, f.property, g.property, LinearMap.sub_apply]⟩
  have hz (h : H X) : p t (F.val (i s h)) = 0 := by
    change p t (f.val (i s h) - g.val (i s h)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun e h)
  have he (x : X.V) : p t (F.val x) = p t (F.val (k s (X.d x))) := by
    rw [natural s t F x, hz, add_zero]
  let v := (k t).comp F.val + (i t).comp ((p t).comp (F.val.comp (k s)))
  have hv (x : X.V) : Y.d (v x) + v (X.d x) = F.val x := by
    change Y.d (k t (F.val x) + i t (p t (F.val (k s x)))) +
      (k t (F.val (X.d x)) + i t (p t (F.val (k s (X.d x))))) = F.val x
    rw [map_add, d_inc, add_zero, ← F.property, ← he, ← add_assoc, retract]
  refine ⟨X.V, inferInstance, inferInstance, LinearMap.id.prod X.d,
    (Y.d.comp v).coprod v, ?_, ?_, ?_⟩
  · intro x
    change (X.d x, X.d (X.d x)) = (X.d x,0)
    rw [X.sq]
  · intro a b
    change Y.d (Y.d (v a) + v b) = Y.d (v b) + v 0
    rw [map_add, Y.sq, map_zero, zero_add, add_zero]
  · exact fun x => (hv x).symm

theorem OMA.solution : type_of% @OMA.S_mo_272841_c2.main := by
  intro K _
  refine ⟨splitExists, ?_, ?_, fun X Y s t =>
    ⟨full s t, fun _ _ => ⟨factors s t, free_zero s t⟩⟩, ?_⟩
  · intro X s
    exact LinearMap.ext (proj_inc s)
  · intro X Y W s t u f g
    apply LinearMap.ext
    intro h
    change p u (g.val (f.val (i s h))) =
      p u (g.val (i t (p t (f.val (i s h)))))
    rw [natural t u g, f.property, d_inc, map_zero, map_zero, map_zero, map_zero, zero_add]
  · intro V _ _
    let X := trivial K V
    obtain ⟨s⟩ := splitExists X
    have dz (x : X.V) : X.d x = 0 := rfl
    have back (x : X.V) : i s (p s x) = x := by
      have eq := retract s x
      rwa [dz, dz, map_zero, zero_add, zero_add] at eq
    exact ⟨LinearEquiv.ofBijective (i s)
      ⟨(show Function.LeftInverse (p s) (i s) from proj_inc s).injective,
       (show Function.RightInverse (p s) (i s) from back).surjective⟩⟩
