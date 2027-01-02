import OMAStatements.S_mo_322475_c2

open OMA.S_mo_322475_c2
open LinearMap

variable {k A B C V : Type} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup V] [Module k V]
  {u : A →ₗ[k] A →ₗ[k] B} {w : A →ₗ[k] B →ₗ[k] C}
  {L : V →ₗ[k] V →ₗ[k] V} {p : V →ₗ[k] A} {q : V →ₗ[k] B} {r : V →ₗ[k] C}

private theorem liftCoords (P : Function.Surjective p)
    (Q : ∀ b, ∃ x, p x = 0 ∧ q x = b)
    (R : ∀ c, ∃! x, p x = 0 ∧ q x = 0 ∧ r x = c) :
    ∃ e : V ≃ₗ[k] A × B × C, ∀ x, e x = (p x,q x,r x) := by
  let f := p.prod (q.prod r)
  have inj : Function.Injective f := by
    intro x y h
    change (p x,q x,r x) = (p y,q y,r y) at h
    simp only [Prod.mk.injEq] at h
    apply sub_eq_zero.mp
    apply (R 0).unique
    · simp [h.1,h.2.1,h.2.2]
    · simp
  have sur : Function.Surjective f := by
    rintro ⟨a,b,c⟩
    obtain ⟨x,hx⟩ := P a
    obtain ⟨y,hy,hy'⟩ := Q (b-q x)
    obtain ⟨z,⟨hz,hz',hz''⟩,_⟩ := R (c-r (x+y))
    refine ⟨x+y+z,?_⟩
    change (p (x+y+z),q (x+y+z),r (x+y+z)) = (a,b,c)
    simp only [map_add,hx,hy,hy',hz,hz',hz'',Prod.mk.injEq]
    exact ⟨by abel,by abel,by abel⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

private theorem skew (alt : ∀ x, L x x = 0) (x y : V) : L x y = - L y x := by
  have h := alt (x+y)
  simp only [map_add, add_apply, alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

private theorem normalForm (h : graded u w L p q r) :
    ∃ (e : V ≃ₗ[k] A × B × C) (F : A →ₗ[k] A →ₗ[k] C),
      (∀ x, e x = (p x, q x, r x)) ∧ (∀ a, F a a = 0) ∧
      ∀ x y, e (L x y) = normal u w F (e x) (e y) := by
  obtain ⟨P,Q,R,alt,hb,hc⟩ := h
  obtain ⟨e,he⟩ := liftCoords P Q R
  let i := e.symm.toLinearMap.comp (LinearMap.inl k A (B × C))
  let F := (L.compl₁₂ i i).compr₂ r
  have hi (a : A) : p (i a) = a ∧ q (i a) = 0 := by
    have t : e (i a) = (a,0,0) := e.apply_symm_apply _
    rw [he] at t
    exact ⟨(Prod.mk.inj t).1, (Prod.mk.inj (Prod.mk.inj t).2).1⟩
  refine ⟨e,F,he,?_,?_⟩
  · intro a
    change r (L (i a) (i a)) = 0
    rw [alt,map_zero]
  intro x y
  have step (v z : V) : r (L v z) - r (L v (i (p z))) = w (p v) (q z) := by
    have h := hc v (z-i (p z)) (by rw [map_sub,(hi _).1,sub_self])
    rwa [map_sub, map_sub, map_sub, (hi _).2, sub_zero] at h
  have hy := step x y
  have hx := step (i (p y)) x
  rw [skew alt (i (p y)) x, skew alt (i (p y)) (i (p x)), map_neg,map_neg,(hi _).1] at hx
  rw [he,he,he]
  refine Prod.ext (hb x y).1 (Prod.ext (hb x y).2 ?_)
  change r (L x y) = r (L (i (p x)) (i (p y))) + w (p x) (q y) - w (p y) (q x)
  rw [←hy,←hx]
  abel

private theorem recover (hu : ∀ a, u a a = 0) (e : V ≃ₗ[k] A × B × C)
    (F : A →ₗ[k] A →ₗ[k] C) (he : ∀ x, e x = (p x,q x,r x)) (hf : ∀ a, F a a = 0)
    (eq : ∀ x y, e (L x y) = normal u w F (e x) (e y)) : graded u w L p q r := by
  have inv (a : A) (b : B) (c : C) :
      p (e.symm (a,b,c)) = a ∧ q (e.symm (a,b,c)) = b ∧ r (e.symm (a,b,c)) = c := by
    have h := e.apply_symm_apply (a,b,c)
    rwa [he,Prod.mk.injEq,Prod.mk.injEq] at h
  refine ⟨fun a => ⟨_,(inv a 0 0).1⟩,fun b => ⟨_,(inv 0 b 0).1,(inv 0 b 0).2.1⟩,?_,?_,?_,?_⟩
  · intro c
    refine ⟨_,inv 0 0 c,?_⟩
    rintro x ⟨s,t,z⟩
    apply e.injective
    rw [e.apply_symm_apply,he,s,t,z]
  · intro x
    apply e.injective
    rw [eq,map_zero]
    simp [normal,hf,hu]
  · intro x y
    have t := eq x y
    rw [he,he,he] at t
    exact ⟨(Prod.mk.inj t).1,(Prod.mk.inj (Prod.mk.inj t).2).1⟩
  · intro x y hy
    have t := eq x y
    rw [he,he,he] at t
    simpa [hy,normal] using (Prod.mk.inj (Prod.mk.inj t).2).2

private theorem lower (gu : generates u) (gw : generates w)
    (j : ∀ a b c, w a (u b c) + w b (u c a) + w c (u a b) = 0)
    (h : graded u w L p q r) :
    (∀ x y z, L x (L y z) + L y (L z x) + L z (L x y) = 0) ∧
    bracketSpan L ⊤ = LinearMap.ker p ∧
    bracketSpan L (LinearMap.ker p) = LinearMap.ker p ⊓ LinearMap.ker q ∧
    bracketSpan L (LinearMap.ker p ⊓ LinearMap.ker q) = ⊥ := by
  obtain ⟨e,F,he,hf,eq⟩ := normalForm h
  obtain ⟨P,Q,R,alt,hb,hc⟩ := h
  have l2 : bracketSpan L (ker p) = ker p ⊓ ker q := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,y,hy,rfl⟩
      change p (L x y) = 0 ∧ q (L x y) = 0
      change p y = 0 at hy
      exact ⟨(hb _ _).1,by rw [(hb x y).2,hy,map_zero]⟩
    let i := e.symm.toLinearMap.comp ((LinearMap.inr k A (B × C)).comp (LinearMap.inr k B C))
    have li (a : A) (b : B) : i (w a b) ∈ bracketSpan L (ker p) := by
      obtain ⟨x,hx⟩ := P a
      obtain ⟨y,hy,hy'⟩ := Q b
      apply Submodule.subset_span
      refine ⟨x,y,hy,?_⟩
      apply e.injective
      have g : e (i (w a b)) = (0,0,w a b) := e.apply_symm_apply _
      rw [g,eq,he,he]
      simp [normal,hx,hy,hy']
    have gen := gw ((bracketSpan L (ker p)).comap i) li
    intro x hx
    change p x = 0 ∧ q x = 0 at hx
    have e0 : i (r x) = x := by
      apply e.injective
      have g : e (i (r x)) = (0,0,r x) := e.apply_symm_apply _
      rw [g,he,hx.1,hx.2]
    rw [← e0]
    exact gen _
  have l1 : bracketSpan L ⊤ = ker p := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,y,_,rfl⟩
      exact (hb x y).1
    have incl : ker p ⊓ ker q ≤ bracketSpan L ⊤ := by
      rw [← l2]
      apply Submodule.span_mono
      rintro _ ⟨x,y,_,rfl⟩
      exact ⟨x,y,Submodule.mem_top,rfl⟩
    let i := e.symm.toLinearMap.comp ((LinearMap.inr k A (B × C)).comp (LinearMap.inl k B C))
    have ei (b : B) : p (i b) = 0 ∧ q (i b) = b := by
      have g : e (i b) = (0,b,0) := e.apply_symm_apply _
      rw [he] at g
      exact ⟨(Prod.mk.inj g).1,(Prod.mk.inj (Prod.mk.inj g).2).1⟩
    have li (a b : A) : i (u a b) ∈ bracketSpan L ⊤ := by
      obtain ⟨x,hx⟩ := P a
      obtain ⟨y,hy⟩ := P b
      have raw : L x y ∈ bracketSpan L ⊤ :=
        Submodule.subset_span ⟨x,y,Submodule.mem_top,rfl⟩
      have diff : i (u a b) - L x y ∈ ker p ⊓ ker q := by
        change p _ = 0 ∧ q _ = 0
        rw [map_sub,map_sub,(ei _).1,(ei _).2,(hb x y).1,(hb x y).2,hx,hy]
        simp
      simpa using (bracketSpan L ⊤).add_mem (incl diff) raw
    have gen := gu ((bracketSpan L ⊤).comap i) li
    intro x hx
    have diff : x - i (q x) ∈ ker p ⊓ ker q := by
      change p x = 0 at hx
      change p _ = 0 ∧ q _ = 0
      rw [map_sub,map_sub,hx,(ei _).1,(ei _).2]
      simp
    simpa using (bracketSpan L ⊤).add_mem (incl diff)
      (show i (q x) ∈ bracketSpan L ⊤ from gen _)
  refine ⟨?_,l1,l2,?_⟩
  · intro x y z
    apply e.injective
    simp only [map_add,eq,map_zero]
    simp [normal,j]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hy,rfl⟩
  change p y = 0 ∧ q y = 0 at hy
  change L x y = 0
  apply e.injective
  rw [eq,he,he,map_zero]
  simp [normal,hy.1,hy.2]

private theorem gauge (F G : A →ₗ[k] A →ₗ[k] C) :
    (∃ e : (A × B × C) ≃ₗ[k] (A × B × C), fixesLayers e ∧
      ∀ x y, e (normal u w F x y) = normal u w G (e x) (e y)) ↔
    ∃ (s : A →ₗ[k] B) (t : B →ₗ[k] C), ∀ a b,
      F a b + t (u a b) = G a b + w a (s b) - w b (s a) := by
  constructor
  · rintro ⟨e,⟨ha,_,hc⟩,he⟩
    let s := (LinearMap.fst k B C).comp ((LinearMap.snd k A (B × C)).comp
      (e.toLinearMap.comp (LinearMap.inl k A (B × C))))
    let t := (LinearMap.snd k B C).comp ((LinearMap.snd k A (B × C)).comp
      (e.toLinearMap.comp ((LinearMap.inr k A (B × C)).comp (LinearMap.inl k B C))))
    have mid (b : B) (c : C) : (e (0,b,c)).2.2 = c + t b := by
      rw [show ((0:A),b,c) = (0,0,c) + (0,b,0) by simp,map_add,hc]
      rfl
    refine ⟨s,t,?_⟩
    intro a b
    have h := congrArg (fun x => x.2.2) (he (a,0,0) (b,0,0))
    simp only [normal, map_zero, add_zero, sub_zero, mid, ha] at h
    exact h
  rintro ⟨s,t,h⟩
  let e : (A × B × C) ≃ₗ[k] (A × B × C) := {
    toFun := fun x => (x.1,x.2.1+s x.1,x.2.2+t x.2.1)
    invFun := fun x => (x.1,x.2.1-s x.1,x.2.2-t (x.2.1-s x.1))
    left_inv := by intro x; simp
    right_inv := by intro x; simp
    map_add' := by intro x y; simp [add_add_add_comm]
    map_smul' := by intro c x; simp [smul_add]
  }
  refine ⟨e,⟨fun _ => rfl,?_,?_⟩,?_⟩
  · intro b c
    change b + s 0 = b
    simp
  · intro c
    change ((0:A), (0:B)+s 0, c+t 0) = (0,0,c)
    simp
  intro x y
  change ((0:A),u x.1 y.1 + s 0, (F x.1 y.1 + w x.1 y.2.1 - w y.1 x.2.1) + t (u x.1 y.1)) =
    (0,u x.1 y.1, G x.1 y.1 + w x.1 (y.2.1+s y.1) - w y.1 (x.2.1+s x.1))
  rw [map_zero, add_zero, map_add,map_add]
  congr 2
  have he : F x.1 y.1 = (G x.1 y.1 + w x.1 (s y.1) - w y.1 (s x.1)) - t (u x.1 y.1) :=
    eq_sub_of_add_eq (h _ _)
  rw [he]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_322475_c2.main := by
  intro k A B C _ _ _ _ _ _ _ u w gu gw hu j
  refine ⟨?_,?_,gauge⟩
  · intro V _ _ L p q r
    refine ⟨⟨normalForm,?_⟩,lower gu gw j⟩
    rintro ⟨e,F,he,hf,eq⟩
    exact recover hu e F he hf eq
  intro F hf
  have add₁ (x y z : A × B × C) :
      normal u w F (x+y) z = normal u w F x z + normal u w F y z := by
    simp [normal]
    abel
  have mul₁ (a : k) (x y : A × B × C) :
      normal u w F (a • x) y = a • normal u w F x y := by simp [normal,smul_add,smul_sub]
  have add₂ (x y z : A × B × C) :
      normal u w F x (y+z) = normal u w F x y + normal u w F x z := by
    simp [normal]
    abel
  have mul₂ (a : k) (x y : A × B × C) :
      normal u w F x (a • y) = a • normal u w F x y := by simp [normal,smul_add,smul_sub]
  refine ⟨LinearMap.mk₂ k (normal u w F) add₁ mul₁ add₂ mul₂,fun _ _ => rfl,?_⟩
  exact recover hu (LinearEquiv.refl k _) F (fun _ => rfl) hf (fun _ _ => rfl)
