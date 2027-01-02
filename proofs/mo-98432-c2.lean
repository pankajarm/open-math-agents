import OMAStatements.S_mo_98432_c2
open OMA.S_mo_98432_c2
open LinearMap Function
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

private lemma prodFP {N : Type} [AddCommGroup N] [Module R N]
    (m : FP R M) (n : FP R N) : FP R (M × N) := by
  obtain ⟨_,_⟩ := m
  obtain ⟨_,_⟩ := n
  exact ⟨inferInstance, inferInstance⟩

private lemma cover (f : Module.End R M) (m : FP R M) (n k : ℕ)
    (h : nil (k+n+1) f) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P),
    FP R P ∧ ∃ (j : Module.End R P) (q : P →ₗ[R] M) (i : M →ₗ[R] P),
    nil (n+1) j ∧ (∀ p, q (j p) = f (q p)) ∧
    (∀ x, q (i x) = (f^k) x) ∧ (∀ p, ∃ x, q p = (f^k) x) := by
  induction n generalizing k with
  | zero =>
    refine ⟨M,_,_,m,0,f^k,LinearMap.id,fun _ => rfl,?_,fun _ => rfl,fun x => ⟨x,rfl⟩⟩
    intro x
    rw [zero_apply,map_zero,Module.End.pow_apply]
    simpa only [Nat.add_zero,iterate_succ_apply'] using (h x).symm
  | succ n ih =>
    obtain ⟨P,_,_,hp,j,q,i,hj,hq,hi,hr⟩ :=
      ih (k+1) (by rw [show k+1+n+1 = k+(n+1)+1 by omega]; exact h)
    let J : Module.End R (M × P) := (0 : (M × P) →ₗ[R] M).prod
      (i.comp (fst R M P) + j.comp (snd R M P))
    let Q := (f^k).comp (fst R M P) + q.comp (snd R M P)
    have its (r : ℕ) (p : P) : J^[r] (0,p) = (0,j^[r] p) := by
      induction r with
      | zero => rfl
      | succ r e =>
        rw [iterate_succ_apply',e,iterate_succ_apply' j]
        change ((0:M),i 0 + j (j^[r] p)) = _
        rw [map_zero,zero_add]
    refine ⟨M × P,_,_,prodFP m hp,J,Q,LinearMap.inl R M P,?_,?_,?_,?_⟩
    · intro x
      rw [iterate_succ_apply]
      change J^[n+1] (0,i x.1 + j x.2) = 0
      rw [its,hj]
      rfl
    · intro x
      change (f^k) 0 + q (i x.1 + j x.2) = f ((f^k) x.1 + q x.2)
      rw [map_zero,zero_add,map_add,hi,hq,map_add,pow_succ',Module.End.mul_apply]
    · intro x
      change (f^k) x + q 0 = _
      rw [map_zero,add_zero]
    · intro p
      obtain ⟨x,hx⟩ := hr p.2
      refine ⟨p.1 + f x,?_⟩
      change (f^k) p.1 + q p.2 = _
      rw [hx,pow_succ,Module.End.mul_apply,map_add]

private lemma itsRes {W : Submodule R M} (f : Module.End R M)
    (h : ∀ x ∈ W, f x ∈ W) (x : W) (n : ℕ) :
    ((f.restrict h)^[n] x : M) = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',coe_restrict_apply,ih,iterate_succ_apply' f]

private lemma vanish {A : Type 1} [AddCommGroup A] (C : Reduced R A)
    (hk : Kernels R) (n : ℕ) (m : FP R M) (f : Module.End R M)
    (h : nil (n+1) f) : C.value f = 0 := by
  induction n generalizing M with
  | zero =>
    have e : f = 0 := LinearMap.ext fun x => h x
    rw [e,C.zero m]
  | succ n ih =>
    obtain ⟨P,_,_,hp,j,q,i,hj,hq,hi,hr⟩ :=
      cover f m n 1 (by rw [show 1+n+1 = n+1+1 by omega]; exact h)
    simp only [pow_one] at hi hr
    let d : (M × P) →ₗ[R] M := f.comp (fst R M P) - q.comp (snd R M P)
    let W := LinearMap.ker d
    have hw : FP R W := hk (prodFP m hp) m d
    have mem (x : M × P) : x ∈ W ↔ f x.1 = q x.2 :=
      LinearMap.mem_ker.trans sub_eq_zero
    let T := f.prodMap j
    have ht : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      rw [mem] at hx ⊢
      change f (f x.1) = q (j x.2)
      rw [hq,hx]
    let t : Module.End R W := T.restrict ht
    let a := (fst R M P).domRestrict W
    let b := (snd R M P).domRestrict W
    have ha : Surjective a := fun x => ⟨⟨(x,i x),(mem _).mpr (hi x).symm⟩, rfl⟩
    have hb : Surjective b := by
      intro p
      obtain ⟨x,hx⟩ := hr p
      exact ⟨⟨(x,p),(mem _).mpr hx.symm⟩, rfl⟩
    have he (u v : W) (hu : a u = a v) (hv : b u = b v) : u = v :=
      Subtype.ext (Prod.ext hu hv)
    have it (r : ℕ) (x : W) : a (t^[r] x) = f^[r] (a x) ∧ b (t^[r] x) = j^[r] (b x) := by
      induction r with
      | zero => exact ⟨rfl,rfl⟩
      | succ r e =>
        rw [iterate_succ_apply',iterate_succ_apply' f,iterate_succ_apply' j]
        exact ⟨congrArg f e.1,congrArg j e.2⟩
    have nt : ∃ r, nil r t := by
      refine ⟨n+1+1,fun x => he _ _ ?_ ?_⟩
      · rw [(it _ _).1,h,map_zero]
      · rw [(it _ _).2,iterate_succ_apply' j,hj,map_zero,map_zero]
    have sa : ∀ x ∈ LinearMap.ker a, t x ∈ LinearMap.ker a := by
      intro x hx
      change f (a x) = 0
      rw [mem_ker.mp hx,map_zero]
    have sb : ∀ x ∈ LinearMap.ker b, t x ∈ LinearMap.ker b := by
      intro x hx
      change j (b x) = 0
      rw [mem_ker.mp hx,map_zero]
    have ka := hk hw m a
    have kb := hk hw hp b
    have ca := C.add hw m t f a nt ha (fun _ => rfl) sa ka
    have cb := C.add hw hp t j b nt hb (fun _ => rfl) sb kb
    have za : nil (R := R) (M := LinearMap.ker a) (n+1) (t.restrict sa) := by
      intro x
      apply Subtype.ext
      apply he
      · exact mem_ker.mp ((t.restrict sa)^[n+1] x).2 |>.trans (map_zero a).symm
      · rw [itsRes,(it _ _).2,hj]
        exact (map_zero b).symm
    have zb : t.restrict sb = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply he
      · change f x.val.val.1 = 0
        have eq : q x.val.val.2 = 0 := (congrArg q (mem_ker.mp x.2)).trans (map_zero q)
        exact ((mem _).mp x.val.2).trans eq
      · exact mem_ker.mp ((t.restrict sb) x).2 |>.trans (map_zero b).symm
    rw [ih ka _ za,zero_add] at ca
    rw [zb,C.zero kb,ih hp j hj,zero_add] at cb
    exact ca.symm.trans cb

theorem OMA.solution : type_of% @OMA.S_mo_98432_c2.main := by
  rintro H _ hk A _ C M _ _ hm f ⟨n,h⟩
  apply vanish C hk n hm f
  intro x
  rw [iterate_succ_apply]
  exact h _
