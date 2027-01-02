import OMAStatements.S_mo_381033_c2

open OMA.S_mo_381033_c2
variable {I : Type} {A : Family I}

private theorem linearProd (A : Family I) (t : ℝ) : bilin (prod A t) := by
  unfold bilin prod
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    rw [← map_add]
    congr 1
    funext i j
    exact add_mul _ _ _
  · intro x y z
    rw [← map_add]
    congr 1
    funext i j
    exact mul_add _ _ _
  · intro r x y
    rw [← map_smul]
    congr 1
    funext i j
    exact mul_assoc _ _ _
  · intro r x y
    rw [← map_smul]
    congr 1
    funext i j
    exact mul_left_comm _ _ _

private theorem subLeft (A : Family I) (t : ℝ) (x y z : V I) :
    prod A t (x-y) z = prod A t x z - prod A t y z := by
  unfold prod
  rw [← map_sub]
  congr 1
  funext i j
  exact sub_mul _ _ _

private theorem subRight (A : Family I) (t : ℝ) (x y z : V I) :
    prod A t x (y-z) = prod A t x y - prod A t x z := by
  unfold prod
  rw [← map_sub]
  congr 1
  funext i j
  exact mul_sub _ _ _

private theorem associative (h : Laws A) (t : ℝ) (x y z : V I) :
    prod A t (prod A t x y) z = prod A t x (prod A t y z) := by
  let f : ℝ →ₗ[ℝ] V I := LinearMap.id.smulRight z
  have first : (fun i j => prod A t x y i * z j) =
      A.mu t (V I) (fun i j l => x i * y j * z l) :=
    h.muNat t ℝ (V I) f (fun i j => x i * y j)
  have second (i : I) : A.mu t ℝ (fun j l => x i * y j * z l) =
      (fun j => x i * prod A t y z j) := by
    have e : (fun j l => x i * y j * z l) =
        x i • (fun j l => y j * z l) := by
      funext j l
      exact mul_assoc _ _ _
    rw [e,map_smul]
    rfl
  change A.mu t ℝ (fun i j => prod A t x y i * z j) = _
  rw [first,h.comp]
  simp only [second]
  rfl

private theorem unitLaw (h : Laws A) (x : V I) : prod A 0 (A.eta ℝ 1) x = x := by
  let f : ℝ →ₗ[ℝ] V I := LinearMap.id.smulRight x
  have e : (fun i j => A.eta ℝ 1 i * x j) = A.eta (V I) (f 1) := h.etaNat ℝ (V I) f 1
  have e' : f 1 = x := by change (1:ℝ) • x = x; exact one_smul _ _
  unfold prod
  rw [e,e',h.leftUnit]

private theorem linearLie (A : Family I) : bilin (bracket A) := by
  obtain ⟨al,ar,sl,sr⟩ := linearProd A 1
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    simp only [bracket,al,ar]
    abel
  · intro x y z
    simp only [bracket,al,ar]
    abel
  · intro t x y
    simp only [bracket,sl,sr,smul_sub]
  · intro t x y
    simp only [bracket,sl,sr,smul_sub]

private theorem derivation (h : Laws A) (x y z : V I) :
    bracket A x (prod A 0 y z) =
    prod A 0 (bracket A x y) z + prod A 0 y (bracket A x z) := by
  have m (u v : V I) : prod A 1 u v + prod A (-1) u v = prod A 0 u v + prod A 0 u v :=
    h.mid ℝ (fun i j => u i * v j)
  have minus (u v : V I) : bracket A u v = prod A (-1) v u - prod A (-1) u v := by
    have r := m v u
    rw [h.comm v u] at r
    funext i
    have r1 := congrFun r i
    have r2 := congrFun (m u v) i
    simp only [bracket,Pi.add_apply,Pi.sub_apply] at r1 r2 ⊢
    linarith
  have p : bracket A x (prod A 1 y z) =
      prod A 1 (bracket A x y) z + prod A 1 y (bracket A x z) := by
    simp only [bracket,subLeft,subRight,associative h]
    abel
  have q : bracket A x (prod A (-1) y z) =
      prod A (-1) (bracket A x y) z + prod A (-1) y (bracket A x z) := by
    simp only [minus,subLeft,subRight,associative h]
    abel
  have L := (linearLie A).2.1 x (prod A 1 y z) (prod A (-1) y z)
  rw [m,(linearLie A).2.1,p,q,add_add_add_comm,m,m] at L
  funext i
  have li := congrFun L i
  simp only [Pi.add_apply] at li ⊢
  linarith

private theorem evalLaw (h : Laws A) : poisson A := by
  refine ⟨linearProd A 0,associative h 0,h.comm,unitLaw h,linearLie A,
    fun _ => sub_self _,?_,derivation h⟩
  intro x y z
  simp only [bracket,subLeft,subRight,associative h]
  abel

private noncomputable def exampleA : Family (Fin 3) where
  eta M _ _ :=
    { toFun := fun x i => if i = 0 then x else 0
      map_add' := by intro x y; funext i;by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by intro r x; funext i;by_cases hi : i = 0 <;> simp [hi] }
  mu t M _ _ :=
    { toFun := fun x i => if i = 0 then x 0 0 else x 0 i + x i 0 + t • x 1 i
      map_add' := by
        intro x y
        funext i
        by_cases hi : i = 0 <;> simp [hi,smul_add] <;> abel
      map_smul' := by
        intro r x
        funext i
        by_cases hi : i = 0 <;> simp [hi,smul_add,smul_comm t r] }

private theorem exampleLaws : Laws exampleA := by
  constructor
  · intro M N _ _ _ _ f x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi]
  · intro t M N _ _ _ _ f x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi]
  · intro t M _ _ x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi]
  · intro t M _ _ x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi]
  · intro t M _ _ x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi,smul_add] <;> abel
  · intro M _ _ x
    funext i
    by_cases hi : i = 0 <;> simp [exampleA,hi] <;> abel
  · intro x y
    funext i
    by_cases hi : i = 0 <;> simp [prod,exampleA,hi,mul_comm,add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_381033_c2.main := by
  refine ⟨fun _ _ _ h => evalLaw h,exampleA,exampleLaws,
    fun i => if i = 1 then 1 else 0,fun i => if i = 2 then 1 else 0,?_⟩
  intro h
  have g := congrFun h 2
  simp [bracket,prod,exampleA] at g
