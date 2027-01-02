import OMAStatements.S_arxiv_2007_12119_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

private theorem radial {K I : Type} [Field K] [Nontrivial I]
    (a : I) (e : I → K) (ea : e a = 1) (ez : ∀ i, i ≠ a → e i = 0)
    (T : (I → K) → I → K)
    (add : ∀ x y i, T (x+y) i = T x i + T y i)
    (wed : ∀ x i k, T x i * x k = T x k * x i) :
    ∀ x i, T x i = T e a * x i := by
  classical
  have off (b : I) (f : I → K) (fb : f b = 1) (x : I → K) (i : I)
      (fi : f i = 0) : T x i = T f b * x i := by
    have hf := wed f i b
    rw [fb, fi, mul_one, mul_zero] at hf
    have h := wed (x+f) i b
    simp only [add, Pi.add_apply, fb, fi, hf] at h
    linear_combination h - wed x i b
  intro x i
  by_cases ha : i = a
  · subst i
    obtain ⟨b,hb⟩ := exists_ne a
    let f : I → K := fun k => if k = b then 1 else 0
    have fb : f b = 1 := by simp [f]
    have fa : f a = 0 := by simp [f, Ne.symm hb]
    have h := off b f fb e a fa
    rw [ea, mul_one] at h
    exact h ▸ off b f fb x a fa
  · exact off a e ea x i (ez i ha)

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12119_c2.main := by
  classical
  intro K I J _ _ _ _ _ a e ea ez F
  constructor
  · intro h
    obtain ⟨b⟩ := (inferInstance : Nonempty J)
    let f : J → K := fun j => if j = b then 1 else 0
    have fb : f b = 1 := by simp [f]
    have fz (j : J) (hj : j ≠ b) : f j = 0 := by simp [f,hj]
    let B : (J → K) →ₗ[K] (J → K) :=
      { toFun := fun y => F e y a
        map_add' := by intro v w; rw [map_add]; rfl
        map_smul' := by intro c v; rw [map_smul]; rfl }
    let A : (I → K) →ₗ[K] (I → K) :=
      { toFun := fun x i => F x f i b - x i * F e f a b
        map_add' := by
          intro x y
          funext i
          simp only [map_add, LinearMap.add_apply, Pi.add_apply]
          ring
        map_smul' := by
          intro c x
          funext i
          simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have zero : A e a = 0 := by
      change F e f a b - e a * F e f a b = 0
      rw [ea,one_mul,sub_self]
    have aux (y : J → K) (j l : J) (x : I → K) (i : I) :
        (F x y i j - x i * F e y a j) * y l =
        (F x y i l - x i * F e y a l) * y j := by
      have hh := radial a e ea ez
        (fun u k => F u y k j * y l - F u y k l * y j)
        (by intro u v k; simp only [map_add, LinearMap.add_apply, Pi.add_apply]; ring)
        (fun u k m => h u y k m j l) x i
      linear_combination hh
    refine ⟨(A,B),⟨zero,?_⟩,?_⟩
    · intro x y i j
      have hh := radial b f fb fz
        (fun v k => F x v i k - x i * F e v a k)
        (by intro v w k; simp only [map_add, Pi.add_apply]; ring)
        (fun v k l => aux v k l x i) y j
      exact sub_eq_iff_eq_add.mp hh
    · rintro ⟨U,V⟩ ⟨hu,hp⟩
      change U e a = 0 at hu
      change ∀ x y i j, F x y i j = U x i * y j + x i * V y j at hp
      have hb (y : J → K) (j : J) : F e y a j = V y j := by
        rw [hp,hu,ea,zero_mul,one_mul,zero_add]
      apply Prod.ext
      · apply LinearMap.ext
        intro x
        funext i
        change U x i = F x f i b - x i * F e f a b
        rw [hb,hp,fb,mul_one,add_sub_cancel_right]
      · apply LinearMap.ext
        intro y
        funext j
        exact (hb y j).symm
  · rintro ⟨P,⟨_,hp⟩,_⟩ x y i k j l
    simp only [hp]
    ring
