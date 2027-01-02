import OMAStatements.S_mo_44555_c2
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_44555_c2

private theorem expandFree {R : Type} [CommRing R] {a b : Nat}
    (f : (Fin a → R) →ₗ[R] (Fin b → R)) (x : Fin a → R) :
    f x = ∑ i, x i • f (fun j => if i = j then 1 else 0) := by
  have he : x = ∑ i, x i • (fun j => if i = j then (1 : R) else 0) := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  exact (congrArg f he).trans (by simp only [map_sum, map_smul])

private theorem liftFree {R : Type} [CommRing R] {a b c : Nat}
    (f : (Fin a → R) →ₗ[R] (Fin b → R)) (g : (Fin c → R) →ₗ[R] (Fin b → R))
    (h : ∀ x, ∃ y, g y = f x) :
    ∃ l : (Fin a → R) →ₗ[R] (Fin c → R), ∀ x, g (l x) = f x := by
  let e (i : Fin a) : Fin a → R := fun j => if i = j then 1 else 0
  let v (i : Fin a) := Classical.choose (h (e i))
  have hv (i : Fin a) : g (v i) = f (e i) := Classical.choose_spec (h (e i))
  let l : (Fin a → R) →ₗ[R] (Fin c → R) :=
    { toFun := fun x => ∑ i, x i • v i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  refine ⟨l, fun x => ?_⟩
  change g (∑ i, x i • v i) = f x
  rw [expandFree f x]
  simp only [map_sum, map_smul, hv, e]

private theorem residueZero {R k : Type} [CommRing R] [Field k] {a b : Nat}
    (P : R →+* k) (f : (Fin a → R) →ₗ[R] (Fin b → R)) (x : Fin a → R)
    (h : ∀ i, P (x i) = 0) : ∀ j, P (f x j) = 0 := by
  intro j
  rw [expandFree f x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h,
    zero_mul, Finset.sum_const_zero]

theorem OMA.solution : type_of% @OMA.S_mo_44555_c2.main := by
  intro R k _ _ a b c P hp d₀ d₁ d₂ res
  constructor
  · intro l _ Q hq diff
    obtain ⟨x,hx,hn⟩ := diff
    obtain ⟨y,hy⟩ := hq (Q x)⁻¹
    let t := x*y
    have ht : Q t = 1 := by rw [show t = x*y from rfl, map_mul,hy,mul_inv_cancel₀ hn]
    obtain ⟨v,hv⟩ := (res.atIdeal t).mp (by simp [t,hx])
    -- Lift the homotopy for multiplication by t through the free modules.
    let A : (Fin a → R) →ₗ[R] (Fin a → R) :=
      { toFun := fun u => t • u - d₀ u • v
        map_add' := by
          intro u w
          rw [smul_add,map_add,add_smul,add_sub_add_comm]
        map_smul' := by
          intro r u
          simp only [RingHom.id_apply, map_smul, smul_sub, smul_assoc]
          rw [smul_comm t r] }
    have liftA (u) : ∃ z, d₁ z = A u := by
      apply (res.atZero _).mp
      change d₀ (t • u - d₀ u • v) = 0
      rw [map_sub,map_smul,map_smul,hv,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    obtain ⟨H,hH⟩ := liftFree A d₁ liftA
    let B : (Fin b → R) →ₗ[R] (Fin b → R) := t • LinearMap.id - H.comp d₁
    have liftB (z) : ∃ w, d₂ w = B z := by
      apply (res.atOne _).mp
      have hz := (res.atZero (d₁ z)).mpr ⟨z,rfl⟩
      change d₁ (t • z - H (d₁ z)) = 0
      rw [map_sub, map_smul, hH]
      change t • d₁ z - (t • d₁ z - d₀ (d₁ z) • v) = 0
      rw [hz,zero_smul,sub_zero,sub_self]
    obtain ⟨G,hG⟩ := liftFree B d₂ liftB
    constructor
    intro s t'
    refine Quotient.inductionOn₂ s t' ?_
    intro z z'
    let w := z.val - z'.val
    have hw : d₁ w = 0 := by simp [w,z.property.1,z'.property.1]
    have hwQ (i) : Q (w i) = 0 := by simp [w,z.property.2,z'.property.2]
    obtain ⟨u,hu⟩ := (res.atOne w).mp hw
    apply Quotient.sound
    refine ⟨G w + (1-t) • u, ?_, ?_⟩
    · intro i
      simp [residueZero Q G w hwQ,ht,smul_eq_mul]
    · rw [map_add,hG,map_smul,hu]
      change t • w - H (d₁ w) + (1-t) • w = w
      rw [hw,map_zero,sub_zero,← add_smul,add_sub_cancel,one_smul]
  · intro hmin hker
    let z (w : Fin c → R) : Cycles P d₁ :=
      ⟨d₂ w, (res.atOne _).mpr ⟨w,rfl⟩, hmin w⟩
    let cls (w : Fin c → R) : TorOne P d₁ d₂ := Quotient.mk _ (z w)
    have criterion (u v : Fin c → R) : cls u = cls v ↔ P ∘ u = P ∘ v := by
      constructor
      · intro e
        obtain ⟨y,hy,he⟩ := Quotient.exact e
        change d₂ y = d₂ u - d₂ v at he
        have h := hker (u-v-y) (by rw [map_sub,map_sub,he,sub_self])
        funext i
        have hi := h i
        simp only [Pi.sub_apply,map_sub,hy,sub_zero] at hi
        exact sub_eq_zero.mp hi
      · intro he
        apply Quotient.sound
        refine ⟨u-v,?_,map_sub d₂ u v⟩
        intro i
        rw [Pi.sub_apply,map_sub]
        exact sub_eq_zero.mpr (congrFun he i)
    let liftV (v : Fin c → k) := Function.surjInv hp ∘ v
    have reduce (v : Fin c → k) : P ∘ liftV v = v :=
      funext fun i => Function.surjInv_eq hp (v i)
    let F (v : Fin c → k) := cls (liftV v)
    have evalF (w : Fin c → R) (s : Cycles P d₁) (hs : s.val = d₂ w) :
        F (P ∘ w) = Quotient.mk (moduloBoundaries P d₁ d₂) s := by
      have eq : s = z w := Subtype.ext hs
      rw [eq]
      exact (criterion _ _).mpr (reduce _)
    have bij : Function.Bijective F := by
      constructor
      · intro u v h
        exact (reduce u).symm.trans (((criterion (liftV u) (liftV v)).mp h).trans (reduce v))
      · intro x
        refine Quotient.inductionOn x ?_
        intro s
        obtain ⟨w,hw⟩ := (res.atOne _).mp s.property.1
        exact ⟨P ∘ w,evalF w s hw.symm⟩
    exact ⟨Equiv.ofBijective F bij,evalF⟩
