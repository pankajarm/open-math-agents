import OMAStatements.S_mo_408786_c2
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_408786_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_408786_c2.main := by
  intro K _
  have formula (T : polys K →ₗ[K] K) (p : polys K) (N : Nat)
      (hp : ∀ i, N ≤ i → p.val i = 0) :
      T p = ∑ i ∈ range N, p.val i * T (mono K i) := by
    have ep : p = ∑ i ∈ range N, p.val i • mono K i := by
      apply Subtype.ext
      funext j
      let coord : polys K →ₗ[K] K :=
        { toFun := fun r => r.val j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change p.val j = coord (∑ i ∈ range N, p.val i • mono K i)
      rw [map_sum, sum_eq_single j]
      · rw [map_smul]
        change p.val j = p.val j * (if j = j then 1 else 0)
        simp
      · intro i _ h
        rw [map_smul]
        change p.val i * (if j = i then 1 else 0) = 0
        rw [if_neg (Ne.symm h),mul_zero]
      · intro h
        rw [hp _ (by rw [mem_range] at h; omega),zero_smul,map_zero]
    calc
      T p = T (∑ i ∈ range N, p.val i • mono K i) := congrArg T ep
      _ = _ := by rw [map_sum];simp only [map_smul,smul_eq_mul]
  refine ⟨⟨?_,?_⟩,formula⟩
  · intro T U h
    apply LinearMap.ext
    intro p
    obtain ⟨N,hN⟩ := p.property
    rw [formula T p N hN,formula U p N hN]
    exact sum_congr rfl (fun i _ => congrArg (p.val i * ·) (congrFun h i))
  · intro w
    let b := fun p : polys K => Classical.choose p.property
    have hb (p : polys K) : ∀ i, b p ≤ i → p.val i = 0 :=
      Classical.choose_spec p.property
    let s := fun (p : polys K) (N : Nat) => ∑ i ∈ range N, p.val i * w i
    let f := fun p => s p (b p)
    have stable (p : polys K) (m n : Nat) (hm : ∀ i, m ≤ i → p.val i = 0)
        (h : m ≤ n) : s p m = s p n := by
      apply sum_subset (range_mono h)
      intro i _ hi
      rw [mem_range] at hi
      rw [hm i (by omega),zero_mul]
    have eval (p : polys K) (N : Nat) (h : ∀ i, N ≤ i → p.val i = 0) :
        f p = s p N := by
      exact (stable p _ (N+b p) (hb p) (by omega)).trans
        (stable p N _ h (by omega)).symm
    let T : polys K →ₗ[K] K :=
      { toFun := f
        map_add' := by
          intro p q
          let N := b p + b q
          have hp : ∀ i, N ≤ i → p.val i = 0 := fun i hi => hb p i (by unfold N at hi; omega)
          have hq : ∀ i, N ≤ i → q.val i = 0 := fun i hi => hb q i (by unfold N at hi; omega)
          have ht : ∀ i, N ≤ i → (p+q).val i = 0 := by
            intro i hi
            change p.val i + q.val i = 0
            rw [hp i hi,hq i hi,add_zero]
          rw [eval _ N ht,eval _ N hp,eval _ N hq]
          simp [s,add_mul,sum_add_distrib]
        map_smul' := by
          intro a p
          have ht : ∀ i, b p ≤ i → (a • p).val i = 0 := by
            intro i hi
            change a * p.val i = 0
            rw [hb p i hi,mul_zero]
          rw [eval _ _ ht,eval _ _ (hb p)]
          change s _ _ = a * s _ _
          simp [s,mul_assoc,mul_sum] }
    refine ⟨T,?_⟩
    funext n
    change f (mono K n) = w n
    rw [eval _ (n+1) (by intro i hi; exact if_neg (by omega))]
    simp [s,mono]
