import OMAStatements.S_mo_297142_c2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem OMA.solution : type_of% @OMA.S_mo_297142_c2.main := by
  intro K G _ _ V _ _ _ ρ s r split hs hr
  have stable (n : ℕ) (g : G) (x : V (n+1)) (hx : x ∈ LinearMap.ker (r n)) :
      ρ (n+1) g x ∈ LinearMap.ker (r n) := by
    rw [LinearMap.mem_ker, hr, LinearMap.mem_ker.mp hx, map_zero]
  let τ (n : ℕ) : G →* Module.End K (LinearMap.ker (r n)) :=
    { toFun := fun g => (ρ (n+1) g).restrict (stable n g)
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ (n+1) 1 x.val = x.val
        rw [map_one]
        rfl
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change ρ (n+1) (g*h) x.val = ρ (n+1) g (ρ (n+1) h x.val)
        rw [map_mul]
        rfl }
  have step (n : ℕ) (g : G) :
      (ρ (n+1) g).charpoly = (ρ n g).charpoly * (τ n g).charpoly := by
    let e : (V n × LinearMap.ker (r n)) ≃ₗ[K] V (n+1) :=
      { toFun := fun x => s n x.1 + x.2.val
        invFun := fun y => (r n y, ⟨y - s n (r n y), by
          rw [LinearMap.mem_ker, map_sub, split, sub_self]⟩)
        left_inv := by
          rintro ⟨x,y⟩
          have hy := LinearMap.mem_ker.mp y.property
          apply Prod.ext
          · simp [split,hy]
          · apply Subtype.ext
            simp [split,hy]
        right_inv := by intro y; change s n (r n y) + (y - s n (r n y)) = y; rw [add_comm (s n (r n y)), sub_add_cancel]
        map_add' := by
          rintro ⟨u,x⟩ ⟨v,y⟩
          simp [add_assoc,add_comm,add_left_comm]
        map_smul' := by
          rintro a ⟨u,x⟩
          simp [smul_add] }
    have eq : e.conj ((ρ n g).prodMap (τ n g)) = ρ (n+1) g := by
      apply LinearMap.ext
      intro z
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      change s n (ρ n g x) + ρ (n+1) g y.val = ρ (n+1) g (s n x + y.val)
      rw [map_add, hs]
    rw [← eq, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  have tower (n : ℕ) (g : G) :
      (ρ n g).charpoly = (ρ 0 g).charpoly * ∏ i ∈ Finset.range n, (τ i g).charpoly := by
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, Finset.prod_range_succ, mul_assoc]
  refine ⟨τ, fun _ _ _ => rfl, tower, ?_⟩
  intro P L Frob sat fits
  have test (a : ℕ → L) :
      fits a ↔ ∀ i p, sat (a i) p = (τ i (Frob p)).charpoly := by
    constructor
    · intro h i p
      have q := h (i+1) p
      rw [Finset.prod_range_succ, ← mul_assoc, ← h i p, step] at q
      exact mul_left_cancel₀ (ρ i (Frob p)).charpoly_monic.ne_zero q.symm
    · intro h n p
      simp_rw [h]
      exact tower n (Frob p)
  refine ⟨test, ?_⟩
  intro hinj a b ha hb
  funext i
  apply hinj
  funext p
  exact ((test a).mp ha i p).trans ((test b).mp hb i p).symm
