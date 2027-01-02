import OMAStatements.S_mo_499265_c2
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_499265_c2

theorem OMA.solution : type_of% @OMA.S_mo_499265_c2.main := by
  intro R _ p M X _ _ _ _ cancel complete f
  have lim (u : systems p M) : ∃! x : X, converges p (fun i => f (u.val i)) x := by
    apply complete
    intro i j h
    obtain ⟨a,ha⟩ := u.property i j h
    refine ⟨f a,?_⟩
    change f (u.val j) - f (u.val i) = p^i • f a
    rw [← map_sub,ha,map_smul]
  let L := fun u => (lim u).exists.choose
  have approx (u : systems p M) :
      converges p (fun i => f (u.val i)) (L u) := (lim u).exists.choose_spec
  have uniq (u : systems p M) (x : X)
      (h : converges p (fun i => f (u.val i)) x) : x = L u :=
    (lim u).unique h (approx u)
  let F : systems p M →ₗ[R] X := {
    toFun := L
    map_add' := by
      intro u v
      symm
      apply uniq
      intro i
      obtain ⟨a,ha⟩ := approx u i
      obtain ⟨b,hb⟩ := approx v i
      refine ⟨a+b,?_⟩
      change L u + L v - f (u.val i + v.val i) = p^i • (a+b)
      rw [map_add,smul_add,← ha,← hb]
      abel
    map_smul' := by
      intro r u
      change L (r • u) = r • L u
      symm
      apply uniq
      intro i
      obtain ⟨a,ha⟩ := approx u i
      refine ⟨r • a,?_⟩
      change r • L u - f (r • u.val i) = p^i • r • a
      rw [map_smul,← smul_sub,ha,smul_comm] }
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro u v h
    apply uniq v (L u)
    intro i
    obtain ⟨a,ha⟩ := approx u i
    obtain ⟨b,hb⟩ := h i
    refine ⟨a + f b,?_⟩
    have t : f (u.val i) - f (v.val i) = p^i • f b := by
      rw [← map_sub,hb,map_smul]
    rw [smul_add,← ha,← t]
    abel
  · intro m
    symm
    apply uniq
    intro i
    exact ⟨0, by change f m - f m = p^i • (0:X); simp⟩
  · rintro G ⟨resp,ext⟩
    apply LinearMap.ext
    intro u
    apply uniq
    intro n
    have tail : ∀ i : ℕ, ∃ a : M, u.val (n+i) - u.val n = p^n • a :=
      fun i => u.property n (n+i) (Nat.le_add_right _ _)
    choose v hv using tail
    have vc : compatible p v := by
      intro i j hij
      obtain ⟨a,ha⟩ := u.property (n+i) (n+j) (Nat.add_le_add_left hij n)
      refine ⟨a,cancel n ?_⟩
      change p^n • (v j - v i) = p^n • (p^i • a)
      rw [smul_sub,← hv,← hv,← mul_smul,← pow_add,← ha]
      abel
    let w : systems p M := ⟨v,vc⟩
    have eq : same p u (constSys p (u.val n) + p^n • w) := by
      intro i
      obtain ⟨a,ha⟩ := u.property i (n+i) (Nat.le_add_left _ _)
      refine ⟨-a,?_⟩
      change u.val i - (u.val n + p^n • v i) = p^i • (-a)
      rw [← hv,smul_neg,← ha]
      abel
    refine ⟨G w,?_⟩
    change G u - f (u.val n) = p^n • G w
    rw [resp _ _ eq,map_add,ext,map_smul]
    abel
