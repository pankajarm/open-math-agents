import OMAStatements.S_mo_62460_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_62460_c2


open Finset

private theorem power_unique {n : ℕ} {x : ℂˣ} (hx : x ^ n.factorial ≠ 1)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (eq : x ^ a = x ^ b) : a = b := by
  have bad (i j : ℕ) (h : i < j) (hj : j ≤ n) (e : x ^ i = x ^ j) : False := by
    have z : x ^ (j - i) = 1 := by
      apply mul_left_cancel (a := x^i)
      rw [← pow_add, Nat.add_sub_of_le h.le, e, mul_one]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ n by omega)
    exact hx (by rw [hk,pow_mul,z,one_pow])
  exact le_antisymm (le_of_not_gt (fun h => bad _ _ h ha eq.symm))
    (le_of_not_gt (fun h => bad _ _ h hb eq))

private theorem weight_kernel {A I : Type} [Group A]
    (wt : I → (A →* ℂˣ)) (root : ∀ t : A, ∀ n : ℕ, 0 < n → ∃ u : A, u^n = t)
    (s : Finset I) (cover : ∀ t, ∃ i ∈ s, wt i t = 1) :
    ∃ i ∈ s, ∀ t, wt i t = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cover 1
  | @insert i s _ ih =>
    by_cases rest : ∀ t, ∃ j ∈ s, wt j t = 1
    · obtain ⟨j,hj,h⟩ := ih rest
      exact ⟨j,mem_insert_of_mem hj,h⟩
    push Not at rest
    obtain ⟨a,ha⟩ := rest
    have hi : wt i a = 1 := by
      obtain ⟨j,hj,he⟩ := cover a
      rcases mem_insert.mp hj with rfl|hs
      · exact he
      · exact (ha j hs he).elim
    refine ⟨i,mem_insert_self _ _,fun t => ?_⟩
    by_contra ht
    obtain ⟨x,hx⟩ := root a _ (Nat.factorial_pos s.card)
    obtain ⟨y,hy⟩ := root t _ (Nat.factorial_pos s.card)
    have many (k : ℕ) : ∃ j ∈ s, wt j (x^k*y) = 1 := by
      obtain ⟨j,hj,he⟩ := cover (x^k*y)
      rcases mem_insert.mp hj with rfl|hm
      · have eq := congrArg (fun z : ℂˣ => z^s.card.factorial) he
        simp only [map_mul,map_pow,mul_pow,one_pow] at eq
        rw [← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, hx,hi,one_pow,one_mul,
          ← map_pow,hy] at eq
        exact (ht eq).elim
      · exact ⟨_,hm,he⟩
    choose j hj ej using many
    have small : s.card < (range (s.card+1)).card := by rw [card_range];omega
    obtain ⟨l,hl,r,hr,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := j) small (fun {k} _ => hj k)
    have same := (ej l).trans (ej r).symm
    rw [eq,map_mul,map_mul,map_pow,map_pow] at same
    apply ne
    apply power_unique (x := wt (j r) x) (n := s.card) _ (Nat.le_of_lt_succ (mem_range.mp hl))
      (Nat.le_of_lt_succ (mem_range.mp hr)) (mul_right_cancel same)
    rw [← map_pow,hx]
    exact ha _ (hj r)

private theorem extend {D I J : Type} [Group D] (π : D →* Module.End ℂ (I → ℂ))
    (block : I → J) (b : J) (T : Subgroup D)
    (gen : Subgroup.normalClosure (T : Set D) = ⊤)
    (inv : ∀ g v, InBlock block b v → InBlock block b (π g v))
    (ht : ∀ v, InBlock block b v → ∀ t : T, π t.val v = v) :
    ∀ v, InBlock block b v → ∀ g : D, π g v = v := by
  let K : Subgroup D :=
    { carrier := {g | ∀ v, InBlock block b v → π g v = v}
      one_mem' := fun v _ => by rw [map_one,Module.End.one_apply]
      mul_mem' := by
        intro a c ha hc v hv
        rw [map_mul,Module.End.mul_apply,hc v hv,ha v hv]
      inv_mem' := by
        intro a ha v hv
        calc
          π a⁻¹ v = π a⁻¹ (π a v) := congrArg (π a⁻¹) (ha v hv).symm
          _ = v := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
            Module.End.one_apply] }
  have normal : K.Normal := by
    constructor
    intro a ha g v hv
    rw [mul_assoc,map_mul,Module.End.mul_apply,map_mul,Module.End.mul_apply,
      ha _ (inv g⁻¹ v hv),← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Module.End.one_apply]
  have all : Subgroup.normalClosure (T : Set D) ≤ K :=
    Subgroup.normalClosure_le_normal (fun {x} hx v hv => ht _ hv ⟨x,hx⟩)
  rw [gen] at all
  intro v hv g
  exact (show g ∈ K from all (Subgroup.mem_top _)) v hv

theorem OMA.solution : type_of% @OMA.S_mo_62460_c2.main := by
  classical
  intro M I J _ _ ρ T wt block root gen stable diag orbit fixed
  have cover (t : T) : ∃ i ∈ (univ : Finset I), wt i t = 1 := by
    obtain ⟨v,hv,eq⟩ := fixed t
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    refine ⟨i,mem_univ i,Units.ext ?_⟩
    have e := congrFun eq i
    rw [diag] at e
    exact mul_right_cancel₀ hi (e.trans (one_mul _).symm)
  obtain ⟨i,_,hi⟩ := weight_kernel wt root univ cover
  have all : ∀ v, InBlock block (block i) v → ∀ g : Derived M, ρ g.val v = v := by
    apply extend (ρ.comp (Derived M).subtype) block (block i) T gen
      (fun g => stable g (block i))
    intro v hv t
    funext j
    change ρ t.val.val v j = _
    rw [diag]
    by_cases h : block j = block i
    · obtain ⟨σ,hσ⟩ := orbit i j h.symm
      rw [hσ,hi,Units.val_one,one_mul]
    · rw [hv j h,mul_zero]
  let v : I → ℂ := fun j => if j = i then 1 else 0
  have hv : InBlock block (block i) v := fun j h => if_neg (fun e => h (congrArg block e))
  refine ⟨i,all,v,?_,hv,all v hv⟩
  intro e
  simpa [v] using congrFun e i

