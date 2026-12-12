import OMAStatements.S_mo_279926
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_279926 in
deriving instance DecidableEq for OMA.S_mo_279926.Shape

namespace OMA.X279926

open OMA.S_mo_279926

instance shapeFintype : Fintype Shape :=
  ⟨{Shape.z, Shape.prime, Shape.doublePrime}, fun x => by cases x <;> simp⟩

theorem sum_shape {M : Type*} [AddCommMonoid M] (f : Shape → M) :
    ∑ s, f s = f Shape.z + f Shape.prime + f Shape.doublePrime := by
  show ∑ s ∈ ({Shape.z, Shape.prime, Shape.doublePrime} : Finset Shape), f s = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]

variable {k : ℕ}

def cnt : Walk k → Arc k → ZMod 2
  | [] => 0
  | (a, _) :: w => Pi.single a 1 + cnt w

def dot (t : Arc k → ZMod 2) : (Arc k → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ a, v a * t a
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

def P : (Arc k → ZMod 2) →ₗ[ZMod 2] (Coord k → ZMod 2) where
  toFun v j := if j.2 then v (j.1, Shape.prime) + v (j.1, Shape.doublePrime)
    else v (j.1, Shape.z) + v (j.1, Shape.prime)
  map_add' x y := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem dot_single (t : Arc k → ZMod 2) (a : Arc k) : dot t (Pi.single a 1) = t a := by
  simp [dot, Pi.single_apply]

theorem lift_eq (t : Arc k → ZMod 2) (w : Walk k) (b : ZMod 2) :
    liftSheet t w b = b + dot t (cnt w) := by
  induction w generalizing b with
  | nil => simp [liftSheet, cnt]
  | cons p w ih =>
    obtain ⟨a, s⟩ := p
    simp only [liftSheet, cnt, ih, map_add, dot_single]
    ring

theorem powers_cast (a : Arc k) (j : Coord k) :
    ((powers a j : ℤ) : ZMod 2) = P (Pi.single a 1) j := by
  obtain ⟨i', sh⟩ := a
  obtain ⟨i, bo⟩ := j
  cases sh <;> cases bo <;> by_cases h : i = i' <;>
    simp [powers, P, h]

theorem row_cast (w : Walk k) (j : Coord k) :
    ((row w j : ℤ) : ZMod 2) = P (cnt w) j := by
  induction w with
  | nil => simp [row, cnt]
  | cons p w ih =>
    obtain ⟨a, s⟩ := p
    simp only [row, cnt, map_add, Pi.add_apply, Int.cast_add, ih]
    congr 1
    split_ifs
    · exact powers_cast a j
    · rw [Pi.neg_apply, Int.cast_neg, ZMod.neg_eq_self_mod_two]; exact powers_cast a j

theorem dot_tri (t : Arc k → ZMod 2) (i : Fin k) :
    dot t (cnt (triangle i)) = t (i, Shape.z) + t (i, Shape.prime) + t (i, Shape.doublePrime) := by
  simp [triangle, around, cnt, map_add, dot_single]
  ring

theorem P_tri (i : Fin k) : P (cnt (triangle i)) = 0 := by
  funext ⟨i0, bo⟩
  by_cases h : i = i0 <;> cases bo <;>
    simp [triangle, around, cnt, P, h] <;> decide

theorem two_eq (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem eq_of_add (x y : ZMod 2) (h : x + y = 0) : y = x := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

theorem dot_ker (t : Arc k → ZMod 2) (v : Arc k → ZMod 2) (hv : P v = 0)
    (ht : ∀ i, dot t (cnt (triangle i)) = 0) : dot t v = 0 := by
  have h1 : ∀ i, v (i, Shape.prime) = v (i, Shape.z) := fun i => by
    have := congrFun hv (i, false); simpa [P] using eq_of_add _ _ this
  have h2 : ∀ i, v (i, Shape.doublePrime) = v (i, Shape.z) := fun i => by
    have := congrFun hv (i, true); rw [← h1 i]; simpa [P] using eq_of_add _ _ this
  show ∑ a, v a * t a = 0
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sum_shape, h1, h2, ← mul_add, ← mul_add, ← dot_tri, ht, mul_zero]

theorem two_dvd_of (x : ℤ) (h : ((x : ℤ) : ZMod 2) = 0) : 2 ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h

theorem cast_of_dvd (x : ℤ) (h : 2 ∣ x) : ((x : ℤ) : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mpr h

theorem thm (k : ℕ) (edges : Fin k → List (Arc k)) (m : Walk k) :
    adjustable edges m ↔
      ∀ t, coversLink edges t → ∀ b, liftSheet t m b = b := by
  constructor
  · rintro ⟨n, hn⟩ t ⟨htri, hed⟩ b
    have htri' : ∀ i, dot t (cnt (triangle i)) = 0 := fun i => by
      have := htri i 0; rw [lift_eq] at this; simpa using this
    have hed' : ∀ i, dot t (cnt (around (edges i))) = 0 := fun i => by
      have := hed i 0; rw [lift_eq] at this; simpa using this
    set v := cnt m + ∑ i, ((n i : ℤ) : ZMod 2) • cnt (around (edges i)) with hvdef
    have hPv : P v = 0 := by
      funext j
      have := cast_of_dvd _ (hn j)
      push_cast at this
      simp only [row_cast] at this
      rw [hvdef, map_add, map_sum]
      simpa [map_smul] using this
    have h0 := dot_ker t v hPv htri'
    rw [hvdef, map_add, map_sum] at h0
    simp only [map_smul, hed', smul_zero, Finset.sum_const_zero, add_zero] at h0
    rw [lift_eq, h0, add_zero]
  · intro H
    by_contra hna
    set S : Submodule (ZMod 2) (Arc k → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range fun i => cnt (around (edges i))) ⊔ LinearMap.ker P
      with hS
    by_cases hm : cnt m ∈ S
    · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hy
      apply hna
      refine ⟨fun i => ((c i).val : ℤ), fun j => two_dvd_of _ ?_⟩
      push_cast
      simp only [row_cast, ZMod.natCast_val, ZMod.cast_id', id]
      have hPm : P (cnt m) = ∑ i, c i • P (cnt (around (edges i))) := by
        rw [← hyz, map_add, LinearMap.mem_ker.mp hz, add_zero, ← hc, map_sum]
        simp [map_smul]
      rw [hPm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact two_eq _
    · obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
      set t : Arc k → ZMod 2 := fun a => f (Pi.single a 1)
      have hft : ∀ v, f v = dot t v := fun v => by
        show f v = ∑ a, v a * f (Pi.single a 1)
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        ext b
        simp [Pi.single_apply]
      have hS0 : ∀ v ∈ S, f v = 0 := fun v hv => by
        have : f v ∈ S.map f := ⟨v, hv, rfl⟩
        rw [hf2] at this; simpa using this
      have hc : coversLink edges t := by
        refine ⟨fun i b => ?_, fun i b => ?_⟩
        · rw [lift_eq, ← hft, hS0 _ (Submodule.mem_sup_right (LinearMap.mem_ker.mpr (P_tri i))),
            add_zero]
        · rw [lift_eq, ← hft, hS0 _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)),
            add_zero]
      have := H t hc 0
      rw [lift_eq, ← hft, zero_add] at this
      exact hf1 this

end OMA.X279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := OMA.X279926.thm
