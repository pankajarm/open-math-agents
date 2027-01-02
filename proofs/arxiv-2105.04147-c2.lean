import OMAStatements.S_arxiv_2105_04147_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find

open OMA.S_arxiv_2105_04147_c2

variable {A : Type} [CommRing A] [IsDomain A]

private theorem branchPrime (i : Bool) : prime (A := A) (branch i) := by
  classical
  refine ⟨fun _ => rfl, fun h => ?_, ?_, ?_, ?_⟩
  · have h0 := h 0
    exact one_ne_zero h0
  · intro x y hx hy n
    change x.val i n + y.val i n = 0
    rw [hx n,hy n,add_zero]
  · intro x y hy n
    change conv (x.val i) (y.val i) n = 0
    unfold branch at hy
    simp [conv,hy]
  · intro x y h
    by_cases hx : branch i x
    · exact Or.inl hx
    right
    by_contra hy
    unfold branch at hx hy
    have ex := not_forall.mp hx
    have ey := not_forall.mp hy
    let a := Nat.find ex
    let b := Nat.find ey
    have ha : x.val i a ≠ 0 := Nat.find_spec ex
    have hb : y.val i b ≠ 0 := Nat.find_spec ey
    apply mul_ne_zero ha hb
    have van := h (a+b)
    change conv (x.val i) (y.val i) (a+b) = 0 at van
    unfold conv at van
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))] at van
    · simpa using van
    · intro j hjm hj
      have bound := Finset.mem_range.mp hjm
      rcases lt_or_gt_of_ne hj with lt | gt
      · have hzero : x.val i j = 0 := not_not.mp (Nat.find_min ex lt)
        rw [hzero,zero_mul]
      · have lt : a+b-j < b := by omega
        have hzero : y.val i (a+b-j) = 0 := not_not.mp (Nat.find_min ey lt)
        rw [hzero,mul_zero]

omit [IsDomain A] in
private theorem eitherBranch (P : Node A → Prop) (h : prime P) :
    (∀ x, branch true x → P x) ∨ (∀ x, branch false x → P x) := by
  by_cases H : ∀ x, branch true x → P x
  · exact Or.inl H
  right
  obtain ⟨x,hx⟩ := not_forall.mp H
  obtain ⟨hx,hpx⟩ := Classical.not_imp.mp hx
  intro y hy
  have zero : times x y = zeroSeries := by
    apply Subtype.ext
    funext i n
    change conv (x.val i) (y.val i) n = (0 : A)
    unfold branch at hx hy
    cases i <;> simp [conv,hx,hy]
  exact (h.2.2.2.2 x y (zero.symm ▸ h.1)).resolve_left hpx

private theorem distinct (i j : Bool) (incl : ∀ x : Node A, branch i x → branch j x) :
    i = j := by
  by_contra h
  let z : Node A := ⟨fun b n => if b=j ∧ n=1 then 1 else 0, by simp⟩
  have hz : branch i z := by intro n; simp [z,h]
  have bad := incl z hz 1
  simp [z] at bad

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147_c2.main := by
  intro A cr dom
  have minBranch (i : Bool) : minimal (A := A) (branch i) := by
    refine ⟨branchPrime i,?_⟩
    intro Q hQ incl
    have same (j : Bool) (hj : ∀ x, branch j x → Q x) : Q = branch i := by
      have ij := distinct j i (fun x h => incl x (hj x h))
      subst j
      exact funext fun x => propext ⟨incl x,hj x⟩
    exact (eitherBranch Q hQ).elim (same true) (same false)
  constructor
  · intro eq
    have bad := distinct (A := A) true false (fun x h => eq ▸ h)
    contradiction
  · intro P
    constructor
    · intro h
      rcases eitherBranch P h.1 with l | r
      · exact Or.inl (h.2 _ (branchPrime true) l).symm
      · exact Or.inr (h.2 _ (branchPrime false) r).symm
    · rintro (rfl | rfl)
      · exact minBranch true
      · exact minBranch false
