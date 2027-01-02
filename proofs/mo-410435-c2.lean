import OMAStatements.S_mo_410435_c2
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi

open OMA.S_mo_410435_c2
open scoped Classical

private def proj (P : Pair) : Chains P →+ Hzero P := QuotientAddGroup.mk' (boundaries P)
private def point (P : Pair) (i : Fin P.n) : Hzero P := proj P (vertex (P := P) i)

private noncomputable def mass (P : Pair) (q : Hzero P) : Chains P →+ ℤ where
  toFun x := ∑ i, if point P i = q then x i else 0
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : point P i = q <;> simp [h]

private theorem mass_point (P : Pair) (q : Hzero P) (i : Fin P.n) :
    mass P q (vertex (P := P) i) = if point P i = q then 1 else 0 := by
  change (∑ j, if point P j = q then vertex (P := P) i j else 0) = _
  rw [Finset.sum_eq_single i]
  · simp [vertex]
  · intro j _ h
    simp [vertex,h]
  · simp

private theorem charge_zero (P : Pair) (q : Hzero P) (hq : q ≠ 0) :
    boundaries P ≤ (mass P q).ker := by
  rw [boundaries, AddSubgroup.closure_le]
  intro x hx
  change mass P q x = 0
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, j, hij, rfl⟩
  · have h : point P i = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (Or.inl ⟨i,hi,rfl⟩))
    rw [mass_point, h, if_neg (Ne.symm hq)]
  · have h : proj P (vertex (P := P) i - vertex (P := P) j) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (Or.inr ⟨i,j,hij,rfl⟩))
    have h' : point P i = point P j := sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)
    rw [map_sub, mass_point, mass_point, h', sub_self]

private theorem regroup (P : Pair) (x : Chains P) :
    (∑ q ∈ Finset.univ.image (point P), mass P q x • q) = proj P x := by
  have hx : (∑ i, x i • vertex (P := P) i) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [vertex]
  calc
    _ = ∑ i, x i • point P i := by
      change (∑ q ∈ Finset.univ.image (point P),
        (∑ i, if point P i = q then x i else 0) • q) = _
      have zsum (f : Fin P.n → ℤ) (q : Hzero P) :
          (∑ i, f i) • q = ∑ i, f i • q := by
        let h : ℤ →+ Hzero P :=
          { toFun := fun a => a • q
            map_zero' := zero_zsmul q
            map_add' := by intros; simp only [add_zsmul] }
        exact map_sum h f Finset.univ
      simp_rw [zsum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (point P i)]
      · simp
      · intro q _ h
        simp [Ne.symm h]
      · intro h
        exact (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).elim
    _ = proj P (∑ i, x i • vertex (P := P) i) := by
      rw [map_sum]
      simp only [point, map_zsmul]
    _ = proj P x := congrArg (proj P) hx

private theorem torsionFree (P : Pair) (m : ℕ) (hm : 0 < m) (x : Hzero P)
    (hx : m • x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries P) x
  change m • proj P y = 0 at hx
  rw [← map_nsmul] at hx
  have hy : m • y ∈ boundaries P := (QuotientAddGroup.eq_zero_iff _).mp hx
  change proj P y = 0
  rw [← regroup]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : q = 0
  · rw [hq, smul_zero]
  have hz : mass P q (m • y) = 0 := charge_zero P q hq hy
  rw [map_nsmul, nsmul_eq_mul] at hz
  have h : (m : ℤ) ≠ 0 := by omega
  rw [(mul_eq_zero.mp hz).resolve_left h, zero_zsmul]

theorem OMA.solution : type_of% @OMA.S_mo_410435_c2.main := by
  refine ⟨torsionFree, ?_⟩
  intro P
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hprime,hinf⟩ := hp
  obtain ⟨d,x,hx,h⟩ := hinf.nonempty
  exact hx (torsionFree (P d) p hprime.pos x h)
