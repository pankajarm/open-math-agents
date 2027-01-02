import OMAStatements.S_mo_125194_c2

open OMA.S_mo_125194_c2

namespace HyperplaneCalculation
variable {d : ℕ} {A R H : Type} [CommRing A] [Ring R] [Algebra ℚ R]
  [AddCommGroup H] [Module ℚ H]
  (X : Hypersurface d A R H)

private theorem indices {k : ℕ} : k ∈ (degrees d).erase d ↔ k ≠ d ∧ k ≤ 2*d := by
  simp [degrees,Nat.lt_succ_iff]

private theorem codimension (k : ℕ) (hk : k ≤ 2*d) : projector X k ∈ X.codim d := by
  have aux : ∀ j, j ≤ 2*d → ambient X j ∈ X.codim d := by
    intro j hj
    unfold ambient
    split
    · apply (X.codim d).smul_mem
      have h := X.product_grade (d-j/2) (j/2)
      rwa [show d-j/2+j/2 = d by omega] at h
    · exact (X.codim d).zero_mem
  unfold projector
  split
  · exact (X.codim d).sub_mem X.diagonal
      ((X.codim d).sum_mem (fun j hj => aux j (indices.mp hj).2))
  · exact aux k hk

private theorem orth (j k : ℕ) (hj : j ≤ 2*d) (hk : k ≤ 2*d) :
    ambient X j * ambient X k = if j = k then ambient X j else 0 := by
  by_cases ej : j % 2 = 0
  · by_cases ek : k % 2 = 0
    · rw [ambient,if_pos ej,ambient,if_pos ek,smul_mul_assoc,mul_smul_comm,
        X.push_pull,← pow_add,X.degree]
      by_cases h : j = k
      · subst k
        rw [if_pos (show d-j/2+j/2=d by omega),if_pos rfl,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ X.nonzero,
          mul_one]
      · rw [if_neg (show d-j/2+k/2≠d by omega),if_neg h,zero_smul,smul_zero,smul_zero]
    · rw [if_neg (show j ≠ k by omega)]
      simp [ambient,ek]
  · simp [ambient,ej]

private theorem midLeft (k : ℕ) (hk : k ≤ 2*d) (hne : k ≠ d) :
    projector X d * ambient X k = 0 := by
  rw [projector,if_pos rfl,sub_mul,one_mul,Finset.sum_mul,Finset.sum_eq_single k]
  · rw [orth X k k hk hk,if_pos rfl,sub_self]
  · intro i hi hik
    rw [orth X i k (indices.mp hi).2 hk,if_neg hik]
  · exact fun h => (h (indices.mpr ⟨hne,hk⟩)).elim

private theorem orthogonal (j k : ℕ) (hj : j ≤ 2*d) (hk : k ≤ 2*d) :
    projector X j * projector X k = if j = k then projector X j else 0 := by
  by_cases h : j = d
  · subst j
    by_cases h : k = d
    · subst k
      rw [if_pos rfl]
      conv_lhs => rhs; rw [projector,if_pos rfl]
      rw [mul_sub,mul_one,Finset.mul_sum,Finset.sum_eq_zero,sub_zero]
      exact fun i hi => midLeft X i (indices.mp hi).2 (indices.mp hi).1
    · rw [if_neg (Ne.symm h)]
      conv_lhs => rhs; rw [projector,if_neg h]
      exact midLeft X k hk h
  rw [projector,if_neg h]
  by_cases h' : k = d
  · subst k
    rw [if_neg h,projector,if_pos rfl,mul_sub,mul_one,Finset.mul_sum,Finset.sum_eq_single j]
    · rw [orth X j j hj hj,if_pos rfl,sub_self]
    · intro i hi hij
      rw [orth X j i hj (indices.mp hi).2,if_neg hij.symm]
    · exact fun he => (he (indices.mpr ⟨h,hj⟩)).elim
  rw [projector,if_neg h']
  exact orth X j k hj hk

private theorem total : (∑ k ∈ degrees d, projector X k) = 1 := by
  have hd : d ∈ degrees d := Finset.mem_range.mpr (by omega)
  have aux : (∑ k ∈ (degrees d).erase d, projector X k) =
      ∑ k ∈ (degrees d).erase d, ambient X k :=
    Finset.sum_congr rfl fun i hi => if_neg (indices.mp hi).1
  rw [← Finset.add_sum_erase _ _ hd,aux,projector,if_pos rfl,sub_add_cancel]

private theorem dualPair (i : ℕ) (hi : i ≤ d) :
    X.pair (X.cl (X.h^(d-i))) (X.cl (X.h^i)) = X.e := by
  rw [X.pairing,← pow_add,Nat.sub_add_cancel hi,X.degree,if_pos rfl]

private theorem evenAct (k : ℕ) (he : k % 2 = 0) (x : H) :
    X.act (ambient X k) x =
      ((X.e : ℚ)⁻¹ * X.pair (X.cl (X.h^(d-k/2))) x) • X.cl (X.h^(k/2)) := by
  rw [ambient,if_pos he,map_smul,LinearMap.smul_apply,X.action,smul_smul]

private theorem offDegree (j k : ℕ) (hj : j ≤ 2*d) (hne : j ≠ k) (x : H)
    (hx : x ∈ X.grade k) : X.act (ambient X j) x = 0 := by
  by_cases he : j % 2 = 0
  · rw [evenAct X j he,X.homogeneous _ _ _ _ (X.cycle_grade _) hx (by omega),mul_zero,zero_smul]
  · simp [ambient,he]

private theorem onDegree (k : ℕ) (hk : k ≤ 2*d) (hne : k ≠ d) (x : H)
    (hx : x ∈ X.grade k) : X.act (ambient X k) x = x := by
  by_cases hl : k < d
  · have low := X.lefschetz k hl x hx
    by_cases he : k % 2 = 0
    · rw [if_pos he] at low
      obtain ⟨c,rfl⟩ := low
      rw [map_smul,evenAct X k he,dualPair X _ (by omega),inv_mul_cancel₀ X.nonzero,one_smul]
    · rw [if_neg he] at low
      simp [low]
  have member : X.act (ambient X k) x ∈ X.grade k := by
    by_cases he : k % 2 = 0
    · rw [evenAct X k he]
      apply (X.grade k).smul_mem
      have h := X.cycle_grade (k/2)
      rwa [show 2*(k/2)=k by omega] at h
    · simp [ambient,he]
  apply X.duality k hk _ x member hx
  intro z hz
  have dual := X.lefschetz (2*d-k) (by omega) z hz
  by_cases he : k % 2 = 0
  · rw [if_pos (show (2*d-k)%2=0 by omega)] at dual
    obtain ⟨c,hc⟩ := dual
    rw [show (2*d-k)/2 = d-k/2 by omega] at hc
    rw [hc,evenAct X k he,map_smul X.pair,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul,dualPair X _ (by omega),smul_eq_mul,smul_eq_mul,smul_eq_mul]
    rw [mul_comm (X.e : ℚ)⁻¹, mul_assoc _ (X.e : ℚ)⁻¹,inv_mul_cancel₀ X.nonzero,mul_one]
  · rw [if_neg (show (2*d-k)%2≠0 by omega)] at dual
    simp [dual]

private theorem realization (j k : ℕ) (hj : j ≤ 2*d) (hk : k ≤ 2*d) (x : H)
    (hx : x ∈ X.grade k) : X.act (projector X j) x = if j = k then x else 0 := by
  by_cases hm : j = d
  · subst j
    rw [projector,if_pos rfl,map_sub,LinearMap.sub_apply,X.unit,map_sum,LinearMap.sum_apply]
    by_cases h : k = d
    · subst k
      rw [if_pos rfl,Finset.sum_eq_zero,sub_zero]
      exact fun i hi => offDegree X i d (indices.mp hi).2 (indices.mp hi).1 _ hx
    · rw [if_neg (Ne.symm h),Finset.sum_eq_single k]
      · rw [onDegree X k hk h x hx,sub_self]
      · exact fun i hi hik => offDegree X i k (indices.mp hi).2 hik _ hx
      · exact fun h' => (h' (indices.mpr ⟨h,hk⟩)).elim
  rw [projector,if_neg hm]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact onDegree X j hj hm x hx
  rw [if_neg h]
  exact offDegree X j k hj h x hx

private theorem image (j : ℕ) (hj : j ≤ 2*d) :
    LinearMap.range (X.act (projector X j)) = X.grade j := by
  apply le_antisymm
  · rintro y ⟨z,rfl⟩
    obtain ⟨v,hv,rfl⟩ := X.graded z
    rw [map_sum,Finset.sum_eq_single j]
    · rw [realization X j j hj hj _ (hv j hj),if_pos rfl]
      exact hv j hj
    · intro i hi hij
      have hi' : i ≤ 2*d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [realization X j i hj hi' _ (hv i hi'),if_neg (Ne.symm hij)]
    · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim
  · intro x hx
    exact ⟨x,(realization X j j hj hj x hx).trans (if_pos rfl)⟩

end HyperplaneCalculation

open HyperplaneCalculation in
theorem OMA.solution : type_of% @OMA.S_mo_125194_c2.main := by
  intro d A R H _ _ _ _ _ X
  exact ⟨codimension X,orthogonal X,total X,realization X,image X⟩
