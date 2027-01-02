import OMAStatements.S_mo_477109_c2
open OMA.S_mo_477109_c2 Finset

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_477109_c2.main := by
  intro I J _ _ _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro W rows cols
    have r (i k : I) (h : i ≠ k) (x : T I J) (hx : x ∈ W) : row i k x ∈ W := by
      simpa using W.sub_mem (rows i k h x hx) hx
    have c (j l : J) (h : j ≠ l) (x : T I J) (hx : x ∈ W) : col j l x ∈ W := by
      simpa using W.sub_mem (cols j l h x hx) hx
    have R (i k : I) (x : T I J) (hx : x ∈ W) : row i k x ∈ W := by
      by_cases e : i = k
      · subst k
        obtain ⟨t,ht⟩ := exists_ne i
        rw [show row i i x = row i t (row t i x) from funext (fun p => by simp [row])]
        exact r i t ht.symm _ (r t i ht x hx)
      exact r i k e x hx
    have C (j l : J) (x : T I J) (hx : x ∈ W) : col j l x ∈ W := by
      by_cases e : j = l
      · subst l
        obtain ⟨t,ht⟩ := exists_ne j
        rw [show col j j x = col j t (col t j x) from funext (fun p => by simp [col])]
        exact c j t ht.symm _ (c t j ht x hx)
      exact c j l e x hx
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    rw [Submodule.eq_bot_iff] at h
    push Not at h
    obtain ⟨x,hx,hn⟩ := h
    obtain ⟨⟨k,l⟩,hp⟩ : ∃ p, x p ≠ 0 := by
      by_contra! no
      exact hn (funext no)
    apply Submodule.eq_top_iff'.mpr
    intro y
    have one (p : I × J) : (fun u => if p = u then y p else 0) ∈ W := by
      have v := W.smul_mem (y p / x (k,l)) (C p.2 l _ (R p.1 k x hx))
      convert v using 1
      funext u
      by_cases a : p.1 = u.1 <;> by_cases b : p.2 = u.2 <;>
        simp [col,row,Prod.ext_iff,a,b,eq_comm (a := u.1),eq_comm (a := u.2),hp]
    have eq : y = ∑ p : I × J, (fun u => if p = u then y p else 0) := by
      funext u
      simp [Finset.sum_apply]
    rw [eq]
    exact W.sum_mem fun p _ => one p
  · let W : Submodule ℂ (T I I) :=
      { carrier := {x | ∀ i j, x (i,j) = x (j,i)}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {x y} h k i j => congrArg₂ (· + ·) (h i j) (k i j)
        smul_mem' := fun a x h i j => congrArg (a • ·) (h i j) }
    refine ⟨W,?_,?_,fun x => Iff.rfl,?_⟩
    · intro he
      have h : (fun _ => (1:ℂ)) ∈ W := fun i j => rfl
      rw [he,Submodule.mem_bot] at h
      exact one_ne_zero (congrFun h (Classical.arbitrary I,Classical.arbitrary I))
    · intro he
      obtain ⟨i,j,hij⟩ := exists_pair_ne I
      let x : T I I := fun u => if u.1 = i then 1 else 0
      have h : x ∈ W := he.symm ▸ Submodule.mem_top
      have t : x (i,j) = x (j,i) := h i j
      simp [x,hij.symm] at t
    · intro A x hx i j
      change ∀ i j, x (i,j) = x (j,i) at hx
      unfold tensor
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [hx v u, mul_comm (A i v)]
  · intro a z
    let f : I × I → ℂ := fun p => 1 - a p.1 * a p.2 * z
    rw [← Fintype.prod_prod_type f, ← prod_filter_mul_prod_filter_not univ (fun p : I × I => p.1 ≤ p.2) f]
    congr 1
    simp only [prod_filter,not_le]
    refine Eq.trans ?_ ((Equiv.prodComm I I).prod_comp (fun p => if p.1 < p.2 then f p else 1))
    exact prod_congr rfl fun p _ => by simp [f,mul_comm (a p.2)]
