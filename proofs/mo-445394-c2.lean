import OMAStatements.S_mo_445394_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_445394_c2

theorem OMA.solution : type_of% @OMA.S_mo_445394_c2.main := by
  have expand {R : Type} [CommRing R] (L : R) (i j : ℕ) :
      res L i j = proj L i * (L * proj L j + 1) := by
    unfold res proj
    rw [geom_sum_succ (n := j+1)]
  refine ⟨?_,?_,?_⟩
  · intro R _ L m n
    rw [expand,expand]
    unfold cone
    refine ⟨by ring,by ring,?_⟩
    rintro d rfl
    have h : proj L (n+1+d) = proj L n + L^(n+1) * proj L d := by
      unfold proj
      rw [Nat.add_assoc (n+1) d 1, Finset.sum_range_add, Finset.mul_sum]
      simp only [pow_add]
    rw [h]
    ring
  · intro m n hnm
    let f : Terms m n → (Terms n m ⊕ Fin (m-n)) := fun p =>
      if h : p.2.val = 0 then
        if hi : p.1.val ≤ n then .inl (⟨p.1.val,by omega⟩,⟨0,by omega⟩)
        else .inr ⟨p.1.val-(n+1),by omega⟩
      else .inl (⟨p.2.val-1,by omega⟩,⟨p.1.val+1,by omega⟩)
    let g : (Terms n m ⊕ Fin (m-n)) → Terms m n := Sum.elim
      (fun q => if h : q.2.val = 0 then (⟨q.1.val,by omega⟩,⟨0,by omega⟩)
        else (⟨q.2.val-1,by omega⟩,⟨q.1.val+1,by omega⟩))
      (fun i => (⟨n+1+i.val,by omega⟩,⟨0,by omega⟩))
    have fg : Function.LeftInverse g f := by
      rintro ⟨⟨i,hi⟩,⟨_|j,hj⟩⟩
      · by_cases hi' : i ≤ n
        · simp [f,g,hi']
        · have eq : n+1+(i-(n+1)) = i := by omega
          simp only [f,g,dif_pos rfl,dif_neg hi',Sum.elim_inr,Prod.mk.injEq,Fin.mk.injEq]
          exact ⟨eq,trivial⟩
      · simp [f,g]
    have gf : Function.RightInverse g f := by
      rintro (⟨⟨i,hi⟩,⟨_|j,hj⟩⟩|⟨k,hk⟩)
      · have hi' : i ≤ n := by omega
        simp [f,g,hi']
      · simp [f,g]
      · have hn : ¬ n+1+k ≤ n := by omega
        simp [f,g,hn]
    refine ⟨⟨f,g,fg,gf⟩,?_⟩
    rintro ⟨⟨i,hi⟩,⟨_|j,hj⟩⟩
    · by_cases hi' : i ≤ n
      · simp [f,deg,hi']
      · simp [f,deg,hi'] <;> omega
    · simp [f,deg] <;> omega
  · intro m n
    have diff : res (1 : ℤ) m n - res 1 n m = (m : ℤ) - n := by
      simp [res,proj]
      <;> ring
    exact ⟨diff, by rw [← sub_eq_zero, diff, sub_eq_zero, Nat.cast_inj]⟩
