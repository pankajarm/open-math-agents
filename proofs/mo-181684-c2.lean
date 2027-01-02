import OMAStatements.S_mo_181684_c2
open OMA.S_mo_181684_c2

theorem OMA.solution : type_of% @OMA.S_mo_181684_c2.main := by
  intro E D A _ _ _ u t v q hu hv ht htu _ vv tt sur rel he hd
  constructor
  · let F := fun z : E × D => (z.1 + t, -z.2)
    let τ : A → A := fun a => q (F (Function.surjInv sur a))
    have act (x : E) (y : D) : τ (q (x,y)) = q (x+t,-y) := by
      apply (rel _ _).mpr
      rcases (rel _ _).mp (Function.surjInv_eq sur (q (x,y))) with h|h
      · exact Or.inl (congrArg F h)
      · right
        rw [h]
        have nv : -v = v := (eq_neg_of_add_eq_zero_left vv).symm
        change (x + u + t, -(y + v)) = (x + t + u, -y + v)
        rw [neg_add, nv, add_right_comm]
    refine ⟨τ, ?_, ?_, act⟩
    · intro a
      obtain ⟨⟨x,y⟩,rfl⟩ := sur a
      rw [act x y, act (x+t) (-y), neg_neg, add_assoc, tt, add_zero]
    · intro a
      obtain ⟨⟨x,y⟩,rfl⟩ := sur a
      rw [act x y, ne_eq, rel]
      rintro (h|h)
      · have hx : x + t = x := congrArg Prod.fst h
        exact ht (add_left_cancel (hx.trans (add_zero x).symm))
      · exact htu (add_left_cancel (show x + t = x + u from congrArg Prod.fst h))
  · rintro p m n hp idp
    obtain ⟨e,he⟩ := he
    obtain ⟨d,hd⟩ := hd
    have idem (a : ℤ) (ha : a*a = a) : a = 0 ∨ a = 1 := by
      have hz : a * (a-1) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
      exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
    have hm : m = 0 ∨ m = 1 := by
      apply idem
      apply he
      have h := idp (q (e,0))
      rw [hp, hp, rel] at h
      simp only [smul_zero, zero_add, Prod.mk.injEq] at h
      dsimp only
      rw [mul_smul]
      exact h.elim And.left (fun a => (hv a.2.symm).elim)
    have hn : n = 0 ∨ n = 1 := by
      apply idem
      apply hd
      have h := idp (q (0,d))
      rw [hp, hp, rel] at h
      simp only [smul_zero, zero_add, Prod.mk.injEq] at h
      dsimp only
      rw [mul_smul]
      exact h.elim And.right (fun a => (hu a.1.symm).elim)
    have glue : q (u,0) = q (0,v) :=
      (rel _ _).mpr (Or.inr (by simp [vv]))
    have h := congrArg p glue
    rw [hp, hp, rel] at h
    rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
    · left
      apply AddMonoidHom.ext
      intro a
      obtain ⟨⟨x,y⟩,rfl⟩ := sur a
      rw [hp, zero_smul, zero_smul]
      exact map_zero q
    · simp [hu.symm, hv.symm] at h
    · simp [hu, hv.symm] at h
    · right
      intro a
      obtain ⟨⟨x,y⟩,rfl⟩ := sur a
      rw [hp, one_smul, one_smul]
