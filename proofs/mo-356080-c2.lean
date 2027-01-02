import OMAStatements.S_mo_356080_c2
open OMA.S_mo_356080_c2 Finsupp Finset

variable {X A : Type} [DecidableEq X] [AddCommGroup A] (x : X)

omit [DecidableEq X] in
private lemma ins (l : List X) (a : A) :
    h x (single l a) = single (x::l) a := by
  rw [h,liftAddHom_apply_single]
  rfl

private lemma faces (l : List X) (a : A) :
    d x (single l a) = ∑ i ∈ range (l.length + 1), ((-1:ℤ)^i) • face x l i a := by
  rw [d,liftAddHom_apply_single]
  let ev : (A →+ Row X A) →+ Row X A :=
    ⟨⟨fun f => f a, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i ∈ range (l.length + 1), ((-1:ℤ)^i) • face x l i) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

private lemma lead (l : List X) (a : A) : face x (x::l) 0 a = single l a := by
  simp [face]

private lemma shifted (y : X) (l : List X) (i : ℕ) (a : A) :
    face x (x::y::l) (i+1) a = h x (face x (y::l) i a) := by
  simp only [face,List.length_cons,Nat.succ_lt_succ_iff,List.getElem?_cons_succ,
    List.getLast?_cons_cons,List.eraseIdx_cons_succ,List.dropLast_cons_cons]
  split_ifs <;> simp [ins]

private lemma degOne (y : X) (a : A) : d x (single [y] a) = 0 := by
  rw [faces]
  by_cases he : x = y
  · subst y
    simp [face,Finset.sum_range_succ]
  · simp [face,Finset.sum_range_succ,he,Ne.symm he]

private lemma degZero (a : A) : d x (single [] a) = 0 := by
  rw [faces]
  simp [face]

private lemma retract (c : Row X A) :
    d x (h x c) + h x (d x c) = c - single [] (c []) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c e hc he =>
    rw [map_add,map_add,map_add,map_add,add_apply,single_add]
    rw [add_add_add_comm,hc,he]
    abel
  | single l a =>
    cases l with
    | nil => simp [ins,degOne,degZero]
    | cons y l =>
      have hp : (single (y::l) a : Row X A) [] = 0 := by simp
      rw [hp,single_zero,sub_zero,ins,faces,faces,List.length_cons (a := x),
        Finset.sum_range_succ', lead, pow_zero, one_smul,map_sum]
      have shift (i : ℕ) :
          ((-1:ℤ)^(i+1)) • face x (x::y::l) (i+1) a =
            -(h x (((-1:ℤ)^i) • face x (y::l) i a)) := by
        rw [shifted,map_zsmul,pow_succ,mul_neg_one,neg_smul]
      simp_rw [shift]
      rw [sum_neg_distrib]
      abel

private lemma evalZero (c : Row X A) : d x c [] = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c e hc he => simp [map_add,hc,he]
  | single l a =>
    rcases l with _ | ⟨y,_|⟨z,l⟩⟩
    · simp [degZero]
    · simp [degOne]
    rw [faces]
    change applyAddHom [] _ = (0:A)
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_zsmul]
    have hn : (y::z::l).eraseIdx i ≠ [] := by
      intro h0
      have hh := List.le_length_eraseIdx (y::z::l) i
      rw [h0] at hh
      simp at hh
    have h0 : face x (y::z::l) i a [] = 0 := by
      unfold face
      split_ifs <;> simp [hn]
    change ((-1:ℤ)^i) • (face x (y::z::l) i a []) = 0
    rw [h0,smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_356080_c2.main := by
  intro X A _ _ _
  refine ⟨fun x c => ⟨retract x c,evalZero x c⟩,fun f x => degZero x (f x),?_⟩
  intro c hc
  refine ⟨fun x => c x [], ⟨fun x => h x (c x),?_⟩,?_⟩
  · intro x
    have hh := retract x (c x)
    rw [hc x,map_zero,add_zero] at hh
    rw [hh]
    abel
  · rintro f ⟨b,hb⟩
    funext x
    rw [hb x,add_apply,single_eq_same,evalZero,add_zero]
