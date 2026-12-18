import OMAStatements.S_mo_196016

namespace OMA.S_mo_196016

private lemma add_zero {V : Type} (D : F2VecData V) (x : V) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

private lemma add_cancel_left {V : Type} (D : F2VecData V) (x y : V) :
    D.add x (D.add x y) = y := by
  rw [← D.add_assoc, D.add_self, D.zero_add]

private lemma add_cancel_mid {V : Type} (D : F2VecData V) (a b c : V) :
    D.add (D.add a b) (D.add b c) = D.add a c := by
  rw [D.add_assoc, add_cancel_left]

private lemma cup1_zero_left {A : Type} (H : HomotopyGAlgF2 A) (b : A) :
    H.cup1 H.zero b = H.zero := by
  have h := H.cup1_add_left H.zero H.zero b
  rw [H.zero_add, H.add_self] at h
  exact h

private lemma cup1_zero_right {A : Type} (H : HomotopyGAlgF2 A) (a : A) :
    H.cup1 a H.zero = H.zero := by
  have h := H.cup1_add_right a H.zero H.zero
  rw [H.zero_add, H.add_self] at h
  exact h

private lemma act_zero_left {A M : Type} {alg : DGAlgF2 A} (mod : LeftDGModF2 alg M) (m : M) :
    mod.act alg.zero m = mod.zero := by
  have h := mod.act_add_left alg.zero alg.zero m
  rw [alg.zero_add, mod.add_self] at h
  exact h

private lemma act_zero_right {A M : Type} {alg : DGAlgF2 A} (mod : LeftDGModF2 alg M) (a : A) :
    mod.act a mod.zero = mod.zero := by
  have h := mod.act_add_right a mod.zero mod.zero
  rw [mod.zero_add, mod.add_self] at h
  exact h

private lemma part1 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ m, rightAct mod m H.one = m) ∧
    (∀ m a b,
      mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
        (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
          (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
            (rightAssocHtpy (H := H) mod m a (H.d b)))) =
      mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b)) := by
  refine ⟨fun m => mod.act_one m, fun m a b => ?_⟩
  dsimp only [rightAssocHtpy, rightAct]
  rw [mod.dM_act]
  rw [add_cancel_mid mod.toF2VecData]
  rw [← mod.act_add_left, ← mod.act_add_left]
  rw [H.cup1_comm_htpy, mod.act_add_left, mod.act_mul, mod.act_mul]

private lemma part2 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ a b, H.d a = H.zero → H.d b = H.zero →
      HomEq H.toF2VecData H.d (H.mul a b) (H.mul b a)) ∧
    (∀ m a b, mod.dM m = mod.zero → H.d a = H.zero → H.d b = H.zero →
      HomEq mod.toF2VecData mod.dM
        (rightAct mod (rightAct mod m a) b) (rightAct mod m (H.mul a b))) ∧
    (∀ m₁ m₂ a₁ a₂, mod.dM m₁ = mod.zero → H.d a₂ = H.zero →
      HomEq mod.toF2VecData mod.dM m₁ m₂ → HomEq H.toF2VecData H.d a₁ a₂ →
      HomEq mod.toF2VecData mod.dM (rightAct mod m₁ a₁) (rightAct mod m₂ a₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨H.cup1 a b, ?_⟩
    have h := H.cup1_comm_htpy a b
    rw [ha, hb, cup1_zero_left, cup1_zero_right, H.zero_add, add_zero H.toF2VecData] at h
    exact h.symm
  · intro m a b hm ha hb
    refine ⟨rightAssocHtpy (H := H) mod m a b, ?_⟩
    have h := (part1 H mod).2 m a b
    dsimp only [rightAssocHtpy] at h ⊢
    rw [hm, ha, hb, act_zero_right, cup1_zero_left, cup1_zero_right, act_zero_left,
      mod.zero_add, mod.zero_add, add_zero mod.toF2VecData] at h
    rw [mod.add_comm] at h
    exact h.symm
  · intro m₁ m₂ a₁ a₂ hm₁ ha₂ ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨mod.add (mod.act v m₁) (mod.act a₂ u), ?_⟩
    dsimp only [rightAct]
    rw [mod.dM_add, mod.dM_act, mod.dM_act, hm₁, ha₂, act_zero_right, act_zero_left,
      add_zero mod.toF2VecData, mod.zero_add, ← hv, ← hu,
      mod.act_add_left, mod.act_add_right, add_cancel_mid mod.toF2VecData]

private lemma part3 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ m a b c,
      rightAssocHtpy (H := H) mod m (H.mul a b) c =
        mod.add (mod.act a (rightAssocHtpy (H := H) mod m b c))
          (rightAssocHtpy (H := H) mod (mod.act b m) a c)) ∧
    (∀ m a c, mod.dM m = mod.zero → H.d a = H.zero → H.d c = H.zero →
      HomEq mod.toF2VecData mod.dM
        (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c))) := by
  refine ⟨?_, ?_⟩
  · intro m a b c
    dsimp only [rightAssocHtpy]
    rw [H.hirsch, mod.act_add_left, mod.act_mul, mod.act_mul]
  · intro m a c hm ha hc
    refine ⟨rightAssocHtpy (H := H) mod m a c, ?_⟩
    have h := (part1 H mod).2 m a c
    dsimp only [rightAssocHtpy, rightAct] at h ⊢
    rw [hm, ha, hc, act_zero_right, cup1_zero_left, cup1_zero_right, act_zero_left,
      mod.zero_add, mod.zero_add, add_zero mod.toF2VecData] at h
    rw [mod.act_mul, mod.add_comm] at h
    exact h.symm

end OMA.S_mo_196016

theorem OMA.solution : type_of% @OMA.S_mo_196016.main := by
  open OMA.S_mo_196016 in
  refine ⟨fun H mod => part1 H mod, fun H mod => part2 H mod, fun H mod => part3 H mod, ?_⟩
  dsimp only
  refine ⟨?_, ?_, rfl, ⟨witnessW, rfl⟩⟩
  · intro h; cases h
  · intro h; cases h
