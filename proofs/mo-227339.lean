import OMAStatements.S_mo_227339

namespace OMA.S_mo_227339_Proof

open OMA.S_mo_227339

private lemma twistAbModule_eq {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : GaloisAbModule G) :
    twistAbModule χ₂ (twistAbModule χ₁ M) = twistAbModule (QuadChar.mul χ₁ χ₂) M := by
  have hact : (twistAbModule χ₂ (twistAbModule χ₁ M)).act =
      (twistAbModule (QuadChar.mul χ₁ χ₂) M).act := by
    funext g x
    simp only [twistAbModule, QuadChar.mul]
    cases χ₁.val g <;> cases χ₂.val g <;> simp [M.neg_neg]
  cases M
  simp only [twistAbModule, GaloisAbModule.mk.injEq, heq_eq_eq, true_and] at hact ⊢
  exact hact

private lemma twistAbModule_invol {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) :
    twistAbModule χ (twistAbModule χ M) = M := by
  have hact : (twistAbModule χ (twistAbModule χ M)).act = M.act := by
    funext g x
    simp only [twistAbModule]
    cases χ.val g <;> simp [M.neg_neg]
  cases M
  simp only [twistAbModule, GaloisAbModule.mk.injEq, heq_eq_eq, true_and] at hact ⊢
  exact hact

private lemma oneMotive_mk_eq {G : GaloisGroup} {X1 X2 A1 A2 : GaloisAbModule G}
    {u1 : GaloisAbHom X1 A1} {u2 : GaloisAbHom X2 A2}
    (hX : X1 = X2) (hA : A1 = A2) (hu : HEq u1.toFun u2.toFun) :
    OneMotive.mk X1 A1 u1 = OneMotive.mk X2 A2 u2 := by
  subst hX
  subst hA
  cases u1
  cases u2
  simp only [heq_eq_eq] at hu
  subst hu
  rfl

private lemma twistOneMotive_mul {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : OneMotive G) :
    twistOneMotive χ₂ (twistOneMotive χ₁ M) = twistOneMotive (QuadChar.mul χ₁ χ₂) M := by
  rcases M with ⟨X, A, u⟩
  exact oneMotive_mk_eq (twistAbModule_eq χ₁ χ₂ X) (twistAbModule_eq χ₁ χ₂ A) HEq.rfl

private lemma twistOneMotive_invol {G : GaloisGroup} (χ : QuadChar G) (M : OneMotive G) :
    twistOneMotive χ (twistOneMotive χ M) = M := by
  rcases M with ⟨X, A, u⟩
  exact oneMotive_mk_eq (twistAbModule_invol χ X) (twistAbModule_invol χ A) HEq.rfl

private lemma neg_eq_self_of_two_tors {G : GaloisGroup} (M : GaloisAbModule G)
    (a : M.Carrier) (ha : M.add a a = M.zero) : M.neg a = a := by
  have h := congrArg (fun z => M.add z (M.neg a)) ha
  rw [M.add_assoc, M.add_neg, M.add_comm a M.zero, M.zero_add, M.zero_add] at h
  exact h.symm

private lemma twist_act_two_tors {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G)
    (g : G.Carrier) (a : M.Carrier) (ha : M.add a a = M.zero) :
    (twistAbModule χ M).act g a = M.act g a := by
  simp only [twistAbModule]
  cases χ.val g with
  | false => rfl
  | true =>
    rw [← M.act_neg, neg_eq_self_of_two_tors M a ha]

end OMA.S_mo_227339_Proof

theorem OMA.solution : type_of% @OMA.S_mo_227339.main :=
  ⟨fun _ _ _ => rfl,
   fun _ _ _ _ _ _ _ => rfl,
   fun _ _ => rfl,
   fun _ χ₁ χ₂ M => OMA.S_mo_227339_Proof.twistOneMotive_mul χ₁ χ₂ M,
   fun _ χ M => OMA.S_mo_227339_Proof.twistOneMotive_invol χ M,
   fun _ χ M g hg => ⟨fun x => by simp [OMA.S_mo_227339.twistOneMotive, OMA.S_mo_227339.twistAbModule, hg],
                      fun a => by simp [OMA.S_mo_227339.twistOneMotive, OMA.S_mo_227339.twistAbModule, hg]⟩,
   fun _ χ M g => ⟨fun a ha => OMA.S_mo_227339_Proof.twist_act_two_tors χ M.A g a ha,
                   fun x hx => OMA.S_mo_227339_Proof.twist_act_two_tors χ M.X g x hx⟩⟩
