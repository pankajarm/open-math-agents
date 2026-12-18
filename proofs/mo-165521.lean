import OMAStatements.S_mo_165521

open OMA.S_mo_165521

namespace OMA_mo_165521

private lemma ab_neg_add (A : AbGroup) (x : A.carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private lemma ab_hom_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg_cancel, f.map_zero]
  have h2 := congrArg (fun z => B.add (B.neg (f.toFun x)) z) h1
  rw [← B.add_assoc, ab_neg_add, B.zero_add, B.add_zero] at h2
  exact h2

private lemma ab_sub_eq_zero {A : AbGroup} {x y : A.carrier} (h : A.add x (A.neg y) = A.zero) :
    x = y := by
  have h1 := congrArg (fun z => A.add z y) h
  rw [A.add_assoc, ab_neg_add, A.add_zero, A.zero_add] at h1
  exact h1

private lemma trivial_of_exact_middle {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (hex : Exact f g) (hA : IsTrivial A) (hC : IsTrivial C) : IsTrivial B := by
  intro b
  have hg : g.toFun b = C.zero := hC (g.toFun b)
  rcases (hex b).mp hg with ⟨a, rfl⟩
  rw [hA a, f.map_zero]

private lemma trivial_directSum (S : UnboundedProjectiveComplementSystem) {q0 q : Nat}
    (hvan : LineBundleVanishingFrom S q0) (hq : q0 ≤ q) (Ls : List S.LineX) :
    IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) := by
  induction Ls with
  | nil =>
    simp only [List.map_nil, directSum, S.res_zero]
    exact S.H_zero q
  | cons L Ls ih =>
    simp only [List.map_cons, directSum, S.res_oplus]
    rcases S.les (S.biproduct_exactU (S.res (S.ofLineX L))
        (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) with ⟨i, p, _, hip, _, _⟩
    exact trivial_of_exact_middle (i q) (p q) (hip q) (hvan q hq L) ih

private lemma dim_shift (S : UnboundedProjectiveComplementSystem) {q0 q : Nat}
    (hvan : LineBundleVanishingFrom S q0) (hq : q0 ≤ q) (F : S.ShU) :
    ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ := by
  rcases S.extend F with ⟨Ftilde, hFtilde⟩
  rcases S.serre_gen Ftilde with ⟨Ls, Ktilde, hsex⟩
  have hsexU : S.ShortExactU (S.res Ktilde)
      (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX))) F := by
    rw [← hFtilde]
    exact S.res_exact _ _ _ hsex
  rcases S.les hsexU with ⟨i, p, δ, _, hpδ, hδi⟩
  have hEq : IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
    trivial_directSum S hvan hq Ls
  have hEq1 : IsTrivial (S.H (q + 1) (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
    trivial_directSum S hvan (by omega) Ls
  refine ⟨S.res Ktilde, δ q, ?_, ?_⟩
  · intro x y hxy
    have hdiff : (δ q).toFun ((S.H q F).add x ((S.H q F).neg y)) = (S.H (q + 1) (S.res Ktilde)).zero := by
      rw [(δ q).map_add, ab_hom_neg, hxy, (S.H (q + 1) (S.res Ktilde)).add_neg_cancel]
    rcases (hpδ q _).mp hdiff with ⟨e, he⟩
    rw [hEq e, (p q).map_zero] at he
    exact ab_sub_eq_zero he.symm
  · intro y
    have hi0 : (i (q + 1)).toFun y = (S.H (q + 1) _).zero := hEq1 _
    exact (hδi q y).mp hi0

private lemma part1 (S : UnboundedProjectiveComplementSystem)
    (hdim : HasFiniteCohomologicalDim S) (q0 : Nat) (hvan : LineBundleVanishingFrom S q0)
    (q : Nat) (hq : q0 ≤ q) (F : S.ShU) : IsTrivial (S.H q F) := by
  rcases hdim with ⟨d, hd⟩
  have haux : ∀ k : Nat, ∀ q' : Nat, d + 1 - q' ≤ k → q0 ≤ q' → ∀ F' : S.ShU,
      IsTrivial (S.H q' F') := by
    intro k
    induction k with
    | zero =>
      intro q' hk _ F'
      exact hd q' (by omega) F'
    | succ k ih =>
      intro q' hk hq' F'
      rcases dim_shift S hvan hq' F' with ⟨K, φ, hinj, _⟩
      have hK : IsTrivial (S.H (q' + 1) K) := ih (q' + 1) (by omega) (by omega) K
      intro x
      apply hinj
      rw [hK (φ.toFun x), φ.map_zero]
  exact haux (d + 1 - q) q (Nat.le_refl _) hq F

private def abZ2Pow (a : Nat) : AbGroup where
  carrier := Fin a → Bool
  zero := fun _ => false
  add := fun f g i => xor (f i) (g i)
  neg := fun f => f
  add_assoc := fun f g h => funext fun i => by dsimp only; cases f i <;> cases g i <;> cases h i <;> rfl
  zero_add := fun f => funext fun i => by cases f i <;> rfl
  add_zero := fun f => funext fun i => by cases f i <;> rfl
  add_comm := fun f g => funext fun i => by cases f i <;> cases g i <;> rfl
  add_neg_cancel := fun f => funext fun i => by cases f i <;> rfl

private def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm

private def idHom (A : AbGroup) : AbHom A A where
  toFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl

private def padHom (a₁ a₂ : Nat) : AbHom (abZ2Pow a₁) (abZ2Pow (a₁ + a₂)) where
  toFun := fun f i => if h : i.val < a₁ then f ⟨i.val, h⟩ else false
  map_zero := funext fun i => by dsimp only [abZ2Pow]; split <;> rfl
  map_add := fun f g => funext fun i => by dsimp only [abZ2Pow]; split <;> rfl

private def projHom (a₁ a₂ : Nat) : AbHom (abZ2Pow (a₁ + a₂)) (abZ2Pow a₂) where
  toFun := fun f i => f ⟨a₁ + i.val, by omega⟩
  map_zero := rfl
  map_add := fun _ _ => rfl

private def dualNumSystem : UnboundedProjectiveComplementSystem where
  ShX := Nat × Nat
  ShU := Nat × Nat
  LineX := Unit
  ofLineX := fun _ => (0, 1)
  zeroX := (0, 0)
  oplusX := fun x y => (x.1 + y.1, x.2 + y.2)
  ShortExactX := fun K E F =>
    E = (K.1 + F.1, K.2 + F.2) ∨ (K.2 = 0 ∧ E = (0, F.1 + F.2) ∧ K.1 = F.1)
  zeroU := (0, 0)
  oplusU := fun x y => (x.1 + y.1, x.2 + y.2)
  ShortExactU := fun K E F =>
    E = (K.1 + F.1, K.2 + F.2) ∨ (K.2 = 0 ∧ E = (0, F.1 + F.2) ∧ K.1 = F.1)
  res := id
  res_zero := rfl
  res_oplus := fun _ _ => rfl
  res_exact := fun _ _ _ h => h
  extend := fun F => ⟨F, rfl⟩
  serre_gen := fun F => by
    have hdir : ∀ m : Nat, directSum (0, 0) (fun x y => (x.1 + y.1, x.2 + y.2))
        ((List.replicate m ()).map (fun _ => (0, 1))) = (0, m) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [List.replicate_succ, List.map_cons, directSum, ih]
        congr 1; omega
    refine ⟨List.replicate (F.1 + F.2) (), (F.1, 0), Or.inr ⟨rfl, hdir (F.1 + F.2), rfl⟩⟩
  biproduct_exactU := fun _ _ => Or.inl rfl
  H := fun _ F => abZ2Pow F.1
  H_zero := fun _ x => funext fun i => Fin.elim0 i
  les := fun {K E F} hsex => by
    rcases hsex with rfl | ⟨_, rfl, hKF⟩
    · refine ⟨fun _ => padHom K.1 F.1, fun _ => projHom K.1 F.1, fun _ => zeroHom _ _, ?_, ?_, ?_⟩
      · intro q b
        constructor
        · intro hb
          refine ⟨fun i => b ⟨i.val, by omega⟩, funext fun j => ?_⟩
          dsimp only [padHom]
          split
          · rfl
          · rename_i hnot
            have h1 := congrFun hb ⟨j.val - K.1, by omega⟩
            dsimp only [projHom, abZ2Pow] at h1
            have hidx : K.1 + (j.val - K.1) = j.val := by omega
            have hfin : (⟨K.1 + (j.val - K.1), by omega⟩ : Fin (K.1 + F.1)) = j := Fin.ext hidx
            rw [hfin] at h1
            exact h1.symm
        · rintro ⟨a, rfl⟩
          funext i
          dsimp only [projHom, padHom, abZ2Pow]
          split
          · omega
          · rfl
      · intro q b
        constructor
        · intro _
          refine ⟨fun i => if h : i.val < K.1 then false else b ⟨i.val - K.1, by omega⟩, ?_⟩
          funext i
          dsimp only [projHom]
          split
          · omega
          · congr 1; apply Fin.ext; dsimp only; omega
        · intro _; rfl
      · intro q b
        constructor
        · intro hb
          refine ⟨fun _ => false, ?_⟩
          funext i
          have h1 := congrFun hb ⟨i.val, by omega⟩
          dsimp only [padHom, abZ2Pow] at h1
          split at h1
          · exact h1.symm
          · omega
        · rintro ⟨a, rfl⟩
          exact (padHom K.1 F.1).map_zero
    · cases K with | mk Ka Kb =>
      cases F with | mk Fa Fb =>
      dsimp only at hKF
      subst hKF
      refine ⟨fun _ => zeroHom _ _, fun _ => zeroHom _ _,
        fun _ => idHom (abZ2Pow Ka), ?_, ?_, ?_⟩
      · intro q b
        constructor
        · intro _; refine ⟨fun _ => false, funext fun i => Fin.elim0 i⟩
        · intro _; rfl
      · intro q b
        constructor
        · intro hb
          exact ⟨fun _ => false, hb.symm⟩
        · rintro ⟨a, rfl⟩
          rfl
      · intro q b
        constructor
        · intro _; exact ⟨b, rfl⟩
        · intro _; funext i; exact Fin.elim0 i

end OMA_mo_165521

theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  refine ⟨OMA_mo_165521.part1, fun S hvan q hq F => OMA_mo_165521.dim_shift S hvan hq F, ?_⟩
  refine ⟨OMA_mo_165521.dualNumSystem, ?_, ⟨(1, 0), fun q _ htriv => ?_⟩⟩
  · intro q _ _ x
    exact funext fun i => Fin.elim0 i
  · have h1 := htriv (fun _ => true)
    have h2 := congrFun h1 ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion h2
