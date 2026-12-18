import OMAStatements.S_mo_355552

open OMA.S_mo_355552

private lemma charMul_self {m : Nat} (a : Fin m → Bool) : charMul a a = charOne m := by
  funext i; dsimp [charMul, charOne]; cases a i <;> rfl

private lemma charMul_comm {m : Nat} (a b : Fin m → Bool) : charMul a b = charMul b a := by
  funext i; dsimp [charMul]; cases a i <;> cases b i <;> rfl

private lemma charMul_assoc {m : Nat} (a b c : Fin m → Bool) :
    charMul (charMul a b) c = charMul a (charMul b c) := by
  funext i; dsimp [charMul]; cases a i <;> cases b i <;> cases c i <;> rfl

private lemma charMul_one {m : Nat} (a : Fin m → Bool) : charMul a (charOne m) = a := by
  funext i; dsimp [charMul, charOne]; cases a i <;> rfl

private lemma one_charMul {m : Nat} (a : Fin m → Bool) : charMul (charOne m) a = a := by
  funext i; dsimp [charMul, charOne]; cases a i <;> rfl

private lemma globalProd_replicate_one (m : Nat) :
    ∀ k : Nat, globalProd (List.replicate k (charOne m)) = charOne m
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, globalProd, globalProd_replicate_one m k, one_charMul]

theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨charMul_self, charMul_comm, charMul_assoc, ?_⟩
    intro etas hgen
    induction etas with
    | nil => rfl
    | cons η rest ih =>
      have hη : η = charOne m := hgen η (List.Mem.head _)
      have hrest : SatisfiesArthurMult rest := ih (fun x hx => hgen x (List.Mem.tail _ hx))
      dsimp only [SatisfiesArthurMult, globalProd]
      rw [hη, hrest, one_charMul]
  · intro m n hm hn
    let e : Fin m → Bool := fun _ => true
    refine ⟨e :: e :: List.replicate (n - 2) (charOne m), ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]; omega
    · dsimp only [SatisfiesArthurMult, globalProd]
      rw [globalProd_replicate_one, charMul_one, charMul_self]
    · intro hgen
      have he : e = charOne m := hgen e (List.Mem.head _)
      have h0 : e ⟨0, hm⟩ = charOne m ⟨0, hm⟩ := congrFun he ⟨0, hm⟩
      cases h0
  · refine ⟨?_, ?_⟩
    · intro etas η _
      funext i; exact Fin.elim0 i
    · intro m etas hlen hmult
      cases etas with
      | nil => intro η hη; cases hη
      | cons η rest =>
        cases rest with
        | nil =>
          intro x hx
          cases hx with
          | head =>
            dsimp only [SatisfiesArthurMult, globalProd] at hmult
            rwa [charMul_one] at hmult
          | tail _ h => cases h
        | cons _ _ =>
          simp only [List.length_cons] at hlen; omega
  · intro m rest
    refine ⟨?_, ?_⟩
    · dsimp only [SatisfiesArthurMult, globalProd]
      exact charMul_self _
    · intro η hmult
      dsimp only [SatisfiesArthurMult, globalProd] at hmult
      have h1 := congrArg (fun x => charMul x (globalProd rest)) hmult
      rw [charMul_assoc, charMul_self, charMul_one, one_charMul] at h1
      exact h1
