import OMAStatements.S_mo_227610_c2
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup

open OMA.S_mo_227610_c2

variable {n : Nat}

private theorem commute (g : Graph n) (hg : simple g) (i j : Fin n) (s : State n) :
    high g (high g s i) j = high g (high g s j) i := by
  rcases s with _|(_|_)
  · simp only [high,hg.2 i j]
  · rfl
  · rfl

private theorem same (g : Graph n) (hg : simple g) (u v : List (Fin n)) (h : u.Perm v) :
    output (u.foldl (high g) none) = output (v.foldl (high g) none) := by
  exact congrArg output (h.foldl_eq' (f := high g) (fun x _ y _ => commute g hg x y) none)

private theorem readPair (g : Graph n) (hg : simple g) (x : Fin n → Bool)
    (i j : Fin n) (hne : i ≠ j) (hx : ∀ t, x t = true ↔ t=i ∨ t=j) :
    compute g x = g i j := by
  have h : ((List.finRange n).filter x).Perm [i,j] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter x) (by simp [hne])).mpr
    intro t
    simp [List.mem_finRange,hx]
  exact same g hg _ _ h

private def rename (f : Fin n ≃ Fin n) : State n → State n
  | none => none
  | some (.inl i) => some (.inl (f i))
  | some (.inr b) => some (.inr b)

private theorem foldMap (g h : Graph n) (f : Fin n ≃ Fin n)
    (he : ∀ i j, g (f i) (f j) = h i j) (l : List (Fin n)) (s : State n) :
    (l.map f).foldl (high g) (rename f s) = rename f (l.foldl (high h) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have ht : high g (rename f s) (f i) = rename f (high h s i) := by
      rcases s with _|(_|_) <;> simp [high,rename,he]
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ht,ih]

theorem OMA.solution : type_of% @OMA.S_mo_227610_c2.main := by
  intro n
  refine ⟨by simp [State],?_⟩
  intro g h hg hh f
  constructor
  · intro eq i j
    by_cases hne : i = j
    · subst j
      rw [hg.1,hh.1]
    let x : Fin n → Bool := fun t => decide (t=f i ∨ t=f j)
    have h₁ := readPair g hg x (f i) (f j) (fun e => hne (f.injective e)) (by simp [x])
    have h₂ := readPair h hh (x ∘ f) i j hne (by simp [x])
    exact h₁.symm.trans ((eq x).trans h₂)
  · intro he x
    let l := (List.finRange n).filter (x ∘ f)
    have hp : ((List.finRange n).filter x).Perm (l.map f) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter x)
        (List.Nodup.map f.injective ((List.nodup_finRange n).filter _))).mpr
      intro t
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,Function.comp_apply]
      constructor
      · intro hx
        exact ⟨f.symm t,by simpa using hx,f.apply_symm_apply t⟩
      · rintro ⟨u,hu,rfl⟩
        exact hu
    have out (s : State n) : output (rename f s) = output s := by
      rcases s with _|(_|_) <;> rfl
    unfold compute
    rw [same g hg _ _ hp]
    exact (congrArg output (foldMap g h f he l none)).trans (out _)
