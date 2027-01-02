import OMAStatements.S_mo_111361_c2
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_111361_c2

private theorem pushMap {M : Type} (f : Nat → M) (n : Nat) (v : Nat → Nat) :
    push (f n) (f ∘ v) = f ∘ push n v := by
  funext i
  cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_111361_c2.main := by
  intro M A g levels e he hlev hsep
  let f : Nat → M := fun i => levels (e (Nat.unpair i).1) (Nat.unpair i).2
  have hf : ∀ x, g.mem x g.reals ↔ ∃ i, f i = x := by
    intro x
    rw [hlev]
    constructor
    · rintro ⟨a,n,rfl⟩
      obtain ⟨i,rfl⟩ := he a
      exact ⟨Nat.pair i n, by simp [f]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,_,rfl⟩
  refine ⟨f, hf, ?_⟩
  let E := fun i n => g.mem (g.num n) (f i)
  have ht : ∀ p v w, bounded g p (g.num ∘ v) (f ∘ w) ↔ sat E p v w := by
    intro p
    induction p with
    | allN p ih =>
      intro v w
      rw [bounded, sat]
      constructor
      · intro h n
        apply (ih _ _).mp
        rw [← pushMap]
        exact h _ ((g.naturals _).mpr ⟨n,rfl⟩)
      · intro h x hx
        obtain ⟨n,rfl⟩ := (g.naturals x).mp hx
        rw [pushMap]
        exact (ih _ _).mpr (h n)
    | allR p ih =>
      intro v w
      rw [bounded, sat]
      constructor
      · intro h n
        apply (ih _ _).mp
        rw [← pushMap]
        exact h _ ((hf _).mpr ⟨n,rfl⟩)
      · intro h x hx
        obtain ⟨n,rfl⟩ := (hf x).mp hx
        rw [pushMap]
        exact (ih _ _).mpr (h n)
    | neg p ih => intro v w; exact not_congr (ih v w)
    | conj p q ih jh => intro v w; exact and_congr (ih v w) (jh v w)
    | _ => intros; simp [bounded, sat, g.inj, g.plusLaw, g.timesLaw, E]
  refine ⟨ht, ?_, ?_⟩
  · intro p v w
    obtain ⟨x,hx,hs⟩ := hsep p (g.num ∘ v) (f ∘ w)
      (fun i => (g.naturals _).mpr ⟨v i,rfl⟩) (fun i => (hf _).mpr ⟨w i,rfl⟩)
    obtain ⟨i,rfl⟩ := (hf x).mp hx
    refine ⟨i, fun n => (hs n).trans ?_⟩
    rw [pushMap]
    exact ht _ _ _
  · rintro ⟨i,hi⟩
    exact (iff_not_self (hi i))
