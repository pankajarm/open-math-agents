import OMAStatements.S_mo_60829
import Mathlib

def OMA.S288d.tequiv {V : Type*} [DecidableEq V] (E : Finset (V × V)) (s : Finset (V × V)) (v : V) :
    OMA.S_mo_60829.Trail E s v ≃
      (PLift (∀ w, (v, w) ∉ E)) ⊕
        (Σ w : OMA.S_mo_60829.Outgoing s v, OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) where
  toFun t := match t with
    | .stop h => Sum.inl ⟨h⟩
    | .step w hw t => Sum.inr ⟨⟨w, hw⟩, t⟩
  invFun x := match x with
    | Sum.inl h => .stop h.down
    | Sum.inr ⟨w, t⟩ => .step w.val w.property t
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with h | ⟨⟨w, hw⟩, t⟩ <;> rfl

theorem OMA.S288d.fin {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∀ n : ℕ, ∀ s : Finset (V × V), s.card = n → ∀ v : V, Finite (OMA.S_mo_60829.Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs v
    have hfin : ∀ w : OMA.S_mo_60829.Outgoing s v,
        Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := by
      intro w
      apply ih (s.erase (v, w.val)).card _ _ rfl
      rw [← hs]
      exact Finset.card_erase_lt_of_mem w.property
    exact Finite.of_equiv _ (OMA.S288d.tequiv E s v).symm

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨fun s hs v => ⟨OMA.S288d.fin E _ s rfl v, ?_⟩, by rw [Finset.card_powerset]⟩
  have hfin : ∀ w : OMA.S_mo_60829.Outgoing s v,
      Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) :=
    fun w => OMA.S288d.fin E _ _ rfl _
  rw [Nat.card_congr (OMA.S288d.tequiv E s v)]
  split_ifs with h
  · have he : IsEmpty (Σ w : OMA.S_mo_60829.Outgoing s v,
        OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) :=
      ⟨fun x => h x.1.val (hs x.1.property)⟩
    rw [Nat.card_sum, Nat.card_of_isEmpty (α := Σ w : OMA.S_mo_60829.Outgoing s v,
        OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val), add_zero]
    have : Unique (PLift (∀ w, (v, w) ∉ E)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    exact Nat.card_unique
  · have he : IsEmpty (PLift (∀ w, (v, w) ∉ E)) := ⟨fun x => h x.down⟩
    rw [Nat.card_sum, Nat.card_of_isEmpty (α := PLift (∀ w, (v, w) ∉ E)), zero_add, Nat.card_sigma]
