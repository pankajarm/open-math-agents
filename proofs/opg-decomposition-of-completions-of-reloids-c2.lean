import OMAStatements.S_opg_decomposition_of_completions_of_reloids_c2
import Mathlib

namespace OMA_P_reloidCompl

open OMA.S_opg_decomposition_of_completions_of_reloids_c2

theorem mem_compose {A B C : Type} {g : ReLoid B C} {f : ReLoid A B} {t : Set (A × C)} :
    t ∈ compose g f ↔ ∃ r ∈ f, ∃ s ∈ g, relComp s r ⊆ t := Iff.rfl

theorem mem_fiberJoin {X I : Type} {c : X → I} {f : Filter X} {t : Set X} :
    t ∈ fiberJoin c f ↔ ∀ i, ∃ r ∈ f, ∀ x ∈ r, c x = i → x ∈ t := Iff.rfl

theorem le_fiberJoin {X I : Type} (c : X → I) (f : Filter X) {t : Set X} (ht : t ∈ f) :
    t ∈ fiberJoin c f := fun _ => ⟨t, ht, fun _ hx _ => hx⟩

theorem clause4 (A B C : Type) (f : ReLoid A B) (g : ReLoid B C) :
    compl (compose g (compl f)) = compl (compose g f) := by
  ext t
  constructor
  · intro ht a
    obtain ⟨u, hu, hut⟩ := ht a
    obtain ⟨r', hr', s, hs, hsub⟩ := hu
    obtain ⟨r, hr, hrr⟩ := hr' a
    refine ⟨relComp s r, ⟨r, hr, s, hs, subset_rfl⟩, ?_⟩
    rintro ⟨x1, x2⟩ ⟨b, hb1, hb2⟩ hx
    simp only at hx
    subst hx
    exact hut _ (hsub ⟨b, hrr _ hb1 rfl, hb2⟩) rfl
  · intro ht a
    obtain ⟨u, hu, hut⟩ := ht a
    obtain ⟨r, hr, s, hs, hsub⟩ := hu
    exact ⟨u, ⟨r, le_fiberJoin _ _ hr, s, hs, hsub⟩, hut⟩

theorem clause5 (A B C : Type) (f : ReLoid A B) (g : ReLoid B C) :
    coCompl (compose (coCompl g) f) = coCompl (compose g f) := by
  ext t
  constructor
  · intro ht c
    obtain ⟨u, hu, hut⟩ := ht c
    obtain ⟨r, hr, s', hs', hsub⟩ := hu
    obtain ⟨s, hs, hss⟩ := hs' c
    refine ⟨relComp s r, ⟨r, hr, s, hs, subset_rfl⟩, ?_⟩
    rintro ⟨x1, x2⟩ ⟨b, hb1, hb2⟩ hx
    simp only at hx
    subst hx
    exact hut _ (hsub ⟨b, hb1, hss _ hb2 rfl⟩) rfl
  · intro ht c
    obtain ⟨u, hu, hut⟩ := ht c
    obtain ⟨r, hr, s, hs, hsub⟩ := hu
    exact ⟨u, ⟨r, hr, s, le_fiberJoin _ _ hs, hsub⟩, hut⟩

/-- The reloid cofinite × point from `ℕ` to a point. -/
def gCof : ReLoid ℕ Unit := Filter.comap Prod.fst Filter.cofinite

/-- The reloid point × cofinite from a point to `ℕ`. -/
def fCof : ReLoid Unit ℕ := Filter.comap Prod.snd Filter.cofinite

theorem avoid_fst (b : ℕ) : {x : ℕ × Unit | x.1 ≠ b} ∈ gCof := by
  refine Filter.mem_comap.2 ⟨{n | n ≠ b}, ?_, fun x hx => hx⟩
  exact Filter.eventually_cofinite_ne b

theorem avoid_snd (b : ℕ) : {x : Unit × ℕ | x.2 ≠ b} ∈ fCof := by
  refine Filter.mem_comap.2 ⟨{n | n ≠ b}, ?_, fun x hx => hx⟩
  exact Filter.eventually_cofinite_ne b

theorem gCof_point {s : Set (ℕ × Unit)} (hs : s ∈ gCof) : ∃ n : ℕ, (n, ()) ∈ s := by
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hs
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem ht
  exact ⟨n, hts hn⟩

theorem fCof_point {s : Set (Unit × ℕ)} (hs : s ∈ fCof) : ∃ n : ℕ, ((), n) ∈ s := by
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hs
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem ht
  exact ⟨n, hts hn⟩

theorem fiberJoin_top {X I : Type} (c : X → I) : fiberJoin c (⊤ : Filter X) = ⊤ := by
  ext t
  constructor
  · intro ht
    rw [Filter.mem_top]
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨r, hr, hrt⟩ := ht (c x)
    rw [Filter.mem_top] at hr
    exact hrt x (hr ▸ Set.mem_univ x) rfl
  · intro ht
    rw [Filter.mem_top] at ht
    subst ht
    exact (fiberJoin c ⊤).univ_sets

theorem clause1_false : ∃ (A B C : Type) (f : ReLoid A B) (g : ReLoid B C),
    coCompl f = f ∧ compl (compose g f) ≠ compose (compl g) f := by
  refine ⟨Unit, ℕ, Unit, ⊤, gCof, fiberJoin_top _, ?_⟩
  intro h
  have h0 : (∅ : Set (Unit × Unit)) ∈ compose (compl gCof) (⊤ : ReLoid Unit ℕ) := by
    refine ⟨Set.univ, Filter.univ_mem, ∅, ?_, ?_⟩
    · intro b
      refine ⟨{x : ℕ × Unit | x.1 ≠ b}, avoid_fst b, ?_⟩
      intro x hx hxb
      exact absurd hxb hx
    · rintro x ⟨b, -, hb⟩
      exact hb
  rw [← h] at h0
  obtain ⟨u, hu, hut⟩ := h0 ()
  obtain ⟨r, hr, s, hs, hsub⟩ := hu
  rw [Filter.mem_top] at hr
  subst hr
  obtain ⟨n, hn⟩ := gCof_point hs
  exact hut ((), ()) (hsub ⟨n, Set.mem_univ _, hn⟩) rfl

theorem clause2_false : ∃ (A B C : Type) (f : ReLoid A B) (g : ReLoid B C),
    compl g = g ∧ coCompl (compose g f) ≠ compose g (coCompl f) := by
  refine ⟨Unit, ℕ, Unit, fCof, ⊤, fiberJoin_top _, ?_⟩
  intro h
  have h0 : (∅ : Set (Unit × Unit)) ∈ compose (⊤ : ReLoid ℕ Unit) (coCompl fCof) := by
    refine ⟨∅, ?_, Set.univ, Filter.univ_mem, ?_⟩
    · intro b
      refine ⟨{x : Unit × ℕ | x.2 ≠ b}, avoid_snd b, ?_⟩
      intro x hx hxb
      exact absurd hxb hx
    · rintro x ⟨b, hb, -⟩
      exact hb
  rw [← h] at h0
  obtain ⟨u, hu, hut⟩ := h0 ()
  obtain ⟨r, hr, s, hs, hsub⟩ := hu
  rw [Filter.mem_top] at hs
  subst hs
  obtain ⟨n, hn⟩ := fCof_point hr
  exact hut ((), ()) (hsub ⟨n, hn, Set.mem_univ _⟩) rfl

end OMA_P_reloidCompl

theorem OMA.solution : type_of% @OMA.S_opg_decomposition_of_completions_of_reloids_c2.main :=
  ⟨OMA_P_reloidCompl.clause1_false, OMA_P_reloidCompl.clause2_false,
    fun A B C f g => ⟨OMA_P_reloidCompl.clause4 A B C f g, OMA_P_reloidCompl.clause5 A B C f g⟩⟩
