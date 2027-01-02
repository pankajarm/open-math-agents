import OMAStatements.S_mo_184583_c2
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_184583_c2

namespace RealizedMaps

private lemma stage {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [SemilatticeSup I] [Nonempty I]
    (A : I → Submodule K M) (h : Monotone A) :
    ∃ i, ∀ j ≥ i, ∀ x, (∃ l, x ∈ A l) ↔ x ∈ A j := by
  have hm : ∃ i, ∀ j, Module.finrank K (A j) ≤ Module.finrank K (A i) := by
    by_contra! hn
    have unbd (n : ℕ) : ∃ i, n ≤ Module.finrank K (A i) := by
      induction n with
      | zero => exact ⟨Classical.arbitrary I, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := hn i
        exact ⟨j, Nat.succ_le_of_lt (lt_of_le_of_lt hi hj)⟩
    obtain ⟨i, hi⟩ := unbd (Module.finrank K M + 1)
    exact Nat.not_succ_le_self _ (hi.trans (A i).finrank_le)
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, fun j hj x => ⟨?_, fun hx => ⟨j, hx⟩⟩⟩
  rintro ⟨l, hl⟩
  have he : A i = A (i ⊔ l) :=
    Submodule.eq_of_le_of_finrank_le (h le_sup_left) (hi _)
  apply h hj
  rw [he]
  exact h le_sup_right hl

private lemma graph {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (S : Set (Module.End K V × Module.End K W)) (f : V →ₗ[K] W) :
    f ∈ inter S ↔ stable S f := by
  constructor
  · intro h e he z hz
    change f (e.1 z.1) = e.2 z.2
    change f z.1 = z.2 at hz
    rw [h e he, hz]
  · intro h e he x
    exact h e he (show (x, f x) ∈ {z : V × W | f z.1 = z.2} from rfl)

end RealizedMaps

open RealizedMaps

theorem OMA.solution : type_of% @OMA.S_mo_184583_c2.main := by
  intro K V W ι _ _ _ _ _ _ _ _ _ P S hp hs
  have ht : Monotone (fun i => inter (S i)) :=
    fun _ _ hij _ hf e he => hf e (hs hij he)
  obtain ⟨n, hn⟩ := stage P hp
  obtain ⟨i, hi⟩ := stage _ ht
  constructor
  · intro hall
    refine ⟨n, i, fun m hm j hj f => ?_⟩
    exact (hn m hm f).symm.trans ((hall f).trans ((hi j hj f).trans (graph _ _)))
  · rintro ⟨a, b, h⟩ f
    exact (hn (n ⊔ a) le_sup_left f).trans
      ((h (n ⊔ a) le_sup_right (i ⊔ b) le_sup_right f).trans
        ((graph _ _).symm.trans (hi (i ⊔ b) le_sup_left f).symm))
