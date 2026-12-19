import OMAStatements.S_mo_219080
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w1P219080

theorem bool_pig (b1 b2 b3 : Bool) : b1 = b2 ∨ b1 = b3 ∨ b2 = b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

theorem solve : ∀ (E : Type) [TopologicalSpace E] [LocallyPathConnectedSpace E]
    (M : Set E) (p : E) (ball : Set E → Prop)
    (H : Set E → Type) (ext : ∀ {A B : Set E}, A ⊆ B → H A → H B)
    (pair : ∀ V : Set E, E → E → H V),
    IsClosed M → p ∈ M →
    (∀ U, IsOpen U → p ∈ U → ∃ V, ball V ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ U) →
    (∀ V, IsOpen V → p ∈ V → ∃ D, IsOpen D ∧ p ∈ D ∧ D ⊆ V ∧ Nonempty (H D ≃ Bool)) →
    (∀ {A B C : Set E} (i : A ⊆ B) (j : B ⊆ C) (z : H A),
      ext (Set.Subset.trans i j) z = ext j (ext i z)) →
    (∀ {A B : Set E}, ball A → ball B → ∀ (i : A ⊆ B) (x y : E),
      x ∈ A \ M → y ∈ A \ M → ext i (pair A x y) = pair B x y) →
    (∀ V, ball V → ∀ a b c, a ∈ V \ M → b ∈ V \ M → c ∈ V \ M →
      (pair V a b = pair V a c ↔ JoinedIn (V \ M) b c)) →
    ∀ U, IsOpen U → p ∈ U → ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∀ x ∈ O \ M, ∀ y ∈ O \ M, ∀ z ∈ O \ M,
        JoinedIn (O \ M) x y ∨ JoinedIn (O \ M) x z ∨ JoinedIn (O \ M) y z := by
  intro E _ _ M p ball H ext pair hM _ hball hdisc hfun hcompat hdual U hU hpU
  obtain ⟨Bb, hBball, hBo, hpB, hBU⟩ := hball U hU hpU
  obtain ⟨Dd, hDo, hpD, hDB, ⟨e⟩⟩ := hdisc Bb hBo hpB
  obtain ⟨Aa, hAball, hAo, hpA, hAD⟩ := hball Dd hDo hpD
  have hAB : Aa ⊆ Bb := hAD.trans hDB
  set F := Bb \ M with hF
  have hFo : IsOpen F := hBo.sdiff hM
  set S := ⋃ a ∈ Aa \ M, pathComponentIn F a with hS
  have hSo : IsOpen S := isOpen_biUnion fun a _ => hFo.pathComponentIn a
  have hSF : S ⊆ F := by
    intro y hy
    simp only [hS, Set.mem_iUnion] at hy
    obtain ⟨a, _, hy⟩ := hy
    exact pathComponentIn_subset hy
  have hAMF : Aa \ M ⊆ F := fun y hy => ⟨hAB hy.1, hy.2⟩
  have hmemS : ∀ y, y ∈ S ↔ ∃ a ∈ Aa \ M, JoinedIn F a y := by
    intro y
    simp only [hS, Set.mem_iUnion, exists_prop]
    rfl
  -- two of three points of A \ M are joined in F
  have pig : ∀ x ∈ Aa \ M, ∀ y ∈ Aa \ M, ∀ z ∈ Aa \ M,
      JoinedIn F x y ∨ JoinedIn F x z ∨ JoinedIn F y z := by
    intro x hx y hy z hz
    have push : ∀ u ∈ Aa \ M, ∀ v ∈ Aa \ M,
        e (ext hAD (pair Aa x u)) = e (ext hAD (pair Aa x v)) → JoinedIn F u v := by
      intro u hu v hv h
      have h1 := congrArg (ext hDB) (e.injective h)
      rw [← hfun, ← hfun, hcompat hAball hBball _ _ _ hx hu,
        hcompat hAball hBball _ _ _ hx hv] at h1
      exact (hdual Bb hBball x u v (hAMF hx) (hAMF hu) (hAMF hv)).mp h1
    rcases bool_pig (e (ext hAD (pair Aa x x))) (e (ext hAD (pair Aa x y)))
      (e (ext hAD (pair Aa x z))) with h | h | h
    · exact Or.inl (push x hx y hy h)
    · exact Or.inr (Or.inl (push x hx z hz h))
    · exact Or.inr (Or.inr (push y hy z hz h))
  have joinS : ∀ u ∈ S, ∀ v, JoinedIn F u v → JoinedIn S u v := by
    intro u hu v huv
    obtain ⟨a, ha, hau⟩ := (hmemS u).mp hu
    have hu' : u ∈ pathComponentIn F a := hau
    have hc := pathComponentIn_congr hu'
    have hpc := isPathConnected_pathComponentIn (hSF hu)
    have hj : JoinedIn (pathComponentIn F u) u v :=
      hpc.joinedIn u (mem_pathComponentIn_self (hSF hu)) v huv
    refine hj.mono ?_
    rw [hc]
    intro w hw
    exact (hmemS w).mpr ⟨a, ha, hw⟩
  refine ⟨Aa ∪ S, hAo.union hSo, Or.inl hpA, Set.union_subset (hAB.trans hBU)
    (hSF.trans (Set.sdiff_subset.trans hBU)), ?_⟩
  have hOS : (Aa ∪ S) \ M = S := by
    ext y
    constructor
    · rintro ⟨hy | hy, hyM⟩
      · exact (hmemS y).mpr ⟨y, ⟨hy, hyM⟩, JoinedIn.refl (hAMF ⟨hy, hyM⟩)⟩
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, (hSF hy).2⟩
  rw [hOS]
  intro x hx y hy z hz
  obtain ⟨ax, hax, hjx⟩ := (hmemS x).mp hx
  obtain ⟨ay, hay, hjy⟩ := (hmemS y).mp hy
  obtain ⟨az, haz, hjz⟩ := (hmemS z).mp hz
  rcases pig ax hax ay hay az haz with h | h | h
  · exact Or.inl (joinS x hx y (hjx.symm.trans (h.trans hjy)))
  · exact Or.inr (Or.inl (joinS x hx z (hjx.symm.trans (h.trans hjz))))
  · exact Or.inr (Or.inr (joinS y hy z (hjy.symm.trans (h.trans hjz))))

end OMA.X283w1P219080

theorem OMA.solution : type_of% @OMA.S_mo_219080.main := OMA.X283w1P219080.solve
