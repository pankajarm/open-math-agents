import OMAStatements.S_mo_295329
import Mathlib
-- Credit: @pankajarm

namespace OMA.X215w7A

theorem img_smul {G Ω : Type} [Group G] [DecidableEq Ω] [MulAction G Ω] (B : Finset Ω) (g h : G) :
    B.image (fun x => (g * h) • x) = (B.image (fun x => h • x)).image (fun x => g • x) := by
  rw [Finset.image_image]; congr 1; funext x; simp [mul_smul]

theorem img_inj {G Ω : Type} [Group G] [DecidableEq Ω] [MulAction G Ω] (g : G) :
    Function.Injective (fun x : Ω => g • x) := MulAction.injective g

theorem blocks_ok :
    ∀ (G Ω : Type) [Group G] [Fintype Ω] [DecidableEq Ω]
      [MulAction G Ω] [MulAction.IsPretransitive G Ω]
      (B : Finset Ω),
      B.Nonempty →
      (∀ g : G, B.image (g • ·) = B ∨ Disjoint (B.image (g • ·)) B) →
      (∀ x : Ω, ∃ g : G, x ∈ B.image (g • ·)) ∧
      (∀ g h : G, B.image (g • ·) = B.image (h • ·) ∨
        Disjoint (B.image (g • ·)) (B.image (h • ·))) ∧
      (∀ g : G, (B.image (g • ·)).card = B.card) ∧
      B.card ∣ Fintype.card Ω := by
  intro G Ω _ _ _ _ _ B hB hblk
  obtain ⟨b, hb⟩ := hB
  have cover : ∀ x : Ω, ∃ g : G, x ∈ B.image (g • ·) := by
    intro x
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b x
    exact ⟨g, Finset.mem_image.2 ⟨b, hb, hg⟩⟩
  have pair : ∀ g h : G, B.image (g • ·) = B.image (h • ·) ∨
        Disjoint (B.image (g • ·)) (B.image (h • ·)) := by
    intro g h
    have e : B.image (g • ·) = (B.image ((h⁻¹ * g) • ·)).image (h • ·) := by
      rw [← img_smul]; simp
    rcases hblk (h⁻¹ * g) with h1 | h1
    · left; rw [e, h1]
    · right; rw [e]
      exact (Finset.disjoint_image (img_inj h)).2 h1
  have cardeq : ∀ g : G, (B.image (g • ·)).card = B.card := fun g =>
    Finset.card_image_of_injective _ (img_inj g)
  refine ⟨cover, pair, cardeq, ?_⟩
  classical
  choose f hf using cover
  set T : Finset (Finset Ω) := (Finset.univ : Finset Ω).image (fun x => B.image (f x • ·)) with hT
  have hU : T.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, hf x⟩
  have hd : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (id s) (id t) := by
    intro s hs t ht hst
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
    rcases pair (f x) (f y) with h | h
    · exact absurd h hst
    · exact h
  have hc := Finset.card_biUnion hd
  rw [hU, Finset.card_univ] at hc
  rw [hc]
  have : ∀ s ∈ T, (id s).card = B.card := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    exact cardeq _
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  exact Dvd.intro_left _ rfl

end OMA.X215w7A

theorem OMA.solution : type_of% @OMA.S_mo_295329.main := OMA.X215w7A.blocks_ok
