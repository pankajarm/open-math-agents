import OMAStatements.S_mo_301710_c2
import Mathlib

namespace W4fMo301710

open CategoryTheory Limits OMA.S_mo_301710_c2

variable {C : Type} [Category.{0} C]

/-- Objectwise orthogonality to `Z` passes to colimits. -/
theorem colim_bij {J : Type} [Category.{0} J] {F F' : J ⥤ C} (φ : F ⟶ F') {c : Cocone F}
    {c' : Cocone F'} (hc : IsColimit c) (hc' : IsColimit c') (f : c.pt ⟶ c'.pt)
    (hf : ∀ j, c.ι.app j ≫ f = φ.app j ≫ c'.ι.app j) (Z : C)
    (h : ∀ j, Function.Bijective (fun u : F'.obj j ⟶ Z => φ.app j ≫ u)) :
    Function.Bijective (fun u : c'.pt ⟶ Z => f ≫ u) := by
  constructor
  · intro u v huv
    refine hc'.hom_ext fun j => (h j).1 ?_
    have huv' : f ≫ u = f ≫ v := huv
    change φ.app j ≫ c'.ι.app j ≫ u = φ.app j ≫ c'.ι.app j ≫ v
    rw [← Category.assoc, ← Category.assoc, ← hf, Category.assoc, Category.assoc, huv']
  · intro g
    choose u hu using fun j => (h j).2 (c.ι.app j ≫ g)
    have hu' : ∀ j, φ.app j ≫ u j = c.ι.app j ≫ g := hu
    have nat : ∀ ⦃i j : J⦄ (a : i ⟶ j), F'.map a ≫ u j = u i := by
      intro i j a
      refine (h i).1 ?_
      change φ.app i ≫ F'.map a ≫ u j = φ.app i ≫ u i
      rw [← Category.assoc, ← φ.naturality, Category.assoc, hu', hu', ← Category.assoc, c.w]
    let d : Cocone F' := ⟨Z, { app := u, naturality := fun i j a => by simp [nat a] }⟩
    refine ⟨hc'.desc d, hc.hom_ext fun j => ?_⟩
    change c.ι.app j ≫ f ≫ hc'.desc d = c.ι.app j ≫ g
    rw [← Category.assoc, hf, Category.assoc, hc'.fac, ← hu']

theorem tool (V : MorphismProperty C) {J : Type} [Category.{0} J] {F F' : J ⥤ C} (φ : F ⟶ F')
    {c : Cocone F} {c' : Cocone F'} (hc : IsColimit c) (hc' : IsColimit c') (f : c.pt ⟶ c'.pt)
    (hf : ∀ j, c.ι.app j ≫ f = φ.app j ≫ c'.ι.app j)
    {K : Type} [Category.{0} K] (G : K ⥤ J) [G.Final] (h : ∀ k, S V (φ.app (G.obj k))) :
    S V f := by
  intro Z hZ
  exact colim_bij (Functor.whiskerLeft G φ) ((Functor.Final.isColimitWhiskerEquiv G c).symm hc)
    ((Functor.Final.isColimitWhiskerEquiv G c').symm hc') f (fun k => hf (G.obj k)) Z
    (fun k => h k Z hZ)

theorem le_S (V : MorphismProperty C) : V ≤ S V := fun _ _ f hf _ hZ => hZ f hf

theorem shift_final (n : ℕ) : (Monotone.functor (f := fun k : ℕ => k + n)
    (fun a b h => Nat.add_le_add_right h n)).Final :=
  (Monotone.final_functor_iff _).mpr fun j => ⟨j, Nat.le_add_right j n⟩

theorem tel_le {W : ℕ → MorphismProperty C} (hW : Antitone W) (n : ℕ) : Tel W ≤ S (W n) := by
  rintro X Y f ⟨F, F', φ, i, i', ⟨hc⟩, ⟨hc'⟩, hφ, hf⟩
  have := shift_final n
  exact tool (W n) φ hc hc' f hf (Monotone.functor (f := fun k : ℕ => k + n)
    (fun a b h => Nat.add_le_add_right h n))
    (fun k => le_S _ _ (hW (Nat.le_add_left n k) _ (hφ (k + n))))

theorem S_idem {V V' : MorphismProperty C} (h : V ≤ S V') : S V ≤ S V' :=
  fun _ _ _ hf Z hZ => hf Z fun _ _ w hw => h w hw Z hZ

theorem const_colim (X : C) :
    Nonempty (IsColimit (Cocone.mk X (𝟙 ((Functor.const ℕ).obj X)))) :=
  ⟨{ desc := fun s => s.ι.app 0
     fac := fun s j => by
      have := s.ι.naturality (homOfLE (Nat.zero_le j))
      simp at this
      simp [this]
     uniq := fun s m h => by simpa using h 0 }⟩

end W4fMo301710

open W4fMo301710 OMA.S_mo_301710_c2 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_301710_c2.main := by
  intro C _ W hW
  refine ⟨fun X Y f => ⟨fun h Z ⟨n, hn⟩ => h n Z hn, fun h n Z hZ => h Z ⟨n, hZ⟩⟩, ?_, ?_, ?_, ?_⟩
  · rintro J _ F F' φ c c' f ⟨hc⟩ ⟨hc'⟩ hf h n
    obtain ⟨K, _, G, hG, hk⟩ := h n
    exact tool (W n) φ hc hc' f hf G hk
  · intro X Y f hf
    rw [MorphismProperty.iInf_iff] at hf
    exact ⟨(Functor.const ℕ).obj X, (Functor.const ℕ).obj Y, (Functor.const ℕ).map f, 𝟙 _, 𝟙 _,
      const_colim X, const_colim Y, fun k => hf k, fun k => by simp⟩
  · exact le_iInf fun n => tel_le hW n
  · exact le_iInf fun n => S_idem (tel_le hW n)
