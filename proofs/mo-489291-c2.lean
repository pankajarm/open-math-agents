import OMAStatements.S_mo_489291_c2
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic

open OMA.S_mo_489291_c2

private theorem rankLe {R : Rel} {α β f g}
    (hf : ranks R α f) (hg : ranks R β g) (x : Code) : f x ≤ g x := by
  have h (r : Ordinal.{0}) : ∀ y, f y = r → f y ≤ g y := by
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro y hy
      by_contra! hbad
      obtain ⟨z,hz⟩ := hf.2.1 (g y) (lt_trans hbad (hf.1 y))
      have hk : f z < f y := hz.symm ▸ hbad
      have hle := ih (f z) (hk.trans_eq hy) z rfl
      have he : g y ≤ g z := hz ▸ hle
      exact (not_le.mpr hk) ((hf.2.2 y z).mp ((hg.2.2 y z).mpr he))
  exact h (f x) x rfl

private theorem rankEq (R : Rel) (α β : Ordinal.{0}) (f g : Code → Ordinal.{0})
    (hf : ranks R α f) (hg : ranks R β g) : f = g ∧ α = β := by
  have hfg : f = g := funext fun i => le_antisymm (rankLe hf hg i) (rankLe hg hf i)
  subst g
  refine ⟨rfl,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨x,hx⟩ := hf.2.1 _ h
    exact (hg.1 x).ne hx
  · by_contra! h
    obtain ⟨x,hx⟩ := hg.2.1 _ h
    exact (hf.1 x).ne hx

theorem OMA.solution : type_of% @OMA.S_mo_489291_c2.main := by
  refine ⟨rankEq,?_⟩
  intro T δ hδ
  have witness (i : δ.ToType) : ∃ p : Code × Code, ∃ α f, ranks (T p.1) α f ∧
      f p.2 = i.toOrd.val := by
    obtain ⟨α,ha,hi⟩ : ∃ α, lengths T α ∧ i.toOrd.val < α := by
      by_contra h
      have hub : δ ≤ i.toOrd.val := by
        apply hδ.2
        intro α hα
        exact le_of_not_gt fun hgt => h ⟨α,hα,hgt⟩
      exact (not_le.mpr (i.toOrd.property)) hub
    obtain ⟨c,f,hf⟩ := ha
    obtain ⟨x,hx⟩ := hf.2.1 _ hi
    exact ⟨(c,x),α,f,hf,hx⟩
  let lab := fun i => (witness i).choose
  have labSpec (i : δ.ToType) : ∃ α f, ranks (T (lab i).1) α f ∧
      f (lab i).2 = i.toOrd.val := (witness i).choose_spec
  have hinj : Function.Injective lab := by
    intro i j hij
    obtain ⟨α,f,hf,hx⟩ := labSpec i
    obtain ⟨β,g,hg,hy⟩ := labSpec j
    rw [hij] at hf hx
    have hfg := (rankEq _ _ _ _ _ hf hg).1
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    change i.toOrd.val = j.toOrd.val
    rw [← hx,← hy,hfg]
  have hcard := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_toType,Cardinal.mk_prod] at hcard
  have hc : δ.card ≤ Cardinal.continuum := by
    simpa [Code,Cardinal.continuum_mul_self] using hcard
  exact ⟨⟨lab,hinj,labSpec⟩,hc,Cardinal.card_le_iff.mp hc⟩
