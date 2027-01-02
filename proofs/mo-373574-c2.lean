import OMAStatements.S_mo_373574_c2
import Mathlib

namespace SimpReedy
open CategoryTheory Opposite OMA.S_mo_373574_c2

variable {X : SSet.{0}}

lemma hext {a b : Simplices X} {f g : a ⟶ b} (h : f.1 = g.1) : f = g := Subtype.ext h

lemma comp_val {a b c : Simplices X} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = f.1 ≫ g.1 := rfl
lemma id_val (a : Simplices X) : (𝟙 a : a ⟶ a).1 = 𝟙 _ := rfl

lemma surj_epi {a b : Simplices X} {f : a ⟶ b} (h : surj X f) : Epi f.1 :=
  SimplexCategory.epi_iff_surjective.2 h
lemma inj_mono {a b : Simplices X} {f : a ⟶ b} (h : inj X f) : Mono f.1 :=
  SimplexCategory.mono_iff_injective.2 h

lemma isoOf {a b : Simplices X} (f : a ⟶ b) (h : IsIso f.1) : IsIso f := by
  refine ⟨⟨⟨inv f.1, ?_⟩, hext (by simp [comp_val, id_val]), hext (by simp [comp_val, id_val])⟩⟩
  refine (congrArg _ f.2.symm).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id]
  simp

lemma isoVal {a b : Simplices X} (f : a ⟶ b) (h : IsIso f) : IsIso f.1 :=
  ⟨⟨(inv f).1, by rw [← comp_val, IsIso.hom_inv_id, id_val], by rw [← comp_val, IsIso.inv_hom_id, id_val]⟩⟩

/-- A section through a given point. -/
lemma sec {a b : Simplices X} (p : a ⟶ b) (h : surj X p) (i : Fin (a.dim + 1)) :
    ∃ s : b ⟶ a, s ≫ p = 𝟙 b ∧ s.1.toOrderHom (p.1.toOrderHom i) = i := by
  classical
  let g : Fin (b.dim + 1) → Fin (a.dim + 1) := fun j =>
    if j = p.1.toOrderHom i then i else Function.surjInv h j
  have hg : ∀ j, p.1.toOrderHom (g j) = j := by
    intro j
    by_cases hj : j = p.1.toOrderHom i
    · simp only [g, if_pos hj]; exact hj.symm
    · simp only [g, if_neg hj]; exact Function.surjInv_eq h j
  have hm : Monotone g := by
    intro j k hjk
    by_contra hcon
    have h1 := p.1.toOrderHom.monotone (le_of_lt (not_le.1 hcon))
    rw [hg, hg] at h1
    have : j = k := le_antisymm hjk h1
    subst this
    exact hcon le_rfl
  have hs : SimplexCategory.Hom.mk ⟨g, hm⟩ ≫ p.1 = 𝟙 _ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact hg j
  refine ⟨⟨SimplexCategory.Hom.mk ⟨g, hm⟩, ?_⟩, hext hs, ?_⟩
  · rw [← p.2, ← Functor.map_comp_apply, ← op_comp, hs]
    simp
  · show g _ = i
    simp [g]

lemma uniq {a b : Simplices X} (c d : Simplices X) (p : a ⟶ c) (i : c ⟶ b) (q : a ⟶ d) (j : d ⟶ b)
    (hp : surj X p) (hi : inj X i) (hq : surj X q) (hj : inj X j) (h : p ≫ i = q ≫ j) :
    (⟨c, p, i⟩ : (c : Simplices X) × (a ⟶ c) × (c ⟶ b)) = ⟨d, q, j⟩ := by
  have hv : p.1 ≫ i.1 = q.1 ≫ j.1 := congrArg Subtype.val h
  have := surj_epi hp
  have := surj_epi hq
  have := inj_mono hi
  have := inj_mono hj
  have : StrongEpi p.1 := strongEpi_of_epi _
  have sq : CommSq q.1 p.1 j.1 i.1 := ⟨hv.symm⟩
  have sq' : CommSq p.1 q.1 i.1 j.1 := ⟨hv⟩
  have : StrongEpi q.1 := strongEpi_of_epi _
  have e1 : p.1 ≫ sq.lift = q.1 := sq.fac_left
  have e2 : sq.lift ≫ j.1 = i.1 := sq.fac_right
  have : Epi sq.lift := by
    have : Epi (p.1 ≫ sq.lift) := by rw [e1]; infer_instance
    exact epi_of_epi p.1 sq.lift
  have : Mono sq.lift := by
    have : Mono (sq.lift ≫ j.1) := by rw [e2]; infer_instance
    exact mono_of_mono sq.lift j.1
  obtain ⟨cn, cx⟩ := c
  obtain ⟨dn, dx⟩ := d
  have hlen : cn = dn := le_antisymm (SimplexCategory.len_le_of_mono sq.lift)
    (SimplexCategory.len_le_of_epi sq.lift)
  subst hlen
  have hid : sq.lift = 𝟙 _ := SimplexCategory.eq_id_of_epi _
  rw [hid] at e1 e2
  have e1' : p.1 = q.1 := by rw [← e1]; exact (Category.comp_id _).symm
  have e2' : j.1 = i.1 := by rw [← e2]; exact (Category.id_comp _).symm
  have hx : cx = dx := by
    have h1 := i.2
    have h2 := j.2
    rw [← e2'] at h1
    exact h1.symm.trans h2
  subst hx
  rw [hext e1', hext e2'.symm]

lemma ex {a b : Simplices X} (f : a ⟶ b) : ∃ (c : Simplices X) (p : a ⟶ c) (i : c ⟶ b),
    surj X p ∧ inj X i ∧ p ≫ i = f := by
  let I := Limits.image f.1
  let i : SimplexCategory.mk I.len ⟶ SimplexCategory.mk b.dim := Limits.image.ι f.1
  let p : SimplexCategory.mk a.dim ⟶ SimplexCategory.mk I.len := Limits.factorThruImage f.1
  have hpi : p ≫ i = f.1 := Limits.image.fac f.1
  have hp : Epi p := inferInstanceAs (Epi (Limits.factorThruImage f.1))
  have hi : Mono i := inferInstanceAs (Mono (Limits.image.ι f.1))
  refine ⟨⟨I.len, X.map i.op b.simplex⟩, ⟨p, ?_⟩, ⟨i, rfl⟩, SimplexCategory.epi_iff_surjective.1 hp,
    SimplexCategory.mono_iff_injective.1 hi, hext hpi⟩
  show X.map p.op (X.map i.op b.simplex) = a.simplex
  rw [← Functor.map_comp_apply, ← op_comp, hpi]
  exact f.2

end SimpReedy

open CategoryTheory SimpReedy OMA.S_mo_373574_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_373574_c2.main := by
  intro X
  constructor
  · intro a b c f g hf hg
    exact hg.comp hf
  · intro a b c f g hf hg
    exact hg.comp hf
  · intro a b f hf
    have := isoVal f hf
    exact ⟨SimplexCategory.epi_iff_surjective.1 inferInstance,
      SimplexCategory.mono_iff_injective.1 inferInstance,
      le_antisymm (SimplexCategory.len_le_of_mono f.1) (SimplexCategory.len_le_of_epi f.1)⟩
  · intro a b f hf hn
    have := inj_mono hf
    refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono f.1) fun he => hn (isoOf f ?_)
    exact SimplexCategory.isIso_of_bijective
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf, by simpa using he⟩)
  · intro a b f hf hn
    have := surj_epi hf
    refine lt_of_le_of_ne (SimplexCategory.len_le_of_epi f.1) fun he => hn (isoOf f ?_)
    exact SimplexCategory.isIso_of_bijective
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hf, by simpa using he.symm⟩)
  · intro a b f
    obtain ⟨c, p, i, hp, hi, h⟩ := ex f
    refine ⟨⟨c, p, i⟩, ⟨hp, hi, h⟩, ?_⟩
    rintro ⟨d, q, j⟩ ⟨hq, hj, h'⟩
    exact uniq d c q j p i hq hj hp hi (h'.trans h.symm)
  · intro a b p hp
    obtain ⟨s, hs, _⟩ := sec p hp 0
    exact ⟨s, hs⟩
  · intro a b p q hp hq h
    apply hext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    obtain ⟨s, hs, hi⟩ := sec p hp i
    have h1 := (h s).1 hs
    have h2 := congrArg (fun t => t.1.toOrderHom (p.1.toOrderHom i)) h1
    have h3 : q.1.toOrderHom (s.1.toOrderHom (p.1.toOrderHom i)) = p.1.toOrderHom i := h2
    rw [hi] at h3
    exact h3.symm
