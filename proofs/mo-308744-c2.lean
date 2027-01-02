import OMAStatements.S_mo_308744_c2
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_308744_c2

theorem OMA.solution : type_of% @OMA.S_mo_308744_c2.main := by
  intro G P Q T Y act q OT OP OY localOpen cont onto fibers OQ F jointF inv
  let pick : Q → P := fun z => Classical.choose (onto z)
  let H : T → Q → Y := fun t z => F t (pick z)
  have fac (t : T) (x : P) : H t (q x) = F t x := by
    have e : q (pick (q x)) = q x := Classical.choose_spec (onto (q x))
    obtain ⟨g,h⟩ := (fibers x _).mp e.symm
    change F t (pick (q x)) = F t x
    rw [← h,inv]
  have openImage (V : P → Prop) (hv : OP V) : OQ (fun z => ∃ x, V x ∧ q x = z) := by
    apply localOpen
    rintro x ⟨y,hy,hxy⟩
    obtain ⟨g,hg⟩ := (fibers x y).mp hxy.symm
    refine ⟨_,cont g V hv,?_,?_⟩
    · exact hg.symm ▸ hy
    · intro z hz
      exact ⟨act g z,hz,((fibers z _).mpr ⟨g,rfl⟩).symm⟩
  refine ⟨H,⟨?_,fac⟩,?_⟩
  · intro W hw t z hz
    obtain ⟨x,rfl⟩ := onto z
    rw [fac] at hz
    obtain ⟨U,V,hu,hv,ht,hx,h⟩ := jointF W hw t x hz
    refine ⟨U,(fun z => ∃ a, V a ∧ q a = z),hu,openImage V hv,ht,⟨x,hx,rfl⟩,?_⟩
    rintro s y hs ⟨u,hu',rfl⟩
    rw [fac]
    exact h s u hs hu'
  · intro K hK
    funext t z
    obtain ⟨x,rfl⟩ := onto z
    exact (hK.2 t x).trans (fac t x).symm
