import OMAStatements.S_mo_511111_c2
import Mathlib.CategoryTheory.EpiMono

open CategoryTheory OMA.S_mo_511111_c2

theorem OMA.solution : type_of% @OMA.S_mo_511111_c2.main := by
  intro C _ R U X I a b f q h k cov
  obtain ⟨m,hm,uniq⟩ := k.2 X f h.1
  have equal {T : C} {s t : T ⟶ U} (hst : s ≫ f = t ≫ f) : s ≫ q = t ≫ q := by
    obtain ⟨j,⟨hjs,hjt⟩,_⟩ := h.2 T s t hst
    rw [← hjs,← hjt,Category.assoc,Category.assoc,k.1]
  constructor
  · refine ⟨k.1, ?_⟩
    intro T s t hst
    apply h.2 T s t
    rw [← hm,← Category.assoc,hst,Category.assoc]
  · refine ⟨m, ⟨hm, ?_⟩, fun n hn => uniq n hn.1⟩
    constructor
    intro T x y hxy
    obtain ⟨S,e,u,he,hu⟩ := cov T x
    obtain ⟨D,d,v,hd,hv⟩ := cov S (e ≫ y)
    have eq : (d ≫ u) ≫ f = v ≫ f := by
      rw [← hm,Category.assoc,← Category.assoc u,hu,← Category.assoc v,hv]
      simp only [Category.assoc,hxy]
    have e' := equal eq
    rw [Category.assoc,hu,hv] at e'
    exact (cancel_epi e).mp ((cancel_epi d).mp e')
