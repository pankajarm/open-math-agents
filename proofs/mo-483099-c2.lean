import OMAStatements.S_mo_483099_c2
import Mathlib.LinearAlgebra.Span.Defs

open OMA.S_mo_483099_c2

namespace LerayFiltered

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private lemma descend (A : Filtered K V) (B : Filtered K W) (r p q : ℤ)
    (f : V →ₗ[K] W) (hc : ∀ x, x ∈ cycles A r p → f x ∈ cycles B r q)
    (hb : ∀ x, x ∈ boundaries A r p → f x ∈ boundaries B r q) :
    ∃ u, induced A B r p q f u := by
  let g := (f.comp (cycles A r p).subtype).codRestrict (cycles B r q)
    (fun x => hc x.val x.property)
  have hg : rel A r p ≤ (rel B r q).comap g := fun x h => hb x.val h
  exact ⟨(rel A r p).mapQ (rel B r q) g hg,fun x => ⟨g x,rfl,rfl⟩⟩

private lemma differential (A : Filtered K V) (r p : ℤ) :
    ∃ u, induced A A r p (p+r) A.d u := by
  apply descend
  · intro x hx
    exact ⟨hx.2,show A.d (A.d x) ∈ A.F (p+r+r) by rw [A.sq]; exact Submodule.zero_mem _⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,_,rfl⟩ := Submodule.mem_map.mp hz
    rw [map_add,A.sq,add_zero]
    exact Submodule.mem_sup_right ⟨y,⟨by rw [show p+r-r+1=p+1 by omega]; exact hy.1,
      hy.2⟩,rfl⟩

private lemma squares (A : Filtered K V) (r : ℤ)
    (d : ∀ p, page A r p →ₗ[K] page A r (p+r))
    (hd : ∀ p, induced A A r p (p+r) A.d (d p)) :
    ∀ p x, d (p+r) (d p x) = 0 := by
  intro p x
  obtain ⟨a,rfl⟩ := (rel A r p).mkQ_surjective x
  obtain ⟨b,hb,h₁⟩ := hd p a
  obtain ⟨c,hc,h₂⟩ := hd (p+r) b
  have hz : c = 0 := Subtype.ext (hc.trans (by rw [hb,A.sq]; rfl))
  rw [h₁,h₂,hz,map_zero]

private lemma pushMap (A : Filtered K V) (B : Filtered K W)
    (f : V →ₗ[K] W) (r p : ℤ) (hf : ∀ i x, x ∈ A.F i → f x ∈ B.F i)
    (comm : ∀ x, f (A.d x) = B.d (f x)) :
    ∃ u, induced A B r p p f u := by
  have pres (i j : ℤ) (x : V) (hx : x ∈ A.F i ⊓ (A.F j).comap A.d) :
      f x ∈ B.F i ⊓ (B.F j).comap B.d :=
    ⟨hf i x hx.1,show B.d (f x) ∈ B.F j by rw [← comm]; exact hf _ _ hx.2⟩
  apply descend
  · exact pres p (p+r)
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
    rw [map_add,comm]
    exact Submodule.mem_sup.mpr ⟨f y,pres _ _ y hy,B.d (f w),⟨f w,pres _ _ w hw,rfl⟩,rfl⟩

end LerayFiltered

open LerayFiltered

theorem OMA.solution : type_of% @OMA.S_mo_483099_c2.main := by
  intro K V W _ _ _ _ _ A B f r hr hf comm
  choose push hpush using fun p => pushMap A B f r p hf comm
  choose dA hA using differential A r
  choose dB hB using differential B r
  have nat (p : ℤ) (x : page A r p) : dB p (push p x) = push (p+r) (dA p x) := by
    obtain ⟨a,rfl⟩ := (rel A r p).mkQ_surjective x
    obtain ⟨b,hb,h₁⟩ := hpush p a
    obtain ⟨c,hc,h₂⟩ := hB p b
    obtain ⟨e,he,h₃⟩ := hA p a
    obtain ⟨g,hg,h₄⟩ := hpush (p+r) e
    have eq : c = g := Subtype.ext (by rw [hc,hg,hb,he,comm])
    rw [h₁,h₂,h₃,h₄,eq]
  refine ⟨push,dA,dB,fun p => ⟨hpush p,hA p,hB p⟩,nat,squares A r dA hA,
    squares B r dB hB,?_⟩
  intro p single x
  haveI := single (p+r) (by omega)
  rw [nat,Subsingleton.elim (dA p x) 0,map_zero]
