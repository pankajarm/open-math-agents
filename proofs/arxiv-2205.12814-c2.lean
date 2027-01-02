import OMAStatements.S_arxiv_2205_12814_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2205_12814_c2 Finset

namespace TwoRows

private def weak (s : Finset ℕ) := (s ×ˢ s).filter fun p => p.1 ≤ p.2

private theorem triangle (s : Finset ℕ) :
    2 * (weak s).card = s.card*(s.card+1) := by
  let t := (s ×ˢ s).filter fun p => ¬ p.1 ≤ p.2
  let u := (s ×ˢ s).filter fun p => p.1 < p.2
  let e := s.image fun x => (x,x)
  have sw : t.card = u.card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨x,y⟩ h
      simp [t,u] at h ⊢
      exact ⟨h.1.symm,h.2⟩
    · rintro ⟨x,y⟩ h
      simp [t,u] at h ⊢
      exact ⟨h.1.symm,h.2⟩
    · intro p _; rfl
    · intro p _; rfl
  have split : weak s = u ∪ e := by
    ext ⟨x,y⟩
    simp [weak,u,e]
    grind
  have ds : Disjoint u e := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ h g
    simp [u,e] at h g
    grind
  have ec : e.card = s.card := card_image_of_injective _ (by
    intro a b eq; exact congrArg Prod.fst eq)
  have c : (weak s).card + t.card = (s ×ˢ s).card :=
    card_filter_add_card_filter_not (s := s ×ˢ s) (fun p => p.1 ≤ p.2)
  rw [card_product, sw] at c
  rw [split,card_union_of_disjoint ds,ec] at c ⊢
  rw [Nat.mul_add s.card,mul_one]
  omega

private theorem dim (n a b : ℕ) : (shape n a b).card = n-a+b := by
  have ds : Disjoint (({0} : Finset ℕ) ×ˢ Ico a n) ({1} ×ˢ Ico 0 b) := by
    rw [disjoint_left]
    simp
    omega
  rw [shape, card_union_of_disjoint ds]
  simp

private theorem hilb (n a b : ℕ) (ha : a < b) (hb : b ≤ n) :
    2*hilbertOne n a b + (b-a)*(b-a+1) = 2*(n-a+1)*(b+1) := by
  let t := (Icc a n ×ˢ Icc 0 b).filter fun p => ¬ p.2 ≤ p.1
  have te : t = (Icc a b ×ˢ Icc a b).filter fun p => ¬ p.2 ≤ p.1 := by
    ext ⟨x,y⟩
    simp [t]
    omega
  have c : hilbertOne n a b + t.card = (Icc a n ×ˢ Icc 0 b).card :=
    card_filter_add_card_filter_not (s := Icc a n ×ˢ Icc 0 b) (fun p => p.2 ≤ p.1)
  have w : t.card + (weak (Icc a b)).card = (Icc a b ×ˢ Icc a b).card := by
    rw [te]
    have eq : ((Icc a b ×ˢ Icc a b).filter fun p => ¬ p.2 ≤ p.1).card =
        ((Icc a b ×ˢ Icc a b).filter fun p => ¬ p.1 ≤ p.2).card := by
      apply card_nbij' Prod.swap Prod.swap
      · rintro ⟨x,y⟩ h; simp at h ⊢; exact ⟨h.1.symm,h.2⟩
      · rintro ⟨x,y⟩ h; simp at h ⊢; exact ⟨h.1.symm,h.2⟩
      · intro p _; rfl
      · intro p _; rfl
    rw [eq,add_comm]
    exact card_filter_add_card_filter_not (s := Icc a b ×ˢ Icc a b) (fun p => p.1 ≤ p.2)
  have k := triangle (Icc a b)
  simp only [card_product,Nat.card_Icc,Nat.sub_zero,
    show b+1-a=b-a+1 by omega, show n+1-a=n-a+1 by omega] at c w k
  nlinarith only [c,w,k]

private def block (i j : ℕ) (s : Finset ℕ) :=
  (weak s).image fun p => ((i,p.1),(j,p.2))

private theorem blockCard (i j : ℕ) (s : Finset ℕ) :
    (block i j s).card = (weak s).card := by
  apply card_image_of_injective
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  simpa using eq

private theorem inBlock (i j x y z w : ℕ) (s : Finset ℕ) :
    ((x,y),(z,w)) ∈ block i j s ↔ i=x ∧ j=z ∧ y ∈ s ∧ w ∈ s ∧ y ≤ w := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,h,e⟩ := mem_image.mp h
    simp [weak] at h e
    grind
  · rintro ⟨rfl,rfl,hy,hw,hle⟩
    exact mem_image.mpr ⟨(y,w),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hw⟩,hle⟩,rfl⟩

private def pairs (S : Finset Box) :=
  (S ×ˢ S).filter fun p => p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2

private theorem inPairs {S : Finset Box} (x y : Box) :
    (x,y) ∈ pairs S ↔ x ∈ S ∧ y ∈ S ∧ precedes x y := by
  simp [pairs,precedes,and_assoc]

private theorem memShape (n a b x y : ℕ) :
    (x,y) ∈ shape n a b ↔ (x=0 ∧ a ≤ y ∧ y<n) ∨ (x=1 ∧ y<b) := by
  simp [shape]
  omega

private theorem count (n a b : ℕ) (ha : a < b) (hb : b ≤ n) :
    2*(pairs (shape n a b)).card =
      (n-a)*(n-a+1) + b*(b+1) + (b-a)*(b-a+1) := by
  let A := block 0 0 (Ico a n)
  let B := block 1 1 (Ico 0 b)
  let C := block 0 1 (Ico a b)
  have union : pairs (shape n a b) = A ∪ B ∪ C := by
    ext ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp only [inPairs,memShape,precedes,mem_union,A,B,C,inBlock,mem_Ico]
    omega
  have dis : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h e
    simp only [A,B,inBlock] at h e
    omega
  have dis' : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h e
    simp only [A,B,C,inBlock,mem_union] at h e
    omega
  rw [union, card_union_of_disjoint dis',card_union_of_disjoint dis]
  simp only [A,B,C,blockCard,Nat.mul_add 2,triangle,Nat.card_Ico,Nat.sub_zero]

private theorem recover {x y z w : ℕ} (s : x+y=z+w) (p : (x+1)*(y+1)=(z+1)*(w+1)) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have sp : (x:ℤ)+y=z+w := by exact_mod_cast s
  have pp : ((x:ℤ)+1)*(y+1)=(z+1)*(w+1) := by exact_mod_cast p
  have f : ((x:ℤ)-z)*(x-w) = 0 := by
    nlinarith only [pp,sp,congrArg (fun t : ℤ => (x:ℤ)*t) sp]
  rcases mul_eq_zero.mp f with l | r <;> omega

private theorem invariants {S T : Finset Box} (h : sameOrOpposite S T) :
    S.card = T.card ∧ (pairs S).card = (pairs T).card := by
  obtain ⟨f,g,hs,ht,ord⟩ := h
  refine ⟨card_nbij' f g (fun x hx => (hs x hx).1) (fun y hy => (ht y hy).1)
    (fun x hx => (hs x hx).2) (fun y hy => (ht y hy).2), ?_⟩
  rcases ord with keep | rev
  · apply card_nbij' (fun p => (f p.1,f p.2)) (fun q => (g q.1,g q.2))
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,o⟩ := (inPairs _ _).mp h
      exact (inPairs _ _).mpr ⟨(hs _ hx).1,(hs _ hy).1,(keep x hx y hy).mp o⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,o⟩ := (inPairs _ _).mp h
      refine (inPairs _ _).mpr ⟨(ht _ hx).1,(ht _ hy).1,
        (keep _ (ht x hx).1 _ (ht y hy).1).mpr ?_⟩
      rwa [(ht x hx).2,(ht y hy).2]
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,_⟩ := (inPairs _ _).mp h
      exact Prod.ext (hs x hx).2 (hs y hy).2
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,_⟩ := (inPairs _ _).mp h
      exact Prod.ext (ht x hx).2 (ht y hy).2
  · apply card_nbij' (fun p => (f p.2,f p.1)) (fun q => (g q.2,g q.1))
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,o⟩ := (inPairs _ _).mp h
      exact (inPairs _ _).mpr ⟨(hs _ hy).1,(hs _ hx).1,(rev x hx y hy).mp o⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,o⟩ := (inPairs _ _).mp h
      refine (inPairs _ _).mpr ⟨(ht _ hy).1,(ht _ hx).1,
        (rev _ (ht y hy).1 _ (ht x hx).1).mpr ?_⟩
      rwa [(ht x hx).2,(ht y hy).2]
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,_⟩ := (inPairs _ _).mp h
      exact Prod.ext (hs x hx).2 (hs y hy).2
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,_⟩ := (inPairs _ _).mp h
      exact Prod.ext (ht x hx).2 (ht y hy).2

private theorem balance (n a b : ℕ) (ha : a < b) (hb : b ≤ n) :
    2*(pairs (shape n a b)).card + 2*hilbertOne n a b =
      ((shape n a b).card+1)*((shape n a b).card+2) := by
  rw [dim]
  nlinarith only [count n a b ha hb,hilb n a b ha hb]

private theorem opposed {n a b c d : ℕ} (ha : a < b) (hb : b ≤ n)
    (hc : c < d) (hd : d ≤ n) (u : n-a=d) (v : b=n-c) :
    sameOrOpposite (shape n a b) (shape n c d) := by
  let r := fun p : Box => (1-p.1,n-1-p.2)
  refine ⟨r,r,?_,?_,Or.inr ?_⟩
  · rintro ⟨i,j⟩ h
    simp only [r,memShape,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [r,memShape,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨k,l⟩ e
    simp only [r,memShape,precedes] at h e ⊢
    omega

end TwoRows

open TwoRows in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_12814_c2.main := by
  intro n a b ha hb
  refine ⟨dim n a b, hilb n a b ha hb, ?_⟩
  intro c d hc hd
  constructor
  · rintro ⟨s,h⟩
    rw [dim,dim] at s
    have e : b-a=d-c := by omega
    have h₁ := hilb n a b ha hb
    rw [h,e,mul_assoc] at h₁
    have h₂ := hilb n c d hc hd
    rw [mul_assoc] at h₂
    have eq : (n-a+1)*(b+1) = (n-c+1)*(d+1) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h₁.symm.trans h₂)
    rcases recover s eq with ⟨l,r⟩ | ⟨l,r⟩
    · have ac : a=c := by omega
      subst c d
      exact ⟨id,id,fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩,Or.inl (fun _ _ _ _ => Iff.rfl)⟩
    · exact opposed ha hb hc hd l r
  · intro h
    obtain ⟨s,e⟩ := invariants h
    refine ⟨s,?_⟩
    have h₁ := balance n a b ha hb
    have h₂ := balance n c d hc hd
    rw [s,e] at h₁
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel (h₁.trans h₂.symm))
