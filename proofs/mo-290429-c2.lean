import OMAStatements.S_mo_290429_c2
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_mo_290429_c2
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private theorem base290 (q : Nat) (f : A →+* B) (u : A →+* C) (v : B →+* C)
    (h : Change q f u v) (F : B →+* B) (hF : ∀ b, F b = b^q) :
    ∃ r : C →+* B, r.comp u = f ∧ ∀ b, r (v b) = b^q := by
  obtain ⟨r, ⟨hr,hv⟩,_⟩ := h.2 B f F (fun a => (map_pow f a q).trans (hF _).symm)
  exact ⟨r,hr,fun b => by rw [← RingHom.comp_apply, hv, hF]⟩

private theorem point290 (p q : Nat) (f : A →+* B) (u : A →+* C) (v : B →+* C)
    (h : Change q f u v) (r : C →+* B) (hu : r.comp u = f)
    (hv : ∀ b, r (v b) = b^q)
    (powerInj : ∀ (K : Type) [Field K] [CharP K p], Function.Injective (fun x : K => x^q)) :
    FieldTest p f ↔ FieldTest p u := by
  constructor
  · intro hf K _ _ a b hab
    have hv' : a.comp v = b.comp v := by
      apply hf K
      apply RingHom.ext
      intro x
      change a (v (f x)) = b (v (f x))
      rw [← h.1]
      exact DFunLike.congr_fun hab _
    obtain ⟨t,_,uniq⟩ := h.2 K (a.comp u) (a.comp v) (fun x => congrArg a (h.1 x))
    exact (uniq a ⟨rfl,rfl⟩).trans (uniq b ⟨hab.symm,hv'.symm⟩).symm
  · intro hf K _ _ a b hab
    have e : a.comp r = b.comp r := by
      apply hf K
      rw [RingHom.comp_assoc, RingHom.comp_assoc, hu, hab]
    apply RingHom.ext
    intro x
    apply powerInj K
    change a x ^ q = b x ^ q
    rw [← map_pow, ← map_pow, ← hv]
    exact DFunLike.congr_fun e _

private theorem up290 (q : Nat) (f : A →+* B) (u : A →+* C) (v : B →+* C)
    (h : Change q f u v) (x z : B) (l : List A) :
    horner u (v x) (v z) (l.map (fun a => a^q)) = v (horner f x z l) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    change horner u (v x) (v z * v x + u (a^q)) _ = v (horner f x (z*x+f a) l)
    rw [h.1, ← map_mul, ← map_add]
    exact ih _

private theorem stretch290 {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (x : B) (q : Nat) (hq : 0 < q) (l : List A) :
    ∃ m : List A, m.length = q * l.length ∧
      ∀ z, horner f x z m = horner f (x^q) z l := by
  have pad (k : Nat) (z : B) :
      horner f x z (List.replicate k 0) = z * x^k := by
    induction k generalizing z with
    | zero => simp [horner]
    | succ k ih =>
      rw [List.replicate_succ]
      change horner f x (z * x + f 0) _ = _
      rw [map_zero, add_zero, ih, mul_assoc, pow_succ']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  induction l with
  | nil => exact ⟨[], by simp, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, he⟩ := ih
    refine ⟨List.replicate k 0 ++ a :: m, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons, hm, Nat.mul_succ]
      omega
    · intro z
      unfold horner
      rw [List.foldl_append, List.foldl_cons, List.foldl_cons]
      change horner f x (horner f x z (List.replicate k 0) * x + f a) m =
        horner f (x ^ (k+1)) (z * x ^ (k+1) + f a) l
      rw [pad, mul_assoc, ← pow_succ, he]

private theorem push290 {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (r : C →+* B) (h : r.comp g = f)
    (x z : C) (l : List A) :
    r (horner g x z l) = horner f (r x) (r z) l := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    have ha : r (g a) = f a := congrArg (fun u : A →+* B => u a) h
    change r (horner g x (z * x + g a) l) =
      horner f (r x) (r z * r x + f a) l
    rw [ih, map_add, map_mul, ha]

theorem OMA.solution : type_of% @OMA.S_mo_290429_c2.main := by
  intro p n _ A B C _ _ _ _ _ _ f u v h
  obtain ⟨r,hr,hrv⟩ := base290 (p^n) f u v h (iterateFrobenius B p n) (fun b => rfl)
  have down (x : B) (l : List A) (hl : horner u (v x) 1 l = 0) :
      ∃ m : List A, m.length = p^n * l.length ∧ horner f x 1 m = 0 := by
    have pos : 0 < p^n := Nat.pow_pos (Fact.out : Nat.Prime p).pos
    obtain ⟨m,hm,he⟩ := stretch290 f x (p^n) pos l
    have e := push290 f u r hr (v x) 1 l
    rw [hl, map_zero, hrv, map_one] at e
    exact ⟨m,hm,(he 1).trans e.symm⟩
  have back (x : B) : (∃ l, horner u (v x) 1 l = 0) → ∃ m, horner f x 1 m = 0 := by
    rintro ⟨l,hl⟩
    obtain ⟨m,_,hm⟩ := down x l hl
    exact ⟨m,hm⟩
  refine ⟨down, fun x => ⟨?_, back x⟩, fun H x => back x (H (v x)), ?_⟩
  · rintro ⟨l,hl⟩
    have e := up290 (p^n) f u v h x 1 l
    rw [map_one, hl, map_zero] at e
    exact ⟨_,e⟩
  · apply point290 p (p^n) f u v h r hr hrv
    intro K _ _ x y e
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^n)
    change iterateFrobenius K p n (x-y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr e
