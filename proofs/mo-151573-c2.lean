import OMAStatements.S_mo_151573_c2
import Mathlib

namespace CT151573
open CategoryTheory CategoryTheory.Limits

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] [IsIdempotentComplete C]

lemma idem_trivial {X : C} (hX : Indecomposable X) (e : X ⟶ X) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 X := by
  obtain ⟨Y, i, r, h1, h2⟩ := IsIdempotentComplete.idempotents_split X e he
  obtain ⟨Z, j, s, h3, h4⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - e)
    (Idempotents.idem_of_id_sub_idem e he)
  have hjr : j ≫ r = 0 := by
    have : j ≫ (s ≫ j) ≫ (r ≫ i) ≫ r = 0 := by
      rw [h4, h2]
      have : (𝟙 X - e) ≫ e = 0 := by simp [he]
      rw [← Category.assoc (𝟙 X - e), this]; simp
    simpa [reassoc_of% h3, h1] using this
  have his : i ≫ s = 0 := by
    have : i ≫ (r ≫ i) ≫ (s ≫ j) ≫ s = 0 := by
      rw [h4, h2]
      have : e ≫ (𝟙 X - e) = 0 := by simp [he]
      rw [← Category.assoc e, this]; simp
    simpa [reassoc_of% h1, h3] using this
  have iso : X ≅ Y ⊞ Z :=
    { hom := biprod.lift r s
      inv := biprod.desc i j
      hom_inv_id := by rw [biprod.lift_desc, h2, h4]; abel
      inv_hom_id := by
        ext <;> simp [h1, h3, hjr, his] }
  rcases hX.2 Y Z iso with h | h
  · left; rw [← h2, h.eq_of_tgt r 0]; simp
  · right
    have : 𝟙 X - e = 0 := by rw [← h4, h.eq_of_tgt s 0]; simp
    exact (sub_eq_zero.1 this).symm

variable (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
include F

lemma idem_trivial' {X : C} (hX : Indecomposable X) (e : F.obj X ⟶ F.obj X) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 _ := by
  obtain ⟨f, rfl⟩ := F.map_surjective e
  have hf : f ≫ f = f := F.map_injective (by simpa using he)
  rcases idem_trivial hX f hf with h | h
  · left; simp [h]
  · right; simp [h]

lemma retract_iso {X : C} (hX : Indecomposable X) {Y : D} (hY : ¬ IsZero Y) (r : Retract Y (F.obj X)) :
    r.r ≫ r.i = 𝟙 _ := by
  rcases idem_trivial' F hX (r.r ≫ r.i) (by simp) with h | h
  · exfalso; apply hY
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 Y = r.i ≫ (r.r ≫ r.i) ≫ r.r := by simp
      _ = 0 := by rw [h]; simp
  · exact h

lemma not_zero {X : C} (hX : Indecomposable X) : ¬ IsZero (F.obj X) := by
  intro h
  apply hX.1
  rw [IsZero.iff_id_eq_zero] at h ⊢
  apply F.map_injective
  simpa using h

lemma indec {X : C} (hX : Indecomposable X) : Indecomposable (F.obj X) := by
  refine ⟨not_zero F hX, fun Y Z φ => ?_⟩
  by_contra hc
  push Not at hc
  let rY : Retract Y (F.obj X) := ⟨biprod.inl ≫ φ.inv, φ.hom ≫ biprod.fst, by simp⟩
  let rZ : Retract Z (F.obj X) := ⟨biprod.inr ≫ φ.inv, φ.hom ≫ biprod.snd, by simp⟩
  have h1 := retract_iso F hX hc.1 rY
  have h2 := retract_iso F hX hc.2 rZ
  apply not_zero F hX
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (F.obj X) = (rY.r ≫ rY.i) ≫ (rZ.r ≫ rZ.i) := by rw [h1, h2]; simp
    _ = 0 := by simp [rY, rZ]

variable [HasFiniteBiproducts D]

lemma family {I K : Type} [Finite K] (A : I → C) (S : K → D) (p : K → I)
    (hA : ∀ i, Indecomposable (A i)) (hS : ∀ k, ¬ IsZero (S k))
    (h : ∀ i, Nonempty (F.obj (A i) ≅ ⨁ fun k : {k // p k = i} => S k)) :
    Function.Bijective p ∧ ∀ k, Nonempty (F.obj (A (p k)) ≅ S k) := by
  classical
  have key : ∀ i, ∃ r : ∀ k : {k // p k = i}, Retract (S k) (F.obj (A i)),
      ∀ k k', k ≠ k' → (r k).i ≫ (r k').r = 0 := by
    intro i
    obtain ⟨φ⟩ := h i
    refine ⟨fun k => ⟨biproduct.ι (fun k : {k // p k = i} => S k) k ≫ φ.inv, φ.hom ≫ biproduct.π _ k, by simp⟩, ?_⟩
    intro k k' hk
    simp [biproduct.ι_π_ne _ hk]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k k' hk
    by_contra hne
    obtain ⟨r, hr⟩ := key (p k')
    have h1 := retract_iso F (hA _) (hS _) (r ⟨k, hk⟩)
    have h2 := retract_iso F (hA _) (hS _) (r ⟨k', rfl⟩)
    have h3 := hr ⟨k, hk⟩ ⟨k', rfl⟩ (by simpa using hne)
    apply not_zero F (hA (p k'))
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (F.obj (A (p k'))) = ((r ⟨k, hk⟩).r ≫ (r ⟨k, hk⟩).i) ≫ ((r ⟨k', rfl⟩).r ≫ (r ⟨k', rfl⟩).i) := by
          rw [h1, h2]; simp
      _ = (r ⟨k, hk⟩).r ≫ ((r ⟨k, hk⟩).i ≫ (r ⟨k', rfl⟩).r) ≫ (r ⟨k', rfl⟩).i := by simp only [Category.assoc]
      _ = 0 := by rw [h3]; simp
  · intro i
    by_contra hne
    push Not at hne
    obtain ⟨φ⟩ := h i
    apply not_zero F (hA i)
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (⨁ fun k : {k // p k = i} => S k) = 0 := by
      apply biproduct.hom_ext'
      intro k; exact absurd k.2 (hne k.1)
    calc 𝟙 (F.obj (A i)) = φ.hom ≫ 𝟙 _ ≫ φ.inv := by simp
      _ = 0 := by rw [this]; simp
  · intro k
    obtain ⟨r, -⟩ := key (p k)
    exact ⟨⟨(r ⟨k, rfl⟩).r, (r ⟨k, rfl⟩).i, retract_iso F (hA _) (hS _) _, (r ⟨k, rfl⟩).retract⟩⟩

end CT151573

open CT151573 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_151573_c2.main := by
  intro C D _ _ _ _ _ _ _ _ _ F _ _ _
  refine ⟨?_, fun X hX => indec F hX, ?_⟩
  · rintro X Y ⟨r⟩
    obtain ⟨e, he⟩ := F.map_surjective (r.r ≫ r.i)
    obtain ⟨X', i, s, h1, h2⟩ := IsIdempotentComplete.idempotents_split X e
      (F.map_injective (by simp [he]))
    have h3 : F.map s ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, h2, he]
    have h4 : F.map i ≫ F.map s = 𝟙 _ := by rw [← F.map_comp, h1, F.map_id]
    refine ⟨X', ⟨⟨i, s, h1⟩⟩, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map s, ?_, ?_⟩⟩⟩
    · calc (F.map i ≫ r.r) ≫ r.i ≫ F.map s = F.map i ≫ (r.r ≫ r.i) ≫ F.map s := by simp
        _ = (F.map i ≫ F.map s) ≫ (F.map i ≫ F.map s) := by rw [← h3]; simp only [Category.assoc]
        _ = 𝟙 _ := by rw [h4]; simp
    · calc (r.i ≫ F.map s) ≫ F.map i ≫ r.r = r.i ≫ (F.map s ≫ F.map i) ≫ r.r := by simp only [Category.assoc]
        _ = 𝟙 _ := by rw [h3]; simp
  · intro I J K _ _ _ A B S p q hA hB hS h1 h2
    obtain ⟨hp, hp'⟩ := family F A S p hA hS h1
    obtain ⟨hq, hq'⟩ := family F B S q hB hS h2
    refine ⟨(Equiv.ofBijective p hp).symm.trans (Equiv.ofBijective q hq), ?_⟩
    intro i
    obtain ⟨k, rfl⟩ := hp.2 i
    have : ((Equiv.ofBijective p hp).symm.trans (Equiv.ofBijective q hq)) (p k) = q k := by
      have : (Equiv.ofBijective p hp).symm (p k) = k := by
        rw [Equiv.symm_apply_eq]; rfl
      simp [this]
    rw [this]
    obtain ⟨a⟩ := hp' k
    obtain ⟨b⟩ := hq' k
    exact ⟨F.preimageIso (a ≪≫ b.symm)⟩
