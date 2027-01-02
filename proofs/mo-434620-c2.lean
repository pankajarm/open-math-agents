import OMAStatements.S_mo_434620_c2
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.Logic.ExistsUnique
import Mathlib.CategoryTheory.Types.Basic

open OMA.S_mo_434620_c2

open CategoryTheory Opposite

variable {C : Type} [Category C]

private theorem nested (F : Cᵒᵖ ⥤ Type) {A B T : C}
    (a : A ⟶ B) (b : B ⟶ T) (x : Sections F T) :
    pull F a (pull F b x) = pull F (a ≫ b) x := by
  unfold pull
  rw [op_comp,F.map_comp]
  rfl

private theorem agrees (F : Cᵒᵖ ⥤ Type) {U V T : C}
    (i : U ⟶ T) (p : V ⟶ T) (x : Sections F T) :
    compatible F i p (pull F i x) (pull F p x) := by
  intro W a b eq
  rw [nested,nested,eq]

private theorem separated (J : Covers C) (F : Cᵒᵖ ⥤ Type) (h : descent J F)
    {A B T : C} (a : A ⟶ T) (b : B ⟶ T) (cov : J a b)
    (x y : Sections F T) (ha : pull F a x = pull F a y)
    (hb : pull F b x = pull F b y) : x = y := by
  obtain ⟨z,_,uniq⟩ := h a b cov _ _ (agrees F a a y)
    (agrees F b b y) (agrees F a b y)
  exact (uniq x ⟨ha,hb⟩).trans (uniq y ⟨rfl,rfl⟩).symm

theorem OMA.solution : type_of% @OMA.S_mo_434620_c2.main := by
  intro C _ U V X W i p f g J F hi square pb cov h localCover
  have glue : ∀ u v, pull F f u = pull F g v →
      ∃! x, pull F i x = u ∧ pull F p x = v := by
    intro u v agree
    have uv : compatible F i p u v := by
      intro T a b hab
      obtain ⟨l,la,lb⟩ := pb T a b hab
      rw [← la,← lb,← nested,← nested,agree]
    apply h i p cov u v _ _ uv
    · intro T r s eq
      rw [(cancel_mono i).mp eq]
    · intro T r s eq
      obtain ⟨A,B,a,b,k,cover,e,fac⟩ := localCover T r s eq
      apply separated J F h a b cover
      · rw [nested,nested,e]
      · have e₁ := uv B k (b ≫ r) (by rw [Category.assoc]; exact fac)
        have e₂ := uv B k (b ≫ s) (by rw [Category.assoc,← eq]; exact fac)
        rw [nested,nested,← e₁,← e₂]
  refine ⟨glue,?_,?_⟩
  · intro z x ex
    rw [nested,nested,← square,← nested,← nested,ex]
  · intro z v e
    apply glue
    rw [e,nested,nested,square]
