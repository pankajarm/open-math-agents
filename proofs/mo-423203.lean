import OMAStatements.S_mo_423203
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA.P423203
open OMA.S_mo_423203

variable {C : Type 1} [Category.{0} C] [Abelian C]

theorem valid_mono (V W : C → Prop) (h : ∀ Z, V Z → W Z) :
    ∀ {Z : C} (p : Row C Z), valid V p → valid W p
  | _, .nil, _ => trivial
  | _, .snoc p d, hp => by
    simp only [valid] at hp ⊢
    exact ⟨valid_mono V W h p hp.1, h _ hp.2.1, hp.2.2⟩

theorem fits_comp {Z Y Y' : C} (q : Row C Z) (d : Z ⟶ Y) (f : Y ⟶ Y') :
    fits q d → fits q (d ≫ f) := by
  cases q with
  | nil => intro _; trivial
  | snoc q a =>
    simp only [fits]
    intro h
    rw [reassoc_of% h]
    simp

theorem fits_lift {Z K' A' : C} (q : Row C Z) (k : Z ⟶ K') (ι : K' ⟶ A') [Mono ι] :
    fits q (k ≫ ι) → fits q k := by
  cases q with
  | nil => intro _; trivial
  | snoc q a =>
    simp only [fits]
    intro h
    rw [← cancel_mono ι]
    simpa using h

theorem key (n : ℕ) (D : Type 1) [Category.{0} D] (G : Geometry C D n) :
    ∀ (m i : ℕ), i + m ≤ n → ∀ (X : C) (p : Row C X), length p = m + 1 →
      valid (G.V i) p → ∃ K : C, G.V (i + m) K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
  intro m
  induction m with
  | zero =>
    intro i hi X p hl hv
    cases p with
    | nil => simp [length] at hl
    | snoc q d =>
      cases q with
      | snoc q' a => simp [length] at hl
      | nil =>
        refine ⟨X, ?_, ?_⟩
        · simp only [valid] at hv
          simpa using hv.2.1
        · have : d = 0 := (isZero_zero C).eq_of_src _ _
          subst this
          exact ⟨Iso.refl _⟩
  | succ m ih =>
    intro i hi X p hl hv
    cases p with
    | nil => simp [length] at hl
    | snoc q e =>
      cases q with
      | nil => simp [length] at hl
      | snoc q d =>
        have hv' := valid_mono (G.V i) (fun _ => True) (fun _ _ => trivial) _ hv
        simp only [valid] at hv
        obtain ⟨⟨hq, hA, hfd⟩, hB, hde⟩ := hv
        simp only [fits] at hde
        obtain ⟨T, hT, hdead, u, hu⟩ := G.coordinates i (by omega) X hB
        obtain ⟨i1⟩ := G.add q d e u hdead hv'
        have hepi : Epi (biprod.desc e u) := by
          have : biprod.inr ≫ biprod.desc e u = u := biprod.inr_desc _ _
          exact epi_of_epi_fac this
        have hz : (d ≫ biprod.inl) ≫ biprod.desc e u = 0 := by simp [hde]
        have hv2 : valid (fun _ => True)
            ((q.snoc (d ≫ biprod.inl)).snoc (biprod.desc e u)) := by
          simp only [valid]
          exact ⟨⟨valid_mono _ _ (fun _ _ => trivial) _ hq, trivial, fits_comp _ _ _ hfd⟩,
            trivial, hz⟩
        obtain ⟨i2⟩ := G.truncate q (d ≫ biprod.inl) (biprod.desc e u)
          (kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hz) hepi hv2 (kernel.lift_ι _ _ _)
        have hvk : valid (G.V (i + 1))
            (q.snoc (kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hz)) := by
          simp only [valid]
          refine ⟨valid_mono _ _ (fun Z hZ => G.next i Z hZ) _ hq, ?_, ?_⟩
          · exact G.ker (i + 1) _ _ _ (G.sum _ _ _ (G.next _ _ hA) hT) (G.next _ _ hB) hepi
          · apply fits_lift _ _ (kernel.ι (biprod.desc e u))
            rw [kernel.lift_ι]
            exact fits_comp _ _ _ hfd
        obtain ⟨K, hK, ⟨i3⟩⟩ := ih (i + 1) (by omega) _ _
          (by simp [length] at hl ⊢; omega) hvk
        refine ⟨K, by rwa [show i + (m + 1) = i + 1 + m by omega], ⟨i1 ≪≫ i2 ≪≫ i3⟩⟩

end OMA.P423203

theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct hl X p hlen hv
  obtain ⟨K, hK, ⟨e⟩⟩ := OMA.P423203.key n D G n 0 (by omega) X p hlen hv
  rw [Nat.zero_add] at hK
  obtain ⟨l, ⟨f⟩⟩ := hl K hK
  exact ⟨K, l, hK, ⟨e⟩, ⟨e ≪≫ f⟩⟩
