import OMAStatements.S_arxiv_2007_01660_c2
import Mathlib

namespace YMAux
open OMA.S_arxiv_2007_01660_c2

variable {X C H : Type} [Group H] [MulAction H X] [AddCommGroup C] {S : C → ℝ}

lemma ext_of {D : Set X} {x y : Ext H S D} (h1 : ∀ a, x.hat a = y.hat a) (h2 : ∀ a, a ∈ x.corr ↔ a ∈ y.corr)
    (h3 : ∀ a (ha : a ∈ x.corr) (hb : a ∈ y.corr), x.delta ⟨a, ha⟩ = y.delta ⟨a, hb⟩) : x = y := by
  obtain ⟨xh, xi, xc, xd, xr, xe⟩ := x
  obtain ⟨yh, yi, yc, yd, yr, ye⟩ := y
  obtain rfl : xh = yh := funext h1
  obtain rfl : xc = yc := Set.ext h2
  obtain rfl : xd = yd := funext fun a => h3 a.1 a.2 a.2
  obtain rfl : xr = yr := funext fun a => by
    have e1 := xe a
    have e2 := ye a
    change xh _ = S _ + xr _ at e1
    change xh _ = S _ + yr _ at e2
    linarith
  rfl

open Classical in
/-- extension by zero outside of `D` -/
noncomputable def sec {D forms : Set X} (hinv : ∀ (h : H), ∀ a ∈ D, h • a ∈ D) (x : Ext H S D) : Ext H S forms where
  hat a := if h : (a : X) ∈ D then x.hat ⟨a, h⟩ else 0
  invariant h a ha := by
    by_cases h1 : (a : X) ∈ D
    · rw [dif_pos h1, dif_pos (hinv h _ h1)]; exact x.invariant h ⟨a, h1⟩ _
    · have h2 : h • (a : X) ∉ D := fun h3 => h1 (by simpa using hinv h⁻¹ _ h3)
      rw [dif_neg h1, dif_neg h2]
  corr := {a | ∀ h : (a : X) ∈ D, (⟨a, h⟩ : D) ∈ x.corr}
  delta a := if h : (a.1 : X) ∈ D then x.delta ⟨⟨a.1, h⟩, a.2 h⟩ else 0
  cor a := if h : (a.1 : X) ∈ D then x.cor ⟨⟨a.1, h⟩, a.2 h⟩ else - S 0
  eq20 a := by
    by_cases h1 : (a.1 : X) ∈ D
    · rw [dif_pos h1, dif_pos h1, dif_pos h1]; exact x.eq20 ⟨⟨a.1, h1⟩, a.2 h1⟩
    · rw [dif_neg h1, dif_neg h1, dif_neg h1]; ring

lemma sec_restrict {D forms : Set X} (hD : D ⊆ forms) (hinv : ∀ (h : H), ∀ a ∈ D, h • a ∈ D) (x : Ext H S D) :
    (sec (forms := forms) hinv x).restrict hD = x := by
  apply ext_of
  · intro a; simp [Ext.restrict, sec]
  · intro a; simp [Ext.restrict, sec]
  · intro a ha hb; simp [Ext.restrict, sec]

lemma sec_add {D forms : Set X} (hinv : ∀ (h : H), ∀ a ∈ D, h • a ∈ D) (x y : Ext H S D) :
    sec (forms := forms) hinv (x.add y) = (sec hinv x).add (sec hinv y) := by
  apply ext_of
  · intro a; by_cases h : (a : X) ∈ D <;> simp [Ext.add, sec, h]
  · intro a; by_cases h : (a : X) ∈ D <;> simp [Ext.add, sec, h]
  · intro a ha hb; by_cases h : (a : X) ∈ D <;> simp [Ext.add, sec, h]

lemma sec_zero {D forms : Set X} (hinv : ∀ (h : H), ∀ a ∈ D, h • a ∈ D) :
    sec (forms := forms) hinv (Ext.zero D : Ext H S D) = Ext.zero forms := by
  apply ext_of
  · intro a; by_cases h : (a : X) ∈ D <;> simp [Ext.zero, sec]
  · intro a; simp [Ext.zero, sec]
  · intro a ha hb; simp [Ext.zero, sec]

end YMAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_01660_c2.main := by
  intro X C H _ _ _ S conn forms τ _
  refine ⟨fun D x y z => ⟨?_, ?_, ?_⟩, ?_, fun D x => YMAux.sec D.2.2.2 x, ?_, fun D x => ?_,
    fun D x y => YMAux.sec_add _ x y, fun D => YMAux.sec_zero _⟩
  · apply YMAux.ext_of
    · intro a; exact add_comm _ _
    · intro a; exact and_comm
    · intro a ha hb; exact add_comm _ _
  · apply YMAux.ext_of
    · intro a; exact add_assoc _ _ _
    · intro a; exact and_assoc
    · intro a ha hb; exact add_assoc _ _ _
  · apply YMAux.ext_of
    · intro a; exact zero_add _
    · intro a; exact Set.mem_univ _ |> fun h => ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
    · intro a ha hb; exact zero_add _
  · exact continuous_induced_rng.2 continuous_induced_dom
  · letI := OMA.S_arxiv_2007_01660_c2.totalTop (H := H) τ S conn forms
    letI := OMA.S_arxiv_2007_01660_c2.trivialTop (H := H) τ S conn forms
    refine ⟨⟨?_⟩, ?_⟩
    · exact (induced_compose (tγ := τ)
        (f := fun t : OMA.S_arxiv_2007_01660_c2.Total (H := H) S conn forms =>
          ((t.1, YMAux.sec t.1.2.2.2 t.2) : OMA.S_arxiv_2007_01660_c2.Trivial (H := H) S conn forms))
        (g := fun t : OMA.S_arxiv_2007_01660_c2.Trivial (H := H) S conn forms => t.1.1)).symm
    · rintro ⟨D, x⟩ ⟨E, y⟩ h
      obtain rfl : D = E := congrArg Prod.fst h
      have h2 : YMAux.sec D.2.2.2 x = YMAux.sec D.2.2.2 y := congrArg Prod.snd h
      have := congrArg (fun e => e.restrict D.2.2.1) h2
      simp only [YMAux.sec_restrict] at this
      rw [this]
  · exact congrArg (Sigma.mk D) (YMAux.sec_restrict D.2.2.1 D.2.2.2 x)
