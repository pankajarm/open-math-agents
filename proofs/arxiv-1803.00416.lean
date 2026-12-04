import OMAStatements.S_arxiv_1803_00416
import Mathlib

namespace OMA.W254d
open OMA.S_arxiv_1803_00416

theorem gen_comm {V : Type} (G : SimpleGraph V) (u w : V) (h : G.Adj u w) :
    generator G u * generator G w = generator G w * generator G u := by
  have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations G)
    (x := FreeGroup.of u * FreeGroup.of w) (y := FreeGroup.of w * FreeGroup.of u) ⟨u, w, h, rfl⟩
  simpa [generator, PresentedGroup.of, map_mul] using this

theorem lift_ok {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (g : V → ArtinGroup H)
    (hg : ∀ u w, G.Adj u w → g u * g w = g w * g u) :
    ∀ r ∈ relations G, FreeGroup.lift g r = 1 := by
  rintro r ⟨u, w, h, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one]
  exact hg u w h

noncomputable def incl {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    ArtinGroup G →* ArtinGroup H :=
  PresentedGroup.toGroup (lift_ok G H (fun v => generator H (φ v))
    (fun _ _ h => gen_comm H _ _ (φ.map_rel_iff.mpr h)))

noncomputable def retr {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    ArtinGroup H →* ArtinGroup G := by
  classical
  exact PresentedGroup.toGroup (lift_ok H G
    (fun w => if h : ∃ v, φ v = w then generator G h.choose else 1)
    (fun u w huw => by
      by_cases hu : ∃ v, φ v = u
      · by_cases hw : ∃ v, φ v = w
        · rw [dif_pos hu, dif_pos hw]
          apply gen_comm
          rw [← φ.map_rel_iff, hu.choose_spec, hw.choose_spec]
          exact huw
        · rw [dif_neg hw]; simp
      · rw [dif_neg hu]; simp))

theorem retr_incl {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    (retr G H φ).comp (incl G H φ) = MonoidHom.id _ := by
  classical
  apply PresentedGroup.ext
  intro v
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, incl, retr, generator,
    PresentedGroup.toGroup.of]
  have h : ∃ v', φ v' = φ v := ⟨v, rfl⟩
  rw [dif_pos h]
  exact congrArg (generator G) (φ.injective h.choose_spec)

theorem incl_inj {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    Function.Injective (incl G H φ) := by
  intro a b hab
  have := congrArg (retr G H φ) hab
  have e := retr_incl G H φ
  have ha : retr G H φ (incl G H φ a) = a := by
    rw [← MonoidHom.comp_apply, e, MonoidHom.id_apply]
  have hb : retr G H φ (incl G H φ b) = b := by
    rw [← MonoidHom.comp_apply, e, MonoidHom.id_apply]
  rw [ha, hb] at this
  exact this

theorem incl_gen {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) (v : V) :
    incl G H φ (generator G v) = generator H (φ v) := by
  simp [incl, generator, PresentedGroup.toGroup.of]

noncomputable def extMap {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    ExtensionVertex G → ExtensionVertex H := fun a =>
  ⟨incl G H φ a.val, by
    obtain ⟨v, g, hg⟩ := a.property
    exact ⟨φ v, incl G H φ g, by rw [hg, map_mul, map_mul, map_inv, incl_gen]⟩⟩

theorem extMap_inj {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    Function.Injective (extMap G H φ) := by
  intro a b h
  apply Subtype.ext
  exact incl_inj G H φ (congrArg Subtype.val h)

theorem main_aux (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (φ : G ↪g H) :
    Nonempty (extensionGraph G ↪g extensionGraph H) := by
  refine ⟨⟨⟨extMap G H φ, extMap_inj G H φ⟩, ?_⟩⟩
  intro a b
  show (extMap G H φ a ≠ extMap G H φ b ∧ Commute (extMap G H φ a).val (extMap G H φ b).val) ↔
    (a ≠ b ∧ Commute a.val b.val)
  have hi := incl_inj G H φ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    apply hi
    have : incl G H φ a.val * incl G H φ b.val = incl G H φ b.val * incl G H φ a.val := h2
    rw [map_mul, map_mul]; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (extMap_inj G H φ h), ?_⟩
    show incl G H φ a.val * incl G H φ b.val = incl G H φ b.val * incl G H φ a.val
    rw [← map_mul, ← map_mul, h2.eq]

end OMA.W254d

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main :=
  fun V W G H φ => OMA.W254d.main_aux V W G H φ
