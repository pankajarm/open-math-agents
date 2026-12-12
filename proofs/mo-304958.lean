import OMAStatements.S_mo_304958
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_304958

theorem part1 {D : Type*} [HeytingAlgebra D] (b a : D) (_hab : b ≤ a) :
    IsMonad (polyFunctor b a) ↔ a = ⊤ := by
  constructor
  · rintro ⟨_, h2, _⟩
    have h := h2 ⊤
    simp only [polyFunctor, himp_top, inf_top_eq] at h
    exact top_le_iff.mp h
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      simp only [polyFunctor, top_inf_eq]
      exact himp_le_himp_left hxy
    · intro x
      simp only [polyFunctor, top_inf_eq]
      exact le_himp
    · intro x
      simp only [polyFunctor, top_inf_eq, himp_himp, inf_idem]
      exact le_rfl

theorem part2 {D : Type*} [HeytingAlgebra D] (f g : D → D)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (gc : GaloisConnection f g) :
    IsMonad (g ∘ f) ∧ IsPullbackPreserving (g ∘ f) := by
  refine ⟨⟨gc.monotone_u.comp gc.monotone_l, fun x => gc.le_u_l x, fun x => ?_⟩, ?_⟩
  · exact gc.monotone_u (gc.l_u_le (f x))
  · intro x y
    simp only [Function.comp, hf, gc.u_inf]

theorem part3a {D : Type*} [HeytingAlgebra D] (f g : D → D) (b : D)
    (gc : GaloisConnection f g) :
    (∀ x, g (f x) = polyFunctor b ⊤ x) ↔ (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) := by
  constructor
  · intro h x y
    rw [gc.le_iff_le, h x]
    simp [polyFunctor, le_himp_iff]
  · intro h x
    apply le_antisymm
    · simp only [polyFunctor, top_inf_eq, le_himp_iff]
      rw [← h x]
      exact gc.l_u_le (f x)
    · simp only [polyFunctor, top_inf_eq]
      rw [← gc.le_iff_le, h x]
      exact himp_inf_le

theorem part3b {D : Type*} [HeytingAlgebra D] (f g : D → D) (b : D)
    (gc : GaloisConnection f g) :
    (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) ↔
      ((∀ x, f x = f (x ⊓ b)) ∧ (∀ x y, x ≤ b → y ≤ b → f x ≤ f y → x ≤ y)) := by
  have mono := gc.monotone_l
  constructor
  · intro h
    refine ⟨fun x => le_antisymm ((h _ _).2 le_rfl) ((h _ _).2 (inf_le_left.trans inf_le_left)),
      fun x y hx _ hxy => ?_⟩
    have := (h y x).1 hxy
    rwa [inf_eq_left.mpr hx] at this
  · rintro ⟨h1, h2⟩ x y
    constructor
    · intro hyx
      rw [h1 y, h1 x] at hyx
      exact (h2 _ _ inf_le_right inf_le_right hyx).trans inf_le_left
    · intro hyx
      rw [h1 y, h1 x]
      exact mono (le_inf hyx inf_le_right)

theorem gc_meet {D : Type*} [HeytingAlgebra D] (b : D) :
    GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) := by
  intro x y
  simp only [le_himp_iff, inf_comm]

theorem part4 {D : Type*} [HeytingAlgebra D] (b : D) :
    InFa (fun x => b ⊓ x) ∧
        GeneratesPolyMonad (fun x => b ⊓ x) ∧
        GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
        (∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x) := by
  have e : ∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
    intro x
    simp [polyFunctor, himp_inf_distrib]
  refine ⟨⟨fun x y => ?_, fun x y => inf_sup_left _ _ _, _, gc_meet b⟩,
    ⟨_, gc_meet b, b, ⊤, le_top, e⟩, gc_meet b, e⟩
  show b ⊓ (x ⊓ y) = (b ⊓ x) ⊓ (b ⊓ y)
  exact inf_inf_distrib_left _ _ _

theorem part5 {D : Type*} [HeytingAlgebra D] (f g : D → D) (gc : GaloisConnection f g) :
    (IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x)) ∧
        ((∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y)) := by
  refine ⟨⟨fun ⟨⟨_, h2, _⟩, _, h3, _⟩ x => ?_, fun h => ?_⟩, ⟨fun h x y => ?_, fun h x => ?_⟩⟩
  · have := h3 x (g (f x)) (h2 x)
    simp only [Function.comp, inf_idem] at this
    exact this.symm
  · have hT : g ∘ f = id := funext h
    rw [hT]
    refine ⟨⟨monotone_id, fun _ => le_rfl, fun _ => le_rfl⟩, fun _ _ => rfl,
      fun x y hxy => ?_, fun x y hxy => ?_⟩
    · simp [inf_eq_right.mpr hxy]
    · simp [inf_eq_right.mpr hxy]
  · rw [gc.le_iff_le, h y]
  · apply le_antisymm
    · exact (h (g (f x)) x).1 (gc.l_u_le (f x))
    · exact gc.le_u_l x

theorem part6 {D : Type*} [HeytingAlgebra D] :
    (∃ b : D, b ≠ ⊤) →
        ∃ f : D → D,
          InFa f ∧
          GeneratesPolyMonad f ∧
          ∀ g : D → D, GaloisConnection f g → ¬ IsCartesianMonad (g ∘ f) := by
  rintro ⟨b, hb⟩
  obtain ⟨h1, h2, _, _⟩ := part4 b
  refine ⟨_, h1, h2, fun g gc hc => hb ?_⟩
  have hid := ((part5 _ g gc).1.1 hc) b
  have htop : ⊤ ≤ g (b ⊓ b) := gc.le_u (by simp)
  rw [hid] at htop
  exact top_le_iff.mp htop

end OMA.S_mo_304958

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro D _
  exact ⟨fun b a hab => OMA.S_mo_304958.part1 b a hab,
    fun f g hf gc => OMA.S_mo_304958.part2 f g hf gc,
    fun f g b gc => ⟨OMA.S_mo_304958.part3a f g b gc, OMA.S_mo_304958.part3b f g b gc⟩,
    fun b => OMA.S_mo_304958.part4 b,
    fun f g gc => OMA.S_mo_304958.part5 f g gc,
    OMA.S_mo_304958.part6⟩
