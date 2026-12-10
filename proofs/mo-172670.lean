import OMAStatements.S_mo_172670
import Mathlib

namespace OMA.P172670

open Order

theorem frame_law (B : Type*) [BooleanAlgebra B] (I : Order.Ideal B) (S : Set (Order.Ideal B)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  apply le_antisymm
  · set T : Order.Ideal B := ⨆ J ∈ S, I ⊓ J with hT
    have hM : Order.IsIdeal {y : B | ∀ x ∈ I, x ⊓ y ∈ T} := by
      refine ⟨?_, ?_, ?_⟩
      · intro y y' hle hy x hx
        exact T.lower (inf_le_inf_left x hle) (hy x hx)
      · refine ⟨⊥, ?_⟩
        intro x hx
        simp only [inf_bot_eq]
        exact Order.Ideal.bot_mem T
      · intro y1 h1 y2 h2
        refine ⟨y1 ⊔ y2, ?_, le_sup_left, le_sup_right⟩
        intro x hx
        rw [inf_sup_left]
        exact Order.Ideal.sup_mem (h1 x hx) (h2 x hx)
    have hSM : sSup S ≤ hM.toIdeal := by
      apply sSup_le
      intro J hJ y hy x hx
      have h1 : x ⊓ y ∈ I ⊓ J := Order.Ideal.mem_inf.mpr ⟨I.lower inf_le_left hx, J.lower inf_le_right hy⟩
      have h2 : I ⊓ J ≤ T := by
        rw [hT]
        exact le_biSup (fun J => I ⊓ J) hJ
      exact h2 h1
    intro x hx
    have hx' := Order.Ideal.mem_inf.mp hx
    have := hSM hx'.2 x hx'.1
    simpa using this
  · apply iSup₂_le
    intro J hJ
    exact inf_le_inf_left I (le_sSup hJ)

theorem principal_compl (B : Type*) [BooleanAlgebra B] (x : B) :
    IsCompl (Order.Ideal.principal x) (Order.Ideal.principal xᶜ) := by
  constructor
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro y hy
    have hy' := Order.Ideal.mem_inf.mp hy
    rw [Order.Ideal.mem_principal, Order.Ideal.mem_principal] at hy'
    show y ∈ Order.Ideal.principal (⊥ : B)
    rw [Order.Ideal.mem_principal]
    have := le_inf hy'.1 hy'.2
    simpa using this
  · rw [codisjoint_iff]
    rw [← Order.Ideal.top_mem_iff_eq_top, Order.Ideal.mem_sup]
    exact ⟨x, Order.Ideal.mem_principal_self, xᶜ, Order.Ideal.mem_principal_self, by simp⟩

theorem compl_principal (B : Type*) [BooleanAlgebra B] (I J : Order.Ideal B) (h : IsCompl I J) :
    ∃ i, I = Order.Ideal.principal i := by
  have htop : (⊤ : B) ∈ I ⊔ J := by
    rw [Order.Ideal.top_mem_iff_eq_top]
    exact h.2.eq_top
  obtain ⟨i, hi, j, hj, hle⟩ := Order.Ideal.mem_sup.mp htop
  refine ⟨i, le_antisymm ?_ (Order.Ideal.principal_le_iff.mpr hi)⟩
  intro x hx
  rw [Order.Ideal.mem_principal]
  have hxj : x ⊓ j ∈ I ⊓ J :=
    Order.Ideal.mem_inf.mpr ⟨I.lower inf_le_left hx, J.lower inf_le_right hj⟩
  rw [h.1.eq_bot] at hxj
  have hxj' : x ⊓ j ≤ ⊥ := by
    have : x ⊓ j ∈ Order.Ideal.principal (⊥ : B) := hxj
    exact Order.Ideal.mem_principal.mp this
  have : x = x ⊓ (i ⊔ j) := by
    rw [top_le_iff] at hle
    rw [hle, inf_top_eq]
  rw [this, inf_sup_left]
  exact sup_le inf_le_right (hxj'.trans bot_le)

noncomputable def iso (B : Type*) [BooleanAlgebra B] :
    B ≃o {I : Order.Ideal B // ∃ J : Order.Ideal B, IsCompl I J} := by
  let f : B → {I : Order.Ideal B // ∃ J : Order.Ideal B, IsCompl I J} :=
    fun x => ⟨Order.Ideal.principal x, Order.Ideal.principal xᶜ, principal_compl B x⟩
  have hf : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    show Order.Ideal.principal x ≤ Order.Ideal.principal y ↔ x ≤ y
    rw [Order.Ideal.principal_le_iff, Order.Ideal.mem_principal]
  have hinj : Function.Injective f := by
    intro x y hxy
    exact le_antisymm ((hf x y).mp hxy.le) ((hf y x).mp hxy.ge)
  have hsurj : Function.Surjective f := by
    rintro ⟨I, J, hIJ⟩
    obtain ⟨i, rfl⟩ := compl_principal B I J hIJ
    exact ⟨i, rfl⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := fun {a b} => hf a b }

end OMA.P172670

theorem OMA.solution : type_of% @OMA.S_mo_172670.main := by
  intro B _
  exact ⟨fun I S => OMA.P172670.frame_law B I S, ⟨OMA.P172670.iso B⟩⟩

