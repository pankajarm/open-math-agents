import OMAStatements.S_mo_220741

namespace OMA.S_mo_220741.Sol5

theorem key {M Γ : Type} [Group Γ] {S : Set (M × Γ × M)} (hS : IsTransitiveGroupoid S)
    {p x y : M} {a b g : Γ} (ha : (p, a, x) ∈ S) (hb : (p, b, y) ∈ S) :
    (x, g, y) ∈ S ↔ (p, b⁻¹ * g * a, p) ∈ S := by
  constructor
  · intro h
    have h1 := hS.mul _ _ _ _ _ ha h
    have h2 := hS.mul _ _ _ _ _ h1 (hS.inv _ _ _ hb)
    simpa [mul_assoc] using h2
  · intro h
    have h1 := hS.mul _ _ _ _ _ (hS.inv _ _ _ ha) h
    have h2 := hS.mul _ _ _ _ _ h1 hb
    simpa [mul_assoc] using h2

end OMA.S_mo_220741.Sol5

open OMA.S_mo_220741.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_220741.main := by
  intro E H E' H' M Γ _ _ _ I _ _ _ I' _ _ _ _ _ _ _ S hS
  have P1 : OMA.S_mo_220741.SmoothSections I I' S ↔ OMA.S_mo_220741.LocallyProduct I I' S := by
    constructor
    · intro hsec p x₀ y₀
      obtain ⟨A, σ, hxA, hAo, hσ, hσS⟩ := hsec x₀
      obtain ⟨B, τ, hyB, hBo, hτ, hτS⟩ := hsec y₀
      obtain ⟨g0, hg0⟩ := hS.trans p x₀
      obtain ⟨h0, hh0⟩ := hS.trans p y₀
      refine ⟨A, B, fun x => σ x * g0, fun y => τ y * h0, hAo, hBo, hxA, hyB,
        hσ.mul contMDiffOn_const, hτ.mul contMDiffOn_const, ?_⟩
      intro x hx y hy g
      exact key hS (hS.mul _ _ _ _ _ hg0 (hσS x hx)) (hS.mul _ _ _ _ _ hh0 (hτS y hy))
    · intro hlp p
      obtain ⟨A, B, α, β, hAo, hBo, hpA, hpB, hα, hβ, hiff⟩ := hlp p p p
      refine ⟨B, fun y => β y * (α p)⁻¹, hpB, hBo, hβ.mul contMDiffOn_const, ?_⟩
      intro y hy
      rw [hiff p hpA y hy]
      simpa [OMA.S_mo_220741.Iso, mul_assoc] using hS.one p
  refine ⟨P1, ?_, ?_⟩
  · intro p A B σ τ hσ hτ
    refine ⟨(hτ.2.1.mono Set.inter_subset_right).inv.mul (hσ.2.1.mono Set.inter_subset_left), ?_⟩
    intro x hx
    exact hS.mul _ _ _ _ _ (hσ.2.2 x hx.1) (hS.inv _ _ _ (hτ.2.2 x hx.2))
  · intro hsec p
    haveI := topologicalGroup_of_lieGroup I' (((⊤ : ℕ∞)) : WithTop ℕ∞) (G := Γ)
    constructor
    · intro hc
      have : Continuous (fun g : Γ => (p, g, p)) := by fun_prop
      exact hc.preimage this
    · intro hc
      have hlp := P1.1 hsec
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      rintro ⟨x, g, y⟩ hz
      obtain ⟨A, B, α, β, hAo, hBo, hxA, hyB, hα, hβ, hiff⟩ := hlp p x y
      let f : M × Γ × M → Γ := fun w => (β w.2.2)⁻¹ * w.2.1 * α w.1
      have hfc : ContinuousOn f (A ×ˢ Set.univ ×ˢ B) := by
        have h1 : ContinuousOn (fun w : M × Γ × M => α w.1) (A ×ˢ Set.univ ×ˢ B) :=
          hα.continuousOn.comp continuous_fst.continuousOn (fun w hw => hw.1)
        have h2 : ContinuousOn (fun w : M × Γ × M => β w.2.2) (A ×ˢ Set.univ ×ˢ B) :=
          hβ.continuousOn.comp (continuous_snd.snd).continuousOn (fun w hw => hw.2.2)
        exact (h2.inv.mul (continuous_snd.fst).continuousOn).mul h1
      refine ⟨(A ×ˢ Set.univ ×ˢ B) ∩ f ⁻¹' (OMA.S_mo_220741.Iso S p)ᶜ, ?_, ?_, ?_⟩
      · rintro ⟨x', g', y'⟩ ⟨⟨hx', -, hy'⟩, hf⟩ hS'
        exact hf ((hiff x' hx' y' hy' g').1 hS')
      · exact hfc.isOpen_inter_preimage (hAo.prod (isOpen_univ.prod hBo)) hc.isOpen_compl
      · refine ⟨⟨hxA, Set.mem_univ _, hyB⟩, ?_⟩
        intro hm
        exact hz ((hiff x hxA y hyB g).2 hm)
