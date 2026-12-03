import OMAStatements.S_mo_389030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  constructor
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, -, hF⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro x t ht
        rw [← (hF x t ht).2]
        exact (ψ (F x)).map_source (hF x t ht).1
      · intro x
        exact (hF x x (hφ x)).2
      · intro x y t hx hy
        rw [← (hF x t hx).2, ← (hF y t hy).2, (ψ _).left_inv (hF x t hx).1,
          (ψ _).left_inv (hF y t hy).1]
    · rintro ⟨c, h1, h2, h3⟩
      have key : ∀ x t, t ∈ (φ x).source → (ψ (c x)).symm (f x (φ x t)) = c t := by
        intro x t ht
        rw [h3 x t t ht (hφ t), ← h2 t, (ψ (c t)).left_inv (hψ (c t))]
      refine ⟨c, ?_, ?_⟩
      · rw [continuous_iff_continuousAt]
        intro x
        have hg : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source :=
          (ψ (c x)).continuousOn_symm.comp ((hf x).comp (φ x).continuousOn (φ x).mapsTo)
            (fun t ht => h1 x t ht)
        have hc : ContinuousOn c (φ x).source :=
          hg.congr (fun t ht => (key x t ht).symm)
        exact hc.continuousAt ((φ x).open_source.mem_nhds (hφ x))
      · intro x t ht
        rw [← key x t ht]
        exact ⟨(ψ _).map_target (h1 x t ht), (ψ _).right_inv (h1 x t ht)⟩
  · refine ⟨fun x _ => x, fun x => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h0 := hF 0 0
    have h1 := hF 1 0
    have := congrFun (h0.symm.trans h1) 0
    simp at this

