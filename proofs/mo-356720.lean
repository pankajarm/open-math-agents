import OMAStatements.S_mo_356720

namespace OMA.S_mo_356720.Sol3

theorem tr {Div : Type} [AddCommGroup Div] (S : OMA.S_mo_356720.RiemannRochSystem Div)
    {A B X Y : Div} (h : S.linEq A B) (T : Div) (hX : X = A + T) (hY : Y = B + T) :
    S.linEq X Y := by
  subst hX hY; exact S.linEq_add h (S.linEq_refl T)

theorem h0pos {Div : Type} [AddCommGroup Div] (S : OMA.S_mo_356720.RiemannRochSystem Div)
    (D : Div) (hD : S.deg D = (S.g : ℤ)) : 1 ≤ S.h0 D := by
  have := S.riemann_roch D
  omega

end OMA.S_mo_356720.Sol3

open OMA.S_mo_356720.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_356720.main := by
  intro Div _ S D₀ hD₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    have h1 : 1 ≤ S.h0 (D + D₀) := h0pos S _ (by rw [map_add]; omega)
    refine ⟨h1, ?_⟩
    obtain ⟨E, hE, hl⟩ := (S.exists_eff_iff _).1 h1
    refine ⟨E, hE, by rw [S.linEq_deg hl, map_add]; omega, tr S hl (-D₀) (by abel) (by abel)⟩
  · intro E₁ E₂ h1 h2 hh
    constructor
    · intro hl
      have : S.linEq E₂ E₁ := S.linEq_symm (tr S hl D₀ (by abel) (by abel))
      exact S.unique_eff_of_h0_one E₁ hh h1 (S.linEq_refl _) h2 this
    · rintro rfl; exact S.linEq_refl _
  · intro E₁ E₂ h1 d1 h2 d2
    have hd : S.deg (E₁ + E₂ - D₀) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    refine ⟨h0pos S _ hd, fun hh => ?_⟩
    obtain ⟨E, hE, hl⟩ := (S.exists_eff_iff _).1 (h0pos S _ hd)
    refine ⟨E, ⟨hE, by rw [S.linEq_deg hl, hd], tr S hl (-D₀) (by abel) (by abel)⟩, ?_⟩
    rintro E' ⟨hE', -, hl'⟩
    exact S.unique_eff_of_h0_one _ hh hE' (tr S hl' D₀ (by abel) (by abel)) hE hl
  · intro E h1 d1
    have hd : S.deg (D₀ + D₀ - E) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    refine ⟨h0pos S _ hd, fun hh => ?_⟩
    obtain ⟨E', hE, hl⟩ := (S.exists_eff_iff _).1 (h0pos S _ hd)
    refine ⟨E', ⟨hE, by rw [S.linEq_deg hl, hd], tr S hl (-D₀) (by abel) (by abel)⟩, ?_⟩
    rintro E'' ⟨hE', -, hl'⟩
    exact S.unique_eff_of_h0_one _ hh hE' (tr S hl' D₀ (by abel) (by abel)) hE hl
  · intro D₁ dD₁ E h1 d1 hh
    have hd : S.deg (E + D₁ - D₀) = (S.g : ℤ) := by rw [map_sub, map_add]; omega
    obtain ⟨E', hE, hl⟩ := (S.exists_eff_iff _).1 (h0pos S _ hd)
    refine ⟨E', ⟨hE, by rw [S.linEq_deg hl, hd], tr S hl (-D₁) (by abel) (by abel)⟩, ?_⟩
    rintro E'' ⟨hE', -, hl'⟩
    exact S.unique_eff_of_h0_one _ hh hE' (tr S hl' D₁ (by abel) (by abel)) hE hl
  · intro D₁ dD₁ E E' hE hE' hh hl
    refine ⟨S.linEq_symm hl, fun E'' hE'' hl'' => ?_⟩
    have h3 : S.linEq (E'' - D₀) (E - D₀) := S.linEq_trans hl'' hl
    have h4 : S.linEq E'' E := tr S h3 D₀ (by abel) (by abel)
    exact S.unique_eff_of_h0_one E hh hE'' h4 hE (S.linEq_refl _)
  · intro D hD
    have h0 : S.h0 (S.K - D) = 0 := S.h0_neg_deg (by rw [map_sub, S.deg_K]; omega)
    refine ⟨h0, ?_⟩
    have := S.riemann_roch D
    rw [h0] at this
    omega
