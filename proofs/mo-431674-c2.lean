import OMAStatements.S_mo_431674_c2
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Ring

open OMA.S_mo_431674_c2

private lemma unit_sub {L : Type} [NormedField L] [IsUltrametricDist L] {x y : L}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans
    (max_le hx (by rw [norm_neg]; exact hy))

theorem OMA.solution : type_of% @OMA.S_mo_431674_c2.main := by
  intro G K L _ _ _ _ _ _ ρ a hcont hfix ha hsmall
  let A := algebraMap K L a
  have hA : A ≠ 0 := (map_ne_zero (algebraMap K L)).mpr ha
  have hnorm : ‖A‖ = ‖a‖ := norm_algebraMap' L a
  have divbound (z : L) (h : ‖z‖ ≤ ‖a‖) : ‖z/A‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hA),hnorm]
    exact h
  have mulbound (z : L) (h : ‖z‖ ≤ 1) : ‖A*z‖ ≤ ‖a‖ := by
    rw [norm_mul,hnorm]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  have inv (x : L) : (‖x‖ ≤ 1 ∧ ∀ g, ρ g x = x) ↔
      ∃ t : K, ‖t‖ ≤ 1 ∧ algebraMap K L t = x := by
    constructor
    · rintro ⟨hx,hg⟩
      obtain ⟨t,ht⟩ := hfix x hg
      exact ⟨t,by rw [← norm_algebraMap' L t,ht]; exact hx,ht⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by rwa [norm_algebraMap'],fun g => (ρ g).commutes t⟩
  have diff (x y : L) (g : G) :
      A * (delta ρ a x - delta ρ a y) g = ρ g (x-y) - (x-y) := by
    change A * ((ρ g x - x)/A - (ρ g y - y)/A) = _
    rw [mul_sub,mul_div_cancel₀ _ hA,mul_div_cancel₀ _ hA,map_sub]
    ring
  refine ⟨inv,?_,?_⟩
  · intro c
    constructor
    · rintro ⟨hc,x,hx,he⟩
      refine ⟨x,⟨hx,fun g => ?_⟩,?_⟩
      · rw [← he]
        exact mulbound _ (hc.2.1 g)
      · funext g
        exact (div_eq_iff hA).mpr (by rw [mul_comm]; exact (he g).symm)
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨((hcont x).sub continuous_const).div_const A,
        fun g => divbound _ (hx.2 g),?_⟩,x,hx.1,fun g => mul_div_cancel₀ _ hA⟩
      intro g h
      simp only [delta,map_mul,AlgEquiv.mul_apply,map_div₀,map_sub,AlgEquiv.commutes]
      ring
  intro x y hx hy
  constructor
  · rintro ⟨z,hz,h⟩
    have small := unit_sub (unit_sub hx.1 hy.1) ((mulbound z hz).trans hsmall)
    have fixed (g : G) : ρ g (x-y-A*z) = x-y-A*z := by
      have hg := diff x y g
      rw [h] at hg
      rw [map_sub,map_mul,show ρ g A = A from (ρ g).commutes a]
      rw [show ρ g (x-y) = A * (ρ g z - z) + (x-y) from (eq_sub_iff_add_eq.mp hg).symm]
      ring
    obtain ⟨t,ht,he⟩ := (inv _).mp ⟨small,fixed⟩
    refine ⟨t,ht,?_⟩
    rw [he,sub_sub_cancel]
    exact mulbound _ hz
  · rintro ⟨t,ht,he⟩
    refine ⟨(x-y-algebraMap K L t)/A,divbound _ he,?_⟩
    intro g
    apply mul_left_cancel₀ hA
    rw [diff,map_div₀,map_sub (ρ g) (x-y) (algebraMap K L t),show ρ g A = A from (ρ g).commutes a,
      (ρ g).commutes,mul_sub,mul_div_cancel₀ _ hA,mul_div_cancel₀ _ hA]
    ring
