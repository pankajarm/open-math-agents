import OMAStatements.S_mo_464092
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8B

lemma fix_of_zmod (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V] (v : V) (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ g : G, g • w = w := by
  classical
  set W : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range fun g : G => g • v) with hW
  have hstab : ∀ g : G, ∀ w ∈ W, g • w ∈ W := by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, by simp [mul_smul]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact W.add_mem hx hy
    | smul c x _ hx =>
      have : g • (c • x) = c • (g • x) := by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_comm]
      rw [this]; exact W.smul_mem c hx
  have hfin : Finite W := by
    have : Module.Finite (ZMod p) W := by
      rw [hW]; exact FiniteDimensional.span_of_finite (ZMod p) (Set.finite_range _)
    exact Module.finite_of_finite (ZMod p)
  let α := {w : W // w ≠ 0}
  letI : MulAction G α :=
    { smul := fun g w => ⟨⟨g • (w.1 : V), hstab g _ w.1.2⟩, by
        intro h
        apply w.2
        have h2 : g • (w.1 : V) = 0 := congrArg Subtype.val h
        rw [smul_eq_zero_iff_eq] at h2
        exact Subtype.ext h2⟩
      one_smul := fun w => by
        apply Subtype.ext; apply Subtype.ext
        show (1 : G) • (w.1 : V) = w.1
        rw [one_smul]
      mul_smul := fun g h w => by
        apply Subtype.ext; apply Subtype.ext
        show (g * h) • (w.1 : V) = g • h • (w.1 : V)
        rw [mul_smul] }
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have : Fintype W := Fintype.ofFinite W
  have hcardW : Nat.card W = p ^ Module.finrank (ZMod p) W := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hrank : 0 < Module.finrank (ZMod p) W := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, hvW⟩, fun h => hv (congrArg Subtype.val h)⟩
  have hcardα : Nat.card α = Nat.card W - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hp := (Fact.out : p.Prime)
  have hndvd : ¬ p ∣ Nat.card α := by
    rw [hcardα, hcardW]
    intro hd
    have h1 : p ∣ p ^ Module.finrank (ZMod p) W := dvd_pow_self p hrank.ne'
    have hpos : 1 ≤ p ^ Module.finrank (ZMod p) W := Nat.one_le_pow _ _ hp.pos
    have : p ∣ 1 := by
      have := Nat.dvd_sub h1 hd
      rwa [Nat.sub_sub_self hpos] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨w, hw⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card α hndvd
  refine ⟨w.1.1, fun h => w.2 (Subtype.ext h), fun g => ?_⟩
  have := hw g
  exact congrArg (fun x : α => (x.1 : V)) this

end OMA.X212w8B

theorem OMA.solution : type_of% @OMA.S_mo_464092.main := by
  intro p _ k _ _ G _ _ hG V _ _ _ _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpV : ∀ x : V, p • x = 0 := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  letI : Module (ZMod p) V := AddCommGroup.zmodModule hpV
  exact OMA.X212w8B.fix_of_zmod p G hG V v hv
