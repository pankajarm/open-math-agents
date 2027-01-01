import OMAStatements.S_mo_345722_c2
import Mathlib

namespace W3_345722

/-- A simple `p`-group is commutative. -/
lemma comm_of_simple_pgroup {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hs : IsSimpleGroup G) (hG : IsPGroup p G) (a b : G) : a * b = b * a := by
  have hnt : Nontrivial G := hs.toNontrivial
  have hc := hG.center_nontrivial
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact absurd h ((Subgroup.nontrivial_iff_ne_bot _).1 hc)
  · have hb : b ∈ Subgroup.center G := by rw [h]; exact Subgroup.mem_top b
    exact (Subgroup.mem_center_iff.1 hb a)

end W3_345722

open W3_345722 in
theorem OMA.solution : type_of% @OMA.S_mo_345722_c2.main := by
  intro G _ _ p _ hs hna hdvd P
  obtain ⟨a, b, hab⟩ := hna
  have hN : Subgroup.normalizer (P : Set G) ≠ ⊤ := by
    intro htop
    have hnorm : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.1 htop
    rcases hs.eq_bot_or_eq_top_of_normal _ hnorm with h | h
    · exact P.ne_bot_of_dvd_card hdvd h
    · have hpg : IsPGroup p G := by
        have := P.isPGroup'
        rw [h] at this
        exact fun g => by
          obtain ⟨k, hk⟩ := this ⟨g, Subgroup.mem_top g⟩
          exact ⟨k, by simpa using congrArg Subtype.val hk⟩
      exact hab (comm_of_simple_pgroup hs hpg a b)
  have hstab : MulAction.stabilizer G P = Subgroup.normalizer (P : Set G) :=
    Sylow.stabilizer_eq_normalizer P
  have hnt : Nontrivial (Sylow p G) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hN (Subgroup.normalizer_eq_top_iff.2 (Sylow.normal_of_subsingleton P))
  have hfaith : ∀ g : G, (∀ Q : Sylow p G, g • Q = Q) → g = 1 := by
    intro g hg
    let K := (MulAction.toPermHom G (Sylow p G)).ker
    have hK : g ∈ K := by
      rw [MonoidHom.mem_ker]; ext Q : 1; exact hg Q
    rcases hs.eq_bot_or_eq_top_of_normal K inferInstance with h | h
    · rw [h] at hK; exact hK
    · exfalso; apply hN
      rw [← hstab, eq_top_iff]
      intro x _
      have hx : x ∈ K := by rw [h]; exact Subgroup.mem_top x
      rw [MulAction.mem_stabilizer_iff]
      have := DFunLike.congr_fun (MonoidHom.mem_ker.1 hx) P
      simpa using this
  refine ⟨hnt, hN, hfaith, ?_⟩
  rw [← hstab]
  exact MulAction.isCoatom_stabilizer_iff_preprimitive (G := G) P
