import OMAStatements.S_mo_454274
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D hfin hnt hSD hdiv
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hn : Nat.card S ≠ 0 := Nat.card_pos.ne'
  obtain ⟨d', hd'D, hd'⟩ := hdiv s.val (hSD s.prop) (Nat.card S) hn
  have hkill : ∀ a : H, a ∈ S → Nat.card S • a = 0 := by
    intro a ha
    have h := card_nsmul_eq_zero' (G := S) (x := ⟨a, ha⟩)
    have h2 := congrArg Subtype.val h
    rw [AddSubgroup.coe_nsmul] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hs
    rw [← hr s, ← hd', map_nsmul, card_nsmul_eq_zero']
  · rintro ⟨K, hinf, hsup⟩
    have hmem : d' ∈ S ⊔ K := by rw [hsup]; exact AddSubgroup.mem_top _
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hmem
    have hsK : s.val ∈ K := by
      rw [← hd', ← hab, nsmul_add, hkill a ha, zero_add]
      exact K.nsmul_mem hb _
    have : s.val ∈ S ⊓ K := ⟨s.prop, hsK⟩
    rw [hinf] at this
    apply hs
    exact Subtype.ext ((AddSubgroup.mem_bot).mp this)
