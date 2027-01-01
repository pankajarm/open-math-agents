import OMAStatements.S_mo_111620_c2
import Mathlib

open QuotientAddGroup

namespace PrimQuot

theorem char (p : ℕ) (A : Type) [AddCommGroup A] (G : AddSubgroup A)
    (hG : G ≤ AddCommGroup.primaryComponent A p) (x : A) :
    (x : A ⧸ G) ∈ AddCommGroup.primaryComponent (A ⧸ G) p ↔
      x ∈ AddCommGroup.primaryComponent A p := by
  simp only [AddCommGroup.mem_primaryComponent]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : p ^ k • x ∈ G := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hk
    obtain ⟨m, hm⟩ := (AddCommGroup.mem_primaryComponent).mp (hG hmem)
    exact ⟨m + k, by rw [pow_add, ← smul_smul, hm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← QuotientAddGroup.mk_nsmul, hk, QuotientAddGroup.mk_zero]⟩

noncomputable def iso (p : ℕ) (A : Type) [AddCommGroup A] (G : AddSubgroup A)
    (hG : G ≤ AddCommGroup.primaryComponent A p) :
    (AddCommGroup.primaryComponent A p ⧸
        G.addSubgroupOf (AddCommGroup.primaryComponent A p)) ≃+
      AddCommGroup.primaryComponent (A ⧸ G) p := by
  let P := AddCommGroup.primaryComponent A p
  let f : P →+ AddCommGroup.primaryComponent (A ⧸ G) p :=
    ((QuotientAddGroup.mk' G).comp P.subtype).codRestrict _
      (fun x => (char p A G hG x).mpr x.2)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨⟨x, (char p A G hG x).mp hy⟩, rfl⟩
  have hker : f.ker = G.addSubgroupOf P := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h
      have := congrArg Subtype.val h
      change ((x : A) : A ⧸ G) = 0 at this
      exact (QuotientAddGroup.eq_zero_iff _).mp this
    · intro h
      apply Subtype.ext
      change ((x : A) : A ⧸ G) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr h
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

end PrimQuot

theorem OMA.solution : type_of% @OMA.S_mo_111620_c2.main := by
  refine ⟨fun p _ A _ G hG => ⟨PrimQuot.char p A G hG, ⟨PrimQuot.iso p A G hG⟩⟩, ?_⟩
  intro p hp
  have hp1 : 1 < p := hp.out.one_lt
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [AddCommGroup.mem_primaryComponent, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨k, hk⟩
      rw [nsmul_eq_mul] at hk
      rcases mul_eq_zero.mp hk with h | h
      · exact absurd h (by positivity)
      · exact h
    · rintro rfl; exact ⟨0, by simp⟩
  · ext x
    simp only [AddCommGroup.mem_primaryComponent, AddSubgroup.mem_top, iff_true]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨1, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_one]
    exact ⟨y, by simp [mul_comm]⟩
  · intro h
    have h1 : ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (p : ℤ)) = 0 := by
      have : ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (p : ℤ)) ∈
          (⊤ : AddSubgroup (ℤ ⧸ AddSubgroup.zmultiples (p : ℤ))) := trivial
      rw [h] at this; exact this
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have : (p : ℤ) ∣ 1 := ⟨k, by rw [← hk]; ring⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega
