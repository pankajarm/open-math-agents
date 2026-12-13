import OMAStatements.S_mo_353999
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_353999.main := by
  intro A B C _ _ _ φ ψ
  have h1 : ((ψ.comp φ).ker.map φ).addSubgroupOf ψ.ker ≤
      (φ.range.addSubgroupOf ψ.ker) := by
    intro x hx
    rw [AddSubgroup.mem_addSubgroupOf] at hx ⊢
    obtain ⟨a, _, ha⟩ := hx
    exact ⟨a, ha⟩
  let g1 : ψ.ker →+ B ⧸ φ.range := (QuotientAddGroup.mk' φ.range).comp ψ.ker.subtype
  have hg1 : ((ψ.comp φ).ker.map φ).addSubgroupOf ψ.ker ≤ g1.ker := by
    intro x hx
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, _, ha⟩ := hx
    rw [AddMonoidHom.mem_ker]
    simp only [g1, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨a, ha⟩
  let f1 := QuotientAddGroup.lift _ g1 hg1
  let g2 : B →+ C ⧸ (ψ.comp φ).range := (QuotientAddGroup.mk' _).comp ψ
  have hg2 : φ.range ≤ g2.ker := by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker]
    simp only [g2, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  let f2 := QuotientAddGroup.lift _ g2 hg2
  have hg3 : (ψ.comp φ).range ≤ (QuotientAddGroup.mk' ψ.range).ker := by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨φ a, rfl⟩
  let f3 := QuotientAddGroup.lift _ (QuotientAddGroup.mk' ψ.range) hg3
  refine ⟨f1, f2, f3, fun b => rfl, fun b => rfl, fun c => rfl, ?_, ?_, ?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddMonoidHom.mem_ker] at hx
      change (QuotientAddGroup.mk b.1 : B ⧸ φ.range) = 0 at hx
      rw [QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨a, ha⟩ := hx
      rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      refine ⟨a, ?_, ha⟩
      change ψ (φ a) = 0
      rw [ha]
      exact b.2
  · ext x
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      change _ ↔ (QuotientAddGroup.mk (ψ b) : C ⧸ (ψ.comp φ).range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H b' =>
          change (QuotientAddGroup.mk b'.1 : B ⧸ φ.range) = QuotientAddGroup.mk b at hy
          rw [QuotientAddGroup.eq] at hy
          obtain ⟨a, ha⟩ := hy
          refine ⟨a, ?_⟩
          have hb' : ψ b'.1 = 0 := b'.2
          simp only [AddMonoidHom.comp_apply, ha, map_add, map_neg, hb']
          simp
      · rintro ⟨a, ha⟩
        refine ⟨QuotientAddGroup.mk ⟨b - φ a, ?_⟩, ?_⟩
        · rw [AddMonoidHom.mem_ker, map_sub, ← AddMonoidHom.comp_apply, ha, sub_self]
        · change (QuotientAddGroup.mk (b - φ a) : B ⧸ φ.range) = QuotientAddGroup.mk b
          rw [QuotientAddGroup.eq]
          exact ⟨a, by simp⟩
  · ext x
    induction x using QuotientAddGroup.induction_on with
    | H c =>
      rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      change _ ↔ (QuotientAddGroup.mk c : C ⧸ ψ.range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H b =>
          change (QuotientAddGroup.mk (ψ b) : C ⧸ (ψ.comp φ).range) = QuotientAddGroup.mk c at hy
          rw [QuotientAddGroup.eq] at hy
          obtain ⟨a, ha⟩ := hy
          refine ⟨b + φ a, ?_⟩
          rw [map_add, ← AddMonoidHom.comp_apply, ha]
          abel
      · rintro ⟨b, rfl⟩
        exact ⟨QuotientAddGroup.mk b, rfl⟩
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | H c => exact ⟨QuotientAddGroup.mk c, rfl⟩
