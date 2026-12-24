import OMAStatements.S_mo_240204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240204.main := by
  intro I K V _ _ _ _ q k X P M hq
  have key : OMA.S_mo_240204.Relations q k X P M ↔
        (∀ i, k i = 1 ∨ k i = -1) ∧ (∀ b i n v, X b i n v = 0) ∧
        ∀ i n v, P i n v = (if n = 0 then k i • v else 0) ∧
          M i n v = (if n = 0 then k i • v else 0) := by
    constructor
    · rintro ⟨hk, h0, hhalf, hw, hc⟩
      have hX : ∀ b i n v, X b i n v = 0 := by
        intro b i n v
        have h := hw i n v
        have hne : q i ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (hq i)
        have aux : ∀ x : V, q i ^ 2 • (k i • x) = k i • x → x = 0 := by
          intro x hx
          have : (q i ^ 2 - 1) • (k i • x) = 0 := by rw [sub_smul, one_smul, hx, sub_self]
          rcases smul_eq_zero.mp this with h | h
          · exact absurd h hne
          · exact (smul_eq_zero.mp h).resolve_left (hk i)
        cases b
        · exact aux _ h.2
        · exact aux _ h.1.symm
      have hPM : ∀ i n v, P i n v = M i n v := by
        intro i n v
        have h := hc i n 0 v
        simp only [hX, sub_self, smul_zero, add_zero] at h
        exact sub_eq_zero.mp h.symm
      have hk1 : ∀ i, k i = 1 ∨ k i = -1 := by
        intro i
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have h := hPM i 0 v
        rw [(h0 i v).1, (h0 i v).2] at h
        have : (k i - (k i)⁻¹) • v = 0 := by rw [sub_smul, h, sub_self]
        have h2 := sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
        have h3 : k i * k i = 1 := by
          nth_rewrite 2 [h2]
          exact mul_inv_cancel₀ (hk i)
        exact mul_self_eq_one_iff.mp h3
      refine ⟨hk1, hX, fun i n v => ?_⟩
      by_cases hn : n = 0
      · subst hn
        simp only [if_true]
        exact ⟨(h0 i v).1, by rw [← hPM]; exact (h0 i v).1⟩
      · simp only [if_neg hn]
        rcases lt_or_gt_of_ne hn with h | h
        · have := (hhalf i n v).1 h
          exact ⟨this, by rw [← hPM]; exact this⟩
        · have := (hhalf i n v).2 h
          exact ⟨by rw [hPM]; exact this, this⟩
    · rintro ⟨hk1, hX, hPM⟩
      have hk : ∀ i, k i ≠ 0 := by
        intro i
        rcases hk1 i with h | h <;> simp [h]
      have hinv : ∀ i, (k i)⁻¹ = k i := by
        intro i
        rcases hk1 i with h | h <;> simp [h, inv_neg]
      refine ⟨hk, ?_, ?_, ?_, ?_⟩
      · intro i v
        rw [(hPM i 0 v).1, (hPM i 0 v).2, hinv]
        simp
      · intro i n v
        constructor
        · intro h
          rw [(hPM i n v).1, if_neg (by omega)]
        · intro h
          rw [(hPM i n v).2, if_neg (by omega)]
      · intro i n v
        simp [hX]
      · intro i r s v
        rw [(hPM i _ v).1, (hPM i _ v).2]
        simp [hX]
  refine ⟨key, fun hR => ?_⟩
  obtain ⟨-, hX, hPM⟩ := key.mp hR
  constructor
  · intro hS
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨v, fun w => ?_⟩
    have := hS (Submodule.span K {v}) (by
      intro u hu i n
      rw [(hPM i n u).1, (hPM i n u).2]
      have : (if n = 0 then k i • u else 0) ∈ Submodule.span K {v} := by
        split
        · exact Submodule.smul_mem _ _ hu
        · exact zero_mem _
      exact ⟨this, this, fun b => by rw [hX]; exact zero_mem _⟩)
      ⟨v, Submodule.mem_span_singleton_self v, hv⟩ w
    exact Submodule.mem_span_singleton.mp this
  · rintro ⟨v, hv⟩ W _ ⟨u, hu, hu0⟩ w
    obtain ⟨a, ha⟩ := hv u
    obtain ⟨b, hb⟩ := hv w
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hu0 (by rw [← ha, zero_smul])
    have hvW : v ∈ W := by
      have := W.smul_mem a⁻¹ hu
      rwa [← ha, inv_smul_smul₀ ha0] at this
    rw [← hb]
    exact W.smul_mem _ hvW
