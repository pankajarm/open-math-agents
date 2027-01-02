import OMAStatements.S_mo_151260_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_151260_c2

theorem OMA.solution : type_of% @OMA.S_mo_151260_c2.main := by
  intro G _ _ g
  constructor
  · constructor
    · intro h B hb hg x
      have diff {a b} (ha : B a) (hz : B b) : B (a*b⁻¹) :=
        (hb.2 _).mp ⟨a,b,ha,hz,rfl⟩
      have unit : B 1 := by simpa using diff hg hg
      have adj {a} (ha : B a) : B a⁻¹ := by simpa using diff unit ha
      induction h x with
      | empty => exact unit
      | letter => exact hg
      | join _ _ ha hb => simpa using diff ha (adj hb)
      | adjoint _ ha => exact adj ha
    · intro h
      apply h (Word g) _ Word.letter
      refine ⟨⟨1,Word.empty⟩,?_⟩
      intro x
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        exact ha.join hb.adjoint
      · intro hx
        exact ⟨x,1,hx,Word.empty,by simp⟩
  · constructor
    · intro h x
      induction h x with
      | empty => exact ⟨0,zpow_zero g⟩
      | letter => exact ⟨1,zpow_one g⟩
      | join _ _ ha hb =>
        obtain ⟨m,rfl⟩ := ha
        obtain ⟨n,rfl⟩ := hb
        exact ⟨m+n,zpow_add g m n⟩
      | adjoint _ ha =>
        obtain ⟨m,rfl⟩ := ha
        exact ⟨-m,zpow_neg g m⟩
    · intro h x
      have hn (n : ℕ) : Word g (g^n) := by
        induction n with
        | zero => rw [pow_zero]; exact Word.empty
        | succ n ih => rw [pow_succ]; exact ih.join Word.letter
      obtain ⟨n,rfl⟩ := h x
      cases n with
      | ofNat n => simpa using hn n
      | negSucc n => rw [zpow_negSucc]; exact (hn _).adjoint
