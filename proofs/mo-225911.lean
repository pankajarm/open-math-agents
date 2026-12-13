import OMAStatements.S_mo_225911
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_225911

theorem OMA.x217w3_prod225911 {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (T : Finset W) (hS : IsIndepSet G S) (hT : IsIndepSet H T) :
    IsIndepSet (strongProd G H) (S ×ˢ T) ∧ (S ×ˢ T).card = S.card * T.card := by
  refine ⟨?_, Finset.card_product _ _⟩
  rintro ⟨s, t⟩ hp ⟨s', t'⟩ hq ⟨hne, h1, h2⟩
  rw [Finset.mem_product] at hp hq
  have e1 : s = s' := h1.resolve_right (hS s hp.1 s' hq.1)
  have e2 : t = t' := h2.resolve_right (hT t hp.2 t' hq.2)
  exact hne (Prod.ext e1 e2)

theorem OMA.x217w3_bdd225911 {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨S, -, rfl⟩
  exact Finset.card_le_univ S

theorem OMA.x217w3_mem225911 {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsIndepSet G S ∧ S.card = indepNum G := by
  have hne : ({k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k}).Nonempty :=
    ⟨0, ∅, fun u hu => absurd hu (Finset.notMem_empty u), rfl⟩
  exact Nat.sSup_mem hne (OMA.x217w3_bdd225911 G)

theorem OMA.solution : type_of% @OMA.S_mo_225911.main := by
  intro V W _ _ G H
  refine ⟨fun S T hS hT => OMA.x217w3_prod225911 G H S T hS hT, ?_⟩
  obtain ⟨S, hS, hSc⟩ := OMA.x217w3_mem225911 G
  obtain ⟨T, hT, hTc⟩ := OMA.x217w3_mem225911 H
  obtain ⟨hP, hPc⟩ := OMA.x217w3_prod225911 G H S T hS hT
  rw [← hSc, ← hTc, ← hPc]
  exact le_csSup (OMA.x217w3_bdd225911 (strongProd G H)) ⟨S ×ˢ T, hP, rfl⟩
