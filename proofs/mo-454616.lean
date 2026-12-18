import OMAStatements.S_mo_454616
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  classical
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare
    havoid hp hinj hpow hker hinc hforget htors
  let e : Nat → Nat → V := fun n j =>
    if h : ∃ x, mul n x = lattice j then h.choose else lattice 0
  obtain ⟨v, hv⟩ := havoid e
  obtain ⟨k, hk⟩ := hp v
  have hfd : forget (flat (cexp k)) = exp v := by rw [hforget, hinc, hk]
  have h1 : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n hn
    rw [hfd, hpow] at hn
    obtain ⟨j, hj⟩ := hker _ hn
    have hex : ∃ x, mul n x = lattice j := ⟨v, hj⟩
    apply hv n j
    have hej : e n j = hex.choose := dif_pos hex
    rw [hej]
    apply hinj n
    rw [hex.choose_spec, hj]
  refine ⟨cexp k, h1, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := htors a
  rw [ha] at hn
  exact h1 n hn
