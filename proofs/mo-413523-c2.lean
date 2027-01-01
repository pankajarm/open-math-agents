import OMAStatements.S_mo_413523_c2
open OMA.S_mo_413523_c2

namespace HornCalculation

private lemma endpoints {n k d i j : ℕ} {F : Fin (d+1) → Set ℕ}
    (h : Generated n k d i j F) : ∀ t, i ∈ F t ∧ j ∈ F t := by
  induction h with
  | face h _ _ => exact fun t => ⟨(h.1 t).1, (h.1 t).2.1⟩
  | join _ _ _ _ ih ig =>
    exact fun t => ⟨Or.inl (ih t).1, Or.inr (ig t).2⟩

end HornCalculation

theorem OMA.solution : type_of% @OMA.S_mo_413523_c2.main := by
  intro n k d hk hkn F hf
  constructor
  · intro h
    cases h with
    | face _ _ ha =>
      obtain ⟨a, han, hak, hnot⟩ := ha
      have haz : a ≠ 0 := fun e => hnot (e.symm ▸ (hf.1 (Fin.last d)).1)
      have hne : a ≠ n := fun e => hnot (e.symm ▸ (hf.1 (Fin.last d)).2.1)
      exact Or.inr ⟨a, by omega, by omega, hak, hnot⟩
    | @join _ p _ _ _ hi hj hl _ =>
      exact Or.inl ⟨p, hi, hj, Or.inl (HornCalculation.endpoints hl 0).2⟩
  · rintro (⟨p, hp, hpn, hpm⟩ | ⟨a, _, han, hak, hnot⟩)
    · have hall : ∀ t, p ∈ F t := fun t => hf.2 0 t (Fin.zero_le t) hpm
      let L := fun t => {x ∈ F t | x ≤ p}
      let R := fun t => {x ∈ F t | p ≤ x}
      have hl : Flag 0 p L := by
        constructor
        · intro t
          exact ⟨⟨(hf.1 t).1, hp.le⟩, ⟨hall t, le_rfl⟩,
            fun a ha => ⟨Nat.zero_le a, ha.2⟩⟩
        · exact fun s t h _ ha => ⟨hf.2 s t h ha.1, ha.2⟩
      have hr : Flag p n R := by
        constructor
        · intro t
          exact ⟨⟨hall t, le_rfl⟩, ⟨(hf.1 t).2.1, hpn.le⟩,
            fun a ha => ⟨ha.2, ((hf.1 t).2.2 a ha.1).2⟩⟩
        · exact fun s t h _ ha => ⟨hf.2 s t h ha.1, ha.2⟩
      have heq : F = fun t => L t ∪ R t := by
        funext t
        apply Set.ext
        intro x
        constructor
        · intro hx
          exact (le_total x p).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
        · exact fun h => h.elim (fun l => l.1) (fun r => r.1)
      rw [heq]
      exact .join hp hpn
        (.face hl hpn.le ⟨n, le_rfl, ne_of_gt hkn, fun h => (not_le_of_gt hpn) h.2⟩)
        (.face hr le_rfl ⟨0, Nat.zero_le _, ne_of_lt hk, fun h => (not_le_of_gt hp) h.2⟩)
    · exact .face hf le_rfl ⟨a, han.le, hak, hnot⟩
