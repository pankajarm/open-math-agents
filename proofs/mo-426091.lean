import OMAStatements.S_mo_426091

open OMA.S_mo_426091

private noncomputable def mkLatticeOps {K : Type} [CommRing K] (r : FieldOrder K) :
    LatticeOps r := by
  classical
  refine
    { meet := fun a b => if r.lt a b then a else b
      join := fun a b => if r.lt a b then b else a
      isMeet := ?_
      isJoin := ?_ }
  · intro a b z
    simp only [FieldOrder.le]
    split_ifs with h
    · constructor
      · intro hza
        refine ⟨hza, fun hbz => hza (r.trans h hbz)⟩
      · exact fun ⟨hza, _⟩ => hza
    · constructor
      · intro hzb
        refine ⟨fun haz => ?_, hzb⟩
        by_cases hba : r.lt b a
        · exact hzb (r.trans hba haz)
        · have hab : a = b := r.tight h hba
          subst hab
          exact hzb haz
      · exact fun ⟨_, hzb⟩ => hzb
  · intro a b z
    simp only [FieldOrder.le]
    split_ifs with h
    · constructor
      · intro hzb
        refine ⟨fun hza => hzb (r.trans hza h), hzb⟩
      · exact fun ⟨_, hzb⟩ => hzb
    · constructor
      · intro hza
        refine ⟨hza, fun hzb => ?_⟩
        by_cases hba : r.lt b a
        · exact hza (r.trans hzb hba)
        · have hab : a = b := r.tight h hba
          subst hab
          exact hza hzb
      · exact fun ⟨hza, _⟩ => hza

private noncomputable def ratFieldOrder : FieldOrder ℚ where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  cotrans := fun h x => by
    rcases lt_or_ge _ x with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (lt_of_le_of_lt h1 h)
  tight := fun h1 h2 => le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  zero_lt_one := zero_lt_one
  add_pos := add_pos
  mul_pos := mul_pos
  inverse := fun a ha =>
    ⟨a⁻¹, mul_inv_cancel₀ (by rcases ha with h | h <;> linarith)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  rintro ⟨h1, _⟩
  obtain ⟨s, _, _, hno⟩ := h1 ℚ ratFieldOrder ⟨mkLatticeOps ratFieldOrder⟩
  exact hno ⟨mkLatticeOps s⟩
