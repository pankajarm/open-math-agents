import OMAStatements.S_mo_401279_c2
open Matrix OMA.S_mo_401279_c2

theorem OMA.solution : type_of% @OMA.S_mo_401279_c2.main := by
  intro Γ ι _ _ _ ne ρ dense H hi
  let I : Matrix ι ι ℤ := 1
  let u : symplecticGroup ι ℤ := ⟨fromBlocks I I 0 I, by
    simp [SymplecticGroup.fromBlocks_mem_iff, I]⟩
  let v : symplecticGroup ι ℤ := ⟨fromBlocks I 0 I I, by
    simp [SymplecticGroup.fromBlocks_mem_iff, I]⟩
  have up (r : ℕ) : (u ^ r).val = fromBlocks I ((r : ℤ) • I) 0 I := by
    induction r with
    | zero => simp [I, fromBlocks_one]
    | succ r ih =>
      rw [pow_succ, Submonoid.coe_mul, ih]
      simp [u,fromBlocks_multiply,I, add_smul, add_comm]
  have lo (r : ℕ) : (v ^ r).val = fromBlocks I 0 ((r : ℤ) • I) I := by
    induction r with
    | zero => simp [I, fromBlocks_one]
    | succ r ih =>
      rw [pow_succ, Submonoid.coe_mul, ih]
      simp [v,fromBlocks_multiply,I, add_smul, add_comm]
  let n := H.index ^ 2 + 1
  let π : symplecticGroup ι ℤ →* symplecticGroup ι (ZMod n) := reduce n
  have hn : NeZero n := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨x,hx⟩ := dense _ π u
  obtain ⟨y,hy⟩ := dense _ π v
  obtain ⟨r,hr,hr',hrx⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero x
  obtain ⟨s,hs,hs',hsy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero y
  refine ⟨_,hrx,_,hsy,?_⟩
  change π (ρ (x^r)) * π (ρ (y^s)) ≠ π (ρ (y^s)) * π (ρ (x^r))
  rw [map_pow,map_pow,map_pow,map_pow,hx,hy,← map_pow,← map_pow,← map_mul,← map_mul]
  intro eq
  obtain ⟨i⟩ := ne
  have ent := congrArg (fun A : symplecticGroup ι (ZMod n) =>
    A.val (Sum.inl i) (Sum.inl i)) eq
  change ((u^r*v^s).val (Sum.inl i) (Sum.inl i) : ZMod n) =
    ((v^s*u^r).val (Sum.inl i) (Sum.inl i) : ZMod n) at ent
  simp only [Submonoid.coe_mul, up,lo,I,fromBlocks_multiply,fromBlocks_apply₁₁, smul_mul_assoc,mul_smul_comm,Matrix.mul_one,Matrix.zero_mul,add_zero,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at ent
  simp at ent
  have hd : n ∣ r*s := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [Nat.cast_mul,mul_comm] using ent
  have lt : r*s < n := Nat.lt_succ_of_le (by rw [sq]; exact Nat.mul_le_mul hr' hs')
  exact (not_le.mpr lt) (Nat.le_of_dvd (Nat.mul_pos hr hs) hd)
