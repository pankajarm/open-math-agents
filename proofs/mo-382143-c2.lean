import OMAStatements.S_mo_382143_c2

theorem OMA.solution : type_of% @OMA.S_mo_382143_c2.main := by
  intro p P G M I _ _ _ b s loop m hs
  have twist (L : P) (n : ℤ) (e : p • L = b n) :
      (p : ℤ) ∣ n ∧ p • (L - b (s L)) = 0 := by
    have en := congrArg s e
    rw [map_nsmul,hs] at en
    refine ⟨⟨s L,by rw [← en,nsmul_eq_mul]⟩,?_⟩
    rw [smul_sub,← map_nsmul,en,e,sub_self]
  refine ⟨twist,?_⟩
  rintro gen rel cop exp ⟨κ⟩
  have uniq (χ : G →* M) : χ = 1 := by
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨i,rfl⟩
    change χ (loop i) = 1
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes (cop i)
      (orderOf_dvd_iff_pow_eq_one.mpr (exp _))
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,rel,map_one]))
  have van (L : P) (h : p • L = 0) : L = 0 := by
    have e : (⟨L,h⟩ : {x : P // p • x = 0}) = ⟨0,smul_zero _⟩ :=
      κ.injective ((uniq _).trans (uniq _).symm)
    exact congrArg Subtype.val e
  have relative (x : P ⧸ b.range) (hx : p • x = 0) : x = 0 := by
    obtain ⟨L,rfl⟩ := QuotientAddGroup.mk_surjective x
    change p • (QuotientAddGroup.mk' b.range) L = 0 at hx
    rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨n,hn⟩ := hx
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨s L,(sub_eq_zero.mp (van _ (twist L n hn.symm).2)).symm⟩
  refine ⟨relative,?_⟩
  intro Y sp x hx y hy _
  exact (relative x hx).trans (relative y hy).symm
