import OMAStatements.S_mo_392893_c2

open OMA.S_mo_392893_c2

theorem OMA.solution : type_of% @OMA.S_mo_392893_c2.main := by
  intro V _ _ B sym nd
  have own (v : V) : latticeForm B v v 0 := ⟨⟨1,one_smul _ _⟩,map_zero _⟩
  have pair {v x y a b} (h : latticeForm B v x y) (g : latticeForm B v a b) :
      B x b + B y a = 0 := by
    rcases h with ⟨⟨c,rfl⟩,hy⟩
    rcases g with ⟨⟨d,rfl⟩,hb⟩
    simp [map_smul, sym y v, hy, hb]
  constructor
  · intro L
    constructor
    · rintro ⟨dual,stable,v,w,hv,hw,pole⟩
      have iso := (dual _ _).1 hw _ _ (stable _ _ hw)
      have ww := (dual _ _).1 hw _ _ hw
      rw [sym w v] at ww
      have vw : B v w = 0 := by linear_combination ww / 2
      have sub (x y) (h : L x y) : latticeForm B v x y := by
        obtain ⟨c,rfl⟩ := pole x y h
        refine ⟨⟨c,rfl⟩, ?_⟩
        have a := (dual _ _).1 hw _ _ h
        simpa [map_smul, sym w v, vw] using a
      refine ⟨v,hv,by simpa using iso, ?_⟩
      funext x y
      exact propext ⟨sub _ _, fun h => (dual x y).2 fun a b g => pair h (sub a b g)⟩
    · rintro ⟨v,hv,iso,rfl⟩
      refine ⟨?_, ?_, v,0,hv,own _, fun _ _ h => h.1⟩
      · intro x y
        refine ⟨fun h a b g => pair h g, ?_⟩
        intro h
        have hy : B v y = 0 := by simpa [sym y v] using h _ _ (own v)
        have nz : ∃ u, B v u ≠ 0 := by
          by_contra! e
          exact hv (nd v e)
        obtain ⟨u,hu⟩ := nz
        let c := B x u / B v u
        refine ⟨⟨c, sub_eq_zero.mp (nd _ ?_)⟩,hy⟩
        intro z
        have orth : latticeForm B v 0 (B v z • u - B v u • z) :=
          ⟨⟨0,zero_smul _ _⟩, by simp [mul_comm]⟩
        have e := h _ _ orth
        simp only [map_sub, map_smul, smul_eq_mul, map_zero, add_zero] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,c]
        field_simp
        <;> linear_combination e
      · rintro _ y ⟨⟨c,rfl⟩,_⟩
        exact ⟨⟨0, zero_smul _ _⟩, by simp [iso]⟩
  · intro v w hv hw
    constructor
    · intro e
      obtain ⟨c,hc⟩ := (show latticeForm B v w 0 by rw [e]; exact own w).1
      exact ⟨c,fun h => hw (by rw [← hc,h,zero_smul]),hc⟩
    · rintro ⟨c,hc,rfl⟩
      funext x y
      apply propext
      have lin : line v x ↔ line (c • v) x := by
        constructor
        · rintro ⟨d,rfl⟩
          exact ⟨d/c, by rw [smul_smul,div_mul_cancel₀ _ hc]⟩
        · rintro ⟨d,rfl⟩
          exact ⟨d*c, (smul_smul d c v).symm⟩
      simp [latticeForm, ← lin, hc]
