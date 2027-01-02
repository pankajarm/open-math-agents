import OMAStatements.S_mo_362613_c2

open OMA.S_mo_362613_c2

theorem OMA.solution : type_of% @OMA.S_mo_362613_c2.main := by
  intro G F K _ _ _ i s χ c _ hc hTate
  have lift : ∀ n x y, period i s χ c n x y → y ≠ 0 →
      ∃ a : K, ∀ g, s g a + i (c g) = a := by
    intro n x y p hy
    obtain rfl := hTate n y (fun g => (p g).2) hy
    refine ⟨x / y, fun g => ?_⟩
    obtain ⟨hx, hey⟩ := p g
    simp only [zpow_zero, one_mul] at hx hey
    rw [hey] at hx
    rw [map_div₀, hey]
    conv_rhs => rw [← hx]
    rw [add_div, mul_div_cancel_right₀ _ hy]
  have crit : ht i s χ c ↔ ∃ a : K, ∀ g, s g a + i (c g) = a := by
    constructor
    · rintro ⟨n,m,x,y,z,w,h,k,d⟩
      by_cases hy : y = 0
      · apply lift _ _ _ k
        intro hw
        exact d (by rw [hy, hw]; ring)
      · exact lift _ _ _ h hy
    · rintro ⟨a,ha⟩
      refine ⟨0,0,1,0,a,1,?_,?_,?_⟩
      · intro g
        simp
      · intro g
        simp [ha]
      · simp
  refine ⟨⟨?_,?_⟩,crit,?_⟩
  · have hz := hc 1 1
    simp only [one_mul] at hz
    have h0 : c 1 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    intro v
    simp [act, h0]
  · intro g h v
    simp only [act, hc, add_mul]
    congr 1
    ring
  · intro l T b a _ hn trans inv h
    rw [crit]
    constructor
    · rintro ⟨z,hz⟩
      let w := z - a
      have he (g : G) : s g w + i (b * l g) = w := by
        dsimp [w]
        rw [map_sub]
        calc
          _ = (s g z + i (c g)) - (s g a + i (c g)) + i (b * l g) := by ring
          _ = _ := by rw [hz, h]; ring
      have hw (g : G) (hg : l g = 0) : s g w = w := by simpa [hg] using he g
      obtain ⟨g,hg⟩ := hn
      have ht := congrArg T (he g)
      rw [trans, inv w hw] at ht
      exact (mul_eq_zero.mp (add_left_cancel (ht.trans (add_zero _).symm))).resolve_right hg
    · rintro rfl
      exact ⟨a, fun g => by simpa using h g⟩
