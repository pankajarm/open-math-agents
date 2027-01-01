import OMAStatements.S_mo_361116_c2
open OMA.S_mo_361116_c2 LinearMap Module

theorem OMA.solution : type_of% @OMA.S_mo_361116_c2.main := by
  classical
  intro d C _ _ i j δ hi hj hδ hex
  have inj (n : ℕ) : Function.Injective (i n) := by
    intro f g h
    funext x
    have eq := congrFun h x.val
    have hx : x.val.val.2.1.val = 0 := x.property
    rwa [hi,hi,dif_pos hx,dif_pos hx] at eq
  have sur : range j = ⊤ := by
    rw [← hδ, ker_eq_top, ← range_eq_bot, hex, ker_eq_bot]
    exact inj _
  have rank : finrank ℚ C = Fintype.card {x : Terms d // ¬ noC3 x} := by
    have eq := j.finrank_range_add_finrank_ker
    rw [sur, finrank_top, hj, finrank_range_of_inj (inj d), finrank_pi, finrank_pi] at eq
    rw [Fintype.card_subtype_compl]
    omega
  refine ⟨range_eq_top.mp sur,by rw [Nat.card_eq_fintype_card,rank],?_⟩
  rw [rank, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨⟨a,b,k,p⟩,he⟩,hn⟩⟩
    change b.val ≠ 0 at hn
    change 4*a.val + 6*b.val + 4*k.val = d at he
    omega
  intro h
  have mk (a b : ℕ) (hb : b ≠ 0) (he : 4*a + 6*b = d) :
      Nonempty {x : Terms d // ¬ noC3 x} := by
    let z : Fin (d+1) := ⟨0, Nat.succ_pos _⟩
    refine ⟨⟨⟨⟨⟨a,by omega⟩,⟨b,by omega⟩,z,default⟩,?_⟩,hb⟩⟩
    change 4*a + 6*b + 4*0 = d
    exact he
  by_cases hm : d % 4 = 2
  · exact mk ((d-6)/4) 1 (by decide) (by omega)
  exact mk ((d-12)/4) 2 (by decide) (by omega)
