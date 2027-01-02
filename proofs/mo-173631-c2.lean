import OMAStatements.S_mo_173631_c2
open OMA.S_mo_173631_c2

theorem OMA.solution : type_of% @OMA.S_mo_173631_c2.main := by
  have group (x y : ℝ) (hx : Deg x) (hy : Deg y) : Deg (x+y) ∧ Deg (-x) := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    refine ⟨⟨a*b, mul_pos ha hb, ?_⟩, ⟨a⁻¹, inv_pos.mpr ha, ?_⟩⟩
    · rw [Rat.cast_mul, Real.log_mul ha'.ne' hb'.ne']
    · rw [Rat.cast_inv, Real.log_inv]
  refine ⟨group, ?_, ?_, ?_⟩
  · intro x y _ _
    constructor
    · intro a t
      unfold L
      rw [show t-x-y = t-(x+y) by ring, show t-y-x = t-(x+y) by ring]
      ring
    · unfold c
      rw [add_comm y x]
      split
      · rename_i h
        rw [show y = -x by linarith]
        ring
      · ring
  · intro x y z _ _ _
    constructor
    · ring
    · unfold c
      rw [show y+z+x = x+y+z by ring, show z+x+y = x+y+z by ring]
      split
      · rename_i h
        rw [show z = -(x+y) by linarith]
        ring
      · ring
  · rintro ⟨f,h⟩
    let t := Real.log 2
    have ht : Deg t := ⟨2, by norm_num, by norm_num [t]⟩
    have h2 := (group t t ht ht).1
    have eq (u : ℝ) (hu : Deg u) : (u^3-u)/12 = (u+u)*f 0 := by
      simpa [c] using h u (-u) hu (group u u hu hu).2
    have hp : 0 < t := Real.log_pos (by norm_num)
    have hn : 0 < t^3 := pow_pos hp _
    linarith only [eq t ht, eq (t+t) h2, hn]
