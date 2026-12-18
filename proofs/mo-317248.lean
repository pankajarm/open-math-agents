import OMAStatements.S_mo_317248

theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc
    rintro ⟨⟨l, m⟩, hlm⟩
    obtain ⟨x, hx, hxu⟩ := ha l
    obtain ⟨y, hy, hyu⟩ := hb m
    have huv : u x = v y := hc _ _ (by rw [← hu, ← hv, hx, hy]; exact hlm)
    refine ⟨⟨(x, y), huv⟩, ?_, ?_⟩
    · apply Subtype.ext
      show (a x, b y) = (l, m)
      rw [hx, hy]
    · rintro ⟨⟨x', y'⟩, h'⟩ hp
      have h1 : a x' = l := congrArg (fun p => p.val.1) hp
      have h2 : b y' = m := congrArg (fun p => p.val.2) hp
      apply Subtype.ext
      show (x', y') = (x, y)
      rw [hxu x' h1, hyu y' h2]
  · intro A B C u v
    constructor
    · intro hv x
      obtain ⟨y, hy, hyu⟩ := hv (u x)
      refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
      rintro ⟨⟨x', y'⟩, h'⟩ hp
      have hx' : x' = x := hp
      subst hx'
      have : y' = y := hyu y' h'.symm
      subst this
      rfl
    · intro hu y
      obtain ⟨x, hx, hxu⟩ := hu (v y)
      refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
      rintro ⟨⟨x', y'⟩, h'⟩ hp
      have hy' : y' = y := hp
      subst hy'
      have : x' = x := hxu x' h'
      subst this
      rfl
  · intro G I mul e hr hl ρ σ
    constructor
    · rintro ⟨f, hfe, hfm, hfρ⟩
      have hf : ∀ x, f x = x := fun x => by
        have := hfm e x
        rw [hl, hfe, hl] at this
        exact this
      funext i
      have := hfρ i e
      rw [hr, hf, hf, hr] at this
      exact this
    · rintro rfl
      exact ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
