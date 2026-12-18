import OMAStatements.S_mo_337320

open OMA.S_mo_337320 in
theorem W40_alt_key (c b r : Nat → Nat) (h : cellular c b r) :
    ∀ n, alt b n + (r (n+1) : Int) = alt c n := by
  intro n
  induction n with
  | zero =>
    have h0 := h.2 0
    have h1 := h.1
    show (b 0 : Int) + (r (0+1) : Int) = (c 0 : Int)
    omega
  | succ n ih =>
    have h0 := h.2 (n+1)
    show (b (n+1) : Int) - alt b n + (r (n+1+1) : Int) = (c (n+1) : Int) - alt c n
    omega

open OMA.S_mo_337320 in
theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  have part1 : ∀ (c b b' r r' : Nat → Nat), cellular c b r → cellular c b' r' →
      ∀ i, alt b (i+1) + alt b' i ≤ (c (i+1) : Int) := by
    intro c b b' r r' hb hb' i
    have h1 := W40_alt_key c b r hb (i+1)
    have h2 := W40_alt_key c b' r' hb' i
    have h3 : alt c (i+1) = (c (i+1) : Int) - alt c i := rfl
    omega
  refine ⟨part1, ?_⟩
  intro c b₂ b₃ r₂ r₃ h₂ h₃ e0 e1 e2 e3 f0 f1 f2 f3
  have key : alt b₃ 3 + alt b₂ 2 ≤ (c 3 : Int) := part1 c b₃ b₂ r₃ r₂ h₃ h₂ 2
  have ea : alt b₃ 3 = (b₃ 3 : Int) - ((b₃ 2 : Int) - ((b₃ 1 : Int) - (b₃ 0 : Int))) := rfl
  have eb : alt b₂ 2 = (b₂ 2 : Int) - ((b₂ 1 : Int) - (b₂ 0 : Int)) := rfl
  omega
