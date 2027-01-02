import OMAStatements.S_arxiv_2412_01974_c2

open OMA.S_arxiv_2412_01974_c2

private theorem collision {A : Type} (L : List A) (u : Nat → A) (h : ∀ n, u n ∈ L) :
    ∃ i j : Nat, i < j ∧ u i = u j := by
  induction L generalizing u with
  | nil => exact False.elim (List.not_mem_nil (h 0))
  | cons a L ih =>
    by_cases ha : ∃ i, u i = a
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ j, i < j ∧ u j = a
      · obtain ⟨j, hlt, hj⟩ := hb
        exact ⟨i, j, hlt, hi.trans hj.symm⟩
      · have ht (n : Nat) : u (i+1+n) ∈ L := by
          exact (List.mem_cons.mp (h _)).resolve_left fun e => hb ⟨i+1+n, by omega, e⟩
        obtain ⟨b, c, hbc, he⟩ := ih (fun n => u (i+1+n)) ht
        exact ⟨i+1+b, i+1+c, Nat.add_lt_add_left hbc _, he⟩
    · exact ih u fun n => (List.mem_cons.mp (h n)).resolve_left fun e => ha ⟨n, e⟩

private theorem again {A : Type} (F : A → A) (x : A) (i d : Nat) :
    power F (power F x i) d = power F x (i+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg F ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974_c2.main := by
  intro A B φ ψ π X F y hc hF hy fibre hex hfin
  have step (x : Int → A) (hx : fibre x) : fibre (F x) := by
    obtain ⟨hX, hout, hcover⟩ := hF x hx.1
    refine ⟨hX, ?_⟩
    have block (i : Int) : (φ (x i)).map π = ψ (y i) := by
      rw [hc, ← hx.2]
      rfl
    have lengths : (fun i => (φ (x i)).length) = (fun i => (ψ (y i)).length) := by
      funext i
      rw [← block, List.length_map]
    funext r
    obtain ⟨i, j, a, ha, hr⟩ := hcover r
    have e : (ψ (y i))[j]? = some (π a) := by
      rw [← block, List.getElem?_map, ha]
      rfl
    rw [← hr, Function.comp_apply, hout i j a ha, lengths]
    exact (hy.1 i j (π a) e).symm
  obtain ⟨L, hL⟩ := hfin
  have stays (x) (hx : fibre x) (n) : fibre (power F x n) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact step _ ih
  have repeats (x) (hx : fibre x) :
      ∃ i d : Nat, 0 < d ∧ power F x (i+d) = power F x i := by
    obtain ⟨i,j,hij,he⟩ := collision L (power F x) (fun n => hL _ (stays x hx n))
    exact ⟨i,j-i,by omega,by rw [show i+(j-i) = j by omega, he]⟩
  constructor
  · obtain ⟨x,hx⟩ := hex
    obtain ⟨i,d,hd,he⟩ := repeats x hx
    exact ⟨power F x i, stays x hx i, d, hd, (again F x i d).trans he⟩
  · intro inj x hx
    obtain ⟨i,d,hd,he⟩ := repeats x hx
    refine ⟨d,hd,?_⟩
    induction i with
    | zero => simpa [power] using he
    | succ i ih =>
      apply ih
      rw [Nat.succ_add] at he
      exact inj _ _ (stays x hx (i+d)) (stays x hx i) he
